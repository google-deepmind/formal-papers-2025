module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Djameleddine Belgoumri, Mohamed
   Reda Bouadjenek, Hakim Hacid, Imran Razzak, Sunil Aryal, "Rolling Ball Optimizer: Learning by
   ironing out loss landscape wrinkles", arXiv:2505.19527 (v3),
   https://arxiv.org/abs/2505.19527. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19527.Basic
public import PaperLib.Geometry.Euclidean.MedialAxis
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Rolling Ball Optimizer Algorithm and Projection Loop

This module formalizes the Rolling Ball Optimizer (RBO) update dynamics, constraint projection,
infinitesimal radius limit `ρ → 0`, and inner projection gradient-descent loop of
`arXiv:2505.19527v3` under standard Lean axioms.

## Main declarations

- `HasDistanceInvariant`: ball-center distance invariant `d(c, graph f) = ρ`.
- `upwardUnitNormal`, `steepestAscentVec`: upward unit normal `ν(p)` and steepest ascent tangent
  vector `τ(p) = (∇f(θ), ‖∇f(θ)‖²)`.
- `rboProject`, `rboCandidate`, `rboStep`, `rboIterate`, `rboOutput`: constraint projection,
  candidate center, update step, RBO trajectory, output parameter vector, and `ρ → 0` limit.
- `halfDistSqToGraph`, `projLoopStep`, `projLoopIterate`: inner projection objective and
  gradient-descent loop.
- `quadLoss_hasDistanceInvariant`, `quadLoss_rboIterate_invariant`, `quadLoss_witness_oneD`,
  `quadLoss_witness_twoD`: concrete non-vacuity witnesses on `f(θ) = (1 / 2) * ‖θ‖²` in one and
  two dimensions.

## Source correspondence

- `rolling-ball.tex`: `\label{eq:distance-invariant}`,
  `\label{eq:descent-step}`, `\label{eq:projection-step}`, `\label{algo:rolling-ball}`,
  `\label{eq:projection-loop}`.
- `assets/figures/asymptote/rolling-ball.asy`: normal orientation
  and quadratic illustration.
- `main.tex`: infinitesimal radius limit `ρ → 0`.
-/

public section

namespace Papers.arxiv_2505_19527

open Filter Metric Set Topology
open scoped InnerProductSpace Gradient

section DistanceAndTangents

variable {d : ℕ}

/-- Ball-center distance invariant `d(c, graph f) = ρ`. -/
def HasDistanceInvariant (f : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (c : EuclideanSpace ℝ (Fin (d + 1))) : Prop :=
  Metric.infDist c (graph f) = ρ

/-- Definitional unfolding of `HasDistanceInvariant`. -/
theorem hasDistanceInvariant_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (c : EuclideanSpace ℝ (Fin (d + 1))) :
    HasDistanceInvariant f ρ c = (Metric.infDist c (graph f) = ρ) := by
  rfl

/-- Equivalence characterization of `HasDistanceInvariant`. -/
@[simp]
theorem hasDistanceInvariant_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ}
    {c : EuclideanSpace ℝ (Fin (d + 1))} :
    HasDistanceInvariant f ρ c ↔ Metric.infDist c (graph f) = ρ := by
  exact Iff.rfl

/-- Any radius satisfying `HasDistanceInvariant` is nonnegative. -/
theorem HasDistanceInvariant.nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ}
    {c : EuclideanSpace ℝ (Fin (d + 1))} (h : HasDistanceInvariant f ρ c) : 0 ≤ ρ := by
  rw [hasDistanceInvariant_iff] at h; rw [← h]; exact Metric.infDist_nonneg

/-- Upward-pointing unit normal `ν(p) = (-∇f(θ), 1) / √(1 + ‖∇f(θ)‖²)` to `graph f`. -/
noncomputable def upwardUnitNormal (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  (1 / Real.sqrt (1 + ‖∇ f θ‖ ^ 2)) • graphPt d (-∇ f θ) 1

/-- Definitional unfolding of `upwardUnitNormal`. -/
theorem upwardUnitNormal_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    upwardUnitNormal f θ = (1 / Real.sqrt (1 + ‖∇ f θ‖ ^ 2)) • graphPt d (-∇ f θ) 1 := by
  rfl

/-- `upwardUnitNormal f θ` has unit Euclidean norm. -/
@[simp]
theorem norm_upwardUnitNormal (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ‖upwardUnitNormal f θ‖ = 1 := by
  have hr2 : 0 < 1 + ‖∇ f θ‖ ^ 2 := by positivity
  have hr : 0 < Real.sqrt (1 + ‖∇ f θ‖ ^ 2) := Real.sqrt_pos.mpr hr2
  have hgn : ‖graphPt d (-∇ f θ) 1‖ = Real.sqrt (1 + ‖∇ f θ‖ ^ 2) := by
    have hsq : ‖graphPt d (-∇ f θ) 1‖ ^ 2 = Real.sqrt (1 + ‖∇ f θ‖ ^ 2) ^ 2 := by
      rw [norm_sq_graphPt, norm_neg, one_pow, Real.sq_sqrt hr2.le, add_comm]
    exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp hsq
  rw [upwardUnitNormal_def, norm_smul, Real.norm_of_nonneg (by positivity), hgn]
  exact one_div_mul_cancel hr.ne'

/-- `upwardUnitNormal f θ` has strictly positive vertical component. -/
theorem heightProj_upwardUnitNormal_pos (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : 0 < heightProj d (upwardUnitNormal f θ) := by
  rw [upwardUnitNormal_def, map_smul, heightProj_graphPt, smul_eq_mul, mul_one]; positivity

/-- Orthogonality of `upwardUnitNormal f θ` to every tangent vector `(v, Df(θ) v) ∈ T_p Γ`. -/
theorem inner_upwardUnitNormal_tangent {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f θ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪upwardUnitNormal f θ, graphPt d v (fderiv ℝ f θ v)⟫_ℝ = 0 := by
  rw [upwardUnitNormal_def, real_inner_smul_left, inner_graphPt, inner_neg_left,
    one_mul, hf.hasGradientAt.fderiv_apply, neg_add_cancel, mul_zero]

/-- For `p ∈ graph f` and `0 ≤ ρ`, `c = p + ρ • ν(θ)` satisfies `d(c, graph f) ≤ ρ`. -/
theorem infDist_add_upwardUnitNormal_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (θ : EuclideanSpace ℝ (Fin d)) {p : EuclideanSpace ℝ (Fin (d + 1))} (hp : p ∈ graph f) :
    Metric.infDist (p + ρ • upwardUnitNormal f θ) (graph f) ≤ ρ := by
  refine (Metric.infDist_le_dist_of_mem hp).trans_eq ?_
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_upwardUnitNormal,
    Real.norm_of_nonneg hρ, mul_one]

/-- Steepest ascent tangent vector `τ(p) = (∇f(θ), ‖∇f(θ)‖²)` on `graph f`. -/
noncomputable def steepestAscentVec (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  graphPt d (∇ f θ) (‖∇ f θ‖ ^ 2)

/-- Definitional unfolding of `steepestAscentVec`. -/
theorem steepestAscentVec_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    steepestAscentVec f θ = graphPt d (∇ f θ) (‖∇ f θ‖ ^ 2) := by
  rfl

/-- Parameter-space projection of `steepestAscentVec f θ`. -/
@[simp]
theorem paramProj_steepestAscentVec (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : paramProj d (steepestAscentVec f θ) = ∇ f θ := by
  rw [steepestAscentVec_def, paramProj_graphPt]

/-- Vertical height projection of `steepestAscentVec f θ`. -/
@[simp]
theorem heightProj_steepestAscentVec (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : heightProj d (steepestAscentVec f θ) = ‖∇ f θ‖ ^ 2 := by
  rw [steepestAscentVec_def, heightProj_graphPt]

/-- Orthogonality of `upwardUnitNormal f θ` and `steepestAscentVec f θ`. -/
@[simp]
theorem inner_upwardUnitNormal_steepestAscentVec (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ⟪upwardUnitNormal f θ, steepestAscentVec f θ⟫_ℝ = 0 := by
  rw [upwardUnitNormal_def, steepestAscentVec_def, real_inner_smul_left, inner_graphPt,
    inner_neg_left, real_inner_self_eq_norm_sq, one_mul, neg_add_cancel, mul_zero]

/-- The descent displacement `-η • τ(p)` lies in the tangent hyperplane `T_p Γ` and satisfies
`Df(θ)(-η ∇f(θ)) = -η ‖∇f(θ)‖²`. -/
theorem sub_smul_steepestAscentVec_tangent {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f θ) (η : ℝ)
    (p : EuclideanSpace ℝ (Fin (d + 1))) :
    (p - η • steepestAscentVec f θ) - p =
      graphPt d (-η • ∇ f θ) (fderiv ℝ f θ (-η • ∇ f θ)) := by
  rw [sub_sub_cancel_left, steepestAscentVec_def, hf.hasGradientAt.fderiv_apply,
    inner_smul_right, real_inner_self_eq_norm_sq, ← neg_smul, ← graphPt_smul]

/-- Directional derivative of `f` along `-∇f(θ)` equals `-‖∇f(θ)‖² ≤ 0`. -/
theorem hasDerivAt_along_neg_gradient {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f θ) :
    HasDerivAt (fun t : ℝ ↦ f (θ - t • ∇ f θ)) (-(‖∇ f θ‖ ^ 2)) 0 := by
  have hpath : HasDerivAt (fun t : ℝ ↦ θ - t • ∇ f θ) (-∇ f θ) 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) θ).add ((hasDerivAt_id (0 : ℝ)).smul_const (-∇ f θ))
    rw [zero_add, one_smul] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp [sub_eq_add_neg])
  have hcomp : HasDerivAt (f ∘ fun t : ℝ ↦ θ - t • ∇ f θ) (fderiv ℝ f θ (-∇ f θ)) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hpath (by simp)
  rw [hf.hasGradientAt.fderiv_apply, inner_neg_right, real_inner_self_eq_norm_sq] at hcomp
  exact hcomp

end DistanceAndTangents

section ProjectionAndIteration

variable {d : ℕ}

/-- For continuous `f`, the nearest-point set `Metric.metricProjSet (graph f) c̃` is nonempty. -/
theorem metricProjSet_graph_nonempty {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (c_tilde : EuclideanSpace ℝ (Fin (d + 1))) :
    (Metric.metricProjSet (graph f) c_tilde).Nonempty :=
  Metric.metricProjSet_nonempty (graph_nonempty f) (isClosed_graph hf) c_tilde

/-- Nearest-point projection `proj_Γ(c̃)` onto `graph f`. -/
noncomputable def rboProject (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c_tilde : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  Metric.nearestPointProj (graph f) c_tilde

/-- Definitional unfolding of `rboProject`. -/
theorem rboProject_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c_tilde : EuclideanSpace ℝ (Fin (d + 1))) :
    rboProject f c_tilde = Metric.nearestPointProj (graph f) c_tilde := by
  rfl

/-- For continuous `f`, `rboProject f c̃` lies on `graph f`. -/
theorem rboProject_mem_graph {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (c_tilde : EuclideanSpace ℝ (Fin (d + 1))) : rboProject f c_tilde ∈ graph f :=
  Metric.nearestPointProj_mem (metricProjSet_graph_nonempty hf c_tilde)

/-- `rboProject f c̃` minimizes squared Euclidean distance `‖p - c̃‖²` over all `p ∈ graph f`. -/
theorem rboProject_minimizes_dist_sq {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (c_tilde : EuclideanSpace ℝ (Fin (d + 1))) {p : EuclideanSpace ℝ (Fin (d + 1))}
    (hp : p ∈ graph f) : ‖rboProject f c_tilde - c_tilde‖ ^ 2 ≤ ‖p - c_tilde‖ ^ 2 := by
  have hdist := Metric.dist_nearestPointProj_le (metricProjSet_graph_nonempty hf c_tilde) hp
  rw [dist_comm c_tilde _, dist_comm c_tilde p, dist_eq_norm, dist_eq_norm] at hdist
  exact pow_le_pow_left₀ (norm_nonneg _) hdist 2

/-- Candidate ball center `(θ, f(θ)) + ρ ν(θ) - η τ(θ)`. -/
noncomputable def rboCandidate (f : EuclideanSpace ℝ (Fin d) → ℝ) (ρ η : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  graphPt d θ (f θ) + ρ • upwardUnitNormal f θ - η • steepestAscentVec f θ

/-- Definitional unfolding of `rboCandidate`. -/
theorem rboCandidate_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (ρ η : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    rboCandidate f ρ η θ =
      graphPt d θ (f θ) + ρ • upwardUnitNormal f θ - η • steepestAscentVec f θ := by
  rfl

/-- At `ρ = 0`, `paramProj d (rboCandidate f 0 η θ)` equals the gradient-descent step
`θ - η ∇f(θ)`. -/
theorem paramProj_rboCandidate_zero (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : paramProj d (rboCandidate f 0 η θ) = θ - η • ∇ f θ := by
  rw [rboCandidate_def, zero_smul, add_zero, map_sub, map_smul, paramProj_graphPt,
    paramProj_steepestAscentVec]

/-- Infinitesimal radius limit: `rboCandidate f ρ η θ → (θ, f(θ)) - η τ(θ)` as `ρ → 0`, with
parameter-space limit `θ - η ∇f(θ)`. -/
theorem tendsto_rboCandidate_zero (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun ρ ↦ rboCandidate f ρ η θ) (𝓝 0)
      (𝓝 (graphPt d θ (f θ) - η • steepestAscentVec f θ)) := by
  have hlim : Tendsto (fun ρ : ℝ ↦ graphPt d θ (f θ) + ρ • upwardUnitNormal f θ -
      η • steepestAscentVec f θ) (𝓝 0)
      (𝓝 (graphPt d θ (f θ) + (0 : ℝ) • upwardUnitNormal f θ - η • steepestAscentVec f θ)) :=
    (tendsto_const_nhds.add (tendsto_id.smul tendsto_const_nhds)).sub tendsto_const_nhds
  simpa [rboCandidate_def] using hlim

/-- Single RBO update mapping contact point `p_t` to `p_{t+1}` via descent and projection. -/
noncomputable def rboStep (f : EuclideanSpace ℝ (Fin d) → ℝ) (ρ η : ℝ)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  rboProject f
    (p + ρ • upwardUnitNormal f (paramProj d p) - η • steepestAscentVec f (paramProj d p))

/-- Definitional unfolding of `rboStep`. -/
theorem rboStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (ρ η : ℝ)
    (p : EuclideanSpace ℝ (Fin (d + 1))) :
    rboStep f ρ η p = rboProject f (p + ρ • upwardUnitNormal f (paramProj d p) -
      η • steepestAscentVec f (paramProj d p)) := by
  rfl

/-- Quantitative bound comparing the projected RBO parameter update to `θ - η ∇f(θ)`. -/
theorem dist_paramProj_rboStep_gd_le {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (ρ η : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    dist (paramProj d (rboStep f ρ η (graphPt d θ (f θ)))) (θ - η • ∇ f θ) ≤
      |f (θ - η • ∇ f θ) - (f θ - η * ‖∇ f θ‖ ^ 2)| + 2 * |ρ| := by
  let c_rho := rboCandidate f ρ η θ
  let c_0 := rboCandidate f 0 η θ
  let p_rho := rboStep f ρ η (graphPt d θ (f θ))
  let q_gd := graphPt d (θ - η • ∇ f θ) (f (θ - η • ∇ f θ))
  have hp_eq : p_rho = rboProject f c_rho := by
    dsimp only [p_rho, c_rho]; rw [rboStep_def, rboCandidate_def, paramProj_graphPt]
  have hc0_eq : c_0 = graphPt d (θ - η • ∇ f θ) (f θ - η * ‖∇ f θ‖ ^ 2) := by
    dsimp only [c_0]
    rw [rboCandidate_def, zero_smul, add_zero, steepestAscentVec_def, ← graphPt_smul, ← graphPt_sub]
  have hproj_le : dist (paramProj d p_rho) (θ - η • ∇ f θ) ≤ dist p_rho c_0 := by
    rw [← paramProj_rboCandidate_zero f η θ, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_paramProj_le (p_rho - c_0)
  have hdist_c : dist c_rho c_0 = |ρ| := by
    dsimp only [c_rho, c_0]
    rw [rboCandidate_def, rboCandidate_def, zero_smul, add_zero, dist_eq_norm]
    have hsub : (graphPt d θ (f θ) + ρ • upwardUnitNormal f θ - η • steepestAscentVec f θ) -
        (graphPt d θ (f θ) - η • steepestAscentVec f θ) = ρ • upwardUnitNormal f θ := by abel
    rw [hsub, norm_smul, norm_upwardUnitNormal, Real.norm_eq_abs, mul_one]
  have hdist_min : dist p_rho c_rho ≤ dist q_gd c_rho := by
    rw [hp_eq, dist_comm (rboProject f c_rho) c_rho, dist_comm q_gd c_rho]
    exact Metric.dist_nearestPointProj_le (metricProjSet_graph_nonempty hf c_rho)
      (graphPt_self_mem_graph f _)
  have hdist_gd : dist q_gd c_0 = |f (θ - η • ∇ f θ) - (f θ - η * ‖∇ f θ‖ ^ 2)| := by
    rw [hc0_eq]; dsimp only [q_gd]; rw [dist_eq_norm, ← graphPt_sub, sub_self, norm_graphPt_zero]
  have h1 := dist_triangle p_rho c_rho c_0
  have h2 := dist_triangle q_gd c_0 c_rho
  rw [dist_comm c_0 c_rho] at h2; linarith

/-- Paired RBO center-and-contact iterate sequence `(c_t, p_t)`. -/
noncomputable def rboIterate (f : EuclideanSpace ℝ (Fin d) → ℝ) (ρ η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (d + 1))
  | 0 => (graphPt d θ₀ (f θ₀) + ρ • upwardUnitNormal f θ₀, graphPt d θ₀ (f θ₀))
  | t + 1 =>
      let cp := rboIterate f ρ η θ₀ t
      let p_next := rboProject f (cp.1 - η • steepestAscentVec f (paramProj d cp.2))
      (p_next + ρ • upwardUnitNormal f (paramProj d p_next), p_next)

/-- Initial `(c₀, p₀)` pair in `rboIterate`. -/
@[simp]
theorem rboIterate_zero (f : EuclideanSpace ℝ (Fin d) → ℝ) (ρ η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    rboIterate f ρ η θ₀ 0 =
      (graphPt d θ₀ (f θ₀) + ρ • upwardUnitNormal f θ₀, graphPt d θ₀ (f θ₀)) := by
  rfl

/-- Inductive step formula for `rboIterate`. -/
@[simp]
theorem rboIterate_succ (f : EuclideanSpace ℝ (Fin d) → ℝ) (ρ η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    rboIterate f ρ η θ₀ (t + 1) =
      let cp := rboIterate f ρ η θ₀ t
      let p_next := rboProject f (cp.1 - η • steepestAscentVec f (paramProj d cp.2))
      (p_next + ρ • upwardUnitNormal f (paramProj d p_next), p_next) := by
  rfl

/-- At every step `t`, `c_t = p_t + ρ • ν(paramProj d p_t)`. -/
theorem rboIterate_fst_eq (f : EuclideanSpace ℝ (Fin d) → ℝ) (ρ η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (rboIterate f ρ η θ₀ t).1 =
      (rboIterate f ρ η θ₀ t).2 +
        ρ • upwardUnitNormal f (paramProj d (rboIterate f ρ η θ₀ t).2) := by
  cases t <;> simp

/-- For continuous `f`, every contact point `(rboIterate f ρ η θ₀ t).2` lies on `graph f`. -/
theorem rboIterate_snd_mem_graph {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (ρ η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (rboIterate f ρ η θ₀ t).2 ∈ graph f := by
  cases t with
  | zero => simp
  | succ t => simp only [rboIterate_succ]; exact rboProject_mem_graph hf _

/-- Output parameter vector `θ^*` extracted from the `T`-th contact iterate `p_T`. -/
noncomputable def rboOutput (f : EuclideanSpace ℝ (Fin d) → ℝ) (ρ η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) : EuclideanSpace ℝ (Fin d) :=
  paramProj d (rboIterate f ρ η θ₀ T).2

/-- Definitional unfolding of `rboOutput`. -/
theorem rboOutput_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (ρ η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    rboOutput f ρ η θ₀ T = paramProj d (rboIterate f ρ η θ₀ T).2 := by
  rfl

/-- For continuous `f`, `(θ^*, f(θ^*)) = p_T` holds at every iteration horizon `T`. -/
theorem graphPt_rboOutput_eq {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (ρ η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    graphPt d (rboOutput f ρ η θ₀ T) (f (rboOutput f ρ η θ₀ T)) =
      (rboIterate f ρ η θ₀ T).2 := by
  rw [rboOutput_def, ← mem_graph_iff.mp (rboIterate_snd_mem_graph hf ρ η θ₀ T),
    graphPt_paramProj_heightProj]

end ProjectionAndIteration

section ProjectionLoop

variable {d : ℕ}

/-- Half-squared distance objective `(1 / 2) * dist (θ, f(θ)) c̃ ^ 2` for graph projection. -/
noncomputable def halfDistSqToGraph (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c_tilde : EuclideanSpace ℝ (Fin (d + 1))) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * dist (graphPt d θ (f θ)) c_tilde ^ 2

/-- Definitional unfolding of `halfDistSqToGraph`. -/
theorem halfDistSqToGraph_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c_tilde : EuclideanSpace ℝ (Fin (d + 1))) (θ : EuclideanSpace ℝ (Fin d)) :
    halfDistSqToGraph f c_tilde θ = (1 / 2 : ℝ) * dist (graphPt d θ (f θ)) c_tilde ^ 2 := by
  rfl

/-- Exact gradient of `halfDistSqToGraph` when `f` is differentiable at `θ`. -/
theorem hasGradientAt_halfDistSqToGraph {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (c_tilde : EuclideanSpace ℝ (Fin (d + 1))) {θ : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f θ) :
    HasGradientAt (halfDistSqToGraph f c_tilde)
      ((θ - paramProj d c_tilde) + (f θ - heightProj d c_tilde) • ∇ f θ) θ := by
  set θ_tilde := paramProj d c_tilde
  set y_tilde := heightProj d c_tilde
  have h1 : HasFDerivAt (fun ϑ ↦ (1 / 2 : ℝ) * ‖ϑ - θ_tilde‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (θ - θ_tilde)) θ :=
    (((hasFDerivAt_id θ).sub_const θ_tilde).norm_sq.const_mul (1 / 2 : ℝ)).congr_fderiv
      (by ext v; simp [two_nsmul]; ring)
  have hf_fd : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (∇ f θ)) θ :=
    hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt
  have h2 : HasFDerivAt (fun ϑ ↦ (1 / 2 : ℝ) * (f ϑ - y_tilde) ^ 2)
      ((f θ - y_tilde) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (∇ f θ)) θ :=
    (((hf_fd.sub_const y_tilde).pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv
      (by ext v; simp; ring)
  have hsum := h1.add h2
  change HasFDerivAt (fun ϑ ↦ (1 / 2 : ℝ) * ‖ϑ - θ_tilde‖ ^ 2 + (1 / 2 : ℝ) * (f ϑ - y_tilde) ^ 2)
    _ θ at hsum
  have heq : (fun ϑ ↦ halfDistSqToGraph f c_tilde ϑ) =
      fun ϑ ↦ (1 / 2 : ℝ) * ‖ϑ - θ_tilde‖ ^ 2 + (1 / 2 : ℝ) * (f ϑ - y_tilde) ^ 2 := by
    ext ϑ
    rw [halfDistSqToGraph_def]
    nth_rw 1 [← graphPt_paramProj_heightProj c_tilde]
    rw [dist_sq_graphPt, dist_eq_norm]; ring
  rw [← heq] at hsum
  refine hasGradientAt_iff_hasFDerivAt.mpr (hsum.congr_fderiv ?_)
  rw [map_add, map_smul]

/-- One step of the inner projection gradient-descent loop with step size `γ`. -/
noncomputable def projLoopStep (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c_tilde : EuclideanSpace ℝ (Fin (d + 1))) (γ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  θ - γ • ((θ - paramProj d c_tilde) + (f θ - heightProj d c_tilde) • ∇ f θ)

/-- Definitional unfolding of `projLoopStep`. -/
theorem projLoopStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c_tilde : EuclideanSpace ℝ (Fin (d + 1))) (γ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    projLoopStep f c_tilde γ θ =
      θ - γ • ((θ - paramProj d c_tilde) + (f θ - heightProj d c_tilde) • ∇ f θ) := by
  rfl

/-- `projLoopStep` equals gradient descent `θ - γ • ∇ (halfDistSqToGraph f c̃) θ`. -/
theorem projLoopStep_eq_gradient {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (c_tilde : EuclideanSpace ℝ (Fin (d + 1))) (γ : ℝ) {θ : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f θ) :
    projLoopStep f c_tilde γ θ = θ - γ • ∇ (halfDistSqToGraph f c_tilde) θ := by
  rw [projLoopStep_def, (hasGradientAt_halfDistSqToGraph c_tilde hf).gradient]

/-- Iterative inner projection gradient-descent sequence `θ^(k)`. -/
noncomputable def projLoopIterate (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c_tilde : EuclideanSpace ℝ (Fin (d + 1))) (γ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => θ₀
  | k + 1 => projLoopStep f c_tilde γ (projLoopIterate f c_tilde γ θ₀ k)

/-- Initial iterate of `projLoopIterate`. -/
@[simp]
theorem projLoopIterate_zero (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c_tilde : EuclideanSpace ℝ (Fin (d + 1))) (γ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    projLoopIterate f c_tilde γ θ₀ 0 = θ₀ := by
  rfl

/-- Recursive step of `projLoopIterate`. -/
@[simp]
theorem projLoopIterate_succ (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c_tilde : EuclideanSpace ℝ (Fin (d + 1))) (γ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (k : ℕ) :
    projLoopIterate f c_tilde γ θ₀ (k + 1) =
      projLoopStep f c_tilde γ (projLoopIterate f c_tilde γ θ₀ k) := by
  rfl

end ProjectionLoop

section QuadraticWitness

/-- Exact gradient of the quadratic loss `f(θ) = (1 / 2) * ‖θ‖²` on `ℝ^d`. -/
theorem hasGradientAt_quadLoss {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun ϑ : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖ϑ‖ ^ 2) θ θ := by
  have h := ((hasFDerivAt_id θ).norm_sq).const_mul (1 / 2 : ℝ)
  refine hasGradientAt_iff_hasFDerivAt.mpr (h.congr_fderiv ?_)
  ext v; simp [two_nsmul]; ring

/-- For `f(θ) = (1 / 2) * ‖θ‖²` and `0 ≤ ρ ≤ 1`, `HasDistanceInvariant f ρ c` holds at every
normal ball center `c = (θ, f(θ)) + ρ • ν(θ)`. -/
theorem quadLoss_hasDistanceInvariant {d : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin d)) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    HasDistanceInvariant f ρ (graphPt d θ (f θ) + ρ • upwardUnitNormal f θ) := by
  intro f
  set c := graphPt d θ (f θ) + ρ • upwardUnitNormal f θ
  set r := Real.sqrt (1 + ‖θ‖ ^ 2)
  have hr2 : 0 < 1 + ‖θ‖ ^ 2 := by positivity
  have hr_sq : r ^ 2 = 1 + ‖θ‖ ^ 2 := Real.sq_sqrt hr2.le
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
  have hgrad : ∇ f θ = θ := (hasGradientAt_quadLoss θ).gradient
  have hc_eq : c = graphPt d (θ - (ρ / r) • θ) (f θ + ρ / r) := by
    simp only [c, upwardUnitNormal_def, hgrad]
    rw [← graphPt_smul, ← graphPt_smul, ← graphPt_add]
    congr 1
    · rw [smul_neg, smul_neg, smul_smul, sub_eq_add_neg, mul_one_div]
    · ring
  rw [hasDistanceInvariant_iff]
  refine le_antisymm (infDist_add_upwardUnitNormal_le hρ0 θ (graphPt_self_mem_graph f θ)) ?_
  refine (Metric.le_infDist (graph_nonempty f)).mpr fun q hq ↦ ?_
  have hq_eq : q = graphPt d (paramProj d q) (f (paramProj d q)) := by
    conv_lhs => rw [← graphPt_paramProj_heightProj q, mem_graph_iff.mp hq]
  set ϑ := paramProj d q
  have hsq : dist (graphPt d ϑ (f ϑ)) c ^ 2 =
      ρ ^ 2 + (1 - ρ / r) * ‖ϑ - θ‖ ^ 2 + (1 / 4 : ℝ) * (‖ϑ‖ ^ 2 - ‖θ‖ ^ 2) ^ 2 := by
    rw [hc_eq, dist_sq_graphPt, dist_eq_norm]
    have hnorm_sub : ‖ϑ - (θ - (ρ / r) • θ)‖ ^ 2 =
        ‖ϑ - θ‖ ^ 2 + 2 * (ρ / r) * ⟪ϑ - θ, θ⟫_ℝ + (ρ / r) ^ 2 * ‖θ‖ ^ 2 := by
      have hsplit : ϑ - (θ - (ρ / r) • θ) = (ϑ - θ) + (ρ / r) • θ := by abel
      rw [hsplit, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]; ring
    have hinner_id : 2 * ⟪ϑ - θ, θ⟫_ℝ - (‖ϑ‖ ^ 2 - ‖θ‖ ^ 2) = -‖ϑ - θ‖ ^ 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm]; ring
    have hrho_id : (ρ / r) ^ 2 * ‖θ‖ ^ 2 + (ρ / r) ^ 2 = ρ ^ 2 := by
      have hmul : (ρ / r) ^ 2 * (‖θ‖ ^ 2 + 1) = ρ ^ 2 := by
        rw [div_pow, ← add_comm 1 (‖θ‖ ^ 2), ← hr_sq]; field_simp [hr_ne]
      linarith
    rw [hnorm_sub]; dsimp only [f]; linear_combination (ρ / r) * hinner_id + hrho_id
  have hcoef : 0 ≤ 1 - ρ / r := by
    have hr1 : 1 ≤ r := by
      nth_rw 1 [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖θ‖])
    have hdiv : ρ / r ≤ 1 := (div_le_one (by linarith)).mpr (hρ1.trans hr1)
    linarith
  have hpow_ge : ρ ^ 2 ≤ dist (graphPt d ϑ (f ϑ)) c ^ 2 := by
    rw [hsq]; nlinarith [sq_nonneg ‖ϑ - θ‖, sq_nonneg (‖ϑ‖ ^ 2 - ‖θ‖ ^ 2)]
  rw [hq_eq, dist_comm]
  nlinarith [dist_nonneg (x := graphPt d ϑ (f ϑ)) (y := c)]

/-- Along any `rboIterate` trajectory on `f(θ) = (1 / 2) * ‖θ‖²` with `0 ≤ ρ ≤ 1`,
`HasDistanceInvariant f ρ (rboIterate f ρ η θ₀ t).1` holds for all `t`. -/
theorem quadLoss_rboIterate_invariant {d : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    HasDistanceInvariant f ρ (rboIterate f ρ η θ₀ t).1 := by
  intro f
  have hf : Continuous f := continuous_const.mul (continuous_norm.pow 2)
  have hmem := rboIterate_snd_mem_graph hf ρ η θ₀ t
  have hp_eq : (rboIterate f ρ η θ₀ t).2 =
      graphPt d (paramProj d (rboIterate f ρ η θ₀ t).2)
        (f (paramProj d (rboIterate f ρ η θ₀ t).2)) := by
    conv_lhs =>
      rw [← graphPt_paramProj_heightProj (rboIterate f ρ η θ₀ t).2, mem_graph_iff.mp hmem]
  have hinv := quadLoss_hasDistanceInvariant hρ0 hρ1 (paramProj d (rboIterate f ρ η θ₀ t).2)
  dsimp only at hinv
  rw [rboIterate_fst_eq, hp_eq, paramProj_graphPt]
  exact hinv

/-- Concrete 1D non-vacuity witness on `f(θ) = (1 / 2) * ‖θ‖²` with `ρ = 2 / 5` and `η = 4 / 5`. -/
theorem quadLoss_witness_oneD :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2
    let θ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (9 / 5 : ℝ))
    let ρ : ℝ := 2 / 5
    let η : ℝ := 4 / 5
    0 < ρ ∧ 0 < η ∧ ∇ f θ₀ ≠ 0 ∧ steepestAscentVec f θ₀ ≠ 0 ∧
      ⟪upwardUnitNormal f θ₀, steepestAscentVec f θ₀⟫_ℝ = 0 ∧
      (∀ t : ℕ, HasDistanceInvariant f ρ (rboIterate f ρ η θ₀ t).1) ∧
      projLoopStep f (rboCandidate f ρ η θ₀) (1 / 2) θ₀ =
        θ₀ - (1 / 2 : ℝ) • ∇ (halfDistSqToGraph f (rboCandidate f ρ η θ₀)) θ₀ := by
  intro f θ₀ ρ η
  have hθ₀ : θ₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
    norm_num [θ₀] at h0
  have hgrad : ∇ f θ₀ = θ₀ := (hasGradientAt_quadLoss θ₀).gradient
  have htau : steepestAscentVec f θ₀ ≠ 0 := by
    intro h
    have hp := congrArg (paramProj 1) h
    rw [paramProj_steepestAscentVec, map_zero, hgrad] at hp
    exact hθ₀ hp
  have hdiff : DifferentiableAt ℝ f θ₀ := (hasGradientAt_quadLoss θ₀).differentiableAt
  refine ⟨by norm_num, by norm_num, ?_, htau, inner_upwardUnitNormal_steepestAscentVec f θ₀,
    fun t ↦ quadLoss_rboIterate_invariant (by norm_num) (by norm_num) η θ₀ t,
    projLoopStep_eq_gradient _ (1 / 2) hdiff⟩
  rwa [hgrad]

/-- Multi-dimensional (`d = 2`) non-vacuity witness on `f(θ) = (1 / 2) * ‖θ‖²` at `θ₀ = (1, -2)`
with `ρ = 2 / 5` and `η = 4 / 5`. -/
theorem quadLoss_witness_twoD :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
    let ρ : ℝ := 2 / 5
    let η : ℝ := 4 / 5
    0 < ρ ∧ 0 < η ∧ θ₀ 0 ≠ 0 ∧ θ₀ 1 ≠ 0 ∧ ∇ f θ₀ ≠ 0 ∧ steepestAscentVec f θ₀ ≠ 0 ∧
      ⟪upwardUnitNormal f θ₀, steepestAscentVec f θ₀⟫_ℝ = 0 ∧
      (∀ t : ℕ, HasDistanceInvariant f ρ (rboIterate f ρ η θ₀ t).1) ∧
      projLoopStep f (rboCandidate f ρ η θ₀) (1 / 2) θ₀ =
        θ₀ - (1 / 2 : ℝ) • ∇ (halfDistSqToGraph f (rboCandidate f ρ η θ₀)) θ₀ := by
  intro f θ₀ ρ η
  have h0 : θ₀ 0 ≠ 0 := by simp [θ₀]
  have h1 : θ₀ 1 ≠ 0 := by simp [θ₀]
  have hθ₀ : θ₀ ≠ 0 := fun h ↦
    h0 (by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h)
  have hgrad : ∇ f θ₀ = θ₀ := (hasGradientAt_quadLoss θ₀).gradient
  have htau : steepestAscentVec f θ₀ ≠ 0 := by
    intro h
    have hp := congrArg (paramProj 2) h
    rw [paramProj_steepestAscentVec, map_zero, hgrad] at hp
    exact hθ₀ hp
  have hdiff : DifferentiableAt ℝ f θ₀ := (hasGradientAt_quadLoss θ₀).differentiableAt
  refine ⟨by norm_num, by norm_num, h0, h1, ?_, htau,
    inner_upwardUnitNormal_steepestAscentVec f θ₀,
    fun t ↦ quadLoss_rboIterate_invariant (by norm_num) (by norm_num) η θ₀ t,
    projLoopStep_eq_gradient _ (1 / 2) hdiff⟩
  rwa [hgrad]

end QuadraticWitness

end Papers.arxiv_2505_19527
