module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woocheol Choi, Piljae Jang, "Adaptive
   Consensus with Exponential Decay", arXiv:2506.07203 (v1), https://arxiv.org/abs/2506.07203v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Bornology.Basic
public import Papers.arxiv_2506_07203.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Monoid
import Papers.arxiv_2506_07203.Krasovskii

/-!
# Exponential Convergence of Concurrent-Learning Adaptive Consensus

This module formalizes the unquantized closed-loop trajectory theory, Lyapunov dissipation
identity, quantitative exponential consensus and parameter-estimation convergence theorems, and
global classical trajectory existence under standard Lean axioms for Woocheol Choi and Piljae
Jang, *Adaptive Consensus with Exponential Decay*, `arXiv:2506.07203v1`:

1. **Closed-loop trajectories and open-loop equivalence**:
   `IsAdaptiveConsensusTrajectory` characterizes classical forward trajectories `(x, θHat)` on
   `[t₀, ∞)` of the closed-loop uncertain multi-agent system paired with the concurrent-learning
   parameter adaptation law, and `isAdaptiveConsensusTrajectory_iff_openLoopDynamics` establishes
   exact equivalence with `IsOpenLoopDynamics` driven by `adaptiveControl`.
2. **Balanced consensus-parameter Lyapunov functional and exact derivative identity**:
   `consensusLyapunov` combines the Kronecker Laplacian quadratic form
   $x^\top (\mathcal{L} \otimes P) x$ with the total squared parameter estimation error
   $\sum_{i=1}^n \|\tilde{\theta}_i\|_2^2$ so that along every closed-loop trajectory solving the
   algebraic Riccati equation $A^\top P + P A - P B B^\top P + I_p = 0$, the state-uncertainty
   coupling cancels identically (`hasDerivWithinAt_consensusLyapunov`), leaving pure Kronecker
   state dissipation and historical Gram parameter dissipation.
3. **Exponential decay rate and quantitative consensus/parameter convergence**:
   Under `2 ≤ n`, graph connectivity, the coupling-gain threshold
   $\alpha \ge 1 / (2 \alpha(\mathcal{L}))$, `IsConsensusARE` (or continuous-time stabilizability
   via `areSolution`), and Concurrent Learning Condition 1 (`IsConditionOne`), `consensusLyapunov`
   decays at the strictly positive exponential rate `adaptiveDecayRate`
   (`consensusLyapunov_le_exp_mul`), yielding explicit exponential bounds on the squared consensus
   error, pairwise configuration diameter `Dynamics.configDiam`, asymptotic consensus
   `Dynamics.ConvergesToConsensus`, and per-agent parameter estimation error
   (`adaptive_consensus_exp_decay`, `adaptive_consensus_exp_decay_of_stabilizable`,
   `convergesToConsensus_of_adaptive_trajectory`, `tendsto_thetaHat_atTop`).
4. **Global classical trajectory existence**:
   Under the standing continuity and boundedness assumptions on the regressor maps $\Phi_i$
   (`Continuous (Function.uncurry (Φ i))` and `Bornology.IsBounded (Set.range ...)`),
   `exists_adaptiveConsensusTrajectory` constructs a global classical trajectory `(x, θHat)` from
   every initial configuration `(t₀, x₀, θHat₀)` via
   `exists_global_classical_sol_of_continuous_linearGrowth`.

## Main declarations

- **Closed-loop adaptive consensus trajectories**:
  `IsAdaptiveConsensusTrajectory`, `isAdaptiveConsensusTrajectory_def`,
  `isAdaptiveConsensusTrajectory_iff`, `isAdaptiveConsensusTrajectory_iff_openLoopDynamics`.
- **Lyapunov functional and derivative identity**:
  `consensusLyapunov`, `consensusLyapunov_def`, `consensusLyapunov_nonneg`,
  `hasDerivWithinAt_consensusLyapunov`.
- **Exponential consensus and parameter estimation**:
  `adaptiveDecayRate`, `adaptiveDecayRate_def`, `adaptiveDecayRate_pos`,
  `consensusLyapunov_le_exp_mul`, `consensusErr_sq_le_exp_mul`, `configDiam_le_exp_mul`,
  `convergesToConsensus_of_adaptive_trajectory`, `paramErr_norm_sq_le_exp_mul`,
  `tendsto_thetaHat_atTop`, `adaptive_consensus_exp_decay`,
  `adaptive_consensus_exp_decay_of_stabilizable`.
- **Global classical trajectory existence**:
  `exists_adaptiveConsensusTrajectory`.

## Source correspondence

Corresponds to `AdCL_v7.tex` (`arXiv:2506.07203v1`):
- Section 2.2, Theorem 2.2 (`\label{thm-1}`, lines 235–241):
  `IsAdaptiveConsensusTrajectory`, `isAdaptiveConsensusTrajectory_iff_openLoopDynamics`,
  `adaptive_consensus_exp_decay`, `adaptive_consensus_exp_decay_of_stabilizable`,
  `convergesToConsensus_of_adaptive_trajectory`, `tendsto_thetaHat_atTop`,
  `exists_adaptiveConsensusTrajectory`.
- Section 3, Lyapunov derivative and dissipation estimates (`\label{section3}`, lines 282–347):
  `consensusLyapunov`, `hasDerivWithinAt_consensusLyapunov`, `adaptiveDecayRate`,
  `consensusLyapunov_le_exp_mul`, `consensusErr_sq_le_exp_mul`, `configDiam_le_exp_mul`,
  `paramErr_norm_sq_le_exp_mul`.

## Formalization notes

- In Section 3 (line 290, Eq. (3.1)), the preprint writes coefficient $\frac{1}{2}$ on
  $\sum_{i=1}^n \mathrm{tr}(\tilde{\theta}_i^\top \tilde{\theta}_i)$ while writing $-2$ on the
  state-uncertainty cross term $-2 \tilde{\Theta}^\top \Phi^\top (\mathcal{L} \otimes B^\top P) x$
  in Eq. (3.2) (`\label{eq-3-20}`, lines 298–302). Weighting the parameter-error sum by $1$ in
  `consensusLyapunov` matches its time derivative $2 \sum_{i=1}^n \tilde{\theta}_i^\top
  \dot{\hat{\theta}}_i$ to $-2 \tilde{\Theta}^\top \Phi^\top (\mathcal{L} \otimes B^\top P) x$
  without altering the ODE, controller, adaptation law, hypotheses, or exponential stability
  conclusion (scaling the concurrent-learning dissipation term by $2$).
- In Theorem 2.2 (`\label{thm-1}`, lines 235–241), the standing assumptions $n \ge 2$, graph
  connectivity, stabilizability / `IsConsensusARE`, and the coupling-gain lower bound
  $\alpha \ge 1 / (2 \alpha(\mathcal{L}))$ used in Section 3 (line 322) are stated explicitly in
  the theorem hypotheses.
-/

@[expose] public section

namespace Papers.arxiv_2506_07203

open Filter Metric PaperLib Set
open scoped Matrix Kronecker Matrix.Norms.Elementwise Topology

/-! ### 1. Private Calculus and Norm Helpers -/

section PrivateHelpers

private lemma dotProduct_mulVec_symm_local {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (u v : ι → ℝ) : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← hM.eq, Matrix.vecMul_transpose, dotProduct_comm, hM.eq]

private lemma transpose_mulVec_dotProduct_local {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix ι₁ ι₂ ℝ) (u : ι₁ → ℝ) (v : ι₂ → ℝ) : Mᵀ *ᵥ u ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]

private lemma hasDerivWithinAt_quadForm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {z : ℝ → ι → ℝ} {dz : ι → ℝ} {s : Set ℝ} {t : ℝ} (hz : HasDerivWithinAt z dz s t) :
    HasDerivWithinAt (fun τ ↦ z τ ⬝ᵥ (M *ᵥ z τ)) (2 * (z t ⬝ᵥ (M *ᵥ dz))) s t := by
  have hdi : ∀ i : ι, HasDerivWithinAt (fun τ ↦ z τ i) (dz i) s t := hasDerivWithinAt_pi.mp hz
  have hsum := HasDerivWithinAt.sum (u := Finset.univ) fun i _ ↦
    HasDerivWithinAt.sum (u := Finset.univ) fun j _ ↦ ((hdi i).mul (hdi j)).const_mul (M i j)
  have hval : (∑ i : ι, ∑ j : ι, M i j * (dz i * z t j + z t i * dz j)) =
      2 * (z t ⬝ᵥ (M *ᵥ dz)) := by
    have hsplit : (∑ i : ι, ∑ j : ι, M i j * (dz i * z t j + z t i * dz j)) =
        (∑ i : ι, ∑ j : ι, M i j * (dz i * z t j)) +
          ∑ i : ι, ∑ j : ι, M i j * (z t i * dz j) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    have hfirst : (∑ i : ι, ∑ j : ι, M i j * (dz i * z t j)) =
        ∑ j : ι, ∑ i : ι, M j i * (z t j * dz i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hij : M j i = M i j := congrFun (congrFun hM i) j
      rw [hij]; ring
    have hrhs : z t ⬝ᵥ (M *ᵥ dz) = ∑ i : ι, ∑ j : ι, M i j * (z t i * dz j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hfirst, ← hrhs, two_mul]
  refine (hsum.congr_deriv hval).congr (fun τ _ ↦ ?_) ?_
  · simp only [Finset.sum_apply, Pi.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · simp only [Finset.sum_apply, Pi.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hasDerivWithinAt_dotProduct_self {ι : Type*} [Fintype ι] {z : ℝ → ι → ℝ}
    {dz : ι → ℝ} {s : Set ℝ} {t : ℝ} (hz : HasDerivWithinAt z dz s t) :
    HasDerivWithinAt (fun τ ↦ z τ ⬝ᵥ z τ) (2 * (z t ⬝ᵥ dz)) s t := by
  classical
  simpa only [Matrix.one_mulVec] using hasDerivWithinAt_quadForm Matrix.isSymm_one hz

private lemma norm_sq_toLp_vec {d : ℕ} (w : Fin d → ℝ) :
    ‖WithLp.toLp 2 w‖ ^ 2 = w ⬝ᵥ w := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq, Real.norm_eq_abs]

private lemma norm_mulVec_le {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (v : Fin c → ℝ) :
    ‖M *ᵥ v‖ ≤ (∑ i : Fin r, ∑ j : Fin c, |M i j|) * ‖v‖ := by
  have hsum_nn : 0 ≤ ∑ i : Fin r, ∑ j : Fin c, |M i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hsum_nn (norm_nonneg v))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc |∑ j : Fin c, M i j * v j|
      ≤ ∑ j : Fin c, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin c, |M i j| * |v j| :=
        Finset.sum_congr rfl fun j _ ↦ abs_mul (M i j) (v j)
    _ ≤ ∑ j : Fin c, |M i j| * ‖v‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j)
          (abs_nonneg _)
    _ = (∑ j : Fin c, |M i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i' : Fin r, ∑ j : Fin c, |M i' j|) * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun i' : Fin r ↦ ∑ j : Fin c, |M i' j|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ i))
          (norm_nonneg v)

end PrivateHelpers

/-! ### 2. Closed-Loop Adaptive Consensus Trajectories and Open-Loop Equivalence -/

section Trajectories

variable {n p q m r : ℕ}

/-- Classical forward trajectory `(x, θHat)` on `[t₀, ∞)` of the closed-loop uncertain multi-agent
system under `adaptiveControl` paired with the concurrent-learning update law
`concurrentUpdateDrift`. -/
def IsAdaptiveConsensusTrajectory (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
    (α : ℝ) (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
    (tHist : Fin n → Fin r → ℝ) (xHist : Fin n → Fin r → Fin p → ℝ)
    (θ : Fin n → Fin m → ℝ) (t₀ : ℝ) (x : ℝ → Fin n → Fin p → ℝ)
    (θHat : ℝ → Fin n → Fin m → ℝ) : Prop :=
  (∀ i : Fin n, ∀ t ≥ t₀,
    HasDerivWithinAt (fun s ↦ x s i)
      (closedLoopStateDrift G A B P α Φ θ (x t) t (θHat t) i) (Set.Ici t₀) t) ∧
  (∀ i : Fin n, ∀ t ≥ t₀,
    HasDerivWithinAt (fun s ↦ θHat s i)
      (concurrentUpdateDrift G B P Φ tHist xHist θ (x t) t (θHat t) i) (Set.Ici t₀) t)

/-- Definitional unfolding of `IsAdaptiveConsensusTrajectory`. -/
theorem isAdaptiveConsensusTrajectory_def (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
    (α : ℝ) (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
    (tHist : Fin n → Fin r → ℝ) (xHist : Fin n → Fin r → Fin p → ℝ)
    (θ : Fin n → Fin m → ℝ) (t₀ : ℝ) (x : ℝ → Fin n → Fin p → ℝ)
    (θHat : ℝ → Fin n → Fin m → ℝ) :
    IsAdaptiveConsensusTrajectory G A B P α Φ tHist xHist θ t₀ x θHat =
      ((∀ i : Fin n, ∀ t ≥ t₀,
          HasDerivWithinAt (fun s ↦ x s i)
            (closedLoopStateDrift G A B P α Φ θ (x t) t (θHat t) i) (Set.Ici t₀) t) ∧
        (∀ i : Fin n, ∀ t ≥ t₀,
          HasDerivWithinAt (fun s ↦ θHat s i)
            (concurrentUpdateDrift G B P Φ tHist xHist θ (x t) t (θHat t) i) (Set.Ici t₀) t)) :=
  rfl

/-- Characterization of `IsAdaptiveConsensusTrajectory`. -/
@[simp, grind =]
theorem isAdaptiveConsensusTrajectory_iff {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin q) ℝ} {P : Matrix (Fin p) (Fin p) ℝ}
    {α : ℝ} {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    {tHist : Fin n → Fin r → ℝ} {xHist : Fin n → Fin r → Fin p → ℝ}
    {θ : Fin n → Fin m → ℝ} {t₀ : ℝ} {x : ℝ → Fin n → Fin p → ℝ}
    {θHat : ℝ → Fin n → Fin m → ℝ} :
    IsAdaptiveConsensusTrajectory G A B P α Φ tHist xHist θ t₀ x θHat ↔
      (∀ i : Fin n, ∀ t ≥ t₀,
        HasDerivWithinAt (fun s ↦ x s i)
          (closedLoopStateDrift G A B P α Φ θ (x t) t (θHat t) i) (Set.Ici t₀) t) ∧
      (∀ i : Fin n, ∀ t ≥ t₀,
        HasDerivWithinAt (fun s ↦ θHat s i)
          (concurrentUpdateDrift G B P Φ tHist xHist θ (x t) t (θHat t) i) (Set.Ici t₀) t) :=
  Iff.rfl

/-- Equivalence between `IsAdaptiveConsensusTrajectory` and the open-loop dynamics
`IsOpenLoopDynamics` driven by `adaptiveControl` paired with `concurrentUpdateDrift`. -/
theorem isAdaptiveConsensusTrajectory_iff_openLoopDynamics (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (P : Matrix (Fin p) (Fin p) ℝ) (α : ℝ)
    (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
    (tHist : Fin n → Fin r → ℝ) (xHist : Fin n → Fin r → Fin p → ℝ)
    (θ : Fin n → Fin m → ℝ) (t₀ : ℝ) (x : ℝ → Fin n → Fin p → ℝ)
    (θHat : ℝ → Fin n → Fin m → ℝ) :
    IsAdaptiveConsensusTrajectory G A B P α Φ tHist xHist θ t₀ x θHat ↔
      IsOpenLoopDynamics A B Φ θ t₀ x (fun t ↦ adaptiveControl G B P α Φ (x t) t (θHat t)) ∧
        (∀ i : Fin n, ∀ t ≥ t₀,
          HasDerivWithinAt (fun s ↦ θHat s i)
            (concurrentUpdateDrift G B P Φ tHist xHist θ (x t) t (θHat t) i) (Set.Ici t₀) t) := by
  rw [isAdaptiveConsensusTrajectory_iff, isOpenLoopDynamics_iff]
  refine and_congr ?_ Iff.rfl
  refine forall_congr' fun i ↦ forall₂_congr fun t _ ↦ ?_
  rw [← openLoopDrift_apply, openLoopDrift_adaptiveControl_eq_closedLoopStateDrift]

end Trajectories

/-! ### 3. Balanced Lyapunov Functional and Exact Derivative Identity -/

section LyapunovDerivative

variable {n p q m r : ℕ}

/-- Balanced consensus-parameter Lyapunov functional
$W(x, \hat{\theta}) = x^\top (\mathcal{L} \otimes P) x +
  \sum_{i=1}^n \|\hat{\theta}_i - \theta_i\|_2^2$. -/
def consensusLyapunov (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (P : Matrix (Fin p) (Fin p) ℝ) (θ : Fin n → Fin m → ℝ)
    (x : Fin n → Fin p → ℝ) (θHat : Fin n → Fin m → ℝ) : ℝ :=
  stackVec x ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec x) +
    ∑ i : Fin n, paramErr θHat θ i ⬝ᵥ paramErr θHat θ i

/-- Definitional unfolding of `consensusLyapunov`. -/
theorem consensusLyapunov_def (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (P : Matrix (Fin p) (Fin p) ℝ) (θ : Fin n → Fin m → ℝ)
    (x : Fin n → Fin p → ℝ) (θHat : Fin n → Fin m → ℝ) :
    consensusLyapunov G P θ x θHat =
      stackVec x ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec x) +
        ∑ i : Fin n, paramErr θHat θ i ⬝ᵥ paramErr θHat θ i :=
  rfl

/-- `consensusLyapunov G P θ x θHat` is nonnegative whenever `P` is positive semidefinite. -/
theorem consensusLyapunov_nonneg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosSemidef) (θ : Fin n → Fin m → ℝ)
    (x : Fin n → Fin p → ℝ) (θHat : Fin n → Fin m → ℝ) :
    0 ≤ consensusLyapunov G P θ x θHat := by
  rw [consensusLyapunov_def]
  have h1 : 0 ≤ stackVec x ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec x) := by
    simpa only [star_trivial] using
      (posSemidef_kronecker (G.posSemidef_lapMatrix ℝ) hP).dotProduct_mulVec_nonneg (stackVec x)
  have h2 : 0 ≤ ∑ i : Fin n, paramErr θHat θ i ⬝ᵥ paramErr θHat θ i :=
    Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun l _ ↦ by simpa only [sq] using sq_nonneg (paramErr θHat θ i l)
  linarith

private lemma state_quad_expansion (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin q) ℝ}
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : IsConsensusARE A B P) (α : ℝ)
    (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
    (θ : Fin n → Fin m → ℝ) (x : Fin n → Fin p → ℝ) (t : ℝ) (θHat : Fin n → Fin m → ℝ) :
    2 * (stackVec x ⬝ᵥ
        ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec (closedLoopStateDrift G A B P α Φ θ x t θHat))) =
      -stackVec x ⬝ᵥ
          (((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
              (((2 * α) • (G.lapMatrix ℝ ^ 2) - G.lapMatrix ℝ) ⊗ₖ (P * B * Bᵀ * P))) *ᵥ
            stackVec x) -
        2 * (stackVec (fun i ↦ (B * Φ i t (x i)) *ᵥ (θHat i - θ i)) ⬝ᵥ
          ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec x)) := by
  obtain ⟨hP_pos, hARE⟩ := isConsensusARE_iff.mp hP
  have hPsymm : P.IsSymm := hP_pos.isHermitian.isSymm
  have hLsymm : (G.lapMatrix ℝ).IsSymm := G.isSymm_lapMatrix ℝ
  have hLPsymm : (G.lapMatrix ℝ ⊗ₖ P).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.kroneckerMap_transpose, hLsymm.eq, hPsymm.eq]
  set X : Fin n × Fin p → ℝ := stackVec x
  set W : Fin n × Fin p → ℝ := stackVec (fun i ↦ (B * Φ i t (x i)) *ᵥ (θHat i - θ i))
  rw [stackVec_closedLoopStateDrift, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hterm1 : 2 * (X ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ A) *ᵥ X))) =
      X ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ (Aᵀ * P + P * A)) *ᵥ X) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hsym : X ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ (P * A)) *ᵥ X) =
        X ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ (Aᵀ * P)) *ᵥ X) := by
      rw [← transpose_mulVec_dotProduct_local (G.lapMatrix ℝ ⊗ₖ (P * A)) X X,
        ← Matrix.kroneckerMap_transpose, hLsymm.eq, Matrix.transpose_mul, hPsymm.eq,
        dotProduct_comm]
    have hadd : G.lapMatrix ℝ ⊗ₖ (Aᵀ * P + P * A) =
        (G.lapMatrix ℝ ⊗ₖ (Aᵀ * P)) + (G.lapMatrix ℝ ⊗ₖ (P * A)) := by
      ext ⟨i, k⟩ ⟨j, l⟩; simp [Matrix.kroneckerMap_apply, mul_add]
    rw [hadd, Matrix.add_mulVec, dotProduct_add, hsym]; ring
  have hterm2 : 2 * (α * (X ⬝ᵥ
        ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ ((G.lapMatrix ℝ ⊗ₖ (B * feedbackGain B P)) *ᵥ X)))) =
      -(X ⬝ᵥ ((((2 * α) • (G.lapMatrix ℝ ^ 2)) ⊗ₖ (P * B * Bᵀ * P)) *ᵥ X)) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, ← sq, ← Matrix.mul_assoc]
    have hL2symm : (G.lapMatrix ℝ ^ 2).IsSymm := by
      rw [sq, Matrix.IsSymm, Matrix.transpose_mul, hLsymm.eq]
    have hsym : X ⬝ᵥ (((G.lapMatrix ℝ ^ 2) ⊗ₖ (P * B * feedbackGain B P)) *ᵥ X) =
        X ⬝ᵥ (((G.lapMatrix ℝ ^ 2) ⊗ₖ ((feedbackGain B P)ᵀ * Bᵀ * P)) *ᵥ X) := by
      rw [← transpose_mulVec_dotProduct_local
          ((G.lapMatrix ℝ ^ 2) ⊗ₖ (P * B * feedbackGain B P)) X X,
        ← Matrix.kroneckerMap_transpose, hL2symm.eq, Matrix.transpose_mul, Matrix.transpose_mul,
        hPsymm.eq, Matrix.mul_assoc, dotProduct_comm]
    have hsum_fb : 2 * (X ⬝ᵥ (((G.lapMatrix ℝ ^ 2) ⊗ₖ (P * B * feedbackGain B P)) *ᵥ X)) =
        X ⬝ᵥ (((G.lapMatrix ℝ ^ 2) ⊗ₖ
          ((feedbackGain B P)ᵀ * Bᵀ * P + P * B * feedbackGain B P)) *ᵥ X) := by
      have hadd : (G.lapMatrix ℝ ^ 2) ⊗ₖ
          ((feedbackGain B P)ᵀ * Bᵀ * P + P * B * feedbackGain B P) =
          ((G.lapMatrix ℝ ^ 2) ⊗ₖ ((feedbackGain B P)ᵀ * Bᵀ * P)) +
            ((G.lapMatrix ℝ ^ 2) ⊗ₖ (P * B * feedbackGain B P)) := by
        ext ⟨i, k⟩ ⟨j, l⟩; simp [Matrix.kroneckerMap_apply, mul_add]
      rw [hadd, Matrix.add_mulVec, dotProduct_add, hsym]; ring
    have hmul : 2 * (α * (X ⬝ᵥ (((G.lapMatrix ℝ ^ 2) ⊗ₖ (P * B * feedbackGain B P)) *ᵥ X))) =
        α * (2 * (X ⬝ᵥ (((G.lapMatrix ℝ ^ 2) ⊗ₖ (P * B * feedbackGain B P)) *ᵥ X))) := by ring
    rw [hmul, hsum_fb, feedbackGain_transpose_mul_add_mul_feedbackGain B hPsymm]
    have hkr : α • (((G.lapMatrix ℝ ^ 2) ⊗ₖ (-((2 : ℝ) • (P * B * Bᵀ * P)))) *ᵥ X) =
        -((((2 * α) • (G.lapMatrix ℝ ^ 2)) ⊗ₖ (P * B * Bᵀ * P)) *ᵥ X) := by
      rw [← Matrix.smul_mulVec, ← Matrix.neg_mulVec]
      congr 1; ext ⟨i, k⟩ ⟨j, l⟩
      simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
      ring
    have hdot := congrArg (X ⬝ᵥ ·) hkr
    rw [dotProduct_smul, smul_eq_mul, dotProduct_neg] at hdot
    exact hdot
  have hARE_eq : Aᵀ * P + P * A = P * B * Bᵀ * P - 1 := by
    have h1 : Aᵀ * P + P * A - P * B * Bᵀ * P = -1 := eq_neg_of_add_eq_zero_left hARE
    calc Aᵀ * P + P * A = (Aᵀ * P + P * A - P * B * Bᵀ * P) + P * B * Bᵀ * P := by abel
      _ = -1 + P * B * Bᵀ * P := by rw [h1]
      _ = P * B * Bᵀ * P - 1 := by abel
  have hterm3 : X ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ W) = W ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ X) :=
    dotProduct_mulVec_symm_local hLPsymm X W
  have hcomb : X ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ (P * B * Bᵀ * P - 1)) *ᵥ X) -
      X ⬝ᵥ ((((2 * α) • (G.lapMatrix ℝ ^ 2)) ⊗ₖ (P * B * Bᵀ * P)) *ᵥ X) =
      -(X ⬝ᵥ (((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
          (((2 * α) • (G.lapMatrix ℝ ^ 2) - G.lapMatrix ℝ) ⊗ₖ (P * B * Bᵀ * P))) *ᵥ X)) := by
    have hmat : G.lapMatrix ℝ ⊗ₖ (P * B * Bᵀ * P - 1) -
        ((2 * α) • (G.lapMatrix ℝ ^ 2)) ⊗ₖ (P * B * Bᵀ * P) =
        -((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
          (((2 * α) • (G.lapMatrix ℝ ^ 2) - G.lapMatrix ℝ) ⊗ₖ (P * B * Bᵀ * P))) := by
      ext ⟨i, k⟩ ⟨j, l⟩
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
    have hdot := congrArg (fun M ↦ X ⬝ᵥ (M *ᵥ X)) hmat
    simpa only [Matrix.sub_mulVec, dotProduct_sub, Matrix.neg_mulVec, dotProduct_neg] using hdot
  calc 2 * (X ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ A) *ᵥ X)) +
          α * (X ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ ((G.lapMatrix ℝ ⊗ₖ (B * feedbackGain B P)) *ᵥ X))) -
          X ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ W))
      = 2 * (X ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ A) *ᵥ X))) +
          2 * (α * (X ⬝ᵥ
            ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ ((G.lapMatrix ℝ ⊗ₖ (B * feedbackGain B P)) *ᵥ X)))) -
          2 * (X ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ W)) := by ring
    _ = (X ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ (P * B * Bᵀ * P - 1)) *ᵥ X) -
          X ⬝ᵥ ((((2 * α) • (G.lapMatrix ℝ ^ 2)) ⊗ₖ (P * B * Bᵀ * P)) *ᵥ X)) -
          2 * (W ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ X)) := by
          rw [hterm1, hARE_eq, hterm2, hterm3]; ring
    _ = -(X ⬝ᵥ (((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
            (((2 * α) • (G.lapMatrix ℝ ^ 2) - G.lapMatrix ℝ) ⊗ₖ (P * B * Bᵀ * P))) *ᵥ X)) -
          2 * (W ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ X)) := by rw [hcomb]
    _ = -X ⬝ᵥ (((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
            (((2 * α) • (G.lapMatrix ℝ ^ 2) - G.lapMatrix ℝ) ⊗ₖ (P * B * Bᵀ * P))) *ᵥ X) -
          2 * (W ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ X)) := by rw [neg_dotProduct]

/-- Exact time-derivative identity for `consensusLyapunov` along any closed-loop trajectory
`IsAdaptiveConsensusTrajectory` when `IsConsensusARE A B P` holds: the matched uncertainty cross
term cancels identically against the gradient term of `concurrentUpdateDrift`. -/
theorem hasDerivWithinAt_consensusLyapunov {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin q) ℝ} {P : Matrix (Fin p) (Fin p) ℝ}
    {α : ℝ} {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    {tHist : Fin n → Fin r → ℝ} {xHist : Fin n → Fin r → Fin p → ℝ}
    {θ : Fin n → Fin m → ℝ} {t₀ : ℝ} {x : ℝ → Fin n → Fin p → ℝ}
    {θHat : ℝ → Fin n → Fin m → ℝ}
    (hP : IsConsensusARE A B P)
    (htraj : IsAdaptiveConsensusTrajectory G A B P α Φ tHist xHist θ t₀ x θHat)
    {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt (fun s ↦ consensusLyapunov G P θ (x s) (θHat s))
      (-stackVec (x t) ⬝ᵥ
          (((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
              (((2 * α) • (G.lapMatrix ℝ ^ 2) - G.lapMatrix ℝ) ⊗ₖ (P * B * Bᵀ * P))) *ᵥ
            stackVec (x t)) -
        2 * ∑ i : Fin n,
          paramErr (θHat t) θ i ⬝ᵥ (historyGram Φ tHist xHist i *ᵥ paramErr (θHat t) θ i))
      (Set.Ici t₀) t := by
  obtain ⟨hx_deriv, hθ_deriv⟩ := isAdaptiveConsensusTrajectory_iff.mp htraj
  have hPsymm : P.IsSymm := (isConsensusARE_iff.mp hP).1.isHermitian.isSymm
  have hLPsymm : (G.lapMatrix ℝ ⊗ₖ P).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.kroneckerMap_transpose, (G.isSymm_lapMatrix ℝ).eq, hPsymm.eq]
  have hstack_deriv := hasDerivWithinAt_stackVec fun i ↦ hx_deriv i t ht
  have hd_state := hasDerivWithinAt_quadForm hLPsymm hstack_deriv
  have hd_param_each : ∀ i : Fin n,
      HasDerivWithinAt (fun s ↦ paramErr (θHat s) θ i ⬝ᵥ paramErr (θHat s) θ i)
        (2 * (paramErr (θHat t) θ i ⬝ᵥ
          concurrentUpdateDrift G B P Φ tHist xHist θ (x t) t (θHat t) i)) (Set.Ici t₀) t := by
    intro i
    have hpe : HasDerivWithinAt (fun s ↦ paramErr (θHat s) θ i)
        (concurrentUpdateDrift G B P Φ tHist xHist θ (x t) t (θHat t) i) (Set.Ici t₀) t := by
      simpa only [paramErr_apply] using (hθ_deriv i t ht).sub_const (θ i)
    exact hasDerivWithinAt_dotProduct_self hpe
  have hd_param := HasDerivWithinAt.sum (u := Finset.univ) fun i _ ↦ hd_param_each i
  have hd_total := hd_state.add hd_param
  have hparam_val : (∑ i : Fin n, 2 * (paramErr (θHat t) θ i ⬝ᵥ
        concurrentUpdateDrift G B P Φ tHist xHist θ (x t) t (θHat t) i)) =
      2 * (stackVec (fun i ↦ (B * Φ i t (x t i)) *ᵥ (θHat t i - θ i)) ⬝ᵥ
          ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec (x t))) -
        2 * ∑ i : Fin n,
          paramErr (θHat t) θ i ⬝ᵥ (historyGram Φ tHist xHist i *ᵥ paramErr (θHat t) θ i) := by
    rw [← Finset.mul_sum]
    have hsplit : (∑ i : Fin n, paramErr (θHat t) θ i ⬝ᵥ
          concurrentUpdateDrift G B P Φ tHist xHist θ (x t) t (θHat t) i) =
        (∑ i : Fin n, (θHat t i - θ i) ⬝ᵥ
          ((Φ i t (x t i))ᵀ *ᵥ (Bᵀ *ᵥ (P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (x t i - x t j))))) -
          ∑ i : Fin n,
            paramErr (θHat t) θ i ⬝ᵥ (historyGram Φ tHist xHist i *ᵥ paramErr (θHat t) θ i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [concurrentUpdateDrift_apply, dotProduct_sub, paramErr_apply]
    rw [hsplit, sum_paramErr_dotProduct_eq_stackVec_dotProduct]; ring
  have hderiv_eq : 2 * (stackVec (x t) ⬝ᵥ
        ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec (closedLoopStateDrift G A B P α Φ θ (x t) t (θHat t)))) +
      ∑ i : Fin n, 2 * (paramErr (θHat t) θ i ⬝ᵥ
        concurrentUpdateDrift G B P Φ tHist xHist θ (x t) t (θHat t) i) =
      -stackVec (x t) ⬝ᵥ
          (((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
              (((2 * α) • (G.lapMatrix ℝ ^ 2) - G.lapMatrix ℝ) ⊗ₖ (P * B * Bᵀ * P))) *ᵥ
            stackVec (x t)) -
        2 * ∑ i : Fin n,
          paramErr (θHat t) θ i ⬝ᵥ (historyGram Φ tHist xHist i *ᵥ paramErr (θHat t) θ i) := by
    rw [state_quad_expansion G hP α Φ θ (x t) t (θHat t), hparam_val]; ring
  refine (hd_total.congr_deriv hderiv_eq).congr (fun s _ ↦ ?_) ?_
  · simp [consensusLyapunov_def]
  · simp [consensusLyapunov_def]

end LyapunovDerivative

/-! ### 4. Exponential Decay Rate and Quantitative Consensus & Parameter Convergence -/

section ExponentialDecay

variable {n p q m r : ℕ}

/-- Exponential decay rate $\mu = \min\{\gamma, q\} > 0$ combining the Kronecker state dissipation
rate `lyapunovStateRate G P` and the concurrent-learning coercivity rate `conditionOneRate`. -/
noncomputable def adaptiveDecayRate (G : SimpleGraph (Fin n)) (P : Matrix (Fin p) (Fin p) ℝ)
    {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    {tHist : Fin n → Fin r → ℝ} {xHist : Fin n → Fin r → Fin p → ℝ}
    (hn : 0 < n) (hCond : IsConditionOne Φ tHist xHist) : ℝ :=
  min (lyapunovStateRate G P) (conditionOneRate hn hCond)

/-- Definitional unfolding of `adaptiveDecayRate`. -/
theorem adaptiveDecayRate_def (G : SimpleGraph (Fin n)) (P : Matrix (Fin p) (Fin p) ℝ)
    {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    {tHist : Fin n → Fin r → ℝ} {xHist : Fin n → Fin r → Fin p → ℝ}
    (hn : 0 < n) (hCond : IsConditionOne Φ tHist xHist) :
    adaptiveDecayRate G P hn hCond =
      min (lyapunovStateRate G P) (conditionOneRate hn hCond) :=
  rfl

/-- Strict positivity of `adaptiveDecayRate` when `2 ≤ n`, `G` is connected, and `P` is positive
definite. -/
theorem adaptiveDecayRate_pos (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) (hG : G.Connected)
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    {tHist : Fin n → Fin r → ℝ} {xHist : Fin n → Fin r → Fin p → ℝ}
    (hCond : IsConditionOne Φ tHist xHist) :
    0 < adaptiveDecayRate G P (by omega) hCond := by
  rw [adaptiveDecayRate_def]
  exact lt_min (lyapunovStateRate_pos G hn hG hP) (conditionOneRate_pos (by omega) hCond)

/-- Exponential Lyapunov decay along every closed-loop adaptive consensus trajectory: for all
`t ≥ t₀`, `W(t) ≤ exp (-μ * (t - t₀)) * W(t₀)` where `μ = adaptiveDecayRate G P (by omega) hCond`.
-/
theorem consensusLyapunov_le_exp_mul {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin q) ℝ} {P : Matrix (Fin p) (Fin p) ℝ}
    {α : ℝ} {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    {tHist : Fin n → Fin r → ℝ} {xHist : Fin n → Fin r → Fin p → ℝ}
    {θ : Fin n → Fin m → ℝ} {t₀ : ℝ} {x : ℝ → Fin n → Fin p → ℝ}
    {θHat : ℝ → Fin n → Fin m → ℝ}
    (hn : 2 ≤ n) (hG : G.Connected) (hP : IsConsensusARE A B P)
    (hCond : IsConditionOne Φ tHist xHist) (hα : 1 / (2 * G.algebraicConnectivity) ≤ α)
    (htraj : IsAdaptiveConsensusTrajectory G A B P α Φ tHist xHist θ t₀ x θHat)
    {t : ℝ} (ht : t₀ ≤ t) :
    consensusLyapunov G P θ (x t) (θHat t) ≤
      Real.exp (-adaptiveDecayRate G P (by omega) hCond * (t - t₀)) *
        consensusLyapunov G P θ (x t₀) (θHat t₀) := by
  have hn0 : 0 < n := by omega
  have hP_pos : P.PosDef := (isConsensusARE_iff.mp hP).1
  set μ : ℝ := adaptiveDecayRate G P hn0 hCond
  let W : ℝ → ℝ := fun s ↦ consensusLyapunov G P θ (x s) (θHat s)
  let e : ℝ → ℝ := fun s ↦ Real.exp (μ * (s - t₀))
  let F : ℝ → ℝ := fun s ↦ e s * W s
  let F' : ℝ → ℝ := fun s ↦
    e s * (μ * W s +
      (-stackVec (x s) ⬝ᵥ
          (((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
              (((2 * α) • (G.lapMatrix ℝ ^ 2) - G.lapMatrix ℝ) ⊗ₖ (P * B * Bᵀ * P))) *ᵥ
            stackVec (x s)) -
        2 * ∑ i : Fin n,
          paramErr (θHat s) θ i ⬝ᵥ (historyGram Φ tHist xHist i *ᵥ paramErr (θHat s) θ i)))
  have hd_F : ∀ s ∈ Set.Ici t₀, HasDerivWithinAt F (F' s) (Set.Ici t₀) s := by
    intro s hs
    have hd_e : HasDerivWithinAt e (μ * e s) (Set.Ici t₀) s := by
      have hlin : HasDerivAt (fun u ↦ μ * (u - t₀)) μ s := by
        simpa using ((hasDerivAt_id s).sub_const t₀).const_mul μ
      simpa [e, mul_comm] using hlin.exp.hasDerivWithinAt
    have hd_W := hasDerivWithinAt_consensusLyapunov hP htraj hs
    exact (hd_e.mul hd_W).congr_deriv (by dsimp [F', W]; ring)
  have hF'_nonpos : ∀ s ∈ Set.Ici t₀, F' s ≤ 0 := by
    intro s _
    have hμ_le_γ : μ ≤ lyapunovStateRate G P := min_le_left _ _
    have hμ_le_q : μ ≤ conditionOneRate hn0 hCond := min_le_right _ _
    have hLP_nn : 0 ≤ stackVec (x s) ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec (x s)) := by
      simpa only [star_trivial] using
        (posSemidef_kronecker (G.posSemidef_lapMatrix ℝ)
          hP_pos.posSemidef).dotProduct_mulVec_nonneg (stackVec (x s))
    have hstate_le : μ * (stackVec (x s) ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec (x s))) ≤
        stackVec (x s) ⬝ᵥ
          (((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
              (((2 * α) • (G.lapMatrix ℝ ^ 2) - G.lapMatrix ℝ) ⊗ₖ (P * B * Bᵀ * P))) *ᵥ
            stackVec (x s)) :=
      (mul_le_mul_of_nonneg_right hμ_le_γ hLP_nn).trans
        (lyapunovStateRate_mul_le_dissipation_quadForm G hn hG hP_pos B hα (x s))
    have hparam_nn : ∀ i : Fin n, 0 ≤ paramErr (θHat s) θ i ⬝ᵥ paramErr (θHat s) θ i := fun i ↦
      Finset.sum_nonneg fun l _ ↦ by simpa only [sq] using sq_nonneg (paramErr (θHat s) θ i l)
    have hgram_nn : 0 ≤ ∑ i : Fin n,
        paramErr (θHat s) θ i ⬝ᵥ (historyGram Φ tHist xHist i *ᵥ paramErr (θHat s) θ i) :=
      Finset.sum_nonneg fun i _ ↦ by
        simpa only [star_trivial] using
          (posSemidef_historyGram Φ tHist xHist i).dotProduct_mulVec_nonneg (paramErr (θHat s) θ i)
    have hparam_le : μ * (∑ i : Fin n, paramErr (θHat s) θ i ⬝ᵥ paramErr (θHat s) θ i) ≤
        2 * ∑ i : Fin n,
          paramErr (θHat s) θ i ⬝ᵥ (historyGram Φ tHist xHist i *ᵥ paramErr (θHat s) θ i) := by
      have h1 : μ * (∑ i : Fin n, paramErr (θHat s) θ i ⬝ᵥ paramErr (θHat s) θ i) ≤
          conditionOneRate hn0 hCond *
            (∑ i : Fin n, paramErr (θHat s) θ i ⬝ᵥ paramErr (θHat s) θ i) :=
        mul_le_mul_of_nonneg_right hμ_le_q (Finset.sum_nonneg fun i _ ↦ hparam_nn i)
      have h2 : conditionOneRate hn0 hCond *
            (∑ i : Fin n, paramErr (θHat s) θ i ⬝ᵥ paramErr (θHat s) θ i) ≤
          ∑ i : Fin n,
            paramErr (θHat s) θ i ⬝ᵥ (historyGram Φ tHist xHist i *ᵥ paramErr (θHat s) θ i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦
          conditionOneRate_mul_dotProduct_le hn0 hCond i (paramErr (θHat s) θ i)
      linarith
    have hW_def : W s = stackVec (x s) ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec (x s)) +
        ∑ i : Fin n, paramErr (θHat s) θ i ⬝ᵥ paramErr (θHat s) θ i := consensusLyapunov_def ..
    have hinner_nonpos : μ * W s +
        (-stackVec (x s) ⬝ᵥ
            (((G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
                (((2 * α) • (G.lapMatrix ℝ ^ 2) - G.lapMatrix ℝ) ⊗ₖ (P * B * Bᵀ * P))) *ᵥ
              stackVec (x s)) -
          2 * ∑ i : Fin n,
            paramErr (θHat s) θ i ⬝ᵥ (historyGram Φ tHist xHist i *ᵥ paramErr (θHat s) θ i)) ≤ 0 :=
      by rw [hW_def, neg_dotProduct]; linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hinner_nonpos
  have hF_cont : ContinuousOn F (Set.Ici t₀) := fun s hs ↦ (hd_F s hs).continuousWithinAt
  have hF_anti : AntitoneOn F (Set.Ici t₀) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀) hF_cont
      (fun s hs ↦ (hd_F s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ hF'_nonpos s (interior_subset hs))
  have hFt_le : F t ≤ F t₀ := hF_anti (le_rfl : t₀ ∈ Set.Ici t₀) ht ht
  have hFt₀ : F t₀ = W t₀ := by simp [F, e]
  rw [hFt₀] at hFt_le
  have hmul := mul_le_mul_of_nonneg_left hFt_le (Real.exp_nonneg (-μ * (t - t₀)))
  have hlhs : Real.exp (-μ * (t - t₀)) * F t = W t := by
    dsimp only [F, e]
    rw [← mul_assoc, ← Real.exp_add, show -μ * (t - t₀) + μ * (t - t₀) = 0 by ring,
      Real.exp_zero, one_mul]
  rwa [hlhs] at hmul

/-- Quantitative exponential decay of the squared stacked consensus error
`stackVec (consensusErr (x t)) ⬝ᵥ stackVec (consensusErr (x t))`. -/
theorem consensusErr_sq_le_exp_mul {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin q) ℝ} {P : Matrix (Fin p) (Fin p) ℝ}
    {α : ℝ} {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    {tHist : Fin n → Fin r → ℝ} {xHist : Fin n → Fin r → Fin p → ℝ}
    {θ : Fin n → Fin m → ℝ} {t₀ : ℝ} {x : ℝ → Fin n → Fin p → ℝ}
    {θHat : ℝ → Fin n → Fin m → ℝ}
    (hn : 2 ≤ n) (hG : G.Connected) (hP : IsConsensusARE A B P)
    (hCond : IsConditionOne Φ tHist xHist) (hα : 1 / (2 * G.algebraicConnectivity) ≤ α)
    (htraj : IsAdaptiveConsensusTrajectory G A B P α Φ tHist xHist θ t₀ x θHat)
    {t : ℝ} (ht : t₀ ≤ t) :
    stackVec (consensusErr (x t)) ⬝ᵥ stackVec (consensusErr (x t)) ≤
      (1 / (G.algebraicConnectivity * posDefMinBound (isConsensusARE_iff.mp hP).1)) *
        Real.exp (-adaptiveDecayRate G P (by omega) hCond * (t - t₀)) *
        consensusLyapunov G P θ (x t₀) (θHat t₀) := by
  have hP_pos : P.PosDef := (isConsensusARE_iff.mp hP).1
  have hc_pos : 0 < G.algebraicConnectivity * posDefMinBound hP_pos :=
    mul_pos (algebraicConnectivity_pos_of_connected G hn hG) (posDefMinBound_pos hP_pos)
  have hcoerc := consensusErr_mul_le_lapMatrix_kronecker_posDef G (by omega) hP_pos (x t)
  have hparam_nn : 0 ≤ ∑ i : Fin n, paramErr (θHat t) θ i ⬝ᵥ paramErr (θHat t) θ i :=
    Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun l _ ↦ by simpa only [sq] using sq_nonneg (paramErr (θHat t) θ i l)
  have hle_W : (G.algebraicConnectivity * posDefMinBound hP_pos) *
      (stackVec (consensusErr (x t)) ⬝ᵥ stackVec (consensusErr (x t))) ≤
      consensusLyapunov G P θ (x t) (θHat t) := by
    rw [consensusLyapunov_def]; linarith
  have hexp := consensusLyapunov_le_exp_mul hn hG hP hCond hα htraj ht
  have hmul_le : (stackVec (consensusErr (x t)) ⬝ᵥ stackVec (consensusErr (x t))) *
      (G.algebraicConnectivity * posDefMinBound hP_pos) ≤
      Real.exp (-adaptiveDecayRate G P (by omega) hCond * (t - t₀)) *
        consensusLyapunov G P θ (x t₀) (θHat t₀) := by
    rw [mul_comm]; exact hle_W.trans hexp
  have hdiv : stackVec (consensusErr (x t)) ⬝ᵥ stackVec (consensusErr (x t)) ≤
      (Real.exp (-adaptiveDecayRate G P (by omega) hCond * (t - t₀)) *
        consensusLyapunov G P θ (x t₀) (θHat t₀)) /
        (G.algebraicConnectivity * posDefMinBound hP_pos) :=
    (le_div_iff₀ hc_pos).mpr hmul_le
  exact hdiv.trans_eq (by ring)

/-- Quantitative exponential decay of the pairwise Euclidean configuration diameter
`Dynamics.configDiam` at rate `adaptiveDecayRate G P (by omega) hCond / 2`. -/
theorem configDiam_le_exp_mul {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] [NeZero n]
    {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin q) ℝ} {P : Matrix (Fin p) (Fin p) ℝ}
    {α : ℝ} {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    {tHist : Fin n → Fin r → ℝ} {xHist : Fin n → Fin r → Fin p → ℝ}
    {θ : Fin n → Fin m → ℝ} {t₀ : ℝ} {x : ℝ → Fin n → Fin p → ℝ}
    {θHat : ℝ → Fin n → Fin m → ℝ}
    (hn : 2 ≤ n) (hG : G.Connected) (hP : IsConsensusARE A B P)
    (hCond : IsConditionOne Φ tHist xHist) (hα : 1 / (2 * G.algebraicConnectivity) ≤ α)
    (htraj : IsAdaptiveConsensusTrajectory G A B P α Φ tHist xHist θ t₀ x θHat)
    {t : ℝ} (ht : t₀ ≤ t) :
    Dynamics.configDiam (fun i s ↦ WithLp.toLp 2 (x s i)) t ≤
      Real.sqrt (2 / (G.algebraicConnectivity * posDefMinBound (isConsensusARE_iff.mp hP).1)) *
        Real.exp (-(adaptiveDecayRate G P (by omega) hCond / 2) * (t - t₀)) *
        Real.sqrt (consensusLyapunov G P θ (x t₀) (θHat t₀)) := by
  have hP_pos : P.PosDef := (isConsensusARE_iff.mp hP).1
  have hc_pos : 0 < G.algebraicConnectivity * posDefMinBound hP_pos :=
    mul_pos (algebraicConnectivity_pos_of_connected G hn hG) (posDefMinBound_pos hP_pos)
  have hW0_nn : 0 ≤ consensusLyapunov G P θ (x t₀) (θHat t₀) :=
    consensusLyapunov_nonneg G hP_pos.posSemidef θ (x t₀) (θHat t₀)
  set μ : ℝ := adaptiveDecayRate G P (by omega) hCond
  have hdiam_le := configDiam_toLp_le_sqrt_consensusErr x t
  have herr_le := consensusErr_sq_le_exp_mul hn hG hP hCond hα htraj ht
  have hmul2 : 2 * (stackVec (consensusErr (x t)) ⬝ᵥ stackVec (consensusErr (x t))) ≤
      (2 / (G.algebraicConnectivity * posDefMinBound hP_pos)) *
        (Real.exp (-μ * (t - t₀)) * consensusLyapunov G P θ (x t₀) (θHat t₀)) := by
    have h := mul_le_mul_of_nonneg_left herr_le (by norm_num : (0 : ℝ) ≤ 2)
    exact h.trans_eq (by ring)
  have hexp_sq : Real.exp (-μ * (t - t₀)) =
      (Real.exp (-(μ / 2) * (t - t₀))) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  calc Dynamics.configDiam (fun i s ↦ WithLp.toLp 2 (x s i)) t
      ≤ Real.sqrt (2 * (stackVec (consensusErr (x t)) ⬝ᵥ stackVec (consensusErr (x t)))) := hdiam_le
    _ ≤ Real.sqrt ((2 / (G.algebraicConnectivity * posDefMinBound hP_pos)) *
          (Real.exp (-μ * (t - t₀)) * consensusLyapunov G P θ (x t₀) (θHat t₀))) :=
        Real.sqrt_le_sqrt hmul2
    _ = Real.sqrt (2 / (G.algebraicConnectivity * posDefMinBound hP_pos)) *
          Real.sqrt (Real.exp (-μ * (t - t₀)) * consensusLyapunov G P θ (x t₀) (θHat t₀)) :=
        Real.sqrt_mul (by positivity) _
    _ = Real.sqrt (2 / (G.algebraicConnectivity * posDefMinBound hP_pos)) *
          (Real.sqrt ((Real.exp (-(μ / 2) * (t - t₀))) ^ 2) *
            Real.sqrt (consensusLyapunov G P θ (x t₀) (θHat t₀))) := by
        rw [hexp_sq, Real.sqrt_mul (sq_nonneg _)]
    _ = Real.sqrt (2 / (G.algebraicConnectivity * posDefMinBound hP_pos)) *
          Real.exp (-(μ / 2) * (t - t₀)) *
          Real.sqrt (consensusLyapunov G P θ (x t₀) (θHat t₀)) := by
        rw [Real.sqrt_sq (Real.exp_nonneg _), mul_assoc]

/-- Asymptotic consensus `Dynamics.ConvergesToConsensus` for any initial time `t₀ : ℝ` along every
closed-loop adaptive consensus trajectory. -/
theorem convergesToConsensus_of_adaptive_trajectory {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [NeZero n]
    {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin q) ℝ} {P : Matrix (Fin p) (Fin p) ℝ}
    {α : ℝ} {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    {tHist : Fin n → Fin r → ℝ} {xHist : Fin n → Fin r → Fin p → ℝ}
    {θ : Fin n → Fin m → ℝ} {t₀ : ℝ} {x : ℝ → Fin n → Fin p → ℝ}
    {θHat : ℝ → Fin n → Fin m → ℝ}
    (hn : 2 ≤ n) (hG : G.Connected) (hP : IsConsensusARE A B P)
    (hCond : IsConditionOne Φ tHist xHist) (hα : 1 / (2 * G.algebraicConnectivity) ≤ α)
    (htraj : IsAdaptiveConsensusTrajectory G A B P α Φ tHist xHist θ t₀ x θHat) :
    Dynamics.ConvergesToConsensus (fun i s ↦ WithLp.toLp 2 (x s i)) := by
  have hP_pos : P.PosDef := (isConsensusARE_iff.mp hP).1
  have hμ_pos : 0 < adaptiveDecayRate G P (by omega) hCond / 2 :=
    half_pos (adaptiveDecayRate_pos G hn hG hP_pos hCond)
  let C : ℝ := Real.sqrt (2 / (G.algebraicConnectivity * posDefMinBound hP_pos)) *
    Real.sqrt (consensusLyapunov G P θ (x t₀) (θHat t₀))
  refine Dynamics.convergesToConsensus_of_le_mul_exp (C := C) (t₀ := t₀) (t₁ := t₀)
    hμ_pos fun t ht ↦ ?_
  exact (configDiam_le_exp_mul hn hG hP hCond hα htraj ht).trans_eq (by dsimp [C]; ring)

/-- Quantitative exponential decay of each agent's squared Euclidean parameter estimation error
`‖WithLp.toLp 2 (paramErr (θHat t) θ i)‖ ^ 2`. -/
theorem paramErr_norm_sq_le_exp_mul {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin q) ℝ} {P : Matrix (Fin p) (Fin p) ℝ}
    {α : ℝ} {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    {tHist : Fin n → Fin r → ℝ} {xHist : Fin n → Fin r → Fin p → ℝ}
    {θ : Fin n → Fin m → ℝ} {t₀ : ℝ} {x : ℝ → Fin n → Fin p → ℝ}
    {θHat : ℝ → Fin n → Fin m → ℝ}
    (hn : 2 ≤ n) (hG : G.Connected) (hP : IsConsensusARE A B P)
    (hCond : IsConditionOne Φ tHist xHist) (hα : 1 / (2 * G.algebraicConnectivity) ≤ α)
    (htraj : IsAdaptiveConsensusTrajectory G A B P α Φ tHist xHist θ t₀ x θHat)
    {t : ℝ} (ht : t₀ ≤ t) (i : Fin n) :
    ‖WithLp.toLp 2 (paramErr (θHat t) θ i)‖ ^ 2 ≤
      Real.exp (-adaptiveDecayRate G P (by omega) hCond * (t - t₀)) *
        consensusLyapunov G P θ (x t₀) (θHat t₀) := by
  have hP_pos : P.PosDef := (isConsensusARE_iff.mp hP).1
  rw [norm_sq_toLp_vec]
  have hLP_nn : 0 ≤ stackVec (x t) ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec (x t)) := by
    simpa only [star_trivial] using
      (posSemidef_kronecker (G.posSemidef_lapMatrix ℝ)
        hP_pos.posSemidef).dotProduct_mulVec_nonneg (stackVec (x t))
  have hsingle_le : paramErr (θHat t) θ i ⬝ᵥ paramErr (θHat t) θ i ≤
      ∑ j : Fin n, paramErr (θHat t) θ j ⬝ᵥ paramErr (θHat t) θ j :=
    Finset.single_le_sum
      (fun j _ ↦ Finset.sum_nonneg fun l _ ↦ by
        simpa only [sq] using sq_nonneg (paramErr (θHat t) θ j l))
      (Finset.mem_univ i)
  have hle_W : paramErr (θHat t) θ i ⬝ᵥ paramErr (θHat t) θ i ≤
      consensusLyapunov G P θ (x t) (θHat t) := by
    rw [consensusLyapunov_def]; linarith
  exact hle_W.trans (consensusLyapunov_le_exp_mul hn hG hP hCond hα htraj ht)

/-- Asymptotic parameter identification: for every agent `i : Fin n`, `θHat t i` converges to the
true unknown parameter vector `θ i` as `t → ∞`. -/
theorem tendsto_thetaHat_atTop {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin q) ℝ} {P : Matrix (Fin p) (Fin p) ℝ}
    {α : ℝ} {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    {tHist : Fin n → Fin r → ℝ} {xHist : Fin n → Fin r → Fin p → ℝ}
    {θ : Fin n → Fin m → ℝ} {t₀ : ℝ} {x : ℝ → Fin n → Fin p → ℝ}
    {θHat : ℝ → Fin n → Fin m → ℝ}
    (hn : 2 ≤ n) (hG : G.Connected) (hP : IsConsensusARE A B P)
    (hCond : IsConditionOne Φ tHist xHist) (hα : 1 / (2 * G.algebraicConnectivity) ≤ α)
    (htraj : IsAdaptiveConsensusTrajectory G A B P α Φ tHist xHist θ t₀ x θHat) (i : Fin n) :
    Tendsto (fun t ↦ θHat t i) atTop (𝓝 (θ i)) := by
  have hP_pos : P.PosDef := (isConsensusARE_iff.mp hP).1
  set μ : ℝ := adaptiveDecayRate G P (by omega) hCond
  have hμ_pos : 0 < μ := adaptiveDecayRate_pos G hn hG hP_pos hCond
  have hW0_nn : 0 ≤ consensusLyapunov G P θ (x t₀) (θHat t₀) :=
    consensusLyapunov_nonneg G hP_pos.posSemidef θ (x t₀) (θHat t₀)
  have hlin : Tendsto (fun t : ℝ ↦ -(μ / 2) * (t - t₀)) atTop atBot := by
    have hsub : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
    have hpos : Tendsto (fun t : ℝ ↦ (μ / 2) * (t - t₀)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (half_pos hμ_pos) hsub
    simpa [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hpos
  have hexp : Tendsto (fun t : ℝ ↦
      Real.sqrt (consensusLyapunov G P θ (x t₀) (θHat t₀)) *
        Real.exp (-(μ / 2) * (t - t₀))) atTop (𝓝 0) := by
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul _
  refine tendsto_pi_nhds.mpr fun l ↦ ?_
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hexp
  filter_upwards [eventually_ge_atTop t₀] with t ht
  rw [Real.norm_eq_abs]
  have hcoord_le : |θHat t i l - θ i l| ≤ ‖WithLp.toLp 2 (paramErr (θHat t) θ i)‖ := by
    have hsq_le : (θHat t i l - θ i l) ^ 2 ≤ ‖WithLp.toLp 2 (paramErr (θHat t) θ i)‖ ^ 2 := by
      rw [norm_sq_toLp_vec]
      have hterm : (θHat t i l - θ i l) ^ 2 = paramErr (θHat t) θ i l * paramErr (θHat t) θ i l :=
        by rw [paramErr_apply, Pi.sub_apply, sq]
      rw [hterm]
      exact Finset.single_le_sum
        (fun k _ ↦ by simpa only [sq] using sq_nonneg (paramErr (θHat t) θ i k))
        (Finset.mem_univ l)
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq_le
  have hnorm_le : ‖WithLp.toLp 2 (paramErr (θHat t) θ i)‖ ≤
      Real.sqrt (consensusLyapunov G P θ (x t₀) (θHat t₀)) *
        Real.exp (-(μ / 2) * (t - t₀)) := by
    have hsq := paramErr_norm_sq_le_exp_mul hn hG hP hCond hα htraj ht i
    have hexp_sq : Real.exp (-μ * (t - t₀)) = (Real.exp (-(μ / 2) * (t - t₀))) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [← Real.sqrt_sq (norm_nonneg _)]
    calc Real.sqrt (‖WithLp.toLp 2 (paramErr (θHat t) θ i)‖ ^ 2)
        ≤ Real.sqrt (Real.exp (-μ * (t - t₀)) * consensusLyapunov G P θ (x t₀) (θHat t₀)) :=
          Real.sqrt_le_sqrt hsq
      _ = Real.sqrt ((Real.exp (-(μ / 2) * (t - t₀))) ^ 2) *
            Real.sqrt (consensusLyapunov G P θ (x t₀) (θHat t₀)) := by
          rw [hexp_sq, Real.sqrt_mul (sq_nonneg _)]
      _ = Real.sqrt (consensusLyapunov G P θ (x t₀) (θHat t₀)) *
            Real.exp (-(μ / 2) * (t - t₀)) := by
          rw [Real.sqrt_sq (Real.exp_nonneg _), mul_comm]
  exact hcoord_le.trans hnorm_le

/-- Complete quantitative exponential stability theorem for concurrent-learning adaptive consensus
under an explicit CARE solution `IsConsensusARE A B P`. -/
theorem adaptive_consensus_exp_decay {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] [NeZero n]
    {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin q) ℝ} {P : Matrix (Fin p) (Fin p) ℝ}
    {α : ℝ} {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    {tHist : Fin n → Fin r → ℝ} {xHist : Fin n → Fin r → Fin p → ℝ}
    {θ : Fin n → Fin m → ℝ} {t₀ : ℝ} {x : ℝ → Fin n → Fin p → ℝ}
    {θHat : ℝ → Fin n → Fin m → ℝ}
    (hn : 2 ≤ n) (hG : G.Connected) (hP : IsConsensusARE A B P)
    (hCond : IsConditionOne Φ tHist xHist) (hα : 1 / (2 * G.algebraicConnectivity) ≤ α)
    (htraj : IsAdaptiveConsensusTrajectory G A B P α Φ tHist xHist θ t₀ x θHat) :
    let μ := adaptiveDecayRate G P (by omega) hCond
    let c₀ := G.algebraicConnectivity * posDefMinBound (isConsensusARE_iff.mp hP).1
    0 < μ ∧
      (∀ t ≥ t₀,
        consensusLyapunov G P θ (x t) (θHat t) ≤
          Real.exp (-μ * (t - t₀)) * consensusLyapunov G P θ (x t₀) (θHat t₀)) ∧
      (∀ t ≥ t₀,
        stackVec (consensusErr (x t)) ⬝ᵥ stackVec (consensusErr (x t)) ≤
          (1 / c₀) * Real.exp (-μ * (t - t₀)) * consensusLyapunov G P θ (x t₀) (θHat t₀)) ∧
      (∀ t ≥ t₀,
        Dynamics.configDiam (fun i s ↦ WithLp.toLp 2 (x s i)) t ≤
          Real.sqrt (2 / c₀) * Real.exp (-(μ / 2) * (t - t₀)) *
            Real.sqrt (consensusLyapunov G P θ (x t₀) (θHat t₀))) ∧
      (∀ t ≥ t₀, ∀ i : Fin n,
        ‖WithLp.toLp 2 (paramErr (θHat t) θ i)‖ ^ 2 ≤
          Real.exp (-μ * (t - t₀)) * consensusLyapunov G P θ (x t₀) (θHat t₀)) ∧
      Dynamics.ConvergesToConsensus (fun i s ↦ WithLp.toLp 2 (x s i)) ∧
      (∀ i : Fin n, Tendsto (fun t ↦ θHat t i) atTop (𝓝 (θ i))) := by
  refine ⟨adaptiveDecayRate_pos G hn hG (isConsensusARE_iff.mp hP).1 hCond,
    fun t ht ↦ consensusLyapunov_le_exp_mul hn hG hP hCond hα htraj ht,
    fun t ht ↦ consensusErr_sq_le_exp_mul hn hG hP hCond hα htraj ht,
    fun t ht ↦ configDiam_le_exp_mul hn hG hP hCond hα htraj ht,
    fun t ht i ↦ paramErr_norm_sq_le_exp_mul hn hG hP hCond hα htraj ht i,
    convergesToConsensus_of_adaptive_trajectory hn hG hP hCond hα htraj,
    tendsto_thetaHat_atTop hn hG hP hCond hα htraj⟩

/-- Complete quantitative exponential stability theorem for concurrent-learning adaptive consensus
under continuous-time stabilizability `A.IsContinuousStabilizable B`, using the unique positive
definite CARE solution `areSolution hAB`. -/
theorem adaptive_consensus_exp_decay_of_stabilizable {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [NeZero n]
    {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin q) ℝ}
    (hAB : A.IsContinuousStabilizable B)
    {α : ℝ} {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    {tHist : Fin n → Fin r → ℝ} {xHist : Fin n → Fin r → Fin p → ℝ}
    {θ : Fin n → Fin m → ℝ} {t₀ : ℝ} {x : ℝ → Fin n → Fin p → ℝ}
    {θHat : ℝ → Fin n → Fin m → ℝ}
    (hn : 2 ≤ n) (hG : G.Connected)
    (hCond : IsConditionOne Φ tHist xHist) (hα : 1 / (2 * G.algebraicConnectivity) ≤ α)
    (htraj : IsAdaptiveConsensusTrajectory G A B (areSolution hAB) α Φ tHist xHist θ t₀ x θHat) :
    let P := areSolution hAB
    let μ := adaptiveDecayRate G P (by omega) hCond
    let c₀ :=
      G.algebraicConnectivity * posDefMinBound (isConsensusARE_iff.mp (areSolution_spec hAB)).1
    0 < μ ∧
      (∀ t ≥ t₀,
        consensusLyapunov G P θ (x t) (θHat t) ≤
          Real.exp (-μ * (t - t₀)) * consensusLyapunov G P θ (x t₀) (θHat t₀)) ∧
      (∀ t ≥ t₀,
        stackVec (consensusErr (x t)) ⬝ᵥ stackVec (consensusErr (x t)) ≤
          (1 / c₀) * Real.exp (-μ * (t - t₀)) * consensusLyapunov G P θ (x t₀) (θHat t₀)) ∧
      (∀ t ≥ t₀,
        Dynamics.configDiam (fun i s ↦ WithLp.toLp 2 (x s i)) t ≤
          Real.sqrt (2 / c₀) * Real.exp (-(μ / 2) * (t - t₀)) *
            Real.sqrt (consensusLyapunov G P θ (x t₀) (θHat t₀))) ∧
      (∀ t ≥ t₀, ∀ i : Fin n,
        ‖WithLp.toLp 2 (paramErr (θHat t) θ i)‖ ^ 2 ≤
          Real.exp (-μ * (t - t₀)) * consensusLyapunov G P θ (x t₀) (θHat t₀)) ∧
      Dynamics.ConvergesToConsensus (fun i s ↦ WithLp.toLp 2 (x s i)) ∧
      (∀ i : Fin n, Tendsto (fun t ↦ θHat t i) atTop (𝓝 (θ i))) :=
  adaptive_consensus_exp_decay hn hG (areSolution_spec hAB) hCond hα htraj

end ExponentialDecay

/-! ### 5. Global Classical Trajectory Existence -/

section GlobalTrajectoryExistence

variable {n p q m r : ℕ}

private lemma exists_entry_bound_of_isBounded
    {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    (hΦ_bdd : ∀ i : Fin n, Bornology.IsBounded (Set.range (Function.uncurry (Φ i)))) :
    ∃ C ≥ (0 : ℝ), ∀ (i : Fin n) (t : ℝ) (y : Fin p → ℝ) (l : Fin q) (k : Fin m),
      |Φ i t y l k| ≤ C := by
  have hi : ∀ i : Fin n, ∃ R ≥ (0 : ℝ), ∀ t y, ‖Φ i t y‖ ≤ R := fun i ↦ by
    obtain ⟨R, hR⟩ := (hΦ_bdd i).subset_closedBall 0
    refine ⟨max R 0, le_max_right R 0, fun t y ↦ ?_⟩
    have hmem : Φ i t y ∈ Metric.closedBall 0 R := hR ⟨(t, y), rfl⟩
    exact (mem_closedBall_zero_iff.mp hmem).trans (le_max_left R 0)
  choose R hR_nn hR using hi
  refine ⟨∑ i : Fin n, R i, Finset.sum_nonneg fun i _ ↦ hR_nn i, fun i t y l k ↦ ?_⟩
  have h1 : |Φ i t y l k| ≤ ‖Φ i t y‖ := by
    simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm (Φ i t y) (i := l) (j := k)
  exact h1.trans ((hR i t y).trans (Finset.single_le_sum (fun j _ ↦ hR_nn j) (Finset.mem_univ i)))

private lemma continuous_mulVec_of_continuous {d₁ d₂ : ℕ} {X : Type*} [TopologicalSpace X]
    {M : X → Matrix (Fin d₁) (Fin d₂) ℝ} {g : X → Fin d₂ → ℝ}
    (hM : ∀ a b, Continuous (fun z ↦ M z a b)) (hg : Continuous g) :
    Continuous (fun z ↦ M z *ᵥ g z) := by
  refine continuous_pi fun a ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun b _ ↦ (hM a b).mul ((continuous_apply b).comp hg)

/-- Global classical existence for the closed-loop concurrent-learning adaptive consensus system:
when each regressor map $\Phi_i : \mathbb{R} \times \mathbb{R}^p \to \mathbb{R}^{q \times m}$ is
jointly continuous and bounded, for every initial time `t₀ : ℝ`, initial state configuration
`x₀ : Fin n → Fin p → ℝ`, and initial parameter estimate `θHat₀ : Fin n → Fin m → ℝ`, there exist
globally continuous trajectories `x` and `θHat` with `x t₀ = x₀`, `θHat t₀ = θHat₀`, and
`IsAdaptiveConsensusTrajectory G A B P α Φ tHist xHist θ t₀ x θHat`. -/
theorem exists_adaptiveConsensusTrajectory (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
    (α : ℝ) (Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ)
    (tHist : Fin n → Fin r → ℝ) (xHist : Fin n → Fin r → Fin p → ℝ)
    (θ : Fin n → Fin m → ℝ)
    (hΦ_cont : ∀ i : Fin n, Continuous (Function.uncurry (Φ i)))
    (hΦ_bdd : ∀ i : Fin n, Bornology.IsBounded (Set.range (Function.uncurry (Φ i))))
    (t₀ : ℝ) (x₀ : Fin n → Fin p → ℝ) (θHat₀ : Fin n → Fin m → ℝ) :
    ∃ (x : ℝ → Fin n → Fin p → ℝ) (θHat : ℝ → Fin n → Fin m → ℝ),
      x t₀ = x₀ ∧ θHat t₀ = θHat₀ ∧ Continuous x ∧ Continuous θHat ∧
      IsAdaptiveConsensusTrajectory G A B P α Φ tHist xHist θ t₀ x θHat := by
  let E := (Fin n → Fin p → ℝ) × (Fin n → Fin m → ℝ)
  let f : ℝ → E → E := fun t z ↦
    (closedLoopStateDrift G A B P α Φ θ z.1 t z.2,
      concurrentUpdateDrift G B P Φ tHist xHist θ z.1 t z.2)
  have hf_cont : Continuous (Function.uncurry f) := by
    have hΦ_entry : ∀ (i : Fin n) (l : Fin q) (k : Fin m),
        Continuous (fun w : ℝ × E ↦ Φ i w.1 (w.2.1 i) l k) := fun i l k ↦ by
      have harg : Continuous (fun w : ℝ × E ↦ (w.1, w.2.1 i)) :=
        continuous_fst.prodMk ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
      exact ((continuous_apply k).comp (continuous_apply l)).comp ((hΦ_cont i).comp harg)
    have hx_i : ∀ i : Fin n, Continuous (fun w : ℝ × E ↦ w.2.1 i) := fun i ↦
      (continuous_apply i).comp (continuous_fst.comp continuous_snd)
    have hθ_i : ∀ i : Fin n, Continuous (fun w : ℝ × E ↦ w.2.2 i) := fun i ↦
      (continuous_apply i).comp (continuous_snd.comp continuous_snd)
    have hdiff_i : ∀ i : Fin n,
        Continuous (fun w : ℝ × E ↦ ∑ j : Fin n, G.adjMatrix ℝ i j • (w.2.1 i - w.2.1 j)) :=
      fun i ↦ continuous_finsetSum _ fun j _ ↦
        ((hx_i i).sub (hx_i j)).const_smul (G.adjMatrix ℝ i j)
    have hf1 : Continuous (fun w : ℝ × E ↦
        closedLoopStateDrift G A B P α Φ θ w.2.1 w.1 w.2.2) := by
      refine continuous_pi fun i ↦ ?_
      have hpe : Continuous (fun w : ℝ × E ↦ paramErr w.2.2 θ i) :=
        ((hθ_i i).sub continuous_const).congr fun w ↦ (paramErr_apply w.2.2 θ i).symm
      have hfb : Continuous (fun w : ℝ × E ↦
          α • (feedbackGain B P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (w.2.1 i - w.2.1 j))) :=
        (continuous_mulVec_of_continuous (M := fun _ ↦ feedbackGain B P)
          (fun _ _ ↦ continuous_const) (hdiff_i i)).const_smul α
      have hΦpe : Continuous (fun w : ℝ × E ↦ Φ i w.1 (w.2.1 i) *ᵥ paramErr w.2.2 θ i) :=
        continuous_mulVec_of_continuous (M := fun w ↦ Φ i w.1 (w.2.1 i)) (hΦ_entry i) hpe
      have hu : Continuous (fun w : ℝ × E ↦
          α • (feedbackGain B P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (w.2.1 i - w.2.1 j)) -
            Φ i w.1 (w.2.1 i) *ᵥ paramErr w.2.2 θ i) := hfb.sub hΦpe
      have hAx : Continuous (fun w : ℝ × E ↦ A *ᵥ w.2.1 i) :=
        continuous_mulVec_of_continuous (M := fun _ ↦ A) (fun _ _ ↦ continuous_const) (hx_i i)
      have hBu : Continuous (fun w : ℝ × E ↦ B *ᵥ
          (α • (feedbackGain B P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (w.2.1 i - w.2.1 j)) -
            Φ i w.1 (w.2.1 i) *ᵥ paramErr w.2.2 θ i)) :=
        continuous_mulVec_of_continuous (M := fun _ ↦ B) (fun _ _ ↦ continuous_const) hu
      exact (hAx.add hBu).congr fun w ↦
        (closedLoopStateDrift_apply G A B P α Φ θ w.2.1 w.1 w.2.2 i).symm
    have hf2 : Continuous (fun w : ℝ × E ↦
        concurrentUpdateDrift G B P Φ tHist xHist θ w.2.1 w.1 w.2.2) := by
      refine continuous_pi fun i ↦ ?_
      have hPd : Continuous (fun w : ℝ × E ↦
          P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (w.2.1 i - w.2.1 j)) :=
        continuous_mulVec_of_continuous (M := fun _ ↦ P) (fun _ _ ↦ continuous_const) (hdiff_i i)
      have hBP : Continuous (fun w : ℝ × E ↦
          Bᵀ *ᵥ (P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (w.2.1 i - w.2.1 j))) :=
        continuous_mulVec_of_continuous (M := fun _ ↦ Bᵀ) (fun _ _ ↦ continuous_const) hPd
      have hgrad : Continuous (fun w : ℝ × E ↦
          (Φ i w.1 (w.2.1 i))ᵀ *ᵥ
            (Bᵀ *ᵥ (P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (w.2.1 i - w.2.1 j)))) :=
        continuous_mulVec_of_continuous (M := fun w ↦ (Φ i w.1 (w.2.1 i))ᵀ)
          (fun k l ↦ hΦ_entry i l k) hBP
      have hθsub : Continuous (fun w : ℝ × E ↦ w.2.2 i - θ i) :=
        (hθ_i i).sub continuous_const
      have hgram : Continuous (fun w : ℝ × E ↦
          historyGram Φ tHist xHist i *ᵥ (w.2.2 i - θ i)) :=
        continuous_mulVec_of_continuous (M := fun _ ↦ historyGram Φ tHist xHist i)
          (fun _ _ ↦ continuous_const) hθsub
      exact (hgrad.sub hgram).congr fun w ↦
        (concurrentUpdateDrift_apply G B P Φ tHist xHist θ w.2.1 w.1 w.2.2 i).symm
    exact hf1.prodMk hf2
  obtain ⟨CΦ, hCΦ_nn, hCΦ⟩ := exists_entry_bound_of_isBounded hΦ_bdd
  set cA : ℝ := ∑ a : Fin p, ∑ b : Fin p, |A a b|
  set cB : ℝ := ∑ a : Fin p, ∑ b : Fin q, |B a b|
  set cBt : ℝ := ∑ a : Fin q, ∑ b : Fin p, |Bᵀ a b|
  set cP : ℝ := ∑ a : Fin p, ∑ b : Fin p, |P a b|
  set cK : ℝ := ∑ a : Fin q, ∑ b : Fin p, |feedbackGain B P a b|
  set cAdj : ℝ := ∑ i : Fin n, ∑ j : Fin n, |G.adjMatrix ℝ i j|
  set cGram : ℝ := ∑ i : Fin n, ∑ a : Fin m, ∑ b : Fin m, |historyGram Φ tHist xHist i a b|
  set cΦ_mat : ℝ := (q : ℝ) * (m : ℝ) * CΦ
  have hcA_nn : 0 ≤ cA := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcB_nn : 0 ≤ cB := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcBt_nn : 0 ≤ cBt := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcP_nn : 0 ≤ cP := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcK_nn : 0 ≤ cK := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcAdj_nn : 0 ≤ cAdj := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcGram_nn : 0 ≤ cGram := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcΦ_nn : 0 ≤ cΦ_mat := by positivity
  set K₁ : ℝ := cA + cB * (|α| * cK * (2 * cAdj) + cΦ_mat)
  set K₂ : ℝ := cΦ_mat * cBt * cP * (2 * cAdj) + cGram
  have hK₁_nn : 0 ≤ K₁ := by positivity
  have hK₂_nn : 0 ≤ K₂ := by positivity
  set C₁ : ℝ := K₁ + K₂
  set C₂ : ℝ := (cB * cΦ_mat + cGram) * ‖θ‖
  have hC₁_nn : 0 ≤ C₁ := add_nonneg hK₁_nn hK₂_nn
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hgrowth_all : ∀ (t : ℝ) (z : E), ‖f t z‖ ≤ C₁ * ‖z‖ + C₂ := by
    intro t z
    have hz1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
    have hz2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
    have hdiff_le : ∀ i : Fin n,
        ‖∑ j : Fin n, G.adjMatrix ℝ i j • (z.1 i - z.1 j)‖ ≤ (2 * cAdj) * ‖z‖ := fun i ↦ by
      calc ‖∑ j : Fin n, G.adjMatrix ℝ i j • (z.1 i - z.1 j)‖
          ≤ ∑ j : Fin n, ‖G.adjMatrix ℝ i j • (z.1 i - z.1 j)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin n, |G.adjMatrix ℝ i j| * (2 * ‖z‖) := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hi : ‖z.1 i‖ ≤ ‖z‖ := (norm_le_pi_norm z.1 i).trans hz1
            have hj : ‖z.1 j‖ ≤ ‖z‖ := (norm_le_pi_norm z.1 j).trans hz1
            linarith [norm_sub_le (z.1 i) (z.1 j)]
        _ = (∑ j : Fin n, |G.adjMatrix ℝ i j|) * (2 * ‖z‖) := (Finset.sum_mul _ _ _).symm
        _ ≤ cAdj * (2 * ‖z‖) := mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun i' : Fin n ↦ ∑ j : Fin n, |G.adjMatrix ℝ i' j|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ i)) (by positivity)
        _ = (2 * cAdj) * ‖z‖ := by ring
    have hΦ_sum_le : ∀ i : Fin n,
        (∑ l : Fin q, ∑ k : Fin m, |Φ i t (z.1 i) l k|) ≤ cΦ_mat := fun i ↦ by
      calc ∑ l : Fin q, ∑ k : Fin m, |Φ i t (z.1 i) l k|
          ≤ ∑ _l : Fin q, ∑ _k : Fin m, CΦ :=
            Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun k _ ↦ hCΦ i t (z.1 i) l k
        _ = cΦ_mat := by simp [cΦ_mat, mul_assoc]
    have hΦt_sum_le : ∀ i : Fin n,
        (∑ k : Fin m, ∑ l : Fin q, |(Φ i t (z.1 i))ᵀ k l|) ≤ cΦ_mat := fun i ↦ by
      calc ∑ k : Fin m, ∑ l : Fin q, |(Φ i t (z.1 i))ᵀ k l|
          ≤ ∑ _k : Fin m, ∑ _l : Fin q, CΦ :=
            Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hCΦ i t (z.1 i) l k
        _ = cΦ_mat := by simp [cΦ_mat]; ring
    have hstate_le : ‖(f t z).1‖ ≤ K₁ * ‖z‖ + cB * cΦ_mat * ‖θ‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      change ‖closedLoopStateDrift G A B P α Φ θ z.1 t z.2 i‖ ≤ _
      rw [closedLoopStateDrift_apply]
      have h1 : ‖A *ᵥ z.1 i‖ ≤ cA * ‖z‖ :=
        (norm_mulVec_le A (z.1 i)).trans
          (mul_le_mul_of_nonneg_left ((norm_le_pi_norm z.1 i).trans hz1) hcA_nn)
      have hpe : ‖paramErr z.2 θ i‖ ≤ ‖z‖ + ‖θ‖ := by
        rw [paramErr_apply]
        linarith [norm_sub_le (z.2 i) (θ i), (norm_le_pi_norm z.2 i).trans hz2,
          norm_le_pi_norm θ i]
      have h2 : ‖Φ i t (z.1 i) *ᵥ paramErr z.2 θ i‖ ≤ cΦ_mat * (‖z‖ + ‖θ‖) :=
        (norm_mulVec_le _ _).trans (le_trans
          (mul_le_mul_of_nonneg_right (hΦ_sum_le i) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hpe hcΦ_nn))
      have h3 : ‖α • (feedbackGain B P *ᵥ
          ∑ j : Fin n, G.adjMatrix ℝ i j • (z.1 i - z.1 j))‖ ≤
          (|α| * cK * (2 * cAdj)) * ‖z‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hK := (norm_mulVec_le (feedbackGain B P) _).trans
          (mul_le_mul_of_nonneg_left (hdiff_le i) hcK_nn)
        calc |α| * ‖feedbackGain B P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (z.1 i - z.1 j)‖
            ≤ |α| * (cK * ((2 * cAdj) * ‖z‖)) := mul_le_mul_of_nonneg_left hK (abs_nonneg α)
          _ = (|α| * cK * (2 * cAdj)) * ‖z‖ := by ring
      have h4 : ‖B *ᵥ (α • (feedbackGain B P *ᵥ
          ∑ j : Fin n, G.adjMatrix ℝ i j • (z.1 i - z.1 j)) -
            Φ i t (z.1 i) *ᵥ paramErr z.2 θ i)‖ ≤
          cB * ((|α| * cK * (2 * cAdj)) * ‖z‖ + cΦ_mat * (‖z‖ + ‖θ‖)) :=
        (norm_mulVec_le B _).trans
          (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h3 h2)) hcB_nn)
      calc ‖A *ᵥ z.1 i + B *ᵥ (α • (feedbackGain B P *ᵥ
              ∑ j : Fin n, G.adjMatrix ℝ i j • (z.1 i - z.1 j)) -
                Φ i t (z.1 i) *ᵥ paramErr z.2 θ i)‖
          ≤ ‖A *ᵥ z.1 i‖ + ‖B *ᵥ _‖ := norm_add_le _ _
        _ ≤ cA * ‖z‖ + cB * ((|α| * cK * (2 * cAdj)) * ‖z‖ + cΦ_mat * (‖z‖ + ‖θ‖)) :=
            add_le_add h1 h4
        _ = K₁ * ‖z‖ + cB * cΦ_mat * ‖θ‖ := by dsimp only [K₁]; ring
    have hupd_le : ‖(f t z).2‖ ≤ K₂ * ‖z‖ + cGram * ‖θ‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      change ‖concurrentUpdateDrift G B P Φ tHist xHist θ z.1 t z.2 i‖ ≤ _
      rw [concurrentUpdateDrift_apply]
      have hP_le : ‖P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (z.1 i - z.1 j)‖ ≤
          cP * ((2 * cAdj) * ‖z‖) :=
        (norm_mulVec_le P _).trans (mul_le_mul_of_nonneg_left (hdiff_le i) hcP_nn)
      have hBt_le : ‖Bᵀ *ᵥ (P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (z.1 i - z.1 j))‖ ≤
          cBt * (cP * ((2 * cAdj) * ‖z‖)) :=
        (norm_mulVec_le Bᵀ _).trans (mul_le_mul_of_nonneg_left hP_le hcBt_nn)
      have hgrad_le : ‖(Φ i t (z.1 i))ᵀ *ᵥ
          (Bᵀ *ᵥ (P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (z.1 i - z.1 j)))‖ ≤
          (cΦ_mat * cBt * cP * (2 * cAdj)) * ‖z‖ := by
        have h := (norm_mulVec_le (Φ i t (z.1 i))ᵀ _).trans
          (le_trans (mul_le_mul_of_nonneg_right (hΦt_sum_le i) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hBt_le hcΦ_nn))
        linarith
      have hgi_le : (∑ a : Fin m, ∑ b : Fin m, |historyGram Φ tHist xHist i a b|) ≤ cGram :=
        Finset.single_le_sum
          (f := fun i' : Fin n ↦ ∑ a : Fin m, ∑ b : Fin m, |historyGram Φ tHist xHist i' a b|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ i)
      have hpe : ‖z.2 i - θ i‖ ≤ ‖z‖ + ‖θ‖ := by
        linarith [norm_sub_le (z.2 i) (θ i), (norm_le_pi_norm z.2 i).trans hz2,
          norm_le_pi_norm θ i]
      have hgram_le : ‖historyGram Φ tHist xHist i *ᵥ (z.2 i - θ i)‖ ≤ cGram * (‖z‖ + ‖θ‖) :=
        (norm_mulVec_le _ _).trans (le_trans
          (mul_le_mul_of_nonneg_right hgi_le (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hpe hcGram_nn))
      calc ‖(Φ i t (z.1 i))ᵀ *ᵥ
              (Bᵀ *ᵥ (P *ᵥ ∑ j : Fin n, G.adjMatrix ℝ i j • (z.1 i - z.1 j))) -
                historyGram Φ tHist xHist i *ᵥ (z.2 i - θ i)‖
          ≤ ‖(Φ i t (z.1 i))ᵀ *ᵥ _‖ + ‖historyGram Φ tHist xHist i *ᵥ (z.2 i - θ i)‖ :=
            norm_sub_le _ _
        _ ≤ (cΦ_mat * cBt * cP * (2 * cAdj)) * ‖z‖ + cGram * (‖z‖ + ‖θ‖) :=
            add_le_add hgrad_le hgram_le
        _ = K₂ * ‖z‖ + cGram * ‖θ‖ := by dsimp only [K₂]; ring
    rw [Prod.norm_def]
    have hK₂z : 0 ≤ K₂ * ‖z‖ := mul_nonneg hK₂_nn (norm_nonneg z)
    have hK₁z : 0 ≤ K₁ * ‖z‖ := mul_nonneg hK₁_nn (norm_nonneg z)
    have hcGr_θ : 0 ≤ cGram * ‖θ‖ := mul_nonneg hcGram_nn (norm_nonneg θ)
    have hcBΦ_θ : 0 ≤ cB * cΦ_mat * ‖θ‖ :=
      mul_nonneg (mul_nonneg hcB_nn hcΦ_nn) (norm_nonneg θ)
    refine max_le ?_ ?_
    · refine hstate_le.trans ?_
      have hsum_eq : C₁ * ‖z‖ + C₂ = (K₁ * ‖z‖ + cB * cΦ_mat * ‖θ‖) + (K₂ * ‖z‖ + cGram * ‖θ‖) :=
        by dsimp only [C₁, C₂]; ring
      linarith
    · refine hupd_le.trans ?_
      have hsum_eq : C₁ * ‖z‖ + C₂ = (K₂ * ‖z‖ + cGram * ‖θ‖) + (K₁ * ‖z‖ + cB * cΦ_mat * ‖θ‖) :=
        by dsimp only [C₁, C₂]; ring
      linarith
  obtain ⟨z, hz0, hz_cont, _, hz_derivWithin⟩ :=
    exists_global_classical_sol_of_continuous_linearGrowth hf_cont
      (fun _ _ ↦ ⟨C₁, hC₁_nn, C₂, hC₂_nn, fun t _ z ↦ hgrowth_all t z⟩) (x₀, θHat₀)
  refine ⟨fun t ↦ (z t).1, fun t ↦ (z t).2,
    congrArg Prod.fst hz0, congrArg Prod.snd hz0,
    continuous_fst.comp hz_cont, continuous_snd.comp hz_cont, ?_⟩
  rw [isAdaptiveConsensusTrajectory_iff]
  refine ⟨fun i t ht ↦ ?_, fun i t ht ↦ ?_⟩
  · exact hasDerivWithinAt_pi.mp (hz_derivWithin t ht).fst i
  · exact hasDerivWithinAt_pi.mp (hz_derivWithin t ht).snd i

end GlobalTrajectoryExistence

end Papers.arxiv_2506_07203
