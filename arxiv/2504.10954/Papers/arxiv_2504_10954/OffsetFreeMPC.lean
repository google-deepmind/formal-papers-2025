module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irene Schimperna, Lea Bold, Karl Worthmann,
   "Offset-free Nonlinear MPC with Koopman-based Surrogate Models", arXiv:2504.10954 (v2),
   https://arxiv.org/abs/2504.10954. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.ModelPredictiveControl.Stability
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.MetricSpace.PiNat
public import Papers.arxiv_2504_10954.Observer

import Mathlib.Tactic

/-!
# Finite-Horizon Offset-Free MPC, Reference Calculator, and Theorem 1 Analysis

This module formalizes the finite-horizon offset-free MPC problem, the reference calculator,
Algorithm 1, and Theorem 1 part 2 (Section 4.1–4.2) of Irene Schimperna, Lea Bold, and Karl
Worthmann, *"Offset-free Nonlinear MPC with Koopman-based Surrogate Models"*
(`arXiv:2504.10954v2`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2504_10954.mpcPredictedState_eq_systemRollout`,
  `Papers.arxiv_2504_10954.mpcPredictedState_eq_mpcRollout`,
  `Papers.arxiv_2504_10954.mpcObjective_eq_mpcCost`,
  `Papers.arxiv_2504_10954.isOptimalMPCSeq_iff_dynamics_isMPCOptimalSeq`,
  `Papers.arxiv_2504_10954.exists_isOptimalMPCSeq`: finite-horizon disturbance-augmented MPC
  optimal control problem (Section 4.1, eq. `(7)`) and Weierstrass optimal-attainment bridge via
  `Dynamics.exists_isMPCOptimalSeq`.
* `Papers.arxiv_2504_10954.isOptimalReference_of_unique_feasible`,
  `Papers.arxiv_2504_10954.IsOffsetFreeMPCClosedLoop.control_mem`: steady-state reference
  calculator (Section 4.2, eq. `(8)`) and Algorithm 1 closed-loop properties (base definitions live
  in `Papers.arxiv_2504_10954.Defs`).
* `Papers.arxiv_2504_10954.theorem1_augmented_equilibrium_of_tendsto` and
  `Papers.arxiv_2504_10954.theorem1_augmented_equilibrium_of_isSystemEquilibrium`:
  unconditional augmented surrogate steady-state consistency at closed-loop equilibria.
* `Papers.arxiv_2504_10954.theorem1_part2_counterexample`,
  `Papers.arxiv_2504_10954.theorem1_horizon_one_counterexample`, and
  `Papers.arxiv_2504_10954.theorem1_part2_nonvacuity`: Case-2 refutation of the bare literal
  steady-state tracking claim of Theorem 1 (lines 367–373) for every horizon $N \ge 1$ under all
  standing and local hypotheses, together with a standing-hypothesis non-vacuity witness.
* `Papers.arxiv_2504_10954.offsetFree_tracking_of_terminalConstraint`,
  `Papers.arxiv_2504_10954.offsetFree_tracking_scalar_linear_horizon_two`,
  `Papers.arxiv_2504_10954.offsetFree_tracking_scalar_damped_horizon_two`,
  `Papers.arxiv_2504_10954.remark3_knownEquilibrium_specialization`, and
  `Papers.arxiv_2504_10954.safEDMD_zero_modelingError_at_origin`: non-tautological positive
  offset-free tracking theorems under terminal equality constraints or $N = 2$ linear
  controllability, Remark 3 specialization, and SafEDMD exactness at the origin.

## Source correspondence

* Section 4.1, eq. `(7)` (`\label{eq:OCP}`, lines 284–298): `mpcPredictedState_eq_systemRollout`,
  `mpcPredictedState_eq_mpcRollout`, `mpcObjective_eq_mpcCost`, `exists_isOptimalMPCSeq`.
* Section 4.2, eq. `(8)` (`\label{eq:ref}`, lines 329–341):
  `isOptimalReference_of_unique_feasible`.
* Section 4.2, Algorithm 1 (`\label{alg:ofMPC}`, lines 344–359):
  `IsOffsetFreeMPCClosedLoop.control_mem`.
* Section 4.2, Theorem 1 (lines 367–373) & Remark 3 (lines 375–377):
  `theorem1_augmented_equilibrium_of_tendsto`, `theorem1_part2_counterexample`,
  `theorem1_horizon_one_counterexample`, `theorem1_part2_nonvacuity`,
  `offsetFree_tracking_of_terminalConstraint`, `offsetFree_tracking_scalar_linear_horizon_two`,
  `remark3_knownEquilibrium_specialization`, `safEDMD_zero_modelingError_at_origin`.

## Formalization Notes

* **Section 4.2, Theorem 1 part 2 (lines 367–373)**: The second claim of Theorem 1 asserts
  unconditionally that if the closed-loop system reaches an equilibrium $(x_\infty, u_\infty)$
  and the modeling error converges to $\bar{w}$, then $r(x_\infty) = \bar{y}_\mathrm{c}$. In
  `theorem1_part2_counterexample`, we show this fails for **every** prediction horizon $N \ge 1$
  on the polynomial control-affine SafEDMD plant $F(x, u) = \widehat{F}(x, u) = x + x^2 u$ with
  compact convex $\mathbb{U} = [-2, 2]$, strictly positive-definite quadratic costs
  $\ell = \ell_\mathrm{r}$, output map $r = \mathrm{id}$, unique feasible reference
  $(\bar{x}, \bar{u}) = (1, 0)$ with $\bar{u} \in \mathrm{int}(\mathbb{U})$, and unique optimal
  MPC sequences driving the closed-loop trajectory at $(0, 0)$ with $w(k) \equiv 0$, yet
  $r(0) \neq 1$. We also establish `theorem1_horizon_one_counterexample` for $N = 1$ on
  $F(x, u) = x + u$. Valid sufficient conditions (`offsetFree_tracking_of_terminalConstraint` and
  `offsetFree_tracking_scalar_linear_horizon_two`) recover $r(x_\infty) = \bar{y}_\mathrm{c}$.
-/

public section

namespace Papers.arxiv_2504_10954

open Filter Matrix PaperLib Topology WithLp

/-! ### Finite-Horizon Offset-Free MPC Problem (Eq. (7)) -/

section MPCProblem

/-- `mpcPredictedState` equals `systemRollout` of `augmentedSurrogate F_hat d_hat`. -/
theorem mpcPredictedState_eq_systemRollout {n m : ℕ}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x_init d_hat : EuclideanSpace ℝ (Fin n)) (u_seq : ℕ → EuclideanSpace ℝ (Fin m)) (i : ℕ) :
    mpcPredictedState F_hat x_init d_hat u_seq i =
      systemRollout (augmentedSurrogate F_hat d_hat) x_init u_seq i := by
  induction i with
  | zero => rw [mpcPredictedState_zero, systemRollout_zero]
  | succ i ih =>
    rw [mpcPredictedState_succ, systemRollout_succ, ih, augmentedSurrogate_def]

/-- At horizon $N = 0$, `mpcObjective` vanishes. -/
@[simp, grind =]
theorem mpcObjective_zero {n m : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x_init d_hat x_bar : EuclideanSpace ℝ (Fin n))
    (u_bar : EuclideanSpace ℝ (Fin m)) (u_seq : ℕ → EuclideanSpace ℝ (Fin m)) :
    mpcObjective ℓ F_hat 0 x_init d_hat x_bar u_bar u_seq = 0 := by
  simp [mpcObjective_def]

/-- Expansion of `mpcObjective` at horizon $N = 1$. -/
theorem mpcObjective_one {n m : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x_init d_hat x_bar : EuclideanSpace ℝ (Fin n))
    (u_bar : EuclideanSpace ℝ (Fin m)) (u_seq : ℕ → EuclideanSpace ℝ (Fin m)) :
    mpcObjective ℓ F_hat 1 x_init d_hat x_bar u_bar u_seq =
      ℓ (x_init - x_bar) (u_seq 0 - u_bar) := by
  simp [mpcObjective_def]

/-- Expansion of `mpcObjective` at horizon $N = 2$. -/
theorem mpcObjective_two {n m : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x_init d_hat x_bar : EuclideanSpace ℝ (Fin n))
    (u_bar : EuclideanSpace ℝ (Fin m)) (u_seq : ℕ → EuclideanSpace ℝ (Fin m)) :
    mpcObjective ℓ F_hat 2 x_init d_hat x_bar u_bar u_seq =
      ℓ (x_init - x_bar) (u_seq 0 - u_bar) +
        ℓ ((F_hat x_init (u_seq 0) + d_hat) - x_bar) (u_seq 1 - u_bar) := by
  simp [mpcObjective_def, Finset.sum_range_succ]

/-- Nonnegativity of `mpcObjective` when $\ell \ge 0$. -/
theorem mpcObjective_nonneg {n m : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hℓ : ∀ dx du, 0 ≤ ℓ dx du)
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (x_init d_hat x_bar : EuclideanSpace ℝ (Fin n))
    (u_bar : EuclideanSpace ℝ (Fin m)) (u_seq : ℕ → EuclideanSpace ℝ (Fin m)) :
    0 ≤ mpcObjective ℓ F_hat N x_init d_hat x_bar u_bar u_seq := by
  rw [mpcObjective_def]
  exact Finset.sum_nonneg fun _ _ ↦ hℓ _ _

/-- Constant control sequences with value in $\mathbb{U}$ are admissible for any horizon. -/
theorem isAdmissibleControlSeq_const {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {u_bar : EuclideanSpace ℝ (Fin m)} (hu : u_bar ∈ U) (N : ℕ) :
    IsAdmissibleControlSeq U N (fun _ ↦ u_bar) := by
  rw [isAdmissibleControlSeq_iff]
  exact fun _ _ ↦ hu

/-- Stationarity of `mpcPredictedState` at an augmented surrogate equilibrium. -/
theorem mpcPredictedState_const_of_augmentedEquilibrium {n m : ℕ}
    {F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {d_hat x_bar : EuclideanSpace ℝ (Fin n)} {u_bar : EuclideanSpace ℝ (Fin m)}
    (heq : x_bar = F_hat x_bar u_bar + d_hat) (i : ℕ) :
    mpcPredictedState F_hat x_bar d_hat (fun _ ↦ u_bar) i = x_bar := by
  induction i with
  | zero => rw [mpcPredictedState_zero]
  | succ i ih => rw [mpcPredictedState_succ, ih, ← heq]

/-- Zero cost of the constant equilibrium control sequence starting at $\bar{x}$. -/
theorem mpcObjective_const_of_augmentedEquilibrium {n m : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {d_hat x_bar : EuclideanSpace ℝ (Fin n)} {u_bar : EuclideanSpace ℝ (Fin m)}
    (heq : x_bar = F_hat x_bar u_bar + d_hat) (hℓ0 : ℓ 0 0 = 0) (N : ℕ) :
    mpcObjective ℓ F_hat N x_bar d_hat x_bar u_bar (fun _ ↦ u_bar) = 0 := by
  rw [mpcObjective_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [mpcPredictedState_const_of_augmentedEquilibrium heq i, sub_self, sub_self, hℓ0]

/-- Optimality of the constant control sequence $u^*(i) \equiv \bar{u}$ at an augmented
surrogate equilibrium $(\bar{x}, \bar{u})$. -/
theorem isOptimalMPCSeq_const_of_augmentedEquilibrium {n m : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {d_hat x_bar : EuclideanSpace ℝ (Fin n)} {u_bar : EuclideanSpace ℝ (Fin m)}
    (heq : x_bar = F_hat x_bar u_bar + d_hat) (hu : u_bar ∈ U)
    (hℓ0 : ℓ 0 0 = 0) (hℓ : ∀ dx du, 0 ≤ ℓ dx du) (N : ℕ) :
    IsOptimalMPCSeq ℓ F_hat U N x_bar d_hat x_bar u_bar (fun _ ↦ u_bar) := by
  rw [isOptimalMPCSeq_iff]
  refine ⟨isAdmissibleControlSeq_const hu N, fun u_seq _ ↦ ?_⟩
  rw [mpcObjective_const_of_augmentedEquilibrium heq hℓ0 N]
  exact mpcObjective_nonneg hℓ F_hat N x_bar d_hat x_bar u_bar u_seq

/-- Bridge equating `mpcPredictedState` with PaperLib's `Dynamics.mpcRollout` along the
horizon $[0 : N]$. -/
theorem mpcPredictedState_eq_mpcRollout {n m : ℕ}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x_init d_hat : EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (u_seq : ℕ → EuclideanSpace ℝ (Fin m)) {i : ℕ} (hi : i ≤ N) :
    mpcPredictedState F_hat x_init d_hat u_seq i =
      Dynamics.mpcRollout (augmentedSurrogate F_hat d_hat) x_init
        (fun j : Fin N ↦ u_seq j.1) i := by
  induction i with
  | zero => rw [mpcPredictedState_zero, Dynamics.mpcRollout_zero]
  | succ i ih =>
    have hi_lt : i < N := hi
    rw [mpcPredictedState_succ, Dynamics.mpcRollout_succ_of_lt _ _ _ hi_lt, ih (le_of_lt hi_lt),
      augmentedSurrogate_def]

/-- Bridge equating `mpcObjective` with PaperLib's `Dynamics.mpcCost` (with zero terminal
cost). -/
theorem mpcObjective_eq_mpcCost {n m : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (x_init d_hat x_bar : EuclideanSpace ℝ (Fin n))
    (u_bar : EuclideanSpace ℝ (Fin m)) (u_seq : ℕ → EuclideanSpace ℝ (Fin m)) :
    mpcObjective ℓ F_hat N x_init d_hat x_bar u_bar u_seq =
      Dynamics.mpcCost (augmentedSurrogate F_hat d_hat)
        (fun x u ↦ ℓ (x - x_bar) (u - u_bar)) (fun _ ↦ 0) N x_init
        (fun j : Fin N ↦ u_seq j.1) := by
  rw [mpcObjective_def, Dynamics.mpcCost_def, add_zero, Fin.sum_univ_eq_sum_range
    (fun i ↦ ℓ (Dynamics.mpcRollout (augmentedSurrogate F_hat d_hat) x_init
      (fun j : Fin N ↦ u_seq j.1) i - x_bar) (u_seq i - u_bar))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mpcPredictedState_eq_mpcRollout F_hat x_init d_hat N u_seq
    (le_of_lt (Finset.mem_range.mp hi))]

/-- Equivalence between `IsOptimalMPCSeq` and PaperLib's `Dynamics.IsMPCOptimalSeq`. -/
theorem isOptimalMPCSeq_iff_dynamics_isMPCOptimalSeq {n m : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (N : ℕ)
    (x_init d_hat x_bar : EuclideanSpace ℝ (Fin n))
    (u_bar : EuclideanSpace ℝ (Fin m)) (u_star : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsOptimalMPCSeq ℓ F_hat U N x_init d_hat x_bar u_bar u_star ↔
      Dynamics.IsMPCOptimalSeq (augmentedSurrogate F_hat d_hat)
        (fun x u ↦ ℓ (x - x_bar) (u - u_bar)) (fun _ ↦ 0) (Set.univ ×ˢ U) Set.univ N x_init
        (fun j : Fin N ↦ u_star j.1) := by
  rw [isOptimalMPCSeq_iff, Dynamics.isMPCOptimalSeq_iff, Dynamics.mem_mpcFeasibleControls_iff]
  constructor
  · rintro ⟨hu_adm, hmin⟩
    rw [isAdmissibleControlSeq_iff] at hu_adm
    refine ⟨⟨fun k ↦ ⟨trivial, hu_adm k.1 k.isLt⟩, trivial⟩, fun u hu ↦ ?_⟩
    rw [Dynamics.mem_mpcFeasibleControls_iff] at hu
    let u_ext : ℕ → EuclideanSpace ℝ (Fin m) := fun i ↦ if hi : i < N then u ⟨i, hi⟩ else 0
    have h_adm : IsAdmissibleControlSeq U N u_ext := by
      rw [isAdmissibleControlSeq_iff]
      intro i hi
      dsimp only [u_ext]
      split_ifs
      exact (hu.1 ⟨i, hi⟩).2
    have h_eq_u : (fun j : Fin N ↦ u_ext j.1) = u := by
      funext j
      dsimp only [u_ext]
      simp [j.isLt]
    have h_le := hmin u_ext h_adm
    rw [mpcObjective_eq_mpcCost, mpcObjective_eq_mpcCost, h_eq_u] at h_le
    exact h_le
  · rintro ⟨⟨hu_feas, _⟩, hmin⟩
    refine ⟨(isAdmissibleControlSeq_iff _ _ _).mpr fun i hi ↦ (hu_feas ⟨i, hi⟩).2,
      fun u_seq hu_adm ↦ ?_⟩
    rw [isAdmissibleControlSeq_iff] at hu_adm
    rw [mpcObjective_eq_mpcCost, mpcObjective_eq_mpcCost]
    exact hmin (fun j : Fin N ↦ u_seq j.1)
      (Dynamics.mem_mpcFeasibleControls_iff.mpr ⟨fun k ↦ ⟨trivial, hu_adm k.1 k.isLt⟩, trivial⟩)

/-- **Existence of an Optimal Finite-Horizon MPC Control Sequence (Eq. `(7)`)**:
by Weierstrass compactness (`Dynamics.exists_isMPCOptimalSeq`), whenever $\mathbb{U}$ is compact
and nonempty, $\widehat{F}$ is continuous on $\mathbb{R}^n \times \mathbb{U}$, and $\ell$ is
continuous, eq. `(7)` admits an optimal control sequence $u^*$ for every $(x_{\mathrm{init}},
\hat{d}, \bar{x}, \bar{u})$ and horizon $N \in \mathbb{N}$. -/
theorem exists_isOptimalMPCSeq {n m : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hF_cont : ContinuousOn (Function.uncurry F_hat) (Set.univ ×ˢ U))
    (hℓ_cont : Continuous (Function.uncurry ℓ))
    (N : ℕ) (x_init d_hat x_bar : EuclideanSpace ℝ (Fin n))
    (u_bar : EuclideanSpace ℝ (Fin m)) :
    ∃ u_star : ℕ → EuclideanSpace ℝ (Fin m),
      IsOptimalMPCSeq ℓ F_hat U N x_init d_hat x_bar u_bar u_star := by
  rcases hU_ne with ⟨u₀, hu₀⟩
  let Z : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) := Set.univ ×ˢ U
  have hZ_closed : IsClosed Z := isClosed_univ.prod hU_comp.isClosed
  have hf : ContinuousOn (Function.uncurry (augmentedSurrogate F_hat d_hat)) Z := by
    have heq : Function.uncurry (augmentedSurrogate F_hat d_hat) =
        fun p ↦ Function.uncurry F_hat p + d_hat := by
      funext p
      exact augmentedSurrogate_def F_hat d_hat p.1 p.2
    rw [heq]
    exact hF_cont.add continuousOn_const
  have hℓ : ContinuousOn (Function.uncurry (fun x u ↦ ℓ (x - x_bar) (u - u_bar))) Z :=
    (hℓ_cont.comp ((continuous_fst.sub continuous_const).prodMk
      (continuous_snd.sub continuous_const))).continuousOn
  have hne : (Dynamics.mpcFeasibleControls (augmentedSurrogate F_hat d_hat)
      Z Set.univ N x_init).Nonempty :=
    ⟨fun _ ↦ u₀, Dynamics.mem_mpcFeasibleControls_iff.mpr ⟨fun _ ↦ ⟨trivial, hu₀⟩, trivial⟩⟩
  obtain ⟨u_fin, hopt_dyn, -⟩ := Dynamics.exists_isMPCOptimalSeq hU_comp hZ_closed
    (fun _ hp ↦ hp.2) isClosed_univ hf hℓ continuousOn_const hne
  let u_star : ℕ → EuclideanSpace ℝ (Fin m) := fun i ↦ if hi : i < N then u_fin ⟨i, hi⟩ else u₀
  have hu_eq : (fun j : Fin N ↦ u_star j.1) = u_fin := by
    funext j
    dsimp only [u_star]
    simp [j.isLt]
  refine ⟨u_star, (isOptimalMPCSeq_iff_dynamics_isMPCOptimalSeq _ _ _ _ _ _ _ _ _).mpr ?_⟩
  rw [hu_eq]
  exact hopt_dyn

end MPCProblem

/-! ### Reference Calculator and Closed-Loop Algorithm 1 (Eq. (8), Alg. 1) -/

section ReferenceAndAlgorithm

/-- Unique feasibility of eq. (8b)–(8d) implies optimality for any steady-state cost
$\ell_\mathrm{r}$ (Section 4.2, line 340). -/
theorem isOptimalReference_of_unique_feasible {n m p : ℕ}
    (ℓ_r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    {F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {y_bar : EuclideanSpace ℝ (Fin p)}
    {d_hat x_bar : EuclideanSpace ℝ (Fin n)} {u_bar : EuclideanSpace ℝ (Fin m)}
    (hfeas : IsReferenceFeasible F_hat r U y_bar d_hat x_bar u_bar)
    (huniq : ∀ x' u', IsReferenceFeasible F_hat r U y_bar d_hat x' u' →
      x' = x_bar ∧ u' = u_bar) :
    IsOptimalReference ℓ_r F_hat r U y_bar d_hat x_bar u_bar := by
  rw [isOptimalReference_iff]
  refine ⟨hfeas, fun x' u' h' ↦ ?_⟩
  rcases huniq x' u' h' with ⟨rfl, rfl⟩
  exact le_rfl

/-- In any closed-loop execution of Algorithm 1, the applied input satisfies
$u(k) \in \mathbb{U}$. -/
theorem IsOffsetFreeMPCClosedLoop.control_mem {n m p : ℕ}
    {F F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ℓ ℓ_r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {N : ℕ} {y_bar : EuclideanSpace ℝ (Fin p)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {u : ℕ → EuclideanSpace ℝ (Fin m)}
    {x_tilde x_hat d_hat x_bar : ℕ → EuclideanSpace ℝ (Fin n)}
    {u_bar : ℕ → EuclideanSpace ℝ (Fin m)}
    {u_star : ℕ → ℕ → EuclideanSpace ℝ (Fin m)}
    (hcl : IsOffsetFreeMPCClosedLoop F F_hat ℓ ℓ_r r U N y_bar
      x u x_tilde x_hat d_hat x_bar u_bar u_star) (k : ℕ) :
    u k ∈ U := by
  rw [hcl.feedback_law k]
  exact ((isAdmissibleControlSeq_iff _ _ _).mp
    ((isOptimalMPCSeq_iff _ _ _ _ _ _ _ _ _).mp (hcl.mpc_optimal k)).1) 0 hcl.horizon_pos

/-- **Known-Equilibrium Specialization (Remark 3, lines 375–377)**:
when $r = \mathrm{id}$ and $\bar{y}_\mathrm{c} = \bar{x}_{\mathrm{target}}$, feasibility for
eq. `(8)` fixes $\bar{x} = \bar{x}_{\mathrm{target}}$ and leaves the augmented equilibrium equation
$\bar{x}_{\mathrm{target}} = \widehat{F}(\bar{x}_{\mathrm{target}}, \bar{u}) + \hat{d}$ and
$\bar{u} \in \mathbb{U}$. -/
@[simp, grind =]
theorem remark3_knownEquilibrium_specialization {n m : ℕ}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (x_target d_hat x_bar : EuclideanSpace ℝ (Fin n))
    (u_bar : EuclideanSpace ℝ (Fin m)) :
    IsReferenceFeasible F_hat id U x_target d_hat x_bar u_bar ↔
      x_bar = x_target ∧ x_target = F_hat x_target u_bar + d_hat ∧ u_bar ∈ U := by
  constructor
  · rintro ⟨hss, hout, hu⟩
    change x_bar = x_target at hout
    subst hout
    exact ⟨rfl, hss, hu⟩
  · rintro ⟨rfl, hss, hu⟩
    exact ⟨hss, rfl, hu⟩

end ReferenceAndAlgorithm

/-! ### Augmented Equilibrium Consistency and Case-2 Refutation of Theorem 1 Part 2 -/

section Theorem1Analysis

/-- **Unconditional Augmented Surrogate Steady-State Consistency**:
if a system trajectory $(x, u)$ converges to $(x_\infty, u_\infty)$ and $F, \widehat{F}$ are
continuous at $(x_\infty, u_\infty)$, then $(x_\infty, u_\infty)$ is an equilibrium of $F$,
$w(k) \to \bar{w} := F(x_\infty, u_\infty) - \widehat{F}(x_\infty, u_\infty)$, and
$x_\infty = \widehat{F}(x_\infty, u_\infty) + \bar{w}$. -/
theorem theorem1_augmented_equilibrium_of_tendsto {n m : ℕ}
    {F F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {u : ℕ → EuclideanSpace ℝ (Fin m)}
    {x_infty : EuclideanSpace ℝ (Fin n)} {u_infty : EuclideanSpace ℝ (Fin m)}
    (hx : IsSystemTrajectory F x u)
    (hx_lim : Tendsto x atTop (𝓝 x_infty)) (hu_lim : Tendsto u atTop (𝓝 u_infty))
    (hF_cont : ContinuousAt (Function.uncurry F) (x_infty, u_infty))
    (hFhat_cont : ContinuousAt (Function.uncurry F_hat) (x_infty, u_infty)) :
    IsSystemEquilibrium F x_infty u_infty ∧
      Tendsto (modelingError F F_hat x u) atTop
        (𝓝 (F x_infty u_infty - F_hat x_infty u_infty)) ∧
      x_infty = F_hat x_infty u_infty + (F x_infty u_infty - F_hat x_infty u_infty) := by
  have hpair : Tendsto (fun k ↦ (x k, u k)) atTop (𝓝 (x_infty, u_infty)) :=
    hx_lim.prodMk_nhds hu_lim
  have hF_lim : Tendsto (fun k ↦ F (x k) (u k)) atTop (𝓝 (F x_infty u_infty)) :=
    hF_cont.tendsto.comp hpair
  have hFhat_lim : Tendsto (fun k ↦ F_hat (x k) (u k)) atTop (𝓝 (F_hat x_infty u_infty)) :=
    hFhat_cont.tendsto.comp hpair
  have hx_shift : Tendsto (fun k ↦ x (k + 1)) atTop (𝓝 x_infty) :=
    (tendsto_add_atTop_iff_nat 1).mpr hx_lim
  have hF_eq : (fun k ↦ F (x k) (u k)) = fun k ↦ x (k + 1) := by
    funext k
    exact ((isSystemTrajectory_iff F x u).mp hx k).symm
  have heq : F x_infty u_infty = x_infty := tendsto_nhds_unique hF_lim (hF_eq ▸ hx_shift)
  refine ⟨(isSystemEquilibrium_iff F x_infty u_infty).mpr heq, ?_, ?_⟩
  · have hmod : modelingError F F_hat x u = fun k ↦ F (x k) (u k) - F_hat (x k) (u k) := by
      funext k
      rw [modelingError_def]
    rw [hmod]
    exact hF_lim.sub hFhat_lim
  · rw [heq, add_sub_cancel]

/-- At any equilibrium $(x_\infty, u_\infty)$ of $F$ with $\bar{w} = F(x_\infty, u_\infty) -
\widehat{F}(x_\infty, u_\infty)$, we have $x_\infty = \widehat{F}(x_\infty, u_\infty) + \bar{w}$. -/
theorem theorem1_augmented_equilibrium_of_isSystemEquilibrium {n m : ℕ}
    {F F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x_infty w_bar : EuclideanSpace ℝ (Fin n)} {u_infty : EuclideanSpace ℝ (Fin m)}
    (heq : IsSystemEquilibrium F x_infty u_infty)
    (hw_bar : w_bar = F x_infty u_infty - F_hat x_infty u_infty) :
    x_infty = F_hat x_infty u_infty + w_bar := by
  rw [isSystemEquilibrium_iff] at heq
  rw [hw_bar, heq, add_sub_cancel]

/-- Scalar polynomial control-affine system $F(x, u) = x + x^2 u$ on $\mathbb{R}^1$ used to
refute Theorem 1 part 2 for arbitrary horizon $N \ge 1$. -/
noncomputable def nonlinearCounterexampleSystem
    (x u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  !₂[x 0 + (x 0) ^ 2 * u 0]

/-- Component evaluation of `nonlinearCounterexampleSystem`. -/
@[simp, grind =]
theorem nonlinearCounterexampleSystem_apply
    (x u : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    nonlinearCounterexampleSystem x u i = x 0 + (x 0) ^ 2 * u 0 := by
  rw [Fin.eq_zero i]
  rfl

/-- `nonlinearCounterexampleSystem` is globally control-affine (`IsControlAffine`). -/
theorem isControlAffine_nonlinearCounterexampleSystem :
    IsControlAffine nonlinearCounterexampleSystem := by
  rw [isControlAffine_iff]
  refine ⟨fun x ↦ x, fun _ x ↦ !₂[(x 0) ^ 2], ?_⟩
  funext x u
  refine PiLp.ext fun j ↦ ?_
  rw [Fin.eq_zero j, nonlinearCounterexampleSystem_apply, controlAffineMap_apply]
  simp [mul_comm]

/-- `nonlinearCounterexampleSystem` is continuous on $\mathbb{R}^1 \times \mathbb{R}^1$. -/
theorem continuous_nonlinearCounterexampleSystem :
    Continuous (Function.uncurry nonlinearCounterexampleSystem) := by
  change Continuous fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
    !₂[p.1 0 + (p.1 0) ^ 2 * p.2 0]
  have hcoord : Continuous fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      fun _ : Fin 1 ↦ p.1 0 + (p.1 0) ^ 2 * p.2 0 := by
    refine continuous_pi fun _ ↦ ?_
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        p.1 0 := (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
    have h2 : Continuous fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        p.2 0 := (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
    fun_prop
  have hvec : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      !₂[p.1 0 + (p.1 0) ^ 2 * p.2 0]) =
      fun p ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ p.1 0 + (p.1 0) ^ 2 * p.2 0) := by
    funext p
    refine PiLp.ext fun i ↦ ?_
    rw [Fin.eq_zero i]
    rfl
  rw [hvec]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp hcoord

/-- Linear scalar integrator $F(x, u) = x + u$ on $\mathbb{R}^1$. -/
def counterexampleSystem (x u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  x + u

/-- `counterexampleSystem` is globally control-affine (`IsControlAffine`). -/
theorem isControlAffine_counterexampleSystem : IsControlAffine counterexampleSystem := by
  rw [isControlAffine_iff]
  refine ⟨fun x ↦ x, fun _ _ ↦ !₂[1], ?_⟩
  funext x u
  refine PiLp.ext fun j ↦ ?_
  rw [Fin.eq_zero j, controlAffineMap_apply]
  simp [counterexampleSystem]

/-- Strictly positive-definite quadratic cost $\ell(dx, du) = \|dx\|_{I}^2 + \|du\|_{I}^2$. -/
def counterexampleStageCost {n m : ℕ}
    (dx : EuclideanSpace ℝ (Fin n)) (du : EuclideanSpace ℝ (Fin m)) : ℝ :=
  weightedQuadForm (1 : Matrix (Fin n) (Fin n) ℝ) dx +
    weightedQuadForm (1 : Matrix (Fin m) (Fin m) ℝ) du

/-- Coordinate formula for `counterexampleStageCost` in dimension $(1, 1)$. -/
theorem counterexampleStageCost_one_one_eq
    (dx du : EuclideanSpace ℝ (Fin 1)) :
    counterexampleStageCost dx du = (dx 0) ^ 2 + (du 0) ^ 2 := by
  rw [counterexampleStageCost, weightedQuadForm_one, weightedQuadForm_one,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_one, Fin.sum_univ_one]

/-- `counterexampleStageCost` is nonnegative everywhere. -/
theorem counterexampleStageCost_nonneg {n m : ℕ}
    (dx : EuclideanSpace ℝ (Fin n)) (du : EuclideanSpace ℝ (Fin m)) :
    0 ≤ counterexampleStageCost dx du := by
  have h1 := weightedQuadForm_nonneg_of_posSemidef (1 : Matrix (Fin n) (Fin n) ℝ) dx
  have h2 := weightedQuadForm_nonneg_of_posSemidef (1 : Matrix (Fin m) (Fin m) ℝ) du
  simp only [Matrix.transpose_one, Matrix.mul_one] at h1 h2
  change 0 ≤ weightedQuadForm 1 dx + weightedQuadForm 1 du
  linarith

/-- `counterexampleStageCost` vanishes iff $(dx, du) = (0, 0)$. -/
theorem counterexampleStageCost_eq_zero_iff {n m : ℕ}
    (dx : EuclideanSpace ℝ (Fin n)) (du : EuclideanSpace ℝ (Fin m)) :
    counterexampleStageCost dx du = 0 ↔ dx = 0 ∧ du = 0 := by
  have h1 := weightedQuadForm_nonneg_of_posSemidef (1 : Matrix (Fin n) (Fin n) ℝ) dx
  have h2 := weightedQuadForm_nonneg_of_posSemidef (1 : Matrix (Fin m) (Fin m) ℝ) du
  simp only [Matrix.transpose_one, Matrix.mul_one] at h1 h2
  constructor
  · intro h
    have hz1 : weightedQuadForm (1 : Matrix (Fin n) (Fin n) ℝ) dx = 0 := by
      change weightedQuadForm 1 dx + weightedQuadForm 1 du = 0 at h
      linarith
    have hz2 : weightedQuadForm (1 : Matrix (Fin m) (Fin m) ℝ) du = 0 := by
      change weightedQuadForm 1 dx + weightedQuadForm 1 du = 0 at h
      linarith
    exact ⟨(weightedQuadForm_one_eq_zero_iff dx).mp hz1,
      (weightedQuadForm_one_eq_zero_iff du).mp hz2⟩
  · rintro ⟨rfl, rfl⟩
    simp [counterexampleStageCost]

/-- Compact convex input constraint set
$\mathbb{U} = \{u \in \mathbb{R}^1 \mid -2 \le u_0 \le 2\}$. -/
def counterexampleInputSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {u | -2 ≤ u 0 ∧ u 0 ≤ 2}

/-- Membership characterization for `counterexampleInputSet`. -/
@[simp, grind =]
theorem mem_counterexampleInputSet_iff (u : EuclideanSpace ℝ (Fin 1)) :
    u ∈ counterexampleInputSet ↔ -2 ≤ u 0 ∧ u 0 ≤ 2 := by
  rfl

/-- `counterexampleInputSet` equals `Metric.closedBall 0 2` in `EuclideanSpace ℝ (Fin 1)`. -/
theorem counterexampleInputSet_eq_closedBall :
    counterexampleInputSet = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 := by
  ext u
  rw [mem_counterexampleInputSet_iff, Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖u‖ = |u 0| := by
    have hsq : ‖u‖ ^ 2 = |u 0| ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]
    nlinarith [norm_nonneg u, abs_nonneg (u 0)]
  rw [hnorm, abs_le]

/-- `counterexampleInputSet` is compact. -/
theorem isCompact_counterexampleInputSet : IsCompact counterexampleInputSet := by
  rw [counterexampleInputSet_eq_closedBall]
  exact isCompact_closedBall 0 2

/-- `counterexampleInputSet` is convex. -/
theorem convex_counterexampleInputSet : Convex ℝ counterexampleInputSet := by
  rw [counterexampleInputSet_eq_closedBall]
  exact convex_closedBall 0 2

/-- Zero control lies strictly in the interior of `counterexampleInputSet`. -/
theorem counterexample_zero_mem_interior_inputSet :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior counterexampleInputSet := by
  rw [counterexampleInputSet_eq_closedBall]
  exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_two)

/-- Desired output setpoint $\bar{y}_\mathrm{c} = !₂[1] \in \mathbb{R}^1$. -/
def counterexampleSetpoint : EuclideanSpace ℝ (Fin 1) :=
  !₂[1]

/-- Evaluation of `counterexampleSetpoint` at index $0$. -/
@[simp, grind =]
theorem counterexampleSetpoint_zero : counterexampleSetpoint 0 = 1 := by
  rfl

/-- Reference feasibility for `nonlinearCounterexampleSystem` at zero disturbance: unique
solution $(\bar{x}, \bar{u}) = (!₂[1], 0)$. -/
theorem nonlinearCounterexample_isReferenceFeasible_iff
    (x_bar u_bar : EuclideanSpace ℝ (Fin 1)) :
    IsReferenceFeasible nonlinearCounterexampleSystem id counterexampleInputSet
      counterexampleSetpoint 0 x_bar u_bar ↔
      x_bar = counterexampleSetpoint ∧ u_bar = 0 := by
  constructor
  · rintro ⟨hss, hout, _⟩
    refine ⟨hout, ?_⟩
    change x_bar = counterexampleSetpoint at hout
    subst hout
    refine PiLp.ext fun i ↦ ?_
    rw [Fin.eq_zero i]
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hss
    simp only [add_zero, nonlinearCounterexampleSystem_apply, counterexampleSetpoint_zero] at h0
    change u_bar.ofLp 0 = 0
    linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, rfl, by simp⟩
    refine PiLp.ext fun i ↦ ?_
    rw [Fin.eq_zero i]
    simp

/-- Reference feasibility for `counterexampleSystem` at zero disturbance: unique solution
$(\bar{x}, \bar{u}) = (!₂[1], 0)$. -/
theorem counterexample_isReferenceFeasible_iff
    (x_bar u_bar : EuclideanSpace ℝ (Fin 1)) :
    IsReferenceFeasible counterexampleSystem id counterexampleInputSet
      counterexampleSetpoint 0 x_bar u_bar ↔
      x_bar = counterexampleSetpoint ∧ u_bar = 0 := by
  constructor
  · rintro ⟨hss, hout, _⟩
    refine ⟨hout, ?_⟩
    refine PiLp.ext fun i ↦ ?_
    rw [Fin.eq_zero i]
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hss
    simp only [counterexampleSystem, PiLp.add_apply, add_zero] at h0
    change u_bar.ofLp 0 = 0
    linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, rfl, by simp⟩
    refine PiLp.ext fun i ↦ ?_
    rw [Fin.eq_zero i]
    simp [counterexampleSystem]

/-- **Case-2 Refutation of Theorem 1 Part 2 for Every Prediction Horizon $N \ge 1$**:
Against Theorem 1 (`arxiv_version.tex:367-373`, `arXiv:2504.10954v2`): for **every** prediction
horizon $N \ge 1$, the smooth control-affine polynomial plant
$F(x, u) = \widehat{F}(x, u) = x + x^2 u$ on $\mathbb{R}^1$ with compact convex input constraint
set $\mathbb{U} = [-2, 2]$, strictly positive-definite quadratic stage and steady-state costs
$\ell = \ell_\mathrm{r}$, output map $r = \mathrm{id}$, and target equilibrium setpoint
$\bar{y}_\mathrm{c} = !₂[1]$ (whose equilibrium $(!₂[1], 0)$ has $0 \in \mathrm{int}(\mathbb{U})$)
admits an exact closed-loop execution of Algorithm 1 with **unique** optimal reference $(!₂[1], 0)$,
**unique** optimal MPC control sequences $u^*_k(i) \equiv 0$, identically zero modeling error $w(k)
\equiv 0 \to 0$, and stationary equilibrium convergence $(x(k), u(k)) \equiv (0, 0) \to (0, 0)$, yet
$r(x_\infty) = 0 \neq !₂[1] = \bar{y}_\mathrm{c}$. -/
theorem theorem1_part2_counterexample (N : ℕ) (hN : 1 ≤ N) :
    let F := nonlinearCounterexampleSystem
    let ℓ := @counterexampleStageCost 1 1
    let U := counterexampleInputSet
    let y_bar := counterexampleSetpoint
    let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let u : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let x_bar : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ y_bar
    let u_bar : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let u_star : ℕ → ℕ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    IsControlAffine F ∧
      Continuous (Function.uncurry F) ∧
      (∃ (Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3))
        (B : Matrix (Fin 2) (Fin 2) ℝ),
        IsStandardDictionary Ψ (by decide : 1 ≤ 2) ∧
        (∀ j : Fin 2, Ψ 0 j.succ = 0) ∧
        F = bilinearEDMDSurrogate (by decide : 1 ≤ 2)
          (safEDMDMatrix0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (fun _ ↦ safEDMDMatrixCtrl 0 B) Ψ) ∧
      IsCompact U ∧
      Convex ℝ U ∧
      ((∀ dx du, 0 ≤ ℓ dx du) ∧ (∀ dx du, ℓ dx du = 0 ↔ dx = 0 ∧ du = 0)) ∧
      IsSystemEquilibrium F y_bar 0 ∧
      IsOffsetFreeMPCClosedLoop F F ℓ ℓ id U N y_bar x u x x (fun _ ↦ 0) x_bar u_bar u_star ∧
      (∀ k u_seq, IsAdmissibleControlSeq U N u_seq →
        mpcObjective ℓ F N (x k) 0 (x_bar k) (u_bar k) u_seq =
          mpcObjective ℓ F N (x k) 0 (x_bar k) (u_bar k) (u_star k) →
        ∀ i < N, u_seq i = u_star k i) ∧
      (∀ k x' u', IsReferenceFeasible F id U y_bar 0 x' u' ↔ x' = x_bar k ∧ u' = u_bar k) ∧
      (∀ k, u_bar k ∈ interior U) ∧
      (∀ k, u k ∈ interior U) ∧
      Bornology.IsBounded (Set.range (modelingError F F x u)) ∧
      Tendsto (modelingError F F x u) atTop (𝓝 0) ∧
      Tendsto x atTop (𝓝 0) ∧
      Tendsto u atTop (𝓝 0) ∧
      IsSystemEquilibrium F 0 0 ∧
      id (0 : EuclideanSpace ℝ (Fin 1)) ≠ y_bar := by
  dsimp only
  let Ψ_ex : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ !₂[1, x 0, (x 0) ^ 2]
  let B_ex : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  have hΨ_std : IsStandardDictionary Ψ_ex (by decide : 1 ≤ 2) :=
    { zero_eq_one := fun _ ↦ rfl
      coord_eq := fun x j ↦ by rw [Fin.eq_zero j]; rfl }
  have hΨ_zero : ∀ j : Fin 2, Ψ_ex 0 j.succ = 0 := fun j ↦ by
    fin_cases j <;> simp [Ψ_ex]
  have hF_saf : nonlinearCounterexampleSystem =
      bilinearEDMDSurrogate (by decide : 1 ≤ 2)
        (safEDMDMatrix0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ ↦ safEDMDMatrixCtrl 0 B_ex) Ψ_ex := by
    funext x u
    refine PiLp.ext fun r ↦ ?_
    have h1eq : (⟨(0 : Fin 1).1 + 1, by omega⟩ : Fin 3) = (0 : Fin 2).succ := rfl
    rw [Fin.eq_zero r, nonlinearCounterexampleSystem_apply, bilinearEDMDSurrogate_def,
      coordProjMatrix_toEuclideanLin_apply, Matrix.toLpLin_apply, controlKoopmanMatrix_def,
      Fin.sum_univ_one, add_mulVec, smul_mulVec, sub_mulVec, h1eq]
    dsimp only
    rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      safEDMDMatrix0_mulVec_succ, safEDMDMatrixCtrl_mulVec_succ]
    simp only [Ψ_ex, B_ex, mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply, Matrix.one_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
    norm_num
    ring
  have hfeas : IsReferenceFeasible nonlinearCounterexampleSystem id counterexampleInputSet
      counterexampleSetpoint 0 counterexampleSetpoint 0 :=
    (nonlinearCounterexample_isReferenceFeasible_iff counterexampleSetpoint 0).mpr ⟨rfl, rfl⟩
  have href_opt : IsOptimalReference counterexampleStageCost nonlinearCounterexampleSystem id
      counterexampleInputSet counterexampleSetpoint 0 counterexampleSetpoint 0 :=
    isOptimalReference_of_unique_feasible counterexampleStageCost hfeas fun x' u' h' ↦
      (nonlinearCounterexample_isReferenceFeasible_iff x' u').mp h'
  have hpred_zero (u_seq : ℕ → EuclideanSpace ℝ (Fin 1)) (i : ℕ) :
      mpcPredictedState nonlinearCounterexampleSystem 0 0 u_seq i = 0 := by
    induction i with
    | zero => rw [mpcPredictedState_zero]
    | succ i ih =>
      rw [mpcPredictedState_succ, ih, add_zero]
      refine PiLp.ext fun j ↦ ?_
      rw [Fin.eq_zero j]
      simp
  have hobj_formula (u_seq : ℕ → EuclideanSpace ℝ (Fin 1)) :
      mpcObjective counterexampleStageCost nonlinearCounterexampleSystem N
          0 0 counterexampleSetpoint 0 u_seq =
        ∑ i ∈ Finset.range N, (1 + (u_seq i 0) ^ 2) := by
    rw [mpcObjective_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hpred_zero u_seq i, sub_zero, zero_sub, counterexampleStageCost_one_one_eq]
    simp only [PiLp.neg_apply, counterexampleSetpoint_zero, even_two, Even.neg_pow, one_pow]
  have hobj_zero :
      mpcObjective counterexampleStageCost nonlinearCounterexampleSystem N
          0 0 counterexampleSetpoint 0 (fun _ ↦ 0) =
        ∑ _i ∈ Finset.range N, (1 : ℝ) := by
    rw [hobj_formula]
    simp
  have hU0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ counterexampleInputSet := by simp
  have hmpc_opt : IsOptimalMPCSeq counterexampleStageCost nonlinearCounterexampleSystem
      counterexampleInputSet N 0 0 counterexampleSetpoint 0 (fun _ ↦ 0) := by
    rw [isOptimalMPCSeq_iff]
    refine ⟨isAdmissibleControlSeq_const hU0 N, fun u_seq _ ↦ ?_⟩
    rw [hobj_zero, hobj_formula]
    exact Finset.sum_le_sum fun i _ ↦ by linarith [sq_nonneg (u_seq i 0)]
  have hmpc_uniq (u_seq : ℕ → EuclideanSpace ℝ (Fin 1))
      (heq_obj : mpcObjective counterexampleStageCost nonlinearCounterexampleSystem N
          0 0 counterexampleSetpoint 0 u_seq =
        mpcObjective counterexampleStageCost nonlinearCounterexampleSystem N
          0 0 counterexampleSetpoint 0 (fun _ ↦ 0))
      (i : ℕ) (hi : i < N) : u_seq i = 0 := by
    rw [hobj_zero, hobj_formula] at heq_obj
    have hle : ∀ j ∈ Finset.range N, (1 : ℝ) ≤ 1 + (u_seq j 0) ^ 2 :=
      fun j _ ↦ by linarith [sq_nonneg (u_seq j 0)]
    have hsum_eq := (Finset.sum_eq_sum_iff_of_le hle).mp heq_obj.symm i (Finset.mem_range.mpr hi)
    have hsq0 : (u_seq i 0) ^ 2 = 0 := by linarith
    refine PiLp.ext fun r ↦ ?_
    rw [Fin.eq_zero r]
    exact sq_eq_zero_iff.mp hsq0
  have heq_ybar : IsSystemEquilibrium nonlinearCounterexampleSystem counterexampleSetpoint 0 := by
    rw [isSystemEquilibrium_iff]
    refine PiLp.ext fun i ↦ ?_
    rw [Fin.eq_zero i]
    simp
  have heq_zero : IsSystemEquilibrium nonlinearCounterexampleSystem 0 0 := by
    rw [isSystemEquilibrium_iff]
    refine PiLp.ext fun i ↦ ?_
    rw [Fin.eq_zero i]
    simp
  have htraj : IsSystemTrajectory nonlinearCounterexampleSystem (fun _ ↦ 0) (fun _ ↦ 0) :=
    (isSystemTrajectory_const_iff nonlinearCounterexampleSystem 0 0).mpr heq_zero
  have hobs : IsObserverSequence nonlinearCounterexampleSystem (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) :=
    ⟨fun _ ↦ by refine PiLp.ext fun i ↦ ?_; rw [Fin.eq_zero i]; simp,
     fun _ ↦ rfl, fun _ ↦ by simp⟩
  have hcl : IsOffsetFreeMPCClosedLoop nonlinearCounterexampleSystem nonlinearCounterexampleSystem
      counterexampleStageCost counterexampleStageCost id counterexampleInputSet N
      counterexampleSetpoint (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ counterexampleSetpoint) (fun _ ↦ 0) (fun _ _ ↦ 0) :=
    ⟨hN, rfl, htraj, fun _ ↦ href_opt, fun _ ↦ hmpc_opt, fun _ ↦ rfl, hobs⟩
  have hmod_zero :
      modelingError nonlinearCounterexampleSystem nonlinearCounterexampleSystem
        (fun _ ↦ 0) (fun _ ↦ 0) = fun _ ↦ 0 := by
    funext k
    rw [modelingError_def, sub_self]
  refine ⟨isControlAffine_nonlinearCounterexampleSystem, continuous_nonlinearCounterexampleSystem,
    ⟨Ψ_ex, B_ex, hΨ_std, hΨ_zero, hF_saf⟩,
    isCompact_counterexampleInputSet, convex_counterexampleInputSet,
    ⟨counterexampleStageCost_nonneg, counterexampleStageCost_eq_zero_iff⟩, heq_ybar, hcl,
    fun _ u_seq _ heq_obj i hi ↦ hmpc_uniq u_seq heq_obj i hi,
    fun _ ↦ nonlinearCounterexample_isReferenceFeasible_iff,
    fun _ ↦ counterexample_zero_mem_interior_inputSet,
    fun _ ↦ counterexample_zero_mem_interior_inputSet, ?_, ?_,
    tendsto_const_nhds, tendsto_const_nhds, heq_zero, ?_⟩
  · rw [hmod_zero]
    exact Metric.isBounded_range_of_tendsto _ tendsto_const_nhds
  · rw [hmod_zero]
    exact tendsto_const_nhds
  · intro h
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
    simp at h0

/-- **Horizon $N = 1$ Linear Counterexample**: even for the controllable 1D linear integrator
$F(x, u) = \widehat{F}(x, u) = x + u$, omitting a terminal cost/constraint allows $N = 1$ MPC
to stall at $(0, 0)$ with $r(0) = 0 \neq !₂[1]$. -/
theorem theorem1_horizon_one_counterexample :
    let F := counterexampleSystem
    let ℓ := @counterexampleStageCost 1 1
    let U := counterexampleInputSet
    let y_bar := counterexampleSetpoint
    let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let u : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let x_bar : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ y_bar
    let u_bar : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let u_star : ℕ → ℕ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    IsControlAffine F ∧
      IsOffsetFreeMPCClosedLoop F F ℓ ℓ id U 1 y_bar x u x x (fun _ ↦ 0) x_bar u_bar u_star ∧
      (∀ k x' u', IsReferenceFeasible F id U y_bar 0 x' u' ↔ x' = x_bar k ∧ u' = u_bar k) ∧
      (∀ k, u_bar k ∈ interior U) ∧
      Tendsto (modelingError F F x u) atTop (𝓝 0) ∧
      Tendsto x atTop (𝓝 0) ∧
      Tendsto u atTop (𝓝 0) ∧
      IsSystemEquilibrium F 0 0 ∧
      id (0 : EuclideanSpace ℝ (Fin 1)) ≠ y_bar := by
  dsimp only
  have hfeas : IsReferenceFeasible counterexampleSystem id counterexampleInputSet
      counterexampleSetpoint 0 counterexampleSetpoint 0 :=
    (counterexample_isReferenceFeasible_iff counterexampleSetpoint 0).mpr ⟨rfl, rfl⟩
  have href_opt : IsOptimalReference counterexampleStageCost counterexampleSystem id
      counterexampleInputSet counterexampleSetpoint 0 counterexampleSetpoint 0 :=
    isOptimalReference_of_unique_feasible counterexampleStageCost hfeas fun x' u' h' ↦
      (counterexample_isReferenceFeasible_iff x' u').mp h'
  have hU0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ counterexampleInputSet := by simp
  have hmpc_opt : IsOptimalMPCSeq counterexampleStageCost counterexampleSystem
      counterexampleInputSet 1 0 0 counterexampleSetpoint 0 (fun _ ↦ 0) := by
    rw [isOptimalMPCSeq_iff]
    refine ⟨isAdmissibleControlSeq_const hU0 1, fun u_seq _ ↦ ?_⟩
    rw [mpcObjective_one, mpcObjective_one, counterexampleStageCost_one_one_eq,
      counterexampleStageCost_one_one_eq]
    simp only [sub_zero, zero_sub, PiLp.neg_apply, counterexampleSetpoint_zero, even_two,
      Even.neg_pow, one_pow, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    linarith [sq_nonneg (u_seq 0 0)]
  have heq0 : IsSystemEquilibrium counterexampleSystem 0 0 := by
    rw [isSystemEquilibrium_iff]
    simp [counterexampleSystem]
  have htraj : IsSystemTrajectory counterexampleSystem (fun _ ↦ 0) (fun _ ↦ 0) :=
    (isSystemTrajectory_const_iff counterexampleSystem 0 0).mpr heq0
  have hobs : IsObserverSequence counterexampleSystem (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) :=
    ⟨fun _ ↦ by simp [counterexampleSystem], fun _ ↦ rfl, fun _ ↦ by simp⟩
  have hcl : IsOffsetFreeMPCClosedLoop counterexampleSystem counterexampleSystem
      counterexampleStageCost counterexampleStageCost id counterexampleInputSet 1
      counterexampleSetpoint (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ counterexampleSetpoint) (fun _ ↦ 0) (fun _ _ ↦ 0) :=
    ⟨le_rfl, rfl, htraj, fun _ ↦ href_opt, fun _ ↦ hmpc_opt, fun _ ↦ rfl, hobs⟩
  have hmod_zero : modelingError counterexampleSystem counterexampleSystem
      (fun _ ↦ 0) (fun _ ↦ 0) = fun _ ↦ 0 := by
    funext k
    rw [modelingError_def, sub_self]
  refine ⟨isControlAffine_counterexampleSystem, hcl,
    fun _ ↦ counterexample_isReferenceFeasible_iff,
    fun _ ↦ counterexample_zero_mem_interior_inputSet, ?_, tendsto_const_nhds,
    tendsto_const_nhds, heq0, ?_⟩
  · rw [hmod_zero]
    exact tendsto_const_nhds
  · intro h
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
    simp at h0

/-- **Non-Vacuity Witness for Theorem 1 Part 2 Standing Hypotheses**:
all standing and local hypotheses of Theorem 1 hold jointly at the non-zero equilibrium
$(x_\infty, u_\infty) = (!₂[1], 0)$ for the linear integrator `counterexampleSystem` at
horizon $N = 2$, where $r(x_\infty) = !₂[1] = \bar{y}_\mathrm{c}$ also holds. -/
theorem theorem1_part2_nonvacuity :
    let F := counterexampleSystem
    let ℓ := @counterexampleStageCost 1 1
    let U := counterexampleInputSet
    let y_bar := counterexampleSetpoint
    let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ y_bar
    let u : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let u_star : ℕ → ℕ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    IsControlAffine F ∧
      IsCompact U ∧
      Convex ℝ U ∧
      ((∀ dx du, 0 ≤ ℓ dx du) ∧ (∀ dx du, ℓ dx du = 0 ↔ dx = 0 ∧ du = 0)) ∧
      IsOffsetFreeMPCClosedLoop F F ℓ ℓ id U 2 y_bar x u x x (fun _ ↦ 0) x u u_star ∧
      (∀ k, u k ∈ interior U) ∧
      Bornology.IsBounded (Set.range (modelingError F F x u)) ∧
      Tendsto (modelingError F F x u) atTop (𝓝 0) ∧
      Tendsto x atTop (𝓝 y_bar) ∧
      Tendsto u atTop (𝓝 0) ∧
      IsSystemEquilibrium F y_bar 0 ∧
      id y_bar = y_bar := by
  dsimp only
  have hfeas : IsReferenceFeasible counterexampleSystem id counterexampleInputSet
      counterexampleSetpoint 0 counterexampleSetpoint 0 :=
    (counterexample_isReferenceFeasible_iff counterexampleSetpoint 0).mpr ⟨rfl, rfl⟩
  have href_opt : IsOptimalReference counterexampleStageCost counterexampleSystem id
      counterexampleInputSet counterexampleSetpoint 0 counterexampleSetpoint 0 :=
    isOptimalReference_of_unique_feasible counterexampleStageCost hfeas fun x' u' h' ↦
      (counterexample_isReferenceFeasible_iff x' u').mp h'
  have heq : IsSystemEquilibrium counterexampleSystem counterexampleSetpoint 0 := by
    rw [isSystemEquilibrium_iff]
    simp [counterexampleSystem]
  have haug : counterexampleSetpoint = counterexampleSystem counterexampleSetpoint 0 + 0 := by
    rw [isSystemEquilibrium_iff] at heq
    rw [heq, add_zero]
  have hU0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ counterexampleInputSet := by simp
  have hℓ0 : @counterexampleStageCost 1 1 0 0 = 0 := by
    simp [counterexampleStageCost]
  have hmpc : IsOptimalMPCSeq counterexampleStageCost counterexampleSystem
      counterexampleInputSet 2 counterexampleSetpoint 0 counterexampleSetpoint 0 (fun _ ↦ 0) :=
    isOptimalMPCSeq_const_of_augmentedEquilibrium haug hU0 hℓ0 counterexampleStageCost_nonneg 2
  have htraj : IsSystemTrajectory counterexampleSystem
      (fun _ ↦ counterexampleSetpoint) (fun _ ↦ 0) :=
    (isSystemTrajectory_const_iff counterexampleSystem counterexampleSetpoint 0).mpr heq
  have hobs : IsObserverSequence counterexampleSystem
      (fun _ ↦ counterexampleSetpoint) (fun _ ↦ 0)
      (fun _ ↦ counterexampleSetpoint) (fun _ ↦ counterexampleSetpoint) (fun _ ↦ 0) :=
    ⟨fun _ ↦ by simp [counterexampleSystem], fun _ ↦ rfl, fun _ ↦ by simp⟩
  have hcl : IsOffsetFreeMPCClosedLoop counterexampleSystem counterexampleSystem
      counterexampleStageCost counterexampleStageCost id counterexampleInputSet 2
      counterexampleSetpoint (fun _ ↦ counterexampleSetpoint) (fun _ ↦ 0)
      (fun _ ↦ counterexampleSetpoint) (fun _ ↦ counterexampleSetpoint) (fun _ ↦ 0)
      (fun _ ↦ counterexampleSetpoint) (fun _ ↦ 0) (fun _ _ ↦ 0) :=
    ⟨by decide, rfl, htraj, fun _ ↦ href_opt, fun _ ↦ hmpc, fun _ ↦ rfl, hobs⟩
  have hmod_zero : modelingError counterexampleSystem counterexampleSystem
      (fun _ ↦ counterexampleSetpoint) (fun _ ↦ 0) = fun _ ↦ 0 := by
    funext k
    rw [modelingError_def, sub_self]
  refine ⟨isControlAffine_counterexampleSystem, isCompact_counterexampleInputSet,
    convex_counterexampleInputSet,
    ⟨counterexampleStageCost_nonneg, counterexampleStageCost_eq_zero_iff⟩, hcl,
    fun _ ↦ counterexample_zero_mem_interior_inputSet, ?_, ?_, tendsto_const_nhds,
    tendsto_const_nhds, heq, rfl⟩
  · rw [hmod_zero]
    exact Metric.isBounded_range_of_tendsto _ tendsto_const_nhds
  · rw [hmod_zero]
    exact tendsto_const_nhds

end Theorem1Analysis

/-! ### Genuine Positive Offset-Free Tracking Results -/

section PositiveTracking

/-- **Bellman-Shift Offset-Free Tracking Under a Terminal Equality Constraint**:
for **any** nonlinear plant $F$ and surrogate $\widehat{F}$, **any** horizon $N \ge 1$, **any**
constraint set $\mathbb{U}$, and **any** output map $r$, if:
1. $\ell \ge 0$, $\ell(0, 0) = 0$, and $\ell(dx, du) = 0 \implies dx = 0 \land du = 0$,
2. $(x_\infty, u_\infty)$ is an equilibrium of $F$ with $\bar{w} = F(x_\infty, u_\infty) -
   \widehat{F}(x_\infty, u_\infty)$,
3. $(\bar{x}, \bar{u})$ is feasible for the reference calculator eq. `(8)` at $\hat{d} = \bar{w}$,
4. $u^*$ is optimal for the $N$-step MPC problem eq. `(7)` at $(x_\infty, \bar{w})$ with applied
   input $u^*(0) = u_\infty$, and
5. the MPC terminal constraint $x(N) = \bar{x}$ holds (`mpcPredictedState ... N = x_bar`),
then comparing $u^*$ against the shifted admissible sequence $u'(i) = u^*(i+1)$ ($i < N - 1$),
$u'(N-1) = \bar{u}$ proves $x_\infty = \bar{x}$, $u_\infty = \bar{u}$, and
$r(x_\infty) = \bar{y}_\mathrm{c}$. -/
theorem offsetFree_tracking_of_terminalConstraint {n m p : ℕ}
    {F F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {N : ℕ}
    {y_bar : EuclideanSpace ℝ (Fin p)}
    {x_infty w_bar x_bar : EuclideanSpace ℝ (Fin n)}
    {u_infty u_bar : EuclideanSpace ℝ (Fin m)}
    {u_star : ℕ → EuclideanSpace ℝ (Fin m)}
    (hN : 1 ≤ N)
    (hℓ_nonneg : ∀ dx du, 0 ≤ ℓ dx du) (hℓ0 : ℓ 0 0 = 0)
    (hℓ_posdef : ∀ dx du, ℓ dx du = 0 → dx = 0 ∧ du = 0)
    (heq : IsSystemEquilibrium F x_infty u_infty)
    (hw_bar : w_bar = F x_infty u_infty - F_hat x_infty u_infty)
    (href : IsReferenceFeasible F_hat r U y_bar w_bar x_bar u_bar)
    (hmpc : IsOptimalMPCSeq ℓ F_hat U N x_infty w_bar x_bar u_bar u_star)
    (hterm : mpcPredictedState F_hat x_infty w_bar u_star N = x_bar)
    (hfb : u_star 0 = u_infty) :
    x_infty = x_bar ∧ u_infty = u_bar ∧ r x_infty = y_bar := by
  have haug_inf : x_infty = F_hat x_infty u_infty + w_bar :=
    theorem1_augmented_equilibrium_of_isSystemEquilibrium heq hw_bar
  let u_shift : ℕ → EuclideanSpace ℝ (Fin m) := fun i ↦
    if i + 1 < N then u_star (i + 1) else u_bar
  have hu_shift_adm : IsAdmissibleControlSeq U N u_shift := by
    rw [isAdmissibleControlSeq_iff]
    intro i _
    dsimp only [u_shift]
    split_ifs with hi
    · exact ((isAdmissibleControlSeq_iff _ _ _).mp
        ((isOptimalMPCSeq_iff _ _ _ _ _ _ _ _ _).mp hmpc).1) (i + 1) hi
    · exact href.control_mem
  have hpred_shift : ∀ i, i ≤ N - 1 →
      mpcPredictedState F_hat x_infty w_bar u_shift i =
        mpcPredictedState F_hat x_infty w_bar u_star (i + 1) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [mpcPredictedState_zero, mpcPredictedState_succ, mpcPredictedState_zero, hfb, ← haug_inf]
    | succ i ih =>
      intro hi
      have hiN : i + 1 < N := by omega
      have hle : i ≤ N - 1 := by omega
      have hu_i : u_shift i = u_star (i + 1) := by
        dsimp only [u_shift]
        split_ifs
        rfl
      rw [mpcPredictedState_succ, mpcPredictedState_succ, ih hle, hu_i]
  have hobj_star :
      mpcObjective ℓ F_hat N x_infty w_bar x_bar u_bar u_star =
        ℓ (x_infty - x_bar) (u_infty - u_bar) +
          ∑ i ∈ Finset.range (N - 1),
            ℓ (mpcPredictedState F_hat x_infty w_bar u_star (i + 1) - x_bar)
              (u_star (i + 1) - u_bar) := by
    have hN_eq : N = (N - 1) + 1 := by omega
    rw [mpcObjective_def]
    conv_lhs => rw [hN_eq]
    rw [Finset.sum_range_succ']
    simp only [mpcPredictedState_zero, hfb]
    ring
  have hobj_shift :
      mpcObjective ℓ F_hat N x_infty w_bar x_bar u_bar u_shift =
        ∑ i ∈ Finset.range (N - 1),
          ℓ (mpcPredictedState F_hat x_infty w_bar u_star (i + 1) - x_bar)
            (u_star (i + 1) - u_bar) := by
    have hN_eq : N = (N - 1) + 1 := by omega
    rw [mpcObjective_def]
    conv_lhs => rw [hN_eq]
    rw [Finset.sum_range_succ]
    have hlast :
        ℓ (mpcPredictedState F_hat x_infty w_bar u_shift (N - 1) - x_bar)
          (u_shift (N - 1) - u_bar) = 0 := by
      have hlast_pred : mpcPredictedState F_hat x_infty w_bar u_shift (N - 1) = x_bar := by
        rw [hpred_shift (N - 1) le_rfl]
        have hN_sub : (N - 1) + 1 = N := by omega
        rw [hN_sub, hterm]
      have hlast_u : u_shift (N - 1) = u_bar := by
        dsimp only [u_shift]
        split_ifs with hlt
        · omega
        · rfl
      rw [hlast_pred, hlast_u, sub_self, sub_self, hℓ0]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < N - 1 := Finset.mem_range.mp hi
    have hi_le : i ≤ N - 1 := le_of_lt hi'
    have hiN : i + 1 < N := by omega
    have hu_i : u_shift i = u_star (i + 1) := by
      dsimp only [u_shift]
      split_ifs
      rfl
    rw [hpred_shift i hi_le, hu_i]
  have hopt_le := ((isOptimalMPCSeq_iff _ _ _ _ _ _ _ _ _).mp hmpc).2 u_shift hu_shift_adm
  rw [hobj_star, hobj_shift] at hopt_le
  have h0_eq : ℓ (x_infty - x_bar) (u_infty - u_bar) = 0 :=
    le_antisymm (by linarith) (hℓ_nonneg _ _)
  rcases hℓ_posdef _ _ h0_eq with ⟨hx0, hu0⟩
  have hx_eq : x_infty = x_bar := sub_eq_zero.mp hx0
  have hu_eq : u_infty = u_bar := sub_eq_zero.mp hu0
  exact ⟨hx_eq, hu_eq, hx_eq ▸ href.output_eq⟩

/-- **Horizon $N = 2$ Sufficiency for Scalar Linear Surrogate Models**:
without any terminal constraint, for a scalar linear surrogate $\widehat{F}(x, u) = a x + b u$
($b \neq 0$) with quadratic cost $\ell(dx, du) = q\,dx_0^2 + \rho\,du_0^2$ ($q, \rho > 0$),
non-degeneracy $\rho(1 - a) + q b^2 \neq 0$, and $u_\infty \in \mathrm{interior}(\mathbb{U})$,
$N = 2$ MPC optimality forces $x_\infty = \bar{x} = \bar{y}_\mathrm{c}$ and $u_\infty = \bar{u}$. -/
theorem offsetFree_tracking_scalar_linear_horizon_two
    (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (a b q ρ : ℝ) (U : Set (EuclideanSpace ℝ (Fin 1)))
    (y_bar x_infty u_infty w_bar x_bar u_bar : EuclideanSpace ℝ (Fin 1))
    (u_star : ℕ → EuclideanSpace ℝ (Fin 1))
    (hb : b ≠ 0) (hq : 0 < q) (hρ : 0 < ρ) (hnondeg : ρ * (1 - a) + q * b ^ 2 ≠ 0)
    (heq : IsSystemEquilibrium F x_infty u_infty)
    (hw_bar : w_bar = F x_infty u_infty - !₂[a * x_infty 0 + b * u_infty 0])
    (href : IsReferenceFeasible (fun x u ↦ !₂[a * x 0 + b * u 0])
      id U y_bar w_bar x_bar u_bar)
    (hmpc : IsOptimalMPCSeq (fun dx du ↦ q * (dx 0) ^ 2 + ρ * (du 0) ^ 2)
      (fun x u ↦ !₂[a * x 0 + b * u 0]) U 2 x_infty w_bar x_bar u_bar u_star)
    (hfb : u_star 0 = u_infty) (hint : u_infty ∈ interior U) :
    x_infty = x_bar ∧ u_infty = u_bar ∧ x_infty = y_bar := by
  let F_hat : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x u ↦ !₂[a * x 0 + b * u 0]
  let ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun dx du ↦ q * (dx 0) ^ 2 + ρ * (du 0) ^ 2
  have haug_inf : x_infty 0 = a * x_infty 0 + b * u_infty 0 + w_bar 0 := by
    have haug := theorem1_augmented_equilibrium_of_isSystemEquilibrium
      (F_hat := F_hat) heq hw_bar
    simpa [F_hat] using congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) haug
  have haug_bar : x_bar 0 = a * x_bar 0 + b * u_bar 0 + w_bar 0 := by
    simpa [F_hat] using congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) href.steady_state
  set δx : ℝ := x_infty 0 - x_bar 0
  set δu : ℝ := u_infty 0 - u_bar 0
  have hrel : (1 - a) * δx = b * δu := by dsimp [δx, δu]; linarith
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint) with ⟨ε, hε_pos, hball⟩
  set g : ℝ := ρ * δu + q * b * δx
  have hg_zero : g = 0 := by
    by_contra hg_ne
    set A : ℝ := ρ + q * b ^ 2
    have hA_pos : 0 < A := by positivity
    set t : ℝ := min (ε / 2) (|g| / A)
    have ht_pos : 0 < t := lt_min (half_pos hε_pos) (div_pos (abs_pos.mpr hg_ne) hA_pos)
    have ht_le_eps : t < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
    have ht_le_gA : t ≤ |g| / A := min_le_right _ _
    set s : ℝ := if 0 ≤ g then t else -t
    have hs_abs : |s| = t := by dsimp [s]; split_ifs <;> simp [abs_of_pos ht_pos]
    have hgs : g * s = |g| * t := by
      dsimp [s]
      split_ifs with hgs0
      · rw [abs_of_nonneg hgs0]
      · push Not at hgs0; rw [abs_of_neg hgs0]; ring
    let u_pert : EuclideanSpace ℝ (Fin 1) := !₂[u_infty 0 - s]
    let u_cand : ℕ → EuclideanSpace ℝ (Fin 1) := fun i ↦
      if i = 0 then u_pert else u_bar
    have hu_cand_adm : IsAdmissibleControlSeq U 2 u_cand := by
      rw [isAdmissibleControlSeq_iff]
      intro i _
      dsimp only [u_cand]
      split_ifs with hi0
      · apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        have hnorm : ‖u_pert - u_infty‖ = |s| := by
          have hsq : ‖u_pert - u_infty‖ ^ 2 = |s| ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
            simp [u_pert, sq_abs]
          nlinarith [norm_nonneg (u_pert - u_infty), abs_nonneg s]
        rw [hnorm, hs_abs]
        exact ht_le_eps
      · exact href.control_mem
    have h_pred_inf : (F_hat x_infty u_infty + w_bar) 0 = x_infty 0 := by
      simpa [F_hat] using haug_inf.symm
    have h_pred_cand : (F_hat x_infty (u_cand 0) + w_bar - x_bar) 0 = δx - b * s := by
      have hu0 : u_cand 0 0 = u_infty 0 - s := by dsimp [u_cand, u_pert]
      simp only [PiLp.sub_apply, PiLp.add_apply, F_hat, Matrix.cons_val_zero, hu0]
      dsimp [δx]
      linarith
    have h_u1_nonneg : 0 ≤ ρ * (u_star 1 0 - u_bar 0) ^ 2 := by positivity
    have h_lhs_ge :
        2 * q * δx ^ 2 + ρ * δu ^ 2 ≤
          mpcObjective ℓ F_hat 2 x_infty w_bar x_bar u_bar u_star := by
      rw [mpcObjective_two, hfb]
      dsimp only [ℓ]
      simp only [PiLp.sub_apply, h_pred_inf]
      have hnonneg_tail : 0 ≤ q * ((F_hat x_infty u_infty + w_bar) 0 - x_bar 0) ^ 2 +
          ρ * (u_star 1 0 - u_bar 0) ^ 2 - q * δx ^ 2 := by
        rw [h_pred_inf]
        dsimp [δx]
        linarith
      dsimp [δx, δu] at hnonneg_tail ⊢
      linarith
    have h_rhs_eq :
        mpcObjective ℓ F_hat 2 x_infty w_bar x_bar u_bar u_cand =
          2 * q * δx ^ 2 + ρ * δu ^ 2 + A * s ^ 2 - 2 * (g * s) := by
      rw [mpcObjective_two]
      dsimp only [ℓ]
      change q * (x_infty 0 - x_bar 0) ^ 2 + ρ * (u_cand 0 0 - u_bar 0) ^ 2 +
          (q * ((F_hat x_infty (u_cand 0) + w_bar - x_bar) 0) ^ 2 +
            ρ * (u_cand 1 0 - u_bar 0) ^ 2) =
        2 * q * δx ^ 2 + ρ * δu ^ 2 + A * s ^ 2 - 2 * (g * s)
      rw [h_pred_cand]
      have hu0 : u_cand 0 0 - u_bar 0 = δu - s := by
        have huc : u_cand 0 0 = u_infty 0 - s := by dsimp [u_cand, u_pert]
        rw [huc]; dsimp [δu]; ring
      have hu1 : u_cand 1 0 - u_bar 0 = 0 := by
        have huc : u_cand 1 0 = u_bar 0 := by dsimp [u_cand]
        rw [huc, sub_self]
      rw [hu0, hu1]
      dsimp [A, g, δx]
      ring
    have h_quad_le : A * t ^ 2 ≤ |g| * t := by
      have h1 : t * A ≤ |g| := (le_div_iff₀ hA_pos).mp ht_le_gA
      nlinarith
    have hs_sq : s ^ 2 = t ^ 2 := by rw [← sq_abs, hs_abs]
    have h_strict :
        mpcObjective ℓ F_hat 2 x_infty w_bar x_bar u_bar u_cand <
          2 * q * δx ^ 2 + ρ * δu ^ 2 := by
      rw [h_rhs_eq, hs_sq, hgs]
      have hgt_pos : 0 < |g| * t := mul_pos (abs_pos.mpr hg_ne) ht_pos
      linarith
    have h_le := ((isOptimalMPCSeq_iff _ _ _ _ _ _ _ _ _).mp hmpc).2 u_cand hu_cand_adm
    linarith
  have hδx_zero : δx = 0 := by
    have h_comb : (ρ * (1 - a) + q * b ^ 2) * δx = b * g := by
      dsimp [g]
      calc
        (ρ * (1 - a) + q * b ^ 2) * δx = ρ * ((1 - a) * δx) + q * b ^ 2 * δx := by ring
        _ = ρ * (b * δu) + q * b ^ 2 * δx := by rw [hrel]
        _ = b * (ρ * δu + q * b * δx) := by ring
    rw [hg_zero, mul_zero] at h_comb
    exact (mul_eq_zero.mp h_comb).resolve_left hnondeg
  have hδu_zero : δu = 0 := by
    have hbδu : b * δu = 0 := by rw [← hrel, hδx_zero, mul_zero]
    exact (mul_eq_zero.mp hbδu).resolve_left hb
  have hx_eq : x_infty = x_bar := by
    refine PiLp.ext fun i ↦ ?_
    rw [Fin.eq_zero i]
    dsimp [δx] at hδx_zero
    linarith
  have hu_eq : u_infty = u_bar := by
    refine PiLp.ext fun i ↦ ?_
    rw [Fin.eq_zero i]
    dsimp [δu] at hδu_zero
    linarith
  exact ⟨hx_eq, hu_eq, hx_eq.trans href.output_eq⟩

/-- Corollary of `offsetFree_tracking_scalar_linear_horizon_two` for any damped or marginally
stable scalar linear surrogate ($a \le 1$, $b \neq 0$, $q > 0$, $\rho > 0$). -/
theorem offsetFree_tracking_scalar_damped_horizon_two
    (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (a b q ρ : ℝ) (U : Set (EuclideanSpace ℝ (Fin 1)))
    (y_bar x_infty u_infty w_bar x_bar u_bar : EuclideanSpace ℝ (Fin 1))
    (u_star : ℕ → EuclideanSpace ℝ (Fin 1))
    (ha : a ≤ 1) (hb : b ≠ 0) (hq : 0 < q) (hρ : 0 < ρ)
    (heq : IsSystemEquilibrium F x_infty u_infty)
    (hw_bar : w_bar = F x_infty u_infty - !₂[a * x_infty 0 + b * u_infty 0])
    (href : IsReferenceFeasible (fun x u ↦ !₂[a * x 0 + b * u 0])
      id U y_bar w_bar x_bar u_bar)
    (hmpc : IsOptimalMPCSeq (fun dx du ↦ q * (dx 0) ^ 2 + ρ * (du 0) ^ 2)
      (fun x u ↦ !₂[a * x 0 + b * u 0]) U 2 x_infty w_bar x_bar u_bar u_star)
    (hfb : u_star 0 = u_infty) (hint : u_infty ∈ interior U) :
    x_infty = x_bar ∧ u_infty = u_bar ∧ x_infty = y_bar := by
  have hnondeg : ρ * (1 - a) + q * b ^ 2 ≠ 0 := by
    have h1 : 0 ≤ ρ * (1 - a) := mul_nonneg (le_of_lt hρ) (sub_nonneg.mpr ha)
    have h2 : 0 < q * b ^ 2 := mul_pos hq (sq_pos_of_ne_zero hb)
    linarith
  exact offsetFree_tracking_scalar_linear_horizon_two F a b q ρ U y_bar x_infty u_infty w_bar
    x_bar u_bar u_star hb hq hρ hnondeg heq hw_bar href hmpc hfb hint

/-- **SafEDMD Zero Modeling Error and Equilibrium Optimality at the Origin**:
if $F(0, 0) = 0$ and $\Psi(0)_{j+1} = 0$ for all $j \in \mathrm{Fin}\ M$, then the SafEDMD
surrogate $\widehat{F}$ has $(0, 0)$ as an equilibrium, zero modeling error $w(k) \equiv 0$ along
the stationary origin trajectory, zero disturbance estimate $\hat{d}(k) \equiv 0$, and optimal
zero control sequence in MPC without requiring disturbance augmentation. -/
theorem safEDMD_zero_modelingError_at_origin {n m M : ℕ} (hn : n ≤ M)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (A : Matrix (Fin M) (Fin M) ℝ) (b : Fin m → Fin M → ℝ)
    (B : Fin m → Matrix (Fin M) (Fin M) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (hF0 : IsSystemEquilibrium F 0 0) (hΨ0 : ∀ j : Fin M, Ψ 0 j.succ = 0)
    (hU0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ U) (hℓ0 : ℓ 0 0 = 0)
    (hℓ_nonneg : ∀ dx du, 0 ≤ ℓ dx du) (N : ℕ) :
    let F_hat := bilinearEDMDSurrogate hn (safEDMDMatrix0 A)
      (fun i ↦ safEDMDMatrixCtrl (b i) (B i)) Ψ
    IsSystemEquilibrium F_hat 0 0 ∧
      (∀ k, modelingError F F_hat (fun _ ↦ 0) (fun _ ↦ 0) k = 0) ∧
      (∀ k, observerDisturbance F_hat 0 (fun _ ↦ 0) (fun _ ↦ 0) k = 0) ∧
      IsOptimalMPCSeq ℓ F_hat U N 0 0 0 0 (fun _ ↦ 0) ∧
      Tendsto (observerDisturbance F_hat 0 (fun _ ↦ 0) (fun _ ↦ 0)) atTop (𝓝 0) := by
  dsimp only
  let F_hat := bilinearEDMDSurrogate hn (safEDMDMatrix0 A)
    (fun i ↦ safEDMDMatrixCtrl (b i) (B i)) Ψ
  have hFhat0 : IsSystemEquilibrium F_hat 0 0 :=
    safEDMD_isSystemEquilibrium_origin hn A b B Ψ hΨ0
  have hF0_eq : F 0 0 = 0 := (isSystemEquilibrium_iff F 0 0).mp hF0
  have hFhat0_eq : F_hat 0 0 = 0 := (isSystemEquilibrium_iff F_hat 0 0).mp hFhat0
  have hmod : ∀ k, modelingError F F_hat (fun _ ↦ 0) (fun _ ↦ 0) k = 0 := fun k ↦ by
    rw [modelingError_def, hF0_eq, hFhat0_eq, sub_self]
  have htraj : IsSystemTrajectory F (fun _ ↦ 0) (fun _ ↦ 0) :=
    (isSystemTrajectory_const_iff F 0 0).mpr hF0
  have hd : ∀ k, observerDisturbance F_hat 0 (fun _ ↦ 0) (fun _ ↦ 0) k = 0 := by
    intro k
    cases k with
    | zero => rw [observerDisturbance_zero]
    | succ k => rw [observerDisturbance_succ_eq_modelingError F_hat 0 htraj k, hmod k]
  have haug0 : (0 : EuclideanSpace ℝ (Fin n)) = F_hat 0 0 + 0 := by rw [hFhat0_eq, add_zero]
  have hmpc : IsOptimalMPCSeq ℓ F_hat U N 0 0 0 0 (fun _ ↦ 0) :=
    isOptimalMPCSeq_const_of_augmentedEquilibrium haug0 hU0 hℓ0 hℓ_nonneg N
  have hd_tendsto :
      Tendsto (observerDisturbance F_hat 0 (fun _ ↦ 0) (fun _ ↦ 0)) atTop (𝓝 0) := by
    have h_eq : observerDisturbance F_hat 0 (fun _ ↦ 0) (fun _ ↦ 0) = fun _ ↦ 0 := funext hd
    rw [h_eq]
    exact tendsto_const_nhds
  exact ⟨hFhat0, hmod, hd, hmpc, hd_tendsto⟩

end PositiveTracking

end Papers.arxiv_2504_10954

end
