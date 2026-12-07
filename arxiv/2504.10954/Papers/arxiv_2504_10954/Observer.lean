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

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.PiNat
public import Papers.arxiv_2504_10954.KoopmanEDMD

import Mathlib.Tactic

/-!
# Disturbance Observer, Lifted Observer Bridges, and Unconditional Observer Convergence

Formalization of the state-space and lifted-space disturbance observers (Section 4.1, eq. (6)
and Remark 2) and the unconditional observer convergence part of Theorem 1 (Section 4.2) of
Irene Schimperna, Lea Bold, and Karl Worthmann, *"Offset-free Nonlinear MPC with Koopman-based
Surrogate Models"* (`arXiv:2504.10954v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_10954.state_succ_eq_surrogate_add_modelingError`,
  `Papers.arxiv_2504_10954.isObserverSequence_observerRollout`,
  `Papers.arxiv_2504_10954.IsObserverSequence.disturbance_succ_eq`,
  `Papers.arxiv_2504_10954.IsObserverSequence.disturbance_succ_eq_modelingError`,
  `Papers.arxiv_2504_10954.observerDisturbance_succ`,
  `Papers.arxiv_2504_10954.observerDisturbance_succ_eq_modelingError`,
  `Papers.arxiv_2504_10954.state_sub_observerPrediction_succ`
* `Papers.arxiv_2504_10954.isLiftedObserverSequence_rollout`,
  `Papers.arxiv_2504_10954.liftedObserverDisturbance_succ`,
  `Papers.arxiv_2504_10954.IsLiftedObserverSequence.to_isObserverSequence`,
  `Papers.arxiv_2504_10954.proj_liftedObserverDisturbance_eq_observerDisturbance`,
  `Papers.arxiv_2504_10954.proj_liftedObserverPrediction_eq_observerPrediction`,
  `Papers.arxiv_2504_10954.coordProjMatrix_liftedObserverDisturbance_bilinearEDMD`,
  `Papers.arxiv_2504_10954.coordProjMatrix_liftedObserverPrediction_bilinearEDMD`,
  `Papers.arxiv_2504_10954.remark2_frozen_control_ne_lifted_rollout`
* `Papers.arxiv_2504_10954.theorem1_observer_convergence`,
  `Papers.arxiv_2504_10954.theorem1_observer_convergence_rollout`,
  `Papers.arxiv_2504_10954.theorem1_bilinearEDMD_observer_convergence`

## Source correspondence

* Section 4.1, eq. (6) (`\label{eq:observer}`, lines 274–282): `isObserverSequence_observerRollout`
  and algebraic cancellation identities (base definitions live in
  `Papers.arxiv_2504_10954.Defs`).
* Section 4.1, Remark 2 (lines 303–311): `isLiftedObserverSequence_rollout`, projection
  commutation, and `remark2_frozen_control_ne_lifted_rollout`.
* Section 4.2, modeling error (lines 362–365) and Theorem 1 part 1 (lines 367–373):
  `theorem1_observer_convergence`, `theorem1_observer_convergence_rollout`,
  `theorem1_bilinearEDMD_observer_convergence`.

## Formalization Notes

* Section 4.1, Remark 2 (line 308): the lifted prediction update is printed with frozen control
  $\widehat{K}_{u(k)} z(k+i) + \hat{d}(k)$ instead of the time-varying prediction sequence
  $\widehat{K}_{u(k+i)} z(k+i) + \hat{d}(k)$ (`remark2_frozen_control_ne_lifted_rollout`).
-/

public section

namespace Papers.arxiv_2504_10954

open Filter Matrix Topology WithLp

/-! ### Modeling Error and State-Space Disturbance Observer (Eq. (6)) -/

section StateObserver

/-- Along any trajectory of $F$, $x(k + 1) = \widehat{F}(x(k), u(k)) + w(k)$. -/
theorem state_succ_eq_surrogate_add_modelingError {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {u : ℕ → EuclideanSpace ℝ (Fin m)}
    (hx : IsSystemTrajectory F x u) (k : ℕ) :
    x (k + 1) = F_hat (x k) (u k) + modelingError F F_hat x u k := by
  rw [isSystemTrajectory_iff] at hx
  rw [hx k, modelingError_def, add_sub_cancel]

/-- The recursive observer rollout satisfies `IsObserverSequence`. -/
theorem isObserverSequence_observerRollout {n m : ℕ}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (d₀ : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsObserverSequence F_hat x u (observerPrediction F_hat d₀ x u)
      (observerMemoryState x) (observerDisturbance F_hat d₀ x u) :=
  ⟨fun k ↦ by rw [observerPrediction_succ, observerMemoryState_def],
   fun k ↦ observerMemoryState_def x k,
   fun k ↦ by rw [observerDisturbance_succ_raw, observerMemoryState_def, observerPrediction_succ]⟩

/-- Algebraic cancellation in eq. (6): $\hat{d}(k + 1) = x(k + 1) - \widehat{F}(x(k), u(k))$. -/
theorem IsObserverSequence.disturbance_succ_eq {n m : ℕ}
    {F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x x_tilde x_hat d_hat : ℕ → EuclideanSpace ℝ (Fin n)}
    {u : ℕ → EuclideanSpace ℝ (Fin m)}
    (hobs : IsObserverSequence F_hat x u x_tilde x_hat d_hat) (k : ℕ) :
    d_hat (k + 1) = x (k + 1) - F_hat (x k) (u k) := by
  rw [hobs.disturbance_succ k, hobs.prediction_succ k, hobs.memory_eq k, hobs.memory_eq (k + 1)]
  abel

/-- Along any trajectory of $F$, $\hat{d}(k + 1) = w(k)$. -/
theorem IsObserverSequence.disturbance_succ_eq_modelingError {n m : ℕ}
    {F F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x x_tilde x_hat d_hat : ℕ → EuclideanSpace ℝ (Fin n)}
    {u : ℕ → EuclideanSpace ℝ (Fin m)}
    (hobs : IsObserverSequence F_hat x u x_tilde x_hat d_hat)
    (hx : IsSystemTrajectory F x u) (k : ℕ) :
    d_hat (k + 1) = modelingError F F_hat x u k := by
  rw [isSystemTrajectory_iff] at hx
  rw [hobs.disturbance_succ_eq k, hx k, modelingError_def]

/-- $x(k + 1) - \tilde{x}(k + 1) = \hat{d}(k + 1) - \hat{d}(k)$. -/
theorem IsObserverSequence.state_sub_prediction_succ {n m : ℕ}
    {F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x x_tilde x_hat d_hat : ℕ → EuclideanSpace ℝ (Fin n)}
    {u : ℕ → EuclideanSpace ℝ (Fin m)}
    (hobs : IsObserverSequence F_hat x u x_tilde x_hat d_hat) (k : ℕ) :
    x (k + 1) - x_tilde (k + 1) = d_hat (k + 1) - d_hat k := by
  rw [hobs.disturbance_succ k, hobs.memory_eq (k + 1)]
  abel

/-- Along any trajectory of $F$, $x(k + 1) - \tilde{x}(k + 1) = w(k) - \hat{d}(k)$. -/
theorem IsObserverSequence.state_sub_prediction_succ_eq_modelingError_sub {n m : ℕ}
    {F F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x x_tilde x_hat d_hat : ℕ → EuclideanSpace ℝ (Fin n)}
    {u : ℕ → EuclideanSpace ℝ (Fin m)}
    (hobs : IsObserverSequence F_hat x u x_tilde x_hat d_hat)
    (hx : IsSystemTrajectory F x u) (k : ℕ) :
    x (k + 1) - x_tilde (k + 1) = modelingError F F_hat x u k - d_hat k := by
  rw [hobs.state_sub_prediction_succ k, hobs.disturbance_succ_eq_modelingError hx k]

/-- Along any trajectory of $F$, $x(k + 2) - \tilde{x}(k + 2) = w(k + 1) - w(k)$. -/
theorem IsObserverSequence.state_sub_prediction_succ_succ_eq_modelingError_sub {n m : ℕ}
    {F F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x x_tilde x_hat d_hat : ℕ → EuclideanSpace ℝ (Fin n)}
    {u : ℕ → EuclideanSpace ℝ (Fin m)}
    (hobs : IsObserverSequence F_hat x u x_tilde x_hat d_hat)
    (hx : IsSystemTrajectory F x u) (k : ℕ) :
    x (k + 2) - x_tilde (k + 2) =
      modelingError F F_hat x u (k + 1) - modelingError F F_hat x u k := by
  rw [hobs.state_sub_prediction_succ_eq_modelingError_sub hx (k + 1),
    hobs.disturbance_succ_eq_modelingError hx k]

/-- Algebraic cancellation for the recursive rollout `observerDisturbance`. -/
@[simp, grind =]
theorem observerDisturbance_succ {n m : ℕ}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (d₀ : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    observerDisturbance F_hat d₀ x u (k + 1) = x (k + 1) - F_hat (x k) (u k) :=
  (isObserverSequence_observerRollout F_hat d₀ x u).disturbance_succ_eq k

/-- Along any trajectory of $F$, `observerDisturbance ... (k + 1) = modelingError F F_hat x u k`. -/
theorem observerDisturbance_succ_eq_modelingError {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (d₀ : EuclideanSpace ℝ (Fin n))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {u : ℕ → EuclideanSpace ℝ (Fin m)}
    (hx : IsSystemTrajectory F x u) (k : ℕ) :
    observerDisturbance F_hat d₀ x u (k + 1) = modelingError F F_hat x u k :=
  (isObserverSequence_observerRollout F_hat d₀ x u).disturbance_succ_eq_modelingError hx k

/-- For the recursive observer rollout,
$x(k + 1) - \tilde{x}(k + 1) = \hat{d}(k + 1) - \hat{d}(k)$. -/
theorem state_sub_observerPrediction_succ {n m : ℕ}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (d₀ : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    x (k + 1) - observerPrediction F_hat d₀ x u (k + 1) =
      observerDisturbance F_hat d₀ x u (k + 1) - observerDisturbance F_hat d₀ x u k :=
  (isObserverSequence_observerRollout F_hat d₀ x u).state_sub_prediction_succ k

/-- For the recursive observer rollout, $x(k + 1) - \tilde{x}(k + 1) = w(k) - \hat{d}(k)$. -/
theorem state_sub_observerPrediction_succ_eq_modelingError_sub {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (d₀ : EuclideanSpace ℝ (Fin n))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {u : ℕ → EuclideanSpace ℝ (Fin m)}
    (hx : IsSystemTrajectory F x u) (k : ℕ) :
    x (k + 1) - observerPrediction F_hat d₀ x u (k + 1) =
      modelingError F F_hat x u k - observerDisturbance F_hat d₀ x u k :=
  (isObserverSequence_observerRollout F_hat d₀ x u).state_sub_prediction_succ_eq_modelingError_sub
    hx k

/-- For the recursive observer rollout, $x(k + 2) - \tilde{x}(k + 2) = w(k + 1) - w(k)$. -/
theorem state_sub_observerPrediction_succ_succ_eq_modelingError_sub {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (d₀ : EuclideanSpace ℝ (Fin n))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {u : ℕ → EuclideanSpace ℝ (Fin m)}
    (hx : IsSystemTrajectory F x u) (k : ℕ) :
    x (k + 2) - observerPrediction F_hat d₀ x u (k + 2) =
      modelingError F F_hat x u (k + 1) - modelingError F F_hat x u k :=
  (isObserverSequence_observerRollout
    F_hat d₀ x u).state_sub_prediction_succ_succ_eq_modelingError_sub hx k

end StateObserver

/-! ### Lifted-Space Observer and Remark 2 Bridges -/

section LiftedObserver

/-- The lifted observer rollout satisfies `IsLiftedObserverSequence`. -/
theorem isLiftedObserverSequence_rollout {n m M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (K_hat : EuclideanSpace ℝ (Fin m) → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (d_lift₀ : EuclideanSpace ℝ (Fin (M + 1)))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsLiftedObserverSequence Ψ K_hat x u (liftedObserverPrediction Ψ K_hat d_lift₀ x u)
      (fun k ↦ Ψ (x k)) (liftedObserverDisturbance Ψ K_hat d_lift₀ x u) :=
  ⟨fun k ↦ liftedObserverPrediction_succ Ψ K_hat d_lift₀ x u k,
   fun _ ↦ rfl,
   fun k ↦ by rw [liftedObserverDisturbance_succ_raw, liftedObserverPrediction_succ]⟩

/-- Algebraic cancellation for the lifted disturbance observer:
$\hat{d}_{\mathrm{lift}}(k + 1) = \Psi(x(k + 1)) - \widehat{K}_{u(k)} \Psi(x(k))$. -/
@[simp, grind =]
theorem liftedObserverDisturbance_succ {n m M : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (K_hat : EuclideanSpace ℝ (Fin m) → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (d_lift₀ : EuclideanSpace ℝ (Fin (M + 1)))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    liftedObserverDisturbance Ψ K_hat d_lift₀ x u (k + 1) =
      Ψ (x (k + 1)) - (K_hat (u k)).toEuclideanLin (Ψ (x k)) := by
  rw [liftedObserverDisturbance_succ_raw]
  abel

/-- Any lifted observer sequence projects under $P$ to a state-space `IsObserverSequence` whenever
$P \Psi(x) = x$ and $\widehat{F}(x, u) = P \widehat{K}_u \Psi(x)$. -/
theorem IsLiftedObserverSequence.to_isObserverSequence {n m M : ℕ}
    (P : Matrix (Fin n) (Fin (M + 1)) ℝ)
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1))}
    {K_hat : EuclideanSpace ℝ (Fin m) → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ}
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {u : ℕ → EuclideanSpace ℝ (Fin m)}
    {z_tilde z_hat d_lift : ℕ → EuclideanSpace ℝ (Fin (M + 1))}
    (hobs : IsLiftedObserverSequence Ψ K_hat x u z_tilde z_hat d_lift)
    (hPΨ : ∀ y, P.toEuclideanLin (Ψ y) = y)
    (hF : ∀ y v, F_hat y v = P.toEuclideanLin ((K_hat v).toEuclideanLin (Ψ y))) :
    IsObserverSequence F_hat x u (fun k ↦ P.toEuclideanLin (z_tilde k))
      (fun k ↦ P.toEuclideanLin (z_hat k)) (fun k ↦ P.toEuclideanLin (d_lift k)) where
  prediction_succ k := by
    rw [hobs.prediction_succ k, map_add, hobs.memory_eq k, ← hF (x k) (u k), hPΨ (x k)]
  memory_eq k := by
    rw [hobs.memory_eq k, hPΨ (x k)]
  disturbance_succ k := by
    rw [hobs.disturbance_succ k, map_add, map_sub]

/-- Projecting the lifted disturbance estimate recovers the state-space disturbance estimate. -/
theorem proj_liftedObserverDisturbance_eq_observerDisturbance {n m M : ℕ}
    (P : Matrix (Fin n) (Fin (M + 1)) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (K_hat : EuclideanSpace ℝ (Fin m) → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (d_lift₀ : EuclideanSpace ℝ (Fin (M + 1))) (d₀ : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (hPΨ : ∀ y, P.toEuclideanLin (Ψ y) = y)
    (hF : ∀ y v, F_hat y v = P.toEuclideanLin ((K_hat v).toEuclideanLin (Ψ y)))
    (hd₀ : P.toEuclideanLin d_lift₀ = d₀) (k : ℕ) :
    P.toEuclideanLin (liftedObserverDisturbance Ψ K_hat d_lift₀ x u k) =
      observerDisturbance F_hat d₀ x u k := by
  cases k with
  | zero => rw [liftedObserverDisturbance_zero, observerDisturbance_zero, hd₀]
  | succ k =>
    rw [liftedObserverDisturbance_succ, observerDisturbance_succ, map_sub, hPΨ (x (k + 1)),
      ← hF (x k) (u k)]

/-- Projecting the lifted observer prediction recovers the state-space observer prediction. -/
theorem proj_liftedObserverPrediction_eq_observerPrediction {n m M : ℕ}
    (P : Matrix (Fin n) (Fin (M + 1)) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (K_hat : EuclideanSpace ℝ (Fin m) → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (d_lift₀ : EuclideanSpace ℝ (Fin (M + 1))) (d₀ : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (hPΨ : ∀ y, P.toEuclideanLin (Ψ y) = y)
    (hF : ∀ y v, F_hat y v = P.toEuclideanLin ((K_hat v).toEuclideanLin (Ψ y)))
    (hd₀ : P.toEuclideanLin d_lift₀ = d₀) (k : ℕ) :
    P.toEuclideanLin (liftedObserverPrediction Ψ K_hat d_lift₀ x u k) =
      observerPrediction F_hat d₀ x u k := by
  cases k with
  | zero => rw [liftedObserverPrediction_zero, observerPrediction_zero, hPΨ (x 0)]
  | succ k =>
    rw [liftedObserverPrediction_succ, observerPrediction_succ, map_add, ← hF (x k) (u k),
      proj_liftedObserverDisturbance_eq_observerDisturbance P Ψ K_hat F_hat d_lift₀ d₀ x u
        hPΨ hF hd₀ k]

/-- Coordinate projection commutes with the lifted disturbance observer for bilinear EDMD. -/
theorem coordProjMatrix_liftedObserverDisturbance_bilinearEDMD {n m M : ℕ}
    (hn : n ≤ M) {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1))}
    (hΨ : IsStandardDictionary Ψ hn)
    (K₀ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (K : Fin m → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (d_lift₀ : EuclideanSpace ℝ (Fin (M + 1))) (d₀ : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (hd₀ : (coordProjMatrix n M hn).toEuclideanLin d_lift₀ = d₀) (k : ℕ) :
    (coordProjMatrix n M hn).toEuclideanLin
        (liftedObserverDisturbance Ψ (fun v ↦ controlKoopmanMatrix K₀ K v.ofLp)
          d_lift₀ x u k) =
      observerDisturbance (bilinearEDMDSurrogate hn K₀ K Ψ) d₀ x u k :=
  proj_liftedObserverDisturbance_eq_observerDisturbance
    (coordProjMatrix n M hn) Ψ (fun v ↦ controlKoopmanMatrix K₀ K v.ofLp)
    (bilinearEDMDSurrogate hn K₀ K Ψ) d_lift₀ d₀ x u
    (coordProjMatrix_toEuclideanLin_dict hn hΨ)
    (fun y v ↦ bilinearEDMDSurrogate_def hn K₀ K Ψ y v) hd₀ k

/-- Coordinate projection commutes with the lifted prediction observer for bilinear EDMD. -/
theorem coordProjMatrix_liftedObserverPrediction_bilinearEDMD {n m M : ℕ}
    (hn : n ≤ M) {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1))}
    (hΨ : IsStandardDictionary Ψ hn)
    (K₀ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (K : Fin m → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (d_lift₀ : EuclideanSpace ℝ (Fin (M + 1))) (d₀ : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (hd₀ : (coordProjMatrix n M hn).toEuclideanLin d_lift₀ = d₀) (k : ℕ) :
    (coordProjMatrix n M hn).toEuclideanLin
        (liftedObserverPrediction Ψ (fun v ↦ controlKoopmanMatrix K₀ K v.ofLp)
          d_lift₀ x u k) =
      observerPrediction (bilinearEDMDSurrogate hn K₀ K Ψ) d₀ x u k :=
  proj_liftedObserverPrediction_eq_observerPrediction
    (coordProjMatrix n M hn) Ψ (fun v ↦ controlKoopmanMatrix K₀ K v.ofLp)
    (bilinearEDMDSurrogate hn K₀ K Ψ) d_lift₀ d₀ x u
    (coordProjMatrix_toEuclideanLin_dict hn hΨ)
    (fun y v ↦ bilinearEDMDSurrogate_def hn K₀ K Ψ y v) hd₀ k

/-- **Remark 2 Subscript Discrepancy Witness**: on line 308 of `arXiv:2504.10954v2`, the lifted
MPC prediction equation writes $\widehat{K}_{u(k)} z(k + i) + \hat{d}(k)$ with frozen control
$u(k)$ instead of time-varying $u(k + i)$. For a 1D bilinear SafEDMD model ($n = 1, m = 1, M = 1$)
with control sequence $u = (0, 1, \dots)$, the frozen-control update strictly disagrees with the
time-varying lifted rollout at prediction step $i = 2$. -/
theorem remark2_frozen_control_ne_lifted_rollout :
    let K₀ : Matrix (Fin 2) (Fin 2) ℝ := safEDMDMatrix0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let K : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ safEDMDMatrixCtrl (fun _ ↦ 1) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let K_hat : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun v ↦ controlKoopmanMatrix K₀ K v.ofLp
    let z_init : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let u_seq : ℕ → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i = 0 then !₂[0] else !₂[1]
    liftedFrozenControlPredictedState K_hat z_init 0 (u_seq 0) 2 ≠
      liftedPredictedState K_hat z_init 0 u_seq 2 := by
  intro K₀ K K_hat z_init u_seq heq
  have hu0 : K_hat (u_seq 0) = K₀ := by
    simp [K_hat, u_seq, controlKoopmanMatrix_def]
  have hu1 : K_hat (u_seq 1) = K 0 := by
    simp [K_hat, u_seq, controlKoopmanMatrix_def]
  have hstep0 : K₀.toEuclideanLin z_init = z_init := by
    refine PiLp.ext fun i ↦ ?_
    rw [Matrix.toLpLin_apply]
    fin_cases i
    · change (K₀ *ᵥ z_init.ofLp) 0 = 1
      rw [safEDMDMatrix0_mulVec_zero]; rfl
    · change (K₀ *ᵥ z_init.ofLp) (0 : Fin 1).succ = 0
      rw [safEDMDMatrix0_mulVec_succ]
      simp [z_init, mulVec, dotProduct]
  have hL_vec : liftedFrozenControlPredictedState K_hat z_init 0 (u_seq 0) 2 = z_init := by
    rw [liftedFrozenControlPredictedState_succ, liftedFrozenControlPredictedState_succ,
      liftedFrozenControlPredictedState_zero, hu0, add_zero, hstep0, add_zero, hstep0]
  have hR_vec : liftedPredictedState K_hat z_init 0 u_seq 2 = (K 0).toEuclideanLin z_init := by
    rw [liftedPredictedState_succ, liftedPredictedState_succ, liftedPredictedState_zero,
      hu0, add_zero, hstep0, hu1, add_zero]
  have hcoord := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z (0 : Fin 1).succ) heq
  rw [hL_vec, hR_vec] at hcoord
  have hL : z_init (0 : Fin 1).succ = 0 := by rfl
  have hR : (K 0).toEuclideanLin z_init (0 : Fin 1).succ = 1 := by
    rw [Matrix.toLpLin_apply]
    change (safEDMDMatrixCtrl (fun _ ↦ 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
      z_init.ofLp) (0 : Fin 1).succ = 1
    rw [safEDMDMatrixCtrl_mulVec_succ]
    simp [z_init, mulVec, dotProduct]
  linarith

end LiftedObserver

/-! ### Theorem 1 Part 1: Unconditional Observer Convergence -/

section ObserverConvergence

/-- **Theorem 1 (Observer and Prediction-Error Convergence, lines 367–373)**:
Assume $(x, u)$ is a trajectory of $F$, $(\tilde{x}, \hat{x}, \hat{d})$ satisfies
`IsObserverSequence`, and the modeling error converges to $\bar{w}$. Then:
1. $w$ is bounded (`Bornology.IsBounded (Set.range w)`),
2. $\lim_{k \to \infty} (x(k) - \tilde{x}(k)) = 0$, and
3. $\lim_{k \to \infty} \hat{d}(k) = \bar{w}$. -/
theorem theorem1_observer_convergence {n m : ℕ}
    {F F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x x_tilde x_hat d_hat : ℕ → EuclideanSpace ℝ (Fin n)}
    {u : ℕ → EuclideanSpace ℝ (Fin m)} {w_bar : EuclideanSpace ℝ (Fin n)}
    (hx : IsSystemTrajectory F x u)
    (hobs : IsObserverSequence F_hat x u x_tilde x_hat d_hat)
    (hw : Tendsto (modelingError F F_hat x u) atTop (𝓝 w_bar)) :
    Bornology.IsBounded (Set.range (modelingError F F_hat x u)) ∧
      Tendsto (fun k ↦ x k - x_tilde k) atTop (𝓝 0) ∧
      Tendsto d_hat atTop (𝓝 w_bar) := by
  have hbounded : Bornology.IsBounded (Set.range (modelingError F F_hat x u)) :=
    Metric.isBounded_range_of_tendsto (modelingError F F_hat x u) hw
  have hd_shift : Tendsto (fun k ↦ d_hat (k + 1)) atTop (𝓝 w_bar) := by
    have h_eq : (fun k ↦ d_hat (k + 1)) = modelingError F F_hat x u :=
      funext fun k ↦ hobs.disturbance_succ_eq_modelingError hx k
    rw [h_eq]
    exact hw
  have hd : Tendsto d_hat atTop (𝓝 w_bar) := (tendsto_add_atTop_iff_nat 1).mp hd_shift
  have herr_shift : Tendsto (fun k ↦ x (k + 1) - x_tilde (k + 1)) atTop (𝓝 0) := by
    have h_eq : (fun k ↦ x (k + 1) - x_tilde (k + 1)) = fun k ↦ d_hat (k + 1) - d_hat k :=
      funext fun k ↦ hobs.state_sub_prediction_succ k
    rw [h_eq, ← sub_self w_bar]
    exact hd_shift.sub hd
  exact ⟨hbounded, (tendsto_add_atTop_iff_nat 1).mp herr_shift, hd⟩

/-- Specialization of `theorem1_observer_convergence` to the recursive rollout observer. -/
theorem theorem1_observer_convergence_rollout {n m : ℕ}
    {F F_hat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (d₀ : EuclideanSpace ℝ (Fin n))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {u : ℕ → EuclideanSpace ℝ (Fin m)}
    {w_bar : EuclideanSpace ℝ (Fin n)}
    (hx : IsSystemTrajectory F x u)
    (hw : Tendsto (modelingError F F_hat x u) atTop (𝓝 w_bar)) :
    Bornology.IsBounded (Set.range (modelingError F F_hat x u)) ∧
      Tendsto (fun k ↦ x k - observerPrediction F_hat d₀ x u k) atTop (𝓝 0) ∧
      Tendsto (observerDisturbance F_hat d₀ x u) atTop (𝓝 w_bar) :=
  theorem1_observer_convergence hx (isObserverSequence_observerRollout F_hat d₀ x u) hw

/-- **Observer Convergence for Bilinear EDMD Surrogates**. -/
theorem theorem1_bilinearEDMD_observer_convergence {n m M : ℕ} (hn : n ≤ M)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (K₀ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (K : Fin m → Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (M + 1)))
    (d₀ : EuclideanSpace ℝ (Fin n))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {u : ℕ → EuclideanSpace ℝ (Fin m)}
    {w_bar : EuclideanSpace ℝ (Fin n)}
    (hx : IsSystemTrajectory F x u)
    (hw : Tendsto (modelingError F (bilinearEDMDSurrogate hn K₀ K Ψ) x u) atTop (𝓝 w_bar)) :
    Bornology.IsBounded (Set.range (modelingError F (bilinearEDMDSurrogate hn K₀ K Ψ) x u)) ∧
      Tendsto (fun k ↦ x k - observerPrediction (bilinearEDMDSurrogate hn K₀ K Ψ) d₀ x u k)
        atTop (𝓝 0) ∧
      Tendsto (observerDisturbance (bilinearEDMDSurrogate hn K₀ K Ψ) d₀ x u) atTop (𝓝 w_bar) :=
  theorem1_observer_convergence_rollout d₀ hx hw

end ObserverConvergence

end Papers.arxiv_2504_10954

end
