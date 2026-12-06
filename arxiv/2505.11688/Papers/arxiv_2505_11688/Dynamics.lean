module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, Yuchen Fang, Javad Lavaei, "On
   the Sharp Input-Output Analysis of Nonlinear Systems under Adversarial Attacks",
   arXiv:2505.11688v3, https://arxiv.org/abs/2505.11688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Nonlinear Input-Output Dynamics, Contraction, and Concrete Instantiations

This module formalizes the deterministic dynamical-systems models, finite-step composition
identities, `(C, L, ρ)`-contractive input-output structure, and concrete linear and neural-network
instantiations for Jihun Kim, Yuchen Fang, and Javad Lavaei, *On the Sharp Input-Output Analysis
of Nonlinear Systems under Adversarial Attacks* (`arXiv:2505.11688v3`):
- Canonical state rollouts, observations, and finite-step compositions built directly on
  `PaperLib.Dynamics.stateRollout`.
- The `(C, L, ρ)`-contractive input-output hypothesis `IsContractiveIOModel` and its equivalence
  with `1 ≤ k` multi-step oldest-argument contraction.
- Concrete instantiations for linear time-invariant dynamics and `Real.tanh` / `signedLogAct`
  recurrent neural networks.

## Main declarations

- `disturbedRollout`, `disturbedOutput`, `iterStep`, `iterStep_eq_split`, `iterFromOldest`,
  `disturbedRollout_eq_iterStep_sub`, `disturbedOutput_eq_iterStep_sub`.
- `IsContractiveIOModel`, `isContractiveIOModel_iff`, `IsContractiveIOModel.one_sub_ρ_pos`,
  `IsContractiveIOModel.norm_f_sub_le`, `IsContractiveIOModel.norm_iterStep_sub_le`,
  `isContractiveIOModel_iff_iterStep`.
- `signedLogAct`, `signedLogAct_eq_sign_mul_log`, `lipschitzWith_signedLogAct`,
  `isContractiveIOModel_linear`, `isContractiveIOModel_linear_of_norm_le`,
  `isContractiveIOModel_activation`, `isContractiveIOModel_tanh`,
  `isContractiveIOModel_signedLogAct`.

## Source correspondence

In `example_paper.tex` (`arXiv:2505.11688v3`):
- System model and finite-memory expansion (Section 1 & Section 2 Step 1):
  `disturbedRollout`, `disturbedOutput`, `iterStep`, `iterFromOldest`,
  `disturbedRollout_eq_iterStep_sub`, `disturbedOutput_eq_iterStep_sub`.
- `Assumption 2.1` (Section 2):
  `IsContractiveIOModel`, `isContractiveIOModel_iff`, `isContractiveIOModel_iff_iterStep`.
- `Remark 2.2`, Section 4 synthetic RNN dynamics, and `Eq. (83)` (Section 2,
  Section 4, and Appendix F):
  `isContractiveIOModel_linear`, `isContractiveIOModel_linear_of_norm_le`,
  `isContractiveIOModel_activation`, `isContractiveIOModel_tanh`, `signedLogAct`,
  `lipschitzWith_signedLogAct`, `isContractiveIOModel_signedLogAct`.
-/

public section

namespace Papers.arxiv_2505_11688

open PaperLib.Dynamics

/-! ### 1. Disturbed state rollout, readout, and finite-step composition -/

section Rollout
variable {S U_sp W Y : Type*}

/-- Discrete-time state trajectory `t ↦ x_t` starting from `x₀ : S` under time-invariant dynamics
`x_{t+1} = f x_t u_t w_t` with control sequence `u : ℕ → U_sp` and disturbance sequence
`w : ℕ → W`, defined via `PaperLib.Dynamics.stateRollout`. -/
def disturbedRollout (f : S → U_sp → W → S) (x₀ : S) (u : ℕ → U_sp) (w : ℕ → W) : ℕ → S :=
  stateRollout (fun _ x uw ↦ f x uw.1 uw.2) x₀ (fun t ↦ (u t, w t))

/-- Definitional bridge from `disturbedRollout` to `PaperLib.Dynamics.stateRollout`. -/
theorem disturbedRollout_def (f : S → U_sp → W → S) (x₀ : S) (u : ℕ → U_sp) (w : ℕ → W) :
    disturbedRollout f x₀ u w =
      stateRollout (fun _ x uw ↦ f x uw.1 uw.2) x₀ (fun t ↦ (u t, w t)) := by
  rfl

@[simp, grind =]
lemma disturbedRollout_zero (f : S → U_sp → W → S) (x₀ : S) (u : ℕ → U_sp) (w : ℕ → W) :
    disturbedRollout f x₀ u w 0 = x₀ := by
  rw [disturbedRollout_def, stateRollout_zero]

@[simp, grind =]
lemma disturbedRollout_succ (f : S → U_sp → W → S) (x₀ : S) (u : ℕ → U_sp) (w : ℕ → W) (t : ℕ) :
    disturbedRollout f x₀ u w (t + 1) = f (disturbedRollout f x₀ u w t) (u t) (w t) := by
  rw [disturbedRollout_def, stateRollout_succ]

/-- Strict causality of `disturbedRollout`: the state at step `t` depends only on the transition
map and on control and disturbance values at strictly earlier times `s < t`. -/
theorem disturbedRollout_congr {f₁ f₂ : S → U_sp → W → S} {x₀ : S} {u₁ u₂ : ℕ → U_sp}
    {w₁ w₂ : ℕ → W} {t : ℕ} (hf : f₁ = f₂) (hu : ∀ s < t, u₁ s = u₂ s)
    (hw : ∀ s < t, w₁ s = w₂ s) :
    disturbedRollout f₁ x₀ u₁ w₁ t = disturbedRollout f₂ x₀ u₂ w₂ t := by
  subst hf; rw [disturbedRollout_def, disturbedRollout_def]
  exact stateRollout_congr_control fun s hs ↦ Prod.ext (hu s hs) (hw s hs)

/-- Markov time-shift identity for `disturbedRollout` along `s + k`. -/
theorem disturbedRollout_add (f : S → U_sp → W → S) (x₀ : S) (u : ℕ → U_sp) (w : ℕ → W)
    (s k : ℕ) :
    disturbedRollout f x₀ u w (s + k) =
      disturbedRollout f (disturbedRollout f x₀ u w s)
        (fun i ↦ u (s + i)) (fun i ↦ w (s + i)) k := by
  rw [disturbedRollout_def, stateRollout_add, disturbedRollout_def]

/-- Trajectory uniqueness for `disturbedRollout`: a sequence `x : ℕ → S` satisfies `x 0 = x₀` and
`x (t + 1) = f (x t) (u t) (w t)` for all `t` if and only if `x = disturbedRollout f x₀ u w`. -/
theorem isDisturbedTrajectory_iff (f : S → U_sp → W → S) (x₀ : S) (u : ℕ → U_sp)
    (w : ℕ → W) (x : ℕ → S) :
    (x 0 = x₀ ∧ ∀ t, x (t + 1) = f (x t) (u t) (w t)) ↔ x = disturbedRollout f x₀ u w := by
  rw [disturbedRollout_def, ← isStateTrajectory_iff_eq_stateRollout]

/-- Observation sequence `y_t = g(x_t, u_t)` evaluated along `disturbedRollout`. -/
def disturbedOutput (f : S → U_sp → W → S) (g : S → U_sp → Y) (x₀ : S) (u : ℕ → U_sp)
    (w : ℕ → W) (t : ℕ) : Y :=
  g (disturbedRollout f x₀ u w t) (u t)

/-- Function-level definitional identity for `disturbedOutput`. -/
theorem disturbedOutput_def (f : S → U_sp → W → S) (g : S → U_sp → Y) (x₀ : S)
    (u : ℕ → U_sp) (w : ℕ → W) :
    disturbedOutput f g x₀ u w = fun t ↦ g (disturbedRollout f x₀ u w t) (u t) := by
  rfl

@[simp, grind =]
lemma disturbedOutput_apply (f : S → U_sp → W → S) (g : S → U_sp → Y) (x₀ : S)
    (u : ℕ → U_sp) (w : ℕ → W) (t : ℕ) :
    disturbedOutput f g x₀ u w t = g (disturbedRollout f x₀ u w t) (u t) := by
  rfl

/-- Causal congruence of `disturbedOutput`: the output at time `t` depends only on controls `u s`
for `s ≤ t` and disturbances `w s` for `s < t`. -/
theorem disturbedOutput_congr {f : S → U_sp → W → S} {g : S → U_sp → Y} {x₀ : S}
    {u₁ u₂ : ℕ → U_sp} {w₁ w₂ : ℕ → W} {t : ℕ}
    (hu : ∀ s ≤ t, u₁ s = u₂ s) (hw : ∀ s < t, w₁ s = w₂ s) :
    disturbedOutput f g x₀ u₁ w₁ t = disturbedOutput f g x₀ u₂ w₂ t := by
  rw [disturbedOutput_apply, disturbedOutput_apply,
    disturbedRollout_congr rfl (fun s hs ↦ hu s hs.le) hw, hu t le_rfl]

/-- Finite `k`-step composition of `f : S → U_sp → W → S` rolling forward from oldest input pair
`(u 0, w 0)` to newest input pair `(u (k - 1), w (k - 1))`. -/
def iterStep (f : S → U_sp → W → S) : (k : ℕ) → S → (Fin k → U_sp) → (Fin k → W) → S
  | 0, x, _, _ => x
  | k + 1, x, u, w => iterStep f k (f x (u 0) (w 0)) (fun i ↦ u i.succ) (fun i ↦ w i.succ)

@[simp, grind =]
lemma iterStep_zero (f : S → U_sp → W → S) (x : S) (u : Fin 0 → U_sp) (w : Fin 0 → W) :
    iterStep f 0 x u w = x := by
  rfl

@[simp, grind =]
lemma iterStep_succ (f : S → U_sp → W → S) (k : ℕ) (x : S) (u : Fin (k + 1) → U_sp)
    (w : Fin (k + 1) → W) :
    iterStep f (k + 1) x u w =
      iterStep f k (f x (u 0) (w 0)) (fun i ↦ u i.succ) (fun i ↦ w i.succ) := by
  rfl

/-- One-step evaluation of `iterStep`. -/
theorem iterStep_one (f : S → U_sp → W → S) (x : S) (u : Fin 1 → U_sp) (w : Fin 1 → W) :
    iterStep f 1 x u w = f x (u 0) (w 0) := by
  rfl

/-- Pointwise congruence of `iterStep` in its initial state and finite input tuples. -/
theorem iterStep_congr {f : S → U_sp → W → S} {k : ℕ} {x₁ x₂ : S} {u₁ u₂ : Fin k → U_sp}
    {w₁ w₂ : Fin k → W} (hx : x₁ = x₂) (hu : ∀ i, u₁ i = u₂ i) (hw : ∀ i, w₁ i = w₂ i) :
    iterStep f k x₁ u₁ w₁ = iterStep f k x₂ u₂ w₂ := by
  subst hx; congr <;> funext i <;> [exact hu i; exact hw i]

/-- Unfolding the newest step of `iterStep` at `Fin.last k`. -/
theorem iterStep_castSucc (f : S → U_sp → W → S) (k : ℕ) (x : S) (u : Fin (k + 1) → U_sp)
    (w : Fin (k + 1) → W) :
    iterStep f (k + 1) x u w =
      f (iterStep f k x (fun i ↦ u i.castSucc) (fun i ↦ w i.castSucc))
        (u (Fin.last k)) (w (Fin.last k)) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [iterStep_succ, ih]; simp only [Fin.succ_castSucc, Fin.succ_last]; rfl

/-- Semigroup splitting of `iterStep` across `a + b` steps. -/
theorem iterStep_add (f : S → U_sp → W → S) (a b : ℕ) (x : S) (u : Fin (a + b) → U_sp)
    (w : Fin (a + b) → W) :
    iterStep f (a + b) x u w =
      iterStep f b
        (iterStep f a x (fun i ↦ u (Fin.castAdd b i)) (fun i ↦ w (Fin.castAdd b i)))
        (fun j ↦ u (Fin.natAdd a j)) (fun j ↦ w (Fin.natAdd a j)) := by
  induction b with
  | zero =>
    rw [iterStep_zero]; apply iterStep_congr rfl <;> intro i <;> congr 1
  | succ b ih =>
    change iterStep f ((a + b) + 1) x u w = _
    rw [iterStep_castSucc, ih, iterStep_castSucc]
    have hlast : Fin.natAdd a (Fin.last b) = Fin.last (a + b) := by ext; simp
    have hA : ∀ i : Fin a, (Fin.castAdd b i).castSucc = Fin.castAdd (b + 1) i := fun _ ↦ by
      ext; simp
    have hB : ∀ j : Fin b, (Fin.natAdd a j).castSucc = Fin.natAdd a j.castSucc := fun _ ↦ by
      ext; simp
    rw [hlast]
    refine congrArg (fun z ↦ f z _ _) (iterStep_congr ?_
      (fun j ↦ by rw [hB]) (fun j ↦ by rw [hB]))
    exact iterStep_congr rfl (fun i ↦ by rw [hA]) (fun i ↦ by rw [hA])

/-- Semigroup splitting of `iterStep` across `s` and `b` steps when `s + b = k`. -/
theorem iterStep_eq_split (f : S → U_sp → W → S) {k s b : ℕ} (hEq : s + b = k) (x : S)
    (u : Fin k → U_sp) (w : Fin k → W) :
    iterStep f k x u w =
      iterStep f b
        (iterStep f s x (fun i ↦ u ⟨i.val, by omega⟩) (fun i ↦ w ⟨i.val, by omega⟩))
        (fun j ↦ u ⟨s + j.val, by omega⟩) (fun j ↦ w ⟨s + j.val, by omega⟩) := by
  subst hEq; exact iterStep_add f s b x u w

/-- Equilibrium preservation of `iterStep` under zero state, control, and disturbance. -/
theorem iterStep_zero_of_map_zero [Zero S] [Zero U_sp] [Zero W] {f : S → U_sp → W → S}
    (hf : f 0 0 0 = 0) (k : ℕ) : iterStep f k 0 0 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterStep_succ]; change iterStep f k (f 0 0 0) 0 0 = 0; rw [hf]; exact ih

/-- Equivalence between `disturbedRollout` at horizon `k` and `iterStep` over `Fin k`. -/
theorem disturbedRollout_eq_iterStep (f : S → U_sp → W → S) (x₀ : S) (u : ℕ → U_sp)
    (w : ℕ → W) (k : ℕ) :
    disturbedRollout f x₀ u w k =
      iterStep f k x₀ (fun j : Fin k ↦ u j.val) (fun j : Fin k ↦ w j.val) := by
  induction k with
  | zero => simp
  | succ k ih => rw [disturbedRollout_succ, ih, iterStep_castSucc]; rfl

/-- Finite-memory expansion of `disturbedRollout` at time `t` from lag `t - τ` (`τ ≤ t`). -/
theorem disturbedRollout_eq_iterStep_sub (f : S → U_sp → W → S) (x₀ : S) (u : ℕ → U_sp)
    (w : ℕ → W) {τ t : ℕ} (hτ : τ ≤ t) :
    disturbedRollout f x₀ u w t =
      iterStep f τ (disturbedRollout f x₀ u w (t - τ))
        (fun j : Fin τ ↦ u (t - τ + j.val)) (fun j : Fin τ ↦ w (t - τ + j.val)) := by
  conv_lhs => rw [← Nat.sub_add_cancel hτ]
  rw [disturbedRollout_add, disturbedRollout_eq_iterStep]

/-- Finite-memory expansion of `disturbedOutput` at time `t` in terms of the state at `t - τ` and
inputs/disturbances over `[t - τ, t]` (`τ ≤ t`). -/
theorem disturbedOutput_eq_iterStep_sub (f : S → U_sp → W → S) (g : S → U_sp → Y) (x₀ : S)
    (u : ℕ → U_sp) (w : ℕ → W) {τ t : ℕ} (hτ : τ ≤ t) :
    disturbedOutput f g x₀ u w t =
      g (iterStep f τ (disturbedRollout f x₀ u w (t - τ))
          (fun j : Fin τ ↦ u (t - τ + j.val)) (fun j : Fin τ ↦ w (t - τ + j.val))) (u t) := by
  rw [disturbedOutput_apply, disturbedRollout_eq_iterStep_sub f x₀ u w hτ]

/-- Curried `(k + 1)`-fold composition isolating the oldest state, control, and disturbance
arguments `(x, u₀, w₀)` from the subsequent `k` control and disturbance steps `(uTail, wTail)`. -/
def iterFromOldest (f : S → U_sp → W → S) (k : ℕ) (x : S) (u₀ : U_sp) (w₀ : W)
    (uTail : Fin k → U_sp) (wTail : Fin k → W) : S :=
  iterStep f (k + 1) x (Fin.cons u₀ uTail) (Fin.cons w₀ wTail)

/-- Definitional expansion of `iterFromOldest` via `iterStep` and `Fin.cons`. -/
theorem iterFromOldest_def (f : S → U_sp → W → S) (k : ℕ) (x : S) (u₀ : U_sp) (w₀ : W)
    (uTail : Fin k → U_sp) (wTail : Fin k → W) :
    iterFromOldest f k x u₀ w₀ uTail wTail =
      iterStep f (k + 1) x (Fin.cons u₀ uTail) (Fin.cons w₀ wTail) := by
  rfl

@[simp, grind =]
lemma iterFromOldest_apply (f : S → U_sp → W → S) (k : ℕ) (x : S) (u₀ : U_sp) (w₀ : W)
    (uTail : Fin k → U_sp) (wTail : Fin k → W) :
    iterFromOldest f k x u₀ w₀ uTail wTail = iterStep f k (f x u₀ w₀) uTail wTail := by
  rw [iterFromOldest_def, iterStep_succ]; simp only [Fin.cons_zero, Fin.cons_succ]

/-- Expressing a `(k + 1)`-step `iterStep` in curried oldest-argument form `iterFromOldest`. -/
theorem iterStep_succ_eq_iterFromOldest (f : S → U_sp → W → S) (k : ℕ) (x : S)
    (u : Fin (k + 1) → U_sp) (w : Fin (k + 1) → W) :
    iterStep f (k + 1) x u w = iterFromOldest f k x (u 0) (w 0) (Fin.tail u) (Fin.tail w) := by
  rw [iterFromOldest_apply, iterStep_succ]; rfl

end Rollout

/-! ### 2. Contractive nonlinear input-output dynamics -/

section ContractiveIOModel

/-- Contractive nonlinear input-output hypothesis on Euclidean state space `ℝ^n`, admissible
control set `U ⊆ ℝ^m`, disturbance space `ℝ^d`, and output space `ℝ^r`: `0 ∈ U`, `f 0 0 0 = 0`,
`g` is `L`-Lipschitz on `ℝ^n × U`, and for every `k ≥ 0` the `(k + 1)`-fold composition
`iterFromOldest f k` is `C * ρ ^ (k + 1)`-Lipschitz in its oldest `(x, u₀, w₀)` arguments when
all controls lie in `U` and subsequent controls and disturbances are held fixed (`0 < ρ < 1`). -/
structure IsContractiveIOModel {n m d r : ℕ} (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    (C L ρ : ℝ) : Prop where
  /-- Zero control belongs to the admissible input set `U`. -/
  zero_mem : 0 ∈ U
  /-- Positivity of the contraction prefactor `C`. -/
  C_pos : 0 < C
  /-- Positivity of the observation Lipschitz constant `L`. -/
  L_pos : 0 < L
  /-- Positivity of the contraction factor `ρ`. -/
  ρ_pos : 0 < ρ
  /-- Strict contractivity `ρ < 1`. -/
  ρ_lt_one : ρ < 1
  /-- Equilibrium condition `f 0 0 0 = 0`. -/
  map_zero : f 0 0 0 = 0
  /-- Joint `L`-Lipschitz continuity of `g` on `ℝ^n × U`. -/
  lipschitz_output : ∀ x x', ∀ u ∈ U, ∀ u' ∈ U, ‖g x u - g x' u'‖ ≤ L * (‖x - x'‖ + ‖u - u'‖)
  /-- Oldest-argument `(C * ρ ^ (k + 1))`-Lipschitz contractivity of `(k + 1)`-step rollouts. -/
  contractive_iter :
    ∀ (k : ℕ) (x x' : EuclideanSpace ℝ (Fin n)) (u₀ u₀' : EuclideanSpace ℝ (Fin m)),
      u₀ ∈ U → u₀' ∈ U →
      ∀ (w₀ w₀' : EuclideanSpace ℝ (Fin d)) (uTail : Fin k → EuclideanSpace ℝ (Fin m)),
        (∀ j, uTail j ∈ U) → ∀ (wTail : Fin k → EuclideanSpace ℝ (Fin d)),
          ‖iterFromOldest f k x u₀ w₀ uTail wTail -
              iterFromOldest f k x' u₀' w₀' uTail wTail‖ ≤
            C * ρ ^ (k + 1) * (‖x - x'‖ + ‖u₀ - u₀'‖ + ‖w₀ - w₀'‖)

@[simp, grind =]
theorem isContractiveIOModel_iff {n m d r : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r)}
    {C L ρ : ℝ} :
    IsContractiveIOModel U f g C L ρ ↔
      0 ∈ U ∧ 0 < C ∧ 0 < L ∧ 0 < ρ ∧ ρ < 1 ∧ f 0 0 0 = 0 ∧
      (∀ x x', ∀ u ∈ U, ∀ u' ∈ U, ‖g x u - g x' u'‖ ≤ L * (‖x - x'‖ + ‖u - u'‖)) ∧
      (∀ (k : ℕ) (x x' : EuclideanSpace ℝ (Fin n)) (u₀ u₀' : EuclideanSpace ℝ (Fin m)),
        u₀ ∈ U → u₀' ∈ U →
        ∀ (w₀ w₀' : EuclideanSpace ℝ (Fin d)) (uTail : Fin k → EuclideanSpace ℝ (Fin m)),
          (∀ j, uTail j ∈ U) → ∀ (wTail : Fin k → EuclideanSpace ℝ (Fin d)),
            ‖iterFromOldest f k x u₀ w₀ uTail wTail -
                iterFromOldest f k x' u₀' w₀' uTail wTail‖ ≤
              C * ρ ^ (k + 1) * (‖x - x'‖ + ‖u₀ - u₀'‖ + ‖w₀ - w₀'‖)) := by
  constructor
  · rintro ⟨h0, hC, hL, hρ, hρ1, hf0, hg, hiter⟩
    exact ⟨h0, hC, hL, hρ, hρ1, hf0, hg, hiter⟩
  · rintro ⟨h0, hC, hL, hρ, hρ1, hf0, hg, hiter⟩
    exact ⟨h0, hC, hL, hρ, hρ1, hf0, hg, hiter⟩

section Methods
variable {n m d r : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r)}
  {C L ρ : ℝ}

/-- Positivity of `1 - ρ` under `IsContractiveIOModel`. -/
theorem IsContractiveIOModel.one_sub_ρ_pos (hM : IsContractiveIOModel U f g C L ρ) : 0 < 1 - ρ := by
  exact sub_pos.mpr hM.ρ_lt_one

/-- One-step Lipschitz contractivity `‖f x u w - f x' u' w'‖ ≤ C * ρ * (...)` derived from `k = 0`
of `IsContractiveIOModel.contractive_iter`. -/
theorem IsContractiveIOModel.norm_f_sub_le (hM : IsContractiveIOModel U f g C L ρ)
    (x x' : EuclideanSpace ℝ (Fin n)) {u u' : EuclideanSpace ℝ (Fin m)}
    (hu : u ∈ U) (hu' : u' ∈ U) (w w' : EuclideanSpace ℝ (Fin d)) :
    ‖f x u w - f x' u' w'‖ ≤ C * ρ * (‖x - x'‖ + ‖u - u'‖ + ‖w - w'‖) := by
  simpa using hM.contractive_iter 0 x x' u u' hu hu' w w' Fin.elim0 (fun j ↦ Fin.elim0 j) Fin.elim0

/-- Oldest-argument contractivity formulated directly on `iterStep f k` for `1 ≤ k`, whenever the
control and disturbance sequences agree on all indices `j.val ≠ 0`. -/
theorem IsContractiveIOModel.norm_iterStep_sub_le (hM : IsContractiveIOModel U f g C L ρ)
    {k : ℕ} (hk : 1 ≤ k) (x x' : EuclideanSpace ℝ (Fin n))
    {u u' : Fin k → EuclideanSpace ℝ (Fin m)} (hu : ∀ j, u j ∈ U) (hu' : ∀ j, u' j ∈ U)
    {w w' : Fin k → EuclideanSpace ℝ (Fin d)}
    (hu_tail : ∀ j : Fin k, j.val ≠ 0 → u j = u' j)
    (hw_tail : ∀ j : Fin k, j.val ≠ 0 → w j = w' j) :
    ‖iterStep f k x u w - iterStep f k x' u' w'‖ ≤
      C * ρ ^ k * (‖x - x'‖ + ‖u ⟨0, hk⟩ - u' ⟨0, hk⟩‖ + ‖w ⟨0, hk⟩ - w' ⟨0, hk⟩‖) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [iterStep_succ_eq_iterFromOldest, iterStep_succ_eq_iterFromOldest]
  have hTailU : Fin.tail u = Fin.tail u' := funext fun i ↦ hu_tail i.succ (Nat.succ_ne_zero i.val)
  have hTailW : Fin.tail w = Fin.tail w' := funext fun i ↦ hw_tail i.succ (Nat.succ_ne_zero i.val)
  rw [← hTailU, ← hTailW]
  exact hM.contractive_iter k' x x' (u 0) (u' 0) (hu 0) (hu' 0) (w 0) (w' 0)
    (Fin.tail u) (fun j ↦ hu j.succ) (Fin.tail w)

end Methods

/-- Equivalence between `IsContractiveIOModel` and the `1 ≤ k` `iterStep` formulation of
oldest-argument contractivity. -/
theorem isContractiveIOModel_iff_iterStep {n m d r : ℕ} (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    (C L ρ : ℝ) :
    IsContractiveIOModel U f g C L ρ ↔
      0 ∈ U ∧ 0 < C ∧ 0 < L ∧ 0 < ρ ∧ ρ < 1 ∧ f 0 0 0 = 0 ∧
      (∀ x x', ∀ u ∈ U, ∀ u' ∈ U, ‖g x u - g x' u'‖ ≤ L * (‖x - x'‖ + ‖u - u'‖)) ∧
      (∀ (k : ℕ) (hk : 1 ≤ k) (x x' : EuclideanSpace ℝ (Fin n))
          (u u' : Fin k → EuclideanSpace ℝ (Fin m)),
          (∀ j, u j ∈ U) → (∀ j, u' j ∈ U) → ∀ (w w' : Fin k → EuclideanSpace ℝ (Fin d)),
            (∀ j : Fin k, j.val ≠ 0 → u j = u' j) → (∀ j : Fin k, j.val ≠ 0 → w j = w' j) →
            ‖iterStep f k x u w - iterStep f k x' u' w'‖ ≤
              C * ρ ^ k * (‖x - x'‖ + ‖u ⟨0, hk⟩ - u' ⟨0, hk⟩‖ + ‖w ⟨0, hk⟩ - w' ⟨0, hk⟩‖)) := by
  refine ⟨fun hM ↦ ⟨hM.zero_mem, hM.C_pos, hM.L_pos, hM.ρ_pos, hM.ρ_lt_one, hM.map_zero,
      hM.lipschitz_output, fun k hk x x' u u' hu hu' w w' huT hwT ↦
        hM.norm_iterStep_sub_le hk x x' hu hu' huT hwT⟩, ?_⟩
  rintro ⟨h0, hC, hL, hρ, hρ1, hf0, hgL, hIter⟩
  refine ⟨h0, hC, hL, hρ, hρ1, hf0, hgL, fun k x x' u₀ u₀' hu₀ hu₀' w₀ w₀' uTail huTail wTail ↦ ?_⟩
  simpa [iterFromOldest_def] using hIter (k + 1) (Nat.succ_pos k) x x'
    (Fin.cons u₀ uTail) (Fin.cons u₀' uTail) (Fin.cases hu₀ huTail) (Fin.cases hu₀' huTail)
    (Fin.cons w₀ wTail) (Fin.cons w₀' wTail)
    (fun j hj ↦ by cases j using Fin.cases with | zero => exact absurd rfl hj | succ _ => simp)
    (fun j hj ↦ by cases j using Fin.cases with | zero => exact absurd rfl hj | succ _ => simp)

end ContractiveIOModel

/-! ### 3. Concrete linear and neural-network instantiations -/

section ConcreteInstantiations

/-- Unbounded odd `1`-Lipschitz activation `signedLogAct z = sgn(z) * log(|z| + 1)` defined
piecewise without totalized nonpositive logarithms. -/
noncomputable def signedLogAct (z : ℝ) : ℝ :=
  if 0 ≤ z then Real.log (z + 1) else -Real.log (-z + 1)

/-- Definitional unfolding of `signedLogAct`. -/
theorem signedLogAct_def (z : ℝ) :
    signedLogAct z = if 0 ≤ z then Real.log (z + 1) else -Real.log (-z + 1) := by
  rfl

/-- Nonnegative branch evaluation of `signedLogAct`. -/
theorem signedLogAct_of_nonneg {z : ℝ} (hz : 0 ≤ z) : signedLogAct z = Real.log (z + 1) := by
  rw [signedLogAct_def]; exact ite_eq_left hz

/-- Negative branch evaluation of `signedLogAct`. -/
theorem signedLogAct_of_neg {z : ℝ} (hz : z < 0) : signedLogAct z = -Real.log (-z + 1) := by
  rw [signedLogAct_def]; exact ite_eq_right (not_le.mpr hz)

@[simp, grind =]
lemma signedLogAct_zero : signedLogAct 0 = 0 := by
  simp [signedLogAct_def]

/-- Oddness of `signedLogAct`: `signedLogAct (-z) = -signedLogAct z`. -/
@[simp, grind =]
lemma signedLogAct_neg (z : ℝ) : signedLogAct (-z) = -signedLogAct z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [signedLogAct_of_nonneg (by linarith), signedLogAct_of_neg hz, neg_neg]
  · simp
  · rw [signedLogAct_of_neg (by linarith), signedLogAct_of_nonneg hz.le, neg_neg]

/-- Representation of `signedLogAct` as `Real.sign z * Real.log (|z| + 1)` with strictly positive
logarithm argument `|z| + 1 ≥ 1 > 0`. -/
theorem signedLogAct_eq_sign_mul_log (z : ℝ) :
    signedLogAct z = Real.sign z * Real.log (|z| + 1) := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [signedLogAct_of_neg hz, Real.sign_of_neg hz, abs_of_neg hz]; ring
  · simp
  · rw [signedLogAct_of_nonneg hz.le, Real.sign_of_pos hz, abs_of_pos hz, one_mul]

private lemma signedLogAct_sub_le_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |signedLogAct b - signedLogAct a| ≤ b - a := by
  rw [signedLogAct_of_nonneg (ha.trans hab), signedLogAct_of_nonneg ha]
  have ha1 : 0 < a + 1 := by linarith
  have hb1 : 0 < b + 1 := by linarith
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha1 (by linarith))),
    ← Real.log_div hb1.ne' ha1.ne']
  have h1 : (b + 1) / (a + 1) - 1 = (b - a) / (a + 1) := by field_simp [ha1.ne']; ring
  exact (Real.log_le_sub_one_of_pos (div_pos hb1 ha1)).trans
    (h1 ▸ div_le_self (by linarith) (by linarith))

/-- Global `1`-Lipschitz continuity of `signedLogAct` on `ℝ`. -/
theorem lipschitzWith_signedLogAct : LipschitzWith 1 signedLogAct := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this y x (le_of_not_ge hxy)
  rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
  rcases le_or_gt 0 x with hx | hx
  · exact signedLogAct_sub_le_of_nonneg hx hxy
  · rcases le_or_gt 0 y with hy | hy
    · rw [signedLogAct_of_nonneg hy, signedLogAct_of_neg hx, sub_neg_eq_add,
        abs_of_nonneg (add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith)))]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < y + 1),
        Real.log_le_sub_one_of_pos (by linarith : 0 < -x + 1)]
    · have h := signedLogAct_sub_le_of_nonneg (by linarith : 0 ≤ -y) (by linarith : -y ≤ -x)
      rw [signedLogAct_neg, signedLogAct_neg] at h
      rwa [show -signedLogAct x - -signedLogAct y = signedLogAct y - signedLogAct x by ring,
        show -x - -y = y - x by ring] at h

private lemma lipschitzWith_tanh : LipschitzWith 1 Real.tanh := by
  have hfun : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  have hderiv : ∀ x : ℝ, HasDerivAt Real.tanh ((Real.cosh x) ^ 2)⁻¹ x := fun x ↦ by
    rw [hfun]
    convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne' using 1
    have hsq := Real.cosh_sq_sub_sinh_sq x; field_simp [(Real.cosh_pos x).ne']; linarith
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hderiv x).differentiableAt) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, (hderiv x).deriv, Real.norm_eq_abs]
  have hcosh1 : 1 ≤ (Real.cosh x) ^ 2 := by nlinarith [Real.one_le_cosh x]
  rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hcosh1))]
  exact inv_le_one_of_one_le₀ hcosh1

section MatrixModels
variable {n m r : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}

private lemma linearReadout_lipschitz (Cg : Matrix (Fin r) (Fin n) ℝ)
    (Dg : Matrix (Fin r) (Fin m) ℝ) (x x' : EuclideanSpace ℝ (Fin n))
    (u u' : EuclideanSpace ℝ (Fin m)) :
    ‖(Cg.toEuclideanLin x + Dg.toEuclideanLin u) -
        (Cg.toEuclideanLin x' + Dg.toEuclideanLin u')‖ ≤
      max 1 (max ‖Cg.toEuclideanLin.toContinuousLinearMap‖
                 ‖Dg.toEuclideanLin.toContinuousLinearMap‖) * (‖x - x'‖ + ‖u - u'‖) := by
  set L := max 1 (max ‖Cg.toEuclideanLin.toContinuousLinearMap‖
                      ‖Dg.toEuclideanLin.toContinuousLinearMap‖)
  have hC : ‖Cg.toEuclideanLin.toContinuousLinearMap‖ ≤ L :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hD : ‖Dg.toEuclideanLin.toContinuousLinearMap‖ ≤ L :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hsub : (Cg.toEuclideanLin x + Dg.toEuclideanLin u) -
      (Cg.toEuclideanLin x' + Dg.toEuclideanLin u') =
      Cg.toEuclideanLin.toContinuousLinearMap (x - x') +
        Dg.toEuclideanLin.toContinuousLinearMap (u - u') := by
    simp only [LinearMap.coe_toContinuousLinearMap', map_sub]; abel
  rw [hsub]
  exact (norm_add_le _ _).trans <|
    (add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)).trans <|
      (add_le_add (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hD (norm_nonneg _))).trans_eq (by ring)

private lemma linear_iterStep_sub (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (k : ℕ) (z z' : EuclideanSpace ℝ (Fin n))
    (uTail : Fin k → EuclideanSpace ℝ (Fin m)) (wTail : Fin k → EuclideanSpace ℝ (Fin n)) :
    iterStep (fun x u w ↦ A.toEuclideanLin x + B.toEuclideanLin u + w) k z uTail wTail -
      iterStep (fun x u w ↦ A.toEuclideanLin x + B.toEuclideanLin u + w) k z' uTail wTail =
      (A ^ k).toEuclideanLin (z - z') := by
  induction k generalizing z z' with
  | zero => simp [Matrix.toLpLin_one]
  | succ k ih =>
    rw [iterStep_succ, iterStep_succ, ih]
    have hdiff : (A.toEuclideanLin z + B.toEuclideanLin (uTail 0) + wTail 0) -
        (A.toEuclideanLin z' + B.toEuclideanLin (uTail 0) + wTail 0) =
        A.toEuclideanLin (z - z') := by rw [map_sub]; abel
    rw [hdiff, pow_succ, Matrix.toLpLin_mul_same]; rfl

/-- Linear time-invariant systems `f x u w = A x + B u + w` and `g x u = Cg x + Dg u` satisfy
`IsContractiveIOModel` whenever matrix powers satisfy a Gelfand-type operator-norm bound
`‖(A ^ k).toEuclideanLin.toContinuousLinearMap‖ ≤ c * ρ ^ k` with `0 < c` and `0 < ρ < 1`. -/
theorem isContractiveIOModel_linear (h0 : 0 ∈ U) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Cg : Matrix (Fin r) (Fin n) ℝ)
    (Dg : Matrix (Fin r) (Fin m) ℝ) {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hA : ∀ k : ℕ, ‖(A ^ k).toEuclideanLin.toContinuousLinearMap‖ ≤ c * ρ ^ k) :
    IsContractiveIOModel U
      (fun x u w ↦ A.toEuclideanLin x + B.toEuclideanLin u + w)
      (fun x u ↦ Cg.toEuclideanLin x + Dg.toEuclideanLin u)
      (c * max 1 ‖B.toEuclideanLin.toContinuousLinearMap‖ / ρ)
      (max 1 (max ‖Cg.toEuclideanLin.toContinuousLinearMap‖
                  ‖Dg.toEuclideanLin.toContinuousLinearMap‖)) ρ := by
  refine ⟨h0, div_pos (mul_pos hc (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) hρ,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), hρ, hρ1, by simp,
    fun x x' u _ u' _ ↦ linearReadout_lipschitz Cg Dg x x' u u',
    fun k x x' u₀ u₀' _ _ w₀ w₀' uTail _ wTail ↦ ?_⟩
  rw [iterFromOldest_apply, iterFromOldest_apply, linear_iterStep_sub]
  have hstep0 : (A.toEuclideanLin x + B.toEuclideanLin u₀ + w₀) -
      (A.toEuclideanLin x' + B.toEuclideanLin u₀' + w₀') =
      A.toEuclideanLin (x - x') + B.toEuclideanLin (u₀ - u₀') + (w₀ - w₀') := by
    simp only [map_sub]; abel
  rw [hstep0, map_add, map_add,
    show (A ^ k).toEuclideanLin (A.toEuclideanLin (x - x')) =
      (A ^ (k + 1)).toEuclideanLin (x - x') by rw [pow_succ, Matrix.toLpLin_mul_same]; rfl]
  set mB := max 1 ‖B.toEuclideanLin.toContinuousLinearMap‖
  have hmB1 : 1 ≤ mB := le_max_left _ _
  have hmBB : ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ mB := le_max_right _ _
  have hcρk : 0 ≤ c * ρ ^ k := mul_nonneg hc.le (pow_nonneg hρ.le k)
  have hterm1 : ‖(A ^ (k + 1)).toEuclideanLin (x - x')‖ ≤ c * mB * ρ ^ k * ‖x - x'‖ := by
    have h1 : c * ρ ^ (k + 1) ≤ c * mB * ρ ^ k := by
      rw [pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hρ1.le.trans hmB1) hcρk).trans_eq (by ring)
    exact (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul_of_nonneg_right (hA (k + 1)) (norm_nonneg _)).trans <|
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hterm2 : ‖(A ^ k).toEuclideanLin (B.toEuclideanLin (u₀ - u₀'))‖ ≤
      c * mB * ρ ^ k * ‖u₀ - u₀'‖ := by
    have h2 := (mul_le_mul_of_nonneg_left hmBB hcρk).trans_eq
      (show (c * ρ ^ k) * mB = c * mB * ρ ^ k by ring)
    have hAB := (A ^ k).toEuclideanLin.toContinuousLinearMap.le_opNorm
      (B.toEuclideanLin.toContinuousLinearMap (u₀ - u₀'))
    have hBu := B.toEuclideanLin.toContinuousLinearMap.le_opNorm (u₀ - u₀')
    exact hAB.trans <| (mul_le_mul (hA k) hBu (norm_nonneg _) hcρk).trans <|
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans_eq' (by ring)
  have hterm3 : ‖(A ^ k).toEuclideanLin (w₀ - w₀')‖ ≤ c * mB * ρ ^ k * ‖w₀ - w₀'‖ := by
    have h3 : c * ρ ^ k ≤ c * mB * ρ ^ k := (mul_one (c * ρ ^ k)).symm.trans_le
      ((mul_le_mul_of_nonneg_left hmB1 hcρk).trans_eq (by ring))
    exact (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul_of_nonneg_right (hA k) (norm_nonneg _)).trans <|
        mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  rw [show c * mB / ρ * ρ ^ (k + 1) = c * mB * ρ ^ k by rw [pow_succ]; field_simp [hρ.ne']]
  exact (norm_add_le _ _).trans <| (add_le_add (norm_add_le _ _) le_rfl).trans <|
    (add_le_add (add_le_add hterm1 hterm2) hterm3).trans_eq (by ring)

private lemma norm_coordActivation_sub_le {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ)
    (z z' : EuclideanSpace ℝ (Fin n)) :
    ‖(WithLp.toLp 2 (fun i ↦ σ (z.ofLp i)) : EuclideanSpace ℝ (Fin n)) -
        WithLp.toLp 2 (fun i ↦ σ (z'.ofLp i))‖ ≤ ‖z - z'‖ := by
  have hsq : ‖(WithLp.toLp 2 (fun i ↦ σ (z.ofLp i)) : EuclideanSpace ℝ (Fin n)) -
      WithLp.toLp 2 (fun i ↦ σ (z'.ofLp i))‖ ^ 2 ≤ ‖z - z'‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := hσ.dist_le_mul (z.ofLp i) (z'.ofLp i)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hi
    exact pow_le_pow_left₀ (norm_nonneg _) hi 2
  nlinarith [norm_nonneg ((WithLp.toLp 2 (fun i ↦ σ (z.ofLp i)) : EuclideanSpace ℝ (Fin n)) -
      WithLp.toLp 2 (fun i ↦ σ (z'.ofLp i))), norm_nonneg (z - z')]

/-- Nonlinear recurrent neural-network dynamics
`f x u w = WithLp.toLp 2 (fun i ↦ σ ((A x + B u + w)_i))` with linear readout
`g x u = Cg x + Dg u` satisfy `IsContractiveIOModel` for every `1`-Lipschitz activation
`σ : ℝ → ℝ` with `σ 0 = 0` whenever `‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ ρ < 1`. -/
theorem isContractiveIOModel_activation (h0 : 0 ∈ U) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Cg : Matrix (Fin r) (Fin n) ℝ)
    (Dg : Matrix (Fin r) (Fin m) ℝ) {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ) (hσ0 : σ 0 = 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hA : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ ρ) :
    IsContractiveIOModel U
      (fun x u w ↦
        WithLp.toLp 2 (fun i ↦ σ ((A.toEuclideanLin x + B.toEuclideanLin u + w).ofLp i)))
      (fun x u ↦ Cg.toEuclideanLin x + Dg.toEuclideanLin u)
      (max 1 ‖B.toEuclideanLin.toContinuousLinearMap‖ / ρ)
      (max 1 (max ‖Cg.toEuclideanLin.toContinuousLinearMap‖
                  ‖Dg.toEuclideanLin.toContinuousLinearMap‖)) ρ := by
  let fAct : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x u w ↦ WithLp.toLp 2 (fun i ↦ σ ((A.toEuclideanLin x + B.toEuclideanLin u + w).ofLp i))
  have hTail : ∀ (k : ℕ) (z z' : EuclideanSpace ℝ (Fin n))
      (uTail : Fin k → EuclideanSpace ℝ (Fin m)) (wTail : Fin k → EuclideanSpace ℝ (Fin n)),
      ‖iterStep fAct k z uTail wTail - iterStep fAct k z' uTail wTail‖ ≤ ρ ^ k * ‖z - z'‖ := by
    intro k; induction k with
    | zero => intro z z' _ _; simp
    | succ k ih =>
      intro z z' uTail wTail; rw [iterStep_succ, iterStep_succ]
      have h1 : ‖fAct z (uTail 0) (wTail 0) - fAct z' (uTail 0) (wTail 0)‖ ≤ ρ * ‖z - z'‖ := by
        have hact := norm_coordActivation_sub_le hσ
          (A.toEuclideanLin z + B.toEuclideanLin (uTail 0) + wTail 0)
          (A.toEuclideanLin z' + B.toEuclideanLin (uTail 0) + wTail 0)
        rw [show (A.toEuclideanLin z + B.toEuclideanLin (uTail 0) + wTail 0) -
            (A.toEuclideanLin z' + B.toEuclideanLin (uTail 0) + wTail 0) =
            A.toEuclideanLin.toContinuousLinearMap (z - z') by
          simp only [LinearMap.coe_toContinuousLinearMap', map_sub]; abel] at hact
        exact hact.trans <| (ContinuousLinearMap.le_opNorm _ _).trans <|
          mul_le_mul_of_nonneg_right hA (norm_nonneg _)
      exact (ih _ _ _ _).trans <|
        (mul_le_mul_of_nonneg_left h1 (pow_nonneg hρ.le k)).trans_eq (by rw [pow_succ]; ring)
  refine ⟨h0, div_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hρ,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), hρ, hρ1, by ext i; simp [hσ0],
    fun x x' u _ u' _ ↦ linearReadout_lipschitz Cg Dg x x' u u',
    fun k x x' u₀ u₀' _ _ w₀ w₀' uTail _ wTail ↦ ?_⟩
  rw [iterFromOldest_apply, iterFromOldest_apply]
  set mB := max 1 ‖B.toEuclideanLin.toContinuousLinearMap‖
  have hmB1 : 1 ≤ mB := le_max_left _ _
  have hmBB : ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ mB := le_max_right _ _
  have h0_step : ‖fAct x u₀ w₀ - fAct x' u₀' w₀'‖ ≤
      mB * (‖x - x'‖ + ‖u₀ - u₀'‖ + ‖w₀ - w₀'‖) := by
    have hact := norm_coordActivation_sub_le hσ
      (A.toEuclideanLin x + B.toEuclideanLin u₀ + w₀)
      (A.toEuclideanLin x' + B.toEuclideanLin u₀' + w₀')
    rw [show (A.toEuclideanLin x + B.toEuclideanLin u₀ + w₀) -
        (A.toEuclideanLin x' + B.toEuclideanLin u₀' + w₀') =
        A.toEuclideanLin.toContinuousLinearMap (x - x') +
          B.toEuclideanLin.toContinuousLinearMap (u₀ - u₀') + (w₀ - w₀') by
      simp only [LinearMap.coe_toContinuousLinearMap', map_sub]; abel] at hact
    have htri : ‖A.toEuclideanLin.toContinuousLinearMap (x - x') +
        B.toEuclideanLin.toContinuousLinearMap (u₀ - u₀') + (w₀ - w₀')‖ ≤
        ρ * ‖x - x'‖ + mB * ‖u₀ - u₀'‖ + 1 * ‖w₀ - w₀'‖ := by
      refine (norm_add_le _ _).trans <| (add_le_add (norm_add_le _ _) le_rfl).trans ?_
      refine (add_le_add (add_le_add (ContinuousLinearMap.le_opNorm _ _)
        (ContinuousLinearMap.le_opNorm _ _)) le_rfl).trans ?_
      linarith [mul_le_mul_of_nonneg_right hA (norm_nonneg (x - x')),
        mul_le_mul_of_nonneg_right hmBB (norm_nonneg (u₀ - u₀'))]
    exact hact.trans (htri.trans (by
      have := hρ1.le.trans hmB1; nlinarith [norm_nonneg (x - x'), norm_nonneg (w₀ - w₀')]))
  rw [show mB / ρ * ρ ^ (k + 1) = mB * ρ ^ k by rw [pow_succ]; field_simp [hρ.ne']]
  exact (hTail k _ _ uTail wTail).trans <|
    (mul_le_mul_of_nonneg_left h0_step (pow_nonneg hρ.le k)).trans_eq (by ring)

/-- Specialization of `isContractiveIOModel_linear` when `A` is directly contractive in Euclidean
operator norm (`‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ ρ` with `0 < ρ < 1`). -/
theorem isContractiveIOModel_linear_of_norm_le (h0 : 0 ∈ U) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Cg : Matrix (Fin r) (Fin n) ℝ)
    (Dg : Matrix (Fin r) (Fin m) ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hA : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ ρ) :
    IsContractiveIOModel U (fun x u w ↦ A.toEuclideanLin x + B.toEuclideanLin u + w)
      (fun x u ↦ Cg.toEuclideanLin x + Dg.toEuclideanLin u)
      (max 1 ‖B.toEuclideanLin.toContinuousLinearMap‖ / ρ)
      (max 1 (max ‖Cg.toEuclideanLin.toContinuousLinearMap‖
                  ‖Dg.toEuclideanLin.toContinuousLinearMap‖)) ρ := by
  exact isContractiveIOModel_activation h0 A B Cg Dg LipschitzWith.id rfl hρ hρ1 hA

/-- Concrete instantiation of `IsContractiveIOModel` for bounded `Real.tanh` recurrent
neural-network dynamics `x_{t+1} = tanh(A x_t + B u_t + w_t)` with linear readout. -/
theorem isContractiveIOModel_tanh (h0 : 0 ∈ U) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Cg : Matrix (Fin r) (Fin n) ℝ)
    (Dg : Matrix (Fin r) (Fin m) ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hA : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ ρ) :
    IsContractiveIOModel U
      (fun x u w ↦
        WithLp.toLp 2 (fun i ↦ Real.tanh ((A.toEuclideanLin x + B.toEuclideanLin u + w).ofLp i)))
      (fun x u ↦ Cg.toEuclideanLin x + Dg.toEuclideanLin u)
      (max 1 ‖B.toEuclideanLin.toContinuousLinearMap‖ / ρ)
      (max 1 (max ‖Cg.toEuclideanLin.toContinuousLinearMap‖
                  ‖Dg.toEuclideanLin.toContinuousLinearMap‖)) ρ := by
  exact isContractiveIOModel_activation h0 A B Cg Dg lipschitzWith_tanh Real.tanh_zero hρ hρ1 hA

/-- Concrete instantiation of `IsContractiveIOModel` for unbounded `signedLogAct` recurrent
neural-network dynamics `x_{t+1} = sgn(z) * log(|z| + 1)` with linear readout. -/
theorem isContractiveIOModel_signedLogAct (h0 : 0 ∈ U) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Cg : Matrix (Fin r) (Fin n) ℝ)
    (Dg : Matrix (Fin r) (Fin m) ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hA : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ ρ) :
    IsContractiveIOModel U
      (fun x u w ↦ WithLp.toLp 2
        (fun i ↦ signedLogAct ((A.toEuclideanLin x + B.toEuclideanLin u + w).ofLp i)))
      (fun x u ↦ Cg.toEuclideanLin x + Dg.toEuclideanLin u)
      (max 1 ‖B.toEuclideanLin.toContinuousLinearMap‖ / ρ)
      (max 1 (max ‖Cg.toEuclideanLin.toContinuousLinearMap‖
                  ‖Dg.toEuclideanLin.toContinuousLinearMap‖)) ρ := by
  exact isContractiveIOModel_activation h0 A B Cg Dg lipschitzWith_signedLogAct signedLogAct_zero
    hρ hρ1 hA

end MatrixModels
end ConcreteInstantiations

end Papers.arxiv_2505_11688
