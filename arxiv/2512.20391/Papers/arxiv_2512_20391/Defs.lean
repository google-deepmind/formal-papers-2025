module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Schildbach,
   "Contingency Model-based Control (CMC) for Communicationless Cooperative
   Collision Avoidance in Robot Swarms", arXiv:2512.20391 (v1),
   https://arxiv.org/abs/2512.20391. Original paper copyright (c) 2025
   Georg Schildbach, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Cooperative Swarm Control Problem: State Space, Double-Integrator Dynamics, and Separation

Foundational carriers and kinematic identities for Contingency Model-based Control (CMC) of
autonomous robot swarms in Euclidean space $\mathbb{R}^d$, proved under standard Lean axioms:

1. **Block state vector and coordinate projections**: the $2d$-dimensional block state
   `cmcStateVec` stacking position and velocity in `EuclideanSpace ℝ (Fin d)`, coordinate
   projections `cmcPos` and `cmcVel`, velocity extraction matrix `doubleIntegratorVelProj`, and
   position linear functional `cmcPosLinearForm`.
2. **Discrete-time double-integrator dynamics**: state-transition matrix `doubleIntegratorA` and
   input matrix `doubleIntegratorB`, closed-form matrix powers `doubleIntegratorA_pow`, one-step
   kinematic update `doubleIntegrator_step`, and trajectory rollout `doubleIntegratorRollout` (built
   on `Matrix.controlTrajectory`) with causality, time-shift, and variation-of-constants formulas.
3. **Spherical robot separation**: pairwise separation predicate `IsCollisionFreePair`, equivalence
   with open-ball disjointness `disjoint_ball_iff_isCollisionFreePair`, and swarm-wide pairwise
   separation `IsSwarmCollisionFree`.

## Main declarations

- `Papers.arxiv_2512_20391.cmcStateVec`, `Papers.arxiv_2512_20391.cmcPos`,
  `Papers.arxiv_2512_20391.cmcVel`, `Papers.arxiv_2512_20391.doubleIntegratorVelProj`,
  `Papers.arxiv_2512_20391.cmcPosLinearForm`.
- `Papers.arxiv_2512_20391.doubleIntegratorA`, `Papers.arxiv_2512_20391.doubleIntegratorB`,
  `Papers.arxiv_2512_20391.doubleIntegratorA_pow`,
  `Papers.arxiv_2512_20391.doubleIntegrator_step`,
  `Papers.arxiv_2512_20391.doubleIntegratorRollout`,
  `Papers.arxiv_2512_20391.doubleIntegratorRollout_eq_pow_add_sum`.
- `Papers.arxiv_2512_20391.IsCollisionFreePair`,
  `Papers.arxiv_2512_20391.disjoint_ball_iff_isCollisionFreePair`,
  `Papers.arxiv_2512_20391.IsSwarmCollisionFree`.

## Source correspondence

In `MultiAgentMPC_vf.tex` (`arXiv:2512.20391v1`):
- Section III (`MultiAgentMPC_vf.tex:242-328`) and Eq. (26i)–(26j) (`MultiAgentMPC_vf.tex:646-659`):
  `cmcStateVec`, `cmcPos`, `cmcVel`, `doubleIntegratorVelProj`, `cmcPosLinearForm`,
  `dotProduct_sumElim_zero_eq_inner_cmcPos`, `norm_toLp_doubleIntegratorVelProj_mulVec`.
- Eq. (1) (`MultiAgentMPC_vf.tex:245-247`) and Eq. (18) (`MultiAgentMPC_vf.tex:456-458`):
  `doubleIntegratorA`, `doubleIntegratorB`, `doubleIntegratorA_pow`, `doubleIntegrator_step`,
  `doubleIntegratorRollout`, `doubleIntegratorRollout_eq_pow_add_sum`.
- Assumption 2 (`MultiAgentMPC_vf.tex:302-304`) and Assumption 3 (`MultiAgentMPC_vf.tex:319-321`):
  `IsCollisionFreePair`, `disjoint_ball_iff_isCollisionFreePair`, `IsSwarmCollisionFree`,
  `pairwise_disjoint_ball_iff_isSwarmCollisionFree`.
-/

public section

namespace Papers.arxiv_2512_20391

open Matrix

/-! ### Block state vector, coordinate projections, and extraction operators -/

section StateVector

/-- Block state vector $\mathbf{s} = [\mathbf{p}^\top, \mathbf{v}^\top]^\top \in \mathbb{R}^{2d}$
stacking position $\mathbf{p}$ and velocity $\mathbf{v}$ in `EuclideanSpace ℝ (Fin d)`. -/
@[nolint defsWithUnderscore]
def cmcStateVec {d : ℕ} (p v : EuclideanSpace ℝ (Fin d)) : Fin d ⊕ Fin d → ℝ :=
  Sum.elim p v

theorem cmcStateVec_def {d : ℕ} (p v : EuclideanSpace ℝ (Fin d)) :
    cmcStateVec p v = Sum.elim p v := by rfl

@[simp, grind =]
lemma cmcStateVec_inl {d : ℕ} (p v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    cmcStateVec p v (Sum.inl i) = p i := by rfl

@[simp, grind =]
lemma cmcStateVec_inr {d : ℕ} (p v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    cmcStateVec p v (Sum.inr i) = v i := by rfl

/-- Position component $\mathbf{p} \in \mathbb{R}^d$ extracted from a block state vector
$\mathbf{s} \in \mathbb{R}^{2d}$. -/
@[nolint defsWithUnderscore]
def cmcPos {d : ℕ} (s : Fin d ⊕ Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (s ∘ Sum.inl)

theorem cmcPos_def {d : ℕ} (s : Fin d ⊕ Fin d → ℝ) :
    cmcPos s = WithLp.toLp 2 (s ∘ Sum.inl) := by rfl

@[simp, grind =]
lemma cmcPos_apply {d : ℕ} (s : Fin d ⊕ Fin d → ℝ) (i : Fin d) :
    cmcPos s i = s (Sum.inl i) := by rfl

/-- Velocity component $\mathbf{v} \in \mathbb{R}^d$ extracted from a block state vector
$\mathbf{s} \in \mathbb{R}^{2d}$. -/
@[nolint defsWithUnderscore]
def cmcVel {d : ℕ} (s : Fin d ⊕ Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (s ∘ Sum.inr)

theorem cmcVel_def {d : ℕ} (s : Fin d ⊕ Fin d → ℝ) :
    cmcVel s = WithLp.toLp 2 (s ∘ Sum.inr) := by rfl

@[simp, grind =]
lemma cmcVel_apply {d : ℕ} (s : Fin d ⊕ Fin d → ℝ) (i : Fin d) :
    cmcVel s i = s (Sum.inr i) := by rfl

@[simp, grind =]
lemma cmcPos_cmcStateVec {d : ℕ} (p v : EuclideanSpace ℝ (Fin d)) :
    cmcPos (cmcStateVec p v) = p := by
  ext i; rfl

@[simp, grind =]
lemma cmcVel_cmcStateVec {d : ℕ} (p v : EuclideanSpace ℝ (Fin d)) :
    cmcVel (cmcStateVec p v) = v := by
  ext i; rfl

@[simp, grind =]
lemma cmcStateVec_cmcPos_cmcVel {d : ℕ} (s : Fin d ⊕ Fin d → ℝ) :
    cmcStateVec (cmcPos s) (cmcVel s) = s := by
  ext (i | i) <;> rfl

@[simp, grind =]
lemma cmcStateVec_zero {d : ℕ} :
    cmcStateVec (0 : EuclideanSpace ℝ (Fin d)) 0 = 0 := by
  ext (i | i) <;> rfl

@[simp, grind =]
lemma cmcStateVec_add {d : ℕ} (p₁ v₁ p₂ v₂ : EuclideanSpace ℝ (Fin d)) :
    cmcStateVec (p₁ + p₂) (v₁ + v₂) = cmcStateVec p₁ v₁ + cmcStateVec p₂ v₂ := by
  ext (i | i) <;> rfl

@[simp, grind =]
lemma cmcStateVec_smul {d : ℕ} (c : ℝ) (p v : EuclideanSpace ℝ (Fin d)) :
    cmcStateVec (c • p) (c • v) = c • cmcStateVec p v := by
  ext (i | i) <;> rfl

@[simp, grind =]
lemma cmcPos_zero {d : ℕ} :
    cmcPos (0 : Fin d ⊕ Fin d → ℝ) = 0 := by
  ext i; rfl

@[simp, grind =]
lemma cmcPos_add {d : ℕ} (s₁ s₂ : Fin d ⊕ Fin d → ℝ) :
    cmcPos (s₁ + s₂) = cmcPos s₁ + cmcPos s₂ := by
  ext i; rfl

@[simp, grind =]
lemma cmcPos_smul {d : ℕ} (c : ℝ) (s : Fin d ⊕ Fin d → ℝ) :
    cmcPos (c • s) = c • cmcPos s := by
  ext i; rfl

@[simp, grind =]
lemma cmcVel_zero {d : ℕ} :
    cmcVel (0 : Fin d ⊕ Fin d → ℝ) = 0 := by
  ext i; rfl

@[simp, grind =]
lemma cmcVel_add {d : ℕ} (s₁ s₂ : Fin d ⊕ Fin d → ℝ) :
    cmcVel (s₁ + s₂) = cmcVel s₁ + cmcVel s₂ := by
  ext i; rfl

@[simp, grind =]
lemma cmcVel_smul {d : ℕ} (c : ℝ) (s : Fin d ⊕ Fin d → ℝ) :
    cmcVel (c • s) = c • cmcVel s := by
  ext i; rfl

/-- Continuity of the position projection `cmcPos` on $\mathbb{R}^{2d}$. -/
theorem continuous_cmcPos {d : ℕ} :
    Continuous (cmcPos : (Fin d ⊕ Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_apply (Sum.inl i))

/-- Continuity of the velocity projection `cmcVel` on $\mathbb{R}^{2d}$. -/
theorem continuous_cmcVel {d : ℕ} :
    Continuous (cmcVel : (Fin d ⊕ Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_apply (Sum.inr i))

/-- Block matrix $\mathrm{diag}(0_d, I_d) \in \mathbb{R}^{2d \times 2d}$ projecting a block state
onto its velocity subvector. -/
@[nolint defsWithUnderscore]
def doubleIntegratorVelProj (d : ℕ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 0 0 0 1

theorem doubleIntegratorVelProj_def (d : ℕ) :
    doubleIntegratorVelProj d = Matrix.fromBlocks 0 0 0 1 := by rfl

/-- Multiplying `doubleIntegratorVelProj` by a block state zeros out position and retains
velocity. -/
@[simp, grind =]
theorem doubleIntegratorVelProj_mulVec_cmcStateVec {d : ℕ} (p v : EuclideanSpace ℝ (Fin d)) :
    doubleIntegratorVelProj d *ᵥ cmcStateVec p v = cmcStateVec 0 v := by
  rw [doubleIntegratorVelProj_def, cmcStateVec_def, cmcStateVec_def, Matrix.fromBlocks_mulVec]
  ext (i | i) <;> simp

/-- Action of `doubleIntegratorVelProj` on an arbitrary block state vector `s`. -/
theorem doubleIntegratorVelProj_mulVec {d : ℕ} (s : Fin d ⊕ Fin d → ℝ) :
    doubleIntegratorVelProj d *ᵥ s = cmcStateVec 0 (cmcVel s) := by
  conv_lhs => rw [← cmcStateVec_cmcPos_cmcVel s]
  exact doubleIntegratorVelProj_mulVec_cmcStateVec (cmcPos s) (cmcVel s)

/-- Euclidean $L^2$ norm of the velocity-projected state vector equals the Euclidean norm of
`cmcVel s`. -/
@[simp, grind =]
theorem norm_toLp_doubleIntegratorVelProj_mulVec {d : ℕ} (s : Fin d ⊕ Fin d → ℝ) :
    ‖WithLp.toLp 2 (doubleIntegratorVelProj d *ᵥ s)‖ = ‖cmcVel s‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, doubleIntegratorVelProj_mulVec]
  simp

/-- Linear functional $\mathbf{s} \mapsto \langle \mathbf{g}, \mathbf{p} \rangle$ extracting the
inner product of $\mathbf{g} \in \mathbb{R}^d$ with the position block of $\mathbf{s}$. -/
@[nolint defsWithUnderscore]
noncomputable def cmcPosLinearForm {d : ℕ} (g : EuclideanSpace ℝ (Fin d))
    (s : Fin d ⊕ Fin d → ℝ) : ℝ :=
  inner ℝ g (cmcPos s)

theorem cmcPosLinearForm_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) (s : Fin d ⊕ Fin d → ℝ) :
    cmcPosLinearForm g s = inner ℝ g (cmcPos s) := by rfl

@[simp, grind =]
lemma cmcPosLinearForm_cmcStateVec {d : ℕ} (g p v : EuclideanSpace ℝ (Fin d)) :
    cmcPosLinearForm g (cmcStateVec p v) = inner ℝ g p := by
  simp [cmcPosLinearForm_def]

/-- Dot-product representation $[\mathbf{g}^\top \; 0] \mathbf{s} = \langle \mathbf{g},
\mathbf{p} \rangle$ of the position extraction functional. -/
theorem dotProduct_sumElim_zero_eq_inner_cmcPos {d : ℕ} (g : EuclideanSpace ℝ (Fin d))
    (s : Fin d ⊕ Fin d → ℝ) :
    Sum.elim (g : Fin d → ℝ) 0 ⬝ᵥ s = inner ℝ g (cmcPos s) := by
  rw [dotProduct, Fintype.sum_sum_type, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp [mul_comm]

end StateVector

/-! ### Double-integrator system matrices and discrete-time rollout -/

section DoubleIntegrator

/-- Discrete-time double-integrator state-transition matrix
$\mathbf{A}(\Delta t) = \begin{bmatrix} I_d & \Delta t\, I_d \\ 0_d & I_d \end{bmatrix} \in
\mathbb{R}^{2d \times 2d}$. -/
@[nolint defsWithUnderscore]
def doubleIntegratorA (d : ℕ) (dt : ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 1 (dt • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 1

theorem doubleIntegratorA_def (d : ℕ) (dt : ℝ) :
    doubleIntegratorA d dt =
      Matrix.fromBlocks 1 (dt • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 1 := by rfl

/-- Discrete-time double-integrator input matrix
$\mathbf{B}(\Delta t) = \begin{bmatrix} \frac{(\Delta t)^2}{2} I_d \\ \Delta t\, I_d \end{bmatrix}
\in \mathbb{R}^{2d \times d}$. -/
@[nolint defsWithUnderscore]
noncomputable def doubleIntegratorB (d : ℕ) (dt : ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d) ℝ :=
  Matrix.fromRows ((dt ^ 2 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (dt • (1 : Matrix (Fin d) (Fin d) ℝ))

theorem doubleIntegratorB_def (d : ℕ) (dt : ℝ) :
    doubleIntegratorB d dt =
      Matrix.fromRows ((dt ^ 2 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))
        (dt • (1 : Matrix (Fin d) (Fin d) ℝ)) := by rfl

/-- Closed-form matrix power $\mathbf{A}(\Delta t)^i =
\begin{bmatrix} I_d & (i\,\Delta t) I_d \\ 0_d & I_d \end{bmatrix}$ for all $i \in \mathbb{N}$. -/
theorem doubleIntegratorA_pow (d : ℕ) (dt : ℝ) (i : ℕ) :
    doubleIntegratorA d dt ^ i =
      Matrix.fromBlocks 1 (((i : ℝ) * dt) • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 1 := by
  induction i with
  | zero =>
    ext (r | r) (c | c) <;> simp [Matrix.one_apply]
  | succ i ih =>
    rw [pow_succ, ih, doubleIntegratorA_def, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_smul]
    rw [add_comm]

/-- Explicit one-step discrete-time double-integrator transition formula:
$\mathbf{A} [\mathbf{p}^\top, \mathbf{v}^\top]^\top + \mathbf{B} \mathbf{a} =
[(\mathbf{p} + \Delta t\,\mathbf{v} + \frac{(\Delta t)^2}{2}\mathbf{a})^\top,
(\mathbf{v} + \Delta t\,\mathbf{a})^\top]^\top$. -/
theorem doubleIntegrator_step {d : ℕ} (dt : ℝ) (p v a : EuclideanSpace ℝ (Fin d)) :
    doubleIntegratorA d dt *ᵥ cmcStateVec p v + doubleIntegratorB d dt *ᵥ (a : Fin d → ℝ) =
      cmcStateVec (p + dt • v + (dt ^ 2 / 2) • a) (v + dt • a) := by
  rw [doubleIntegratorA_def, doubleIntegratorB_def, cmcStateVec_def, cmcStateVec_def,
    Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec]
  ext (i | i) <;> simp [Matrix.smul_mulVec]

/-- Discrete-time double-integrator state rollout from initial state `s₀` under acceleration
sequence `a : ℕ → EuclideanSpace ℝ (Fin d)`. -/
@[nolint defsWithUnderscore]
noncomputable def doubleIntegratorRollout {d : ℕ} (dt : ℝ) (s₀ : Fin d ⊕ Fin d → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → Fin d ⊕ Fin d → ℝ :=
  Matrix.controlTrajectory (doubleIntegratorA d dt) (doubleIntegratorB d dt) s₀
    (fun k ↦ (a k : Fin d → ℝ))

theorem doubleIntegratorRollout_def {d : ℕ} (dt : ℝ) (s₀ : Fin d ⊕ Fin d → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin d)) :
    doubleIntegratorRollout dt s₀ a =
      Matrix.controlTrajectory (doubleIntegratorA d dt) (doubleIntegratorB d dt) s₀
        (fun k ↦ (a k : Fin d → ℝ)) := by rfl

@[simp, grind =]
lemma doubleIntegratorRollout_zero {d : ℕ} (dt : ℝ) (s₀ : Fin d ⊕ Fin d → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin d)) :
    doubleIntegratorRollout dt s₀ a 0 = s₀ := by rfl

@[grind =]
lemma doubleIntegratorRollout_succ {d : ℕ} (dt : ℝ) (s₀ : Fin d ⊕ Fin d → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    doubleIntegratorRollout dt s₀ a (k + 1) =
      doubleIntegratorA d dt *ᵥ doubleIntegratorRollout dt s₀ a k +
        doubleIntegratorB d dt *ᵥ (a k : Fin d → ℝ) := by rfl

@[grind =]
lemma cmcPos_doubleIntegratorRollout_zero {d : ℕ} (dt : ℝ) (s₀ : Fin d ⊕ Fin d → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin d)) :
    cmcPos (doubleIntegratorRollout dt s₀ a 0) = cmcPos s₀ := by rfl

@[grind =]
lemma cmcVel_doubleIntegratorRollout_zero {d : ℕ} (dt : ℝ) (s₀ : Fin d ⊕ Fin d → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin d)) :
    cmcVel (doubleIntegratorRollout dt s₀ a 0) = cmcVel s₀ := by rfl

@[simp, grind =]
lemma cmcPos_doubleIntegratorRollout_succ {d : ℕ} (dt : ℝ) (s₀ : Fin d ⊕ Fin d → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    cmcPos (doubleIntegratorRollout dt s₀ a (k + 1)) =
      cmcPos (doubleIntegratorRollout dt s₀ a k) +
        dt • cmcVel (doubleIntegratorRollout dt s₀ a k) + (dt ^ 2 / 2) • a k := by
  rw [doubleIntegratorRollout_succ]
  conv_lhs =>
    rw [← cmcStateVec_cmcPos_cmcVel (doubleIntegratorRollout dt s₀ a k), doubleIntegrator_step,
      cmcPos_cmcStateVec]

@[simp, grind =]
lemma cmcVel_doubleIntegratorRollout_succ {d : ℕ} (dt : ℝ) (s₀ : Fin d ⊕ Fin d → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    cmcVel (doubleIntegratorRollout dt s₀ a (k + 1)) =
      cmcVel (doubleIntegratorRollout dt s₀ a k) + dt • a k := by
  rw [doubleIntegratorRollout_succ]
  conv_lhs =>
    rw [← cmcStateVec_cmcPos_cmcVel (doubleIntegratorRollout dt s₀ a k), doubleIntegrator_step,
      cmcVel_cmcStateVec]

/-- Causality of `doubleIntegratorRollout`: the state at step `N` depends only on the
accelerations `a 0, ..., a (N - 1)`. -/
theorem doubleIntegratorRollout_congr {d : ℕ} {dt : ℝ} {s₀ : Fin d ⊕ Fin d → ℝ}
    {a₁ a₂ : ℕ → EuclideanSpace ℝ (Fin d)} {N : ℕ} (ha : ∀ k < N, a₁ k = a₂ k) :
    doubleIntegratorRollout dt s₀ a₁ N = doubleIntegratorRollout dt s₀ a₂ N :=
  Matrix.controlTrajectory_congr fun k hk ↦ congr_arg WithLp.ofLp (ha k hk)

/-- Time-shift semigroup property of `doubleIntegratorRollout`. -/
theorem doubleIntegratorRollout_add_time {d : ℕ} (dt : ℝ) (s₀ : Fin d ⊕ Fin d → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (N k : ℕ) :
    doubleIntegratorRollout dt s₀ a (N + k) =
      doubleIntegratorRollout dt (doubleIntegratorRollout dt s₀ a N) (fun j ↦ a (N + j)) k :=
  Matrix.controlTrajectory_add_time _ _ s₀ _ N k

/-- Variation-of-constants convolution formula for `doubleIntegratorRollout`. -/
theorem doubleIntegratorRollout_eq_pow_add_sum {d : ℕ} (dt : ℝ) (s₀ : Fin d ⊕ Fin d → ℝ)
    (a : ℕ → EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    doubleIntegratorRollout dt s₀ a N =
      (doubleIntegratorA d dt ^ N) *ᵥ s₀ +
        ∑ l ∈ Finset.range N,
          (doubleIntegratorA d dt ^ (N - 1 - l) * doubleIntegratorB d dt) *ᵥ (a l : Fin d → ℝ) :=
  Matrix.controlTrajectory_eq_pow_add_sum _ _ s₀ _ N

end DoubleIntegrator

/-! ### Spherical robot separation and open-ball disjointness -/

section CollisionFree

/-- Pairwise collision-free predicate for spherical agents of radius `ρ` at positions `p₁` and
`p₂` in `EuclideanSpace ℝ (Fin d)`: their center distance is at least `2 * ρ`. -/
@[nolint defsWithUnderscore]
def IsCollisionFreePair {d : ℕ} (ρ : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin d)) : Prop :=
  2 * ρ ≤ dist p₁ p₂

theorem isCollisionFreePair_def {d : ℕ} (ρ : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin d)) :
    IsCollisionFreePair ρ p₁ p₂ = (2 * ρ ≤ dist p₁ p₂) := by rfl

@[simp, grind =]
lemma isCollisionFreePair_iff {d : ℕ} {ρ : ℝ} {p₁ p₂ : EuclideanSpace ℝ (Fin d)} :
    IsCollisionFreePair ρ p₁ p₂ ↔ 2 * ρ ≤ dist p₁ p₂ := Iff.rfl

/-- Symmetry of pairwise spherical collision avoidance. -/
theorem IsCollisionFreePair.symm {d : ℕ} {ρ : ℝ} {p₁ p₂ : EuclideanSpace ℝ (Fin d)}
    (h : IsCollisionFreePair ρ p₁ p₂) : IsCollisionFreePair ρ p₂ p₁ := by
  rwa [isCollisionFreePair_iff, dist_comm]

/-- Two collision-free spherical agents of strictly positive radius occupy distinct positions. -/
theorem IsCollisionFreePair.ne_of_pos {d : ℕ} {ρ : ℝ} {p₁ p₂ : EuclideanSpace ℝ (Fin d)}
    (hρ : 0 < ρ) (h : IsCollisionFreePair ρ p₁ p₂) : p₁ ≠ p₂ := by
  intro heq
  subst heq
  rw [isCollisionFreePair_iff, dist_self] at h
  linarith

/-- Open Euclidean balls of radius `ρ > 0` around `p₁` and `p₂` are disjoint if and only if
`IsCollisionFreePair ρ p₁ p₂` holds. -/
theorem disjoint_ball_iff_isCollisionFreePair {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (p₁ p₂ : EuclideanSpace ℝ (Fin d)) :
    Disjoint (Metric.ball p₁ ρ) (Metric.ball p₂ ρ) ↔ IsCollisionFreePair ρ p₁ p₂ := by
  rw [Set.disjoint_left, isCollisionFreePair_iff]
  refine ⟨fun h ↦ ?_, fun h x hx₁ hx₂ ↦ ?_⟩
  · by_cases heq : p₁ = p₂
    · subst heq
      exfalso
      exact h (Metric.mem_ball_self hρ) (Metric.mem_ball_self hρ)
    · by_contra! hlt
      let m : EuclideanSpace ℝ (Fin d) := (2 : ℝ)⁻¹ • (p₁ + p₂)
      have hm₁ : m ∈ Metric.ball p₁ ρ := by
        rw [Metric.mem_ball, dist_eq_norm,
          show m - p₁ = (2 : ℝ)⁻¹ • (p₂ - p₁) by simp [m, smul_add]; module,
          norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← dist_eq_norm, dist_comm]
        linarith
      have hm₂ : m ∈ Metric.ball p₂ ρ := by
        rw [Metric.mem_ball, dist_eq_norm,
          show m - p₂ = (2 : ℝ)⁻¹ • (p₁ - p₂) by simp [m, smul_add]; module,
          norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← dist_eq_norm]
        linarith
      exact h hm₁ hm₂
  · rw [Metric.mem_ball] at hx₁ hx₂
    have htri : dist p₁ p₂ ≤ dist p₁ x + dist x p₂ := dist_triangle p₁ x p₂
    rw [dist_comm x p₁] at hx₁
    linarith

/-- Swarm-wide collision-free configuration predicate: every pair of distinct agents `m ≠ j`
satisfies `IsCollisionFreePair ρ (p m) (p j)`. -/
@[nolint defsWithUnderscore]
def IsSwarmCollisionFree {M : Type*} {d : ℕ} (ρ : ℝ) (p : M → EuclideanSpace ℝ (Fin d)) : Prop :=
  Pairwise fun m j ↦ IsCollisionFreePair ρ (p m) (p j)

theorem isSwarmCollisionFree_def {M : Type*} {d : ℕ} (ρ : ℝ)
    (p : M → EuclideanSpace ℝ (Fin d)) :
    IsSwarmCollisionFree ρ p = Pairwise (fun m j ↦ IsCollisionFreePair ρ (p m) (p j)) := by rfl

@[simp, grind =]
lemma isSwarmCollisionFree_iff {M : Type*} {d : ℕ} {ρ : ℝ}
    {p : M → EuclideanSpace ℝ (Fin d)} :
    IsSwarmCollisionFree ρ p ↔ ∀ ⦃m j : M⦄, m ≠ j → IsCollisionFreePair ρ (p m) (p j) := Iff.rfl

/-- Swarm-wide collision-free separation for `ρ > 0` is equivalent to pairwise disjointness of the
agents' open spherical safety regions `Metric.ball (p m) ρ`. -/
theorem pairwise_disjoint_ball_iff_isSwarmCollisionFree {M : Type*} {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (p : M → EuclideanSpace ℝ (Fin d)) :
    (Pairwise fun m j ↦ Disjoint (Metric.ball (p m) ρ) (Metric.ball (p j) ρ)) ↔
      IsSwarmCollisionFree ρ p := by
  simp only [Pairwise, isSwarmCollisionFree_iff, disjoint_ball_iff_isCollisionFreePair hρ]

end CollisionFree

end Papers.arxiv_2512_20391
