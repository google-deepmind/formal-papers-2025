module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Schildbach,
   "Contingency Model-based Control (CMC) for Communicationless Cooperative
   Collision Avoidance in Robot Swarms", arXiv:2512.20391 (v3),
   https://arxiv.org/abs/2512.20391. Original paper copyright (c) 2025
   Georg Schildbach, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2512_20391.FTOCP

/-!
# Cooperative Model-Based Control: CMC Algorithm Cascade and Limited Sensor Range

Formalization of Section V-D of Georg Schildbach, *Contingency Model-based Control (CMC) for
Communicationless Cooperative Collision Avoidance in Robot Swarms* (`arXiv:2512.20391v3`), proved
under standard Lean axioms:

1. **CMC algorithm cascade**: velocity-bounded candidate branches `IsFeasibleCMCBranch3a`,
   `IsFeasibleCMCBranch3b`, and `IsFeasibleCMCBranch3c`, convexity and compactness of each branch,
   automatic horizon confirmation (`isConfirmedHorizon_of_branch3c`,
   `isConfirmedHorizon_of_branch3b_zero`), the three-step cascade `IsCMCAlgorithmStep` with
   soundness (`IsCMCAlgorithmStep.isConfirmedFTOCPStep`) and completeness
   (`exists_isCMCAlgorithmStep`), and communicationless independence from other agents' private
   constraint sets (`isCMCAlgorithmStep_congr_state_constraint`).
2. **Limited sensor range**: maximum braking displacement bound `maxBrakingBound`, canonical
   contingency displacement bound `dist_contingencyPos_self_le_maxBrakingBound`, and sufficient
   inter-agent distance threshold `mem_ctgAvoidanceHalfSpace_of_sensor_range_threshold` guaranteeing
   automatic satisfaction of mutual collision-avoidance constraints.

## Main declarations

- `Papers.arxiv_2512_20391.IsFeasibleCMCBranch3a`,
  `Papers.arxiv_2512_20391.IsFeasibleCMCBranch3b`,
  `Papers.arxiv_2512_20391.IsFeasibleCMCBranch3c`,
  `Papers.arxiv_2512_20391.isConfirmedHorizon_of_branch3c`,
  `Papers.arxiv_2512_20391.isConfirmedHorizon_of_branch3b_zero`,
  `Papers.arxiv_2512_20391.IsConfirmedFTOCPStep`,
  `Papers.arxiv_2512_20391.IsCMCAlgorithmStep`,
  `Papers.arxiv_2512_20391.IsCMCAlgorithmStep.isConfirmedFTOCPStep`,
  `Papers.arxiv_2512_20391.exists_isCMCAlgorithmStep`,
  `Papers.arxiv_2512_20391.isCMCAlgorithmStep_congr_state_constraint`,
  `Papers.arxiv_2512_20391.isCMCAlgorithmStep_eq_of_strictConvexOn`,
  `Papers.arxiv_2512_20391.isCMCAlgorithmStep_iff_procedural_of_strictConvexOn`.
- `Papers.arxiv_2512_20391.maxBrakingBound`,
  `Papers.arxiv_2512_20391.dist_contingencyPos_self_le_maxBrakingBound`,
  `Papers.arxiv_2512_20391.mem_ctgAvoidanceHalfSpace_of_sensor_range_threshold`.

## Source correspondence

In `MultiAgentMPC_vf.tex` (`arXiv:2512.20391v3`):
- Section V-D (`MultiAgentMPC_vf.tex:631-667`) and Assumption 4 (`MultiAgentMPC_vf.tex:323-325`):
  `IsFeasibleCMCBranch3a`, `IsFeasibleCMCBranch3b`, `IsFeasibleCMCBranch3c`,
  `convex_setOf_isFeasibleCMCBranch3a`, `convex_setOf_isFeasibleCMCBranch3b`,
  `convex_setOf_isFeasibleCMCBranch3c`, `isCompact_setOf_isFeasibleCMCBranch3a`,
  `isCompact_setOf_isFeasibleCMCBranch3b`, `isCompact_setOf_isFeasibleCMCBranch3c`,
  `isConfirmedHorizon_of_branch3c`, `isConfirmedHorizon_of_branch3b_zero`, `IsConfirmedFTOCPStep`,
  `IsCMCAlgorithmStep`, `IsCMCAlgorithmStep.isConfirmedFTOCPStep`, `exists_isCMCAlgorithmStep`,
  `isCMCAlgorithmStep_congr_state_constraint`, `isCMCAlgorithmStep_eq_of_strictConvexOn`,
  `isCMCAlgorithmStep_iff_procedural_of_strictConvexOn`, `maxBrakingBound`,
  `dist_contingencyPos_self_le_maxBrakingBound`,
  `mem_ctgAvoidanceHalfSpace_of_sensor_range_threshold`.
-/

public section

namespace Papers.arxiv_2512_20391

open Matrix

/-! ### CMC algorithm branches, automatic horizon confirmation, and communicationless invariance -/

section CMCAlgorithm
variable {M : Type*} {d N : ℕ}

/-- Branch (3a) FTOCP feasibility predicate ($\hat{N}_{k+1}^{(m)} = \tilde{N}_k^{(m)} + 1$). -/
@[nolint defsWithUnderscore]
def IsFeasibleCMCBranch3a (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (a : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsFeasibleFTOCP ρ aBar dt S s_k m (contingencyHorizon aBar dt (cmcVel (s_k m)) + 1) a

/-- Branch (3b) FTOCP feasibility predicate ($\hat{N}_{k+1}^{(m)} = \tilde{N}_k^{(m)}$ with
velocity-projection bound $\bar{a}\,\tilde{N}_k^{(m)}\,\Delta t$). -/
@[nolint defsWithUnderscore]
def IsFeasibleCMCBranch3b (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (a : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  let K := contingencyHorizon aBar dt (cmcVel (s_k m))
  IsFeasibleFTOCP ρ aBar dt S s_k m K a ∧
    ‖WithLp.toLp 2 (doubleIntegratorVelProj d *ᵥ nominalPredState dt (s_k m) a 1)‖ ≤
      aBar * (K : ℝ) * dt

/-- Branch (3c) FTOCP feasibility predicate ($\hat{N}_{k+1}^{(m)} = \tilde{N}_k^{(m)} - 1$ with
velocity-projection bound $\bar{a}\,(\tilde{N}_k^{(m)} - 1)\,\Delta t$). -/
@[nolint defsWithUnderscore]
def IsFeasibleCMCBranch3c (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (a : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  let K := contingencyHorizon aBar dt (cmcVel (s_k m)) - 1
  IsFeasibleFTOCP ρ aBar dt S s_k m K a ∧
    ‖WithLp.toLp 2 (doubleIntegratorVelProj d *ᵥ nominalPredState dt (s_k m) a 1)‖ ≤
      aBar * (K : ℝ) * dt

/-- Feasible FTOCP input vector `a` with confirmed contingency horizon `N_hat`. -/
@[nolint defsWithUnderscore]
def IsConfirmedFTOCPStep (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (N_hat : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsFeasibleFTOCP ρ aBar dt S s_k m N_hat a ∧ IsConfirmedHorizon aBar dt (s_k m) N_hat a

/-- Confirmed optimal solution of Branch (3a) when $\tilde{N}_k^{(m)} < \tilde{N}$. -/
@[nolint defsWithUnderscore]
def IsOptimalCMCBranch3a (ρ aBar dt : ℝ) (N_tilde : ℕ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (cost : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  contingencyHorizon aBar dt (cmcVel (s_k m)) < N_tilde ∧
    IsFeasibleCMCBranch3a ρ aBar dt S s_k m a ∧
    IsMinOn cost {a' | IsFeasibleCMCBranch3a ρ aBar dt S s_k m a'} a ∧
    IsConfirmedHorizon aBar dt (s_k m) (contingencyHorizon aBar dt (cmcVel (s_k m)) + 1) a

/-- Confirmed optimal solution of Branch (3b). -/
@[nolint defsWithUnderscore]
def IsOptimalCMCBranch3b (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (cost : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsFeasibleCMCBranch3b ρ aBar dt S s_k m a ∧
    IsMinOn cost {a' | IsFeasibleCMCBranch3b ρ aBar dt S s_k m a'} a ∧
    IsConfirmedHorizon aBar dt (s_k m) (contingencyHorizon aBar dt (cmcVel (s_k m))) a

/-- Optimal solution of Branch (3c) when $1 \le \tilde{N}_k^{(m)}$. -/
@[nolint defsWithUnderscore]
def IsOptimalCMCBranch3c (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (cost : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  1 ≤ contingencyHorizon aBar dt (cmcVel (s_k m)) ∧ IsFeasibleCMCBranch3c ρ aBar dt S s_k m a ∧
    IsMinOn cost {a' | IsFeasibleCMCBranch3c ρ aBar dt S s_k m a'} a

/-- Exact three-branch cascade (Steps 3a → 3b → 3c) of the CMC algorithm for agent `m`. -/
@[nolint defsWithUnderscore]
def IsCMCAlgorithmStep (ρ aBar dt : ℝ) (N_tilde : ℕ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (cost : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (a_star : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsOptimalCMCBranch3a ρ aBar dt N_tilde S s_k m cost a_star ∨
    ((¬ ∃ a, IsOptimalCMCBranch3a ρ aBar dt N_tilde S s_k m cost a) ∧
      IsOptimalCMCBranch3b ρ aBar dt S s_k m cost a_star) ∨
    ((¬ ∃ a, IsOptimalCMCBranch3a ρ aBar dt N_tilde S s_k m cost a) ∧
      (¬ ∃ a, IsOptimalCMCBranch3b ρ aBar dt S s_k m cost a) ∧
      IsOptimalCMCBranch3c ρ aBar dt S s_k m cost a_star)

theorem isFeasibleCMCBranch3a_def (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (a : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsFeasibleCMCBranch3a ρ aBar dt S s_k m a =
      IsFeasibleFTOCP ρ aBar dt S s_k m (contingencyHorizon aBar dt (cmcVel (s_k m)) + 1) a := by
  rfl

theorem isFeasibleCMCBranch3b_def (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (a : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsFeasibleCMCBranch3b ρ aBar dt S s_k m a =
      (IsFeasibleFTOCP ρ aBar dt S s_k m (contingencyHorizon aBar dt (cmcVel (s_k m))) a ∧
        ‖WithLp.toLp 2 (doubleIntegratorVelProj d *ᵥ nominalPredState dt (s_k m) a 1)‖ ≤
          aBar * (contingencyHorizon aBar dt (cmcVel (s_k m)) : ℝ) * dt) := by rfl

@[simp, grind =] lemma isFeasibleCMCBranch3b_iff {ρ aBar dt : ℝ} {S : M → Set (Fin d ⊕ Fin d → ℝ)}
    {s_k : M → Fin d ⊕ Fin d → ℝ} {m : M} {a : Fin N → EuclideanSpace ℝ (Fin d)} :
    IsFeasibleCMCBranch3b ρ aBar dt S s_k m a ↔
      IsFeasibleFTOCP ρ aBar dt S s_k m (contingencyHorizon aBar dt (cmcVel (s_k m))) a ∧
        ‖cmcVel (nominalPredState dt (s_k m) a 1)‖ ≤
          aBar * (contingencyHorizon aBar dt (cmcVel (s_k m)) : ℝ) * dt := by
  rw [isFeasibleCMCBranch3b_def, norm_toLp_doubleIntegratorVelProj_mulVec]

theorem isFeasibleCMCBranch3c_def (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (a : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsFeasibleCMCBranch3c ρ aBar dt S s_k m a =
      (IsFeasibleFTOCP ρ aBar dt S s_k m (contingencyHorizon aBar dt (cmcVel (s_k m)) - 1) a ∧
        ‖WithLp.toLp 2 (doubleIntegratorVelProj d *ᵥ nominalPredState dt (s_k m) a 1)‖ ≤
          aBar * ((contingencyHorizon aBar dt (cmcVel (s_k m)) - 1 : ℕ) : ℝ) * dt) := by rfl

@[simp, grind =] lemma isFeasibleCMCBranch3c_iff {ρ aBar dt : ℝ} {S : M → Set (Fin d ⊕ Fin d → ℝ)}
    {s_k : M → Fin d ⊕ Fin d → ℝ} {m : M} {a : Fin N → EuclideanSpace ℝ (Fin d)} :
    IsFeasibleCMCBranch3c ρ aBar dt S s_k m a ↔
      IsFeasibleFTOCP ρ aBar dt S s_k m (contingencyHorizon aBar dt (cmcVel (s_k m)) - 1) a ∧
        ‖cmcVel (nominalPredState dt (s_k m) a 1)‖ ≤
          aBar * ((contingencyHorizon aBar dt (cmcVel (s_k m)) - 1 : ℕ) : ℝ) * dt := by
  rw [isFeasibleCMCBranch3c_def, norm_toLp_doubleIntegratorVelProj_mulVec]

private lemma norm_combo_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x₁ x₂ : E} {B c₁ c₂ : ℝ} (hx₁ : ‖x₁‖ ≤ B) (hx₂ : ‖x₂‖ ≤ B)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc : c₁ + c₂ = 1) : ‖c₁ • x₁ + c₂ • x₂‖ ≤ B := by
  calc
    ‖c₁ • x₁ + c₂ • x₂‖ ≤ c₁ * ‖x₁‖ + c₂ * ‖x₂‖ := by
      simpa [norm_smul, abs_of_nonneg hc₁, abs_of_nonneg hc₂] using norm_add_le (c₁ • x₁) (c₂ • x₂)
    _ ≤ c₁ * B + c₂ * B :=
      add_le_add (mul_le_mul_of_nonneg_left hx₁ hc₁) (mul_le_mul_of_nonneg_left hx₂ hc₂)
    _ = B := by rw [← add_mul, hc, one_mul]

private lemma convex_velBoundedFTOCP (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (K : ℕ) (hS : Convex ℝ (S m)) :
    Convex ℝ {a : Fin N → EuclideanSpace ℝ (Fin d) | IsFeasibleFTOCP ρ aBar dt S s_k m K a ∧
      ‖WithLp.toLp 2 (doubleIntegratorVelProj d *ᵥ nominalPredState dt (s_k m) a 1)‖ ≤
        aBar * (K : ℝ) * dt} := by
  rw [convex_iff_add_mem]; intro a₁ ha₁ a₂ ha₂ c₁ c₂ hc₁ hc₂ hc
  refine ⟨convex_setOf_isFeasibleFTOCP ρ aBar dt S s_k m K hS ha₁.1 ha₂.1 hc₁ hc₂ hc, ?_⟩
  simp only [norm_toLp_doubleIntegratorVelProj_mulVec] at ha₁ ha₂ ⊢
  rw [nominalPredState_combo dt (s_k m) a₁ a₂ hc 1, cmcVel_add, cmcVel_smul, cmcVel_smul]
  exact norm_combo_le ha₁.2 ha₂.2 hc₁ hc₂ hc

private lemma isCompact_velBoundedFTOCP (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (K : ℕ) (hS : IsClosed (S m)) :
    IsCompact {a : Fin N → EuclideanSpace ℝ (Fin d) | IsFeasibleFTOCP ρ aBar dt S s_k m K a ∧
      ‖WithLp.toLp 2 (doubleIntegratorVelProj d *ᵥ nominalPredState dt (s_k m) a 1)‖ ≤
        aBar * (K : ℝ) * dt} := by
  rw [Set.ofPred_and]
  refine (isCompact_setOf_isFeasibleFTOCP ρ aBar dt S s_k m K hS).inter_right ?_
  simp only [norm_toLp_doubleIntegratorVelProj_mulVec]
  exact isClosed_le (continuous_cmcVel.comp (continuous_nominalPredState dt (s_k m) 1)).norm
    continuous_const

/-- Convexity of the Branch (3a) feasible set when `S m` is convex. -/
theorem convex_setOf_isFeasibleCMCBranch3a (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (hS : Convex ℝ (S m)) :
    Convex ℝ {a : Fin N → EuclideanSpace ℝ (Fin d) | IsFeasibleCMCBranch3a ρ aBar dt S s_k m a} :=
  convex_setOf_isFeasibleFTOCP ρ aBar dt S s_k m _ hS

/-- Convexity of the Branch (3b) feasible set when `S m` is convex. -/
theorem convex_setOf_isFeasibleCMCBranch3b (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (hS : Convex ℝ (S m)) :
    Convex ℝ {a : Fin N → EuclideanSpace ℝ (Fin d) | IsFeasibleCMCBranch3b ρ aBar dt S s_k m a} :=
  convex_velBoundedFTOCP ρ aBar dt S s_k m _ hS

/-- Convexity of the Branch (3c) feasible set when `S m` is convex. -/
theorem convex_setOf_isFeasibleCMCBranch3c (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (hS : Convex ℝ (S m)) :
    Convex ℝ {a : Fin N → EuclideanSpace ℝ (Fin d) | IsFeasibleCMCBranch3c ρ aBar dt S s_k m a} :=
  convex_velBoundedFTOCP ρ aBar dt S s_k m _ hS

/-- Compactness of the Branch (3a) feasible set when `S m` is closed. -/
theorem isCompact_setOf_isFeasibleCMCBranch3a (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (hS : IsClosed (S m)) :
    IsCompact {a : Fin N → EuclideanSpace ℝ (Fin d) | IsFeasibleCMCBranch3a ρ aBar dt S s_k m a} :=
  isCompact_setOf_isFeasibleFTOCP ρ aBar dt S s_k m _ hS

/-- Compactness of the Branch (3b) feasible set when `S m` is closed. -/
theorem isCompact_setOf_isFeasibleCMCBranch3b (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (hS : IsClosed (S m)) :
    IsCompact {a : Fin N → EuclideanSpace ℝ (Fin d) | IsFeasibleCMCBranch3b ρ aBar dt S s_k m a} :=
  isCompact_velBoundedFTOCP ρ aBar dt S s_k m _ hS

/-- Compactness of the Branch (3c) feasible set when `S m` is closed. -/
theorem isCompact_setOf_isFeasibleCMCBranch3c (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (hS : IsClosed (S m)) :
    IsCompact {a : Fin N → EuclideanSpace ℝ (Fin d) | IsFeasibleCMCBranch3c ρ aBar dt S s_k m a} :=
  isCompact_velBoundedFTOCP ρ aBar dt S s_k m _ hS

/-- Automatic horizon confirmation in Branch (3c) when $\tilde{N}_k^{(m)} \ge 1$ and
$\|\mathbf{a}_{0|k}^{(m)}\|_2 \le \bar{a}$. -/
theorem isConfirmedHorizon_of_branch3c {aBar dt : ℝ} (ha : 0 < aBar) (hdt : 0 < dt)
    {s_k : Fin d ⊕ Fin d → ℝ} {a : Fin N → EuclideanSpace ℝ (Fin d)}
    (hK : 1 ≤ contingencyHorizon aBar dt (cmcVel s_k)) (ha₀ : ‖ftocpFirstInput a‖ ≤ aBar)
    (hvel : ‖WithLp.toLp 2 (doubleIntegratorVelProj d *ᵥ nominalPredState dt s_k a 1)‖ ≤
      aBar * ((contingencyHorizon aBar dt (cmcVel s_k) - 1 : ℕ) : ℝ) * dt) :
    IsConfirmedHorizon aBar dt s_k (contingencyHorizon aBar dt (cmcVel s_k) - 1) a := by
  rw [norm_toLp_doubleIntegratorVelProj_mulVec] at hvel
  have hle := (contingencyHorizon_le_iff ha hdt _ _).mpr hvel
  have hcases := contingencyHorizon_step_cases (v_k := cmcVel s_k) ha hdt ha₀
  rw [← cmcVel_nominalPredState_one] at hcases; rw [isConfirmedHorizon_iff]; omega

/-- Automatic horizon confirmation in Branch (3b) when $\tilde{N}_k^{(m)} = 0$: the one-step
predicted velocity vanishes and candidate horizon `0` is confirmed. -/
theorem isConfirmedHorizon_of_branch3b_zero {ρ aBar dt : ℝ} {S : M → Set (Fin d ⊕ Fin d → ℝ)}
    {s_k : M → Fin d ⊕ Fin d → ℝ} {m : M} {a : Fin N → EuclideanSpace ℝ (Fin d)}
    (hK : contingencyHorizon aBar dt (cmcVel (s_k m)) = 0)
    (hb : IsFeasibleCMCBranch3b ρ aBar dt S s_k m a) :
    cmcVel (nominalPredState dt (s_k m) a 1) = 0 ∧ IsConfirmedHorizon aBar dt (s_k m) 0 a := by
  have hvel := hb.2
  rw [hK, norm_toLp_doubleIntegratorVelProj_mulVec, Nat.cast_zero, mul_zero, zero_mul] at hvel
  have hv0 : cmcVel (nominalPredState dt (s_k m) a 1) = 0 := norm_le_zero_iff.mp hvel
  exact ⟨hv0, by rw [isConfirmedHorizon_iff, hv0, contingencyHorizon_zero]⟩

theorem isConfirmedFTOCPStep_def (ρ aBar dt : ℝ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (N_hat : ℕ) (a : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsConfirmedFTOCPStep ρ aBar dt S s_k m N_hat a =
      (IsFeasibleFTOCP ρ aBar dt S s_k m N_hat a ∧
        IsConfirmedHorizon aBar dt (s_k m) N_hat a) := by rfl

@[simp, grind =] lemma isConfirmedFTOCPStep_iff {ρ aBar dt : ℝ} {S : M → Set (Fin d ⊕ Fin d → ℝ)}
    {s_k : M → Fin d ⊕ Fin d → ℝ} {m : M} {N_hat : ℕ} {a : Fin N → EuclideanSpace ℝ (Fin d)} :
    IsConfirmedFTOCPStep ρ aBar dt S s_k m N_hat a ↔
      IsFeasibleFTOCP ρ aBar dt S s_k m N_hat a ∧
        IsConfirmedHorizon aBar dt (s_k m) N_hat a := Iff.rfl

@[simp, grind =] lemma isOptimalCMCBranch3a_iff {ρ aBar dt : ℝ} {N_tilde : ℕ}
    {S : M → Set (Fin d ⊕ Fin d → ℝ)} {s_k : M → Fin d ⊕ Fin d → ℝ} {m : M}
    {cost : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ} {a : Fin N → EuclideanSpace ℝ (Fin d)} :
    IsOptimalCMCBranch3a ρ aBar dt N_tilde S s_k m cost a ↔
      contingencyHorizon aBar dt (cmcVel (s_k m)) < N_tilde ∧
        IsFeasibleCMCBranch3a ρ aBar dt S s_k m a ∧
        IsMinOn cost {a' | IsFeasibleCMCBranch3a ρ aBar dt S s_k m a'} a ∧
        IsConfirmedHorizon aBar dt (s_k m) (contingencyHorizon aBar dt (cmcVel (s_k m)) + 1) a :=
  Iff.rfl

@[simp, grind =] lemma isOptimalCMCBranch3b_iff {ρ aBar dt : ℝ}
    {S : M → Set (Fin d ⊕ Fin d → ℝ)} {s_k : M → Fin d ⊕ Fin d → ℝ} {m : M}
    {cost : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ} {a : Fin N → EuclideanSpace ℝ (Fin d)} :
    IsOptimalCMCBranch3b ρ aBar dt S s_k m cost a ↔
      IsFeasibleCMCBranch3b ρ aBar dt S s_k m a ∧
        IsMinOn cost {a' | IsFeasibleCMCBranch3b ρ aBar dt S s_k m a'} a ∧
        IsConfirmedHorizon aBar dt (s_k m) (contingencyHorizon aBar dt (cmcVel (s_k m))) a :=
  Iff.rfl

@[simp, grind =] lemma isOptimalCMCBranch3c_iff {ρ aBar dt : ℝ}
    {S : M → Set (Fin d ⊕ Fin d → ℝ)} {s_k : M → Fin d ⊕ Fin d → ℝ} {m : M}
    {cost : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ} {a : Fin N → EuclideanSpace ℝ (Fin d)} :
    IsOptimalCMCBranch3c ρ aBar dt S s_k m cost a ↔
      1 ≤ contingencyHorizon aBar dt (cmcVel (s_k m)) ∧
        IsFeasibleCMCBranch3c ρ aBar dt S s_k m a ∧
        IsMinOn cost {a' | IsFeasibleCMCBranch3c ρ aBar dt S s_k m a'} a := Iff.rfl

theorem isCMCAlgorithmStep_def (ρ aBar dt : ℝ) (N_tilde : ℕ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k : M → Fin d ⊕ Fin d → ℝ) (m : M) (cost : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (a_star : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsCMCAlgorithmStep ρ aBar dt N_tilde S s_k m cost a_star =
      (IsOptimalCMCBranch3a ρ aBar dt N_tilde S s_k m cost a_star ∨
        ((¬ ∃ a, IsOptimalCMCBranch3a ρ aBar dt N_tilde S s_k m cost a) ∧
          IsOptimalCMCBranch3b ρ aBar dt S s_k m cost a_star) ∨
        ((¬ ∃ a, IsOptimalCMCBranch3a ρ aBar dt N_tilde S s_k m cost a) ∧
          (¬ ∃ a, IsOptimalCMCBranch3b ρ aBar dt S s_k m cost a) ∧
          IsOptimalCMCBranch3c ρ aBar dt S s_k m cost a_star)) := by rfl

private lemma norm_ftocpFirstInput_le_of_isFeasibleFTOCP {ρ aBar dt : ℝ}
    {S : M → Set (Fin d ⊕ Fin d → ℝ)} {s_k : M → Fin d ⊕ Fin d → ℝ} {m : M} {N_hat : ℕ}
    {a : Fin N → EuclideanSpace ℝ (Fin d)} (ha : 0 ≤ aBar)
    (h : IsFeasibleFTOCP ρ aBar dt S s_k m N_hat a) : ‖ftocpFirstInput a‖ ≤ aBar := by
  by_cases hN : 0 < N
  · rw [ftocpFirstInput_of_pos hN]; rw [isFeasibleFTOCP_iff] at h; exact h.1 ⟨0, hN⟩
  · simp [ftocpFirstInput_def, hN, ha]

/-- Soundness of the CMC algorithm cascade: every output `a_star` of `IsCMCAlgorithmStep` is a
feasible FTOCP solution with confirmed contingency horizon (`IsConfirmedFTOCPStep`). -/
theorem IsCMCAlgorithmStep.isConfirmedFTOCPStep {ρ aBar dt : ℝ} {N_tilde : ℕ}
    {S : M → Set (Fin d ⊕ Fin d → ℝ)} {s_k : M → Fin d ⊕ Fin d → ℝ} {m : M}
    {cost : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ} {a_star : Fin N → EuclideanSpace ℝ (Fin d)}
    (ha : 0 < aBar) (hdt : 0 < dt)
    (hstep : IsCMCAlgorithmStep ρ aBar dt N_tilde S s_k m cost a_star) :
    IsConfirmedFTOCPStep ρ aBar dt S s_k m
      (contingencyHorizon aBar dt (cmcVel (nominalPredState dt (s_k m) a_star 1))) a_star := by
  rw [isConfirmedFTOCPStep_iff]
  rcases hstep with ⟨_, hfeas, _, hconf⟩ | ⟨_, hfeas, _, hconf⟩ | ⟨_, _, hK, hfeas, _⟩
  · rw [isFeasibleCMCBranch3a_def] at hfeas; rw [isConfirmedHorizon_iff] at hconf ⊢
    exact ⟨hconf ▸ hfeas, rfl⟩
  · rw [isFeasibleCMCBranch3b_def] at hfeas; rw [isConfirmedHorizon_iff] at hconf ⊢
    exact ⟨hconf ▸ hfeas.1, rfl⟩
  · rw [isFeasibleCMCBranch3c_def] at hfeas
    have hconf := isConfirmedHorizon_of_branch3c ha hdt hK
      (norm_ftocpFirstInput_le_of_isFeasibleFTOCP ha.le hfeas.1) hfeas.2
    rw [isConfirmedHorizon_iff] at hconf ⊢; exact ⟨hconf ▸ hfeas.1, rfl⟩

/-- Completeness of the CMC algorithm cascade: if `S m` is closed, `cost` is continuous, and the
canonical fallback branch — Branch (3c) when $\tilde{N}_k^{(m)} \ge 1$, or Branch (3b) when
$\tilde{N}_k^{(m)} = 0$ — is nonempty, then `IsCMCAlgorithmStep` produces an optimal confirmed
solution `a_star`. -/
theorem exists_isCMCAlgorithmStep {ρ aBar dt : ℝ} (N_tilde : ℕ) {S : M → Set (Fin d ⊕ Fin d → ℝ)}
    {s_k : M → Fin d ⊕ Fin d → ℝ} {m : M} {cost : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hS : IsClosed (S m)) (hcost : Continuous cost)
    (hfeas : (1 ≤ contingencyHorizon aBar dt (cmcVel (s_k m)) ∧
        ({a : Fin N → EuclideanSpace ℝ (Fin d) |
          IsFeasibleCMCBranch3c ρ aBar dt S s_k m a}).Nonempty) ∨
      (contingencyHorizon aBar dt (cmcVel (s_k m)) = 0 ∧
        ({a : Fin N → EuclideanSpace ℝ (Fin d) |
          IsFeasibleCMCBranch3b ρ aBar dt S s_k m a}).Nonempty)) :
    ∃ a_star, IsCMCAlgorithmStep ρ aBar dt N_tilde S s_k m cost a_star := by
  classical
  by_cases h3a : ∃ a, IsOptimalCMCBranch3a ρ aBar dt N_tilde S s_k m cost a
  · obtain ⟨a_star, ha_star⟩ := h3a; exact ⟨a_star, Or.inl ha_star⟩
  · by_cases h3b : ∃ a, IsOptimalCMCBranch3b ρ aBar dt S s_k m cost a
    · obtain ⟨a_star, hb_star⟩ := h3b; exact ⟨a_star, Or.inr (Or.inl ⟨h3a, hb_star⟩)⟩
    · rcases hfeas with ⟨hK1, hne3c⟩ | ⟨hK0, hne3b⟩
      · obtain ⟨a_star, ha_mem, ha_min⟩ :=
          (isCompact_setOf_isFeasibleCMCBranch3c ρ aBar dt S s_k m hS).exists_isMinOn
            hne3c hcost.continuousOn
        exact ⟨a_star, Or.inr (Or.inr ⟨h3a, h3b, hK1, ha_mem, ha_min⟩)⟩
      · exfalso
        obtain ⟨a_star, ha_mem, ha_min⟩ :=
          (isCompact_setOf_isFeasibleCMCBranch3b ρ aBar dt S s_k m hS).exists_isMinOn
            hne3b hcost.continuousOn
        have hconf := (isConfirmedHorizon_of_branch3b_zero hK0 ha_mem).2
        exact h3b ⟨a_star, ha_mem, ha_min, by simpa [hK0] using hconf⟩

/-- Communicationless decentralization invariance: agent `m`'s CMC algorithm step depends only on
the measured swarm state `s_k`, agent `m`'s own constraint set `S m`, and agent `m`'s own objective
`cost`, remaining invariant under arbitrary changes to `S j` for other agents `j ≠ m`. -/
theorem isCMCAlgorithmStep_congr_state_constraint {ρ aBar dt : ℝ} {N_tilde : ℕ}
    {S₁ S₂ : M → Set (Fin d ⊕ Fin d → ℝ)} {s_k : M → Fin d ⊕ Fin d → ℝ} {m : M}
    {cost : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ} {a_star : Fin N → EuclideanSpace ℝ (Fin d)}
    (hSm : S₁ m = S₂ m) :
    IsCMCAlgorithmStep ρ aBar dt N_tilde S₁ s_k m cost a_star ↔
      IsCMCAlgorithmStep ρ aBar dt N_tilde S₂ s_k m cost a_star := by
  have hftocp : ∀ (K : ℕ) (a : Fin N → EuclideanSpace ℝ (Fin d)),
      IsFeasibleFTOCP ρ aBar dt S₁ s_k m K a = IsFeasibleFTOCP ρ aBar dt S₂ s_k m K a := by
    intro K a
    simp only [isFeasibleFTOCP_def, isFeasibleFTOCPUpTo_def, hSm]
  have h3a : (fun a : Fin N → EuclideanSpace ℝ (Fin d) ↦ IsFeasibleCMCBranch3a ρ aBar dt S₁ s_k m a)
      = (fun a ↦ IsFeasibleCMCBranch3a ρ aBar dt S₂ s_k m a) := by
    ext a; simp only [isFeasibleCMCBranch3a_def, hftocp]
  have h3b : (fun a : Fin N → EuclideanSpace ℝ (Fin d) ↦ IsFeasibleCMCBranch3b ρ aBar dt S₁ s_k m a)
      = (fun a ↦ IsFeasibleCMCBranch3b ρ aBar dt S₂ s_k m a) := by
    ext a; simp only [isFeasibleCMCBranch3b_def, hftocp]
  have h3c : (fun a : Fin N → EuclideanSpace ℝ (Fin d) ↦ IsFeasibleCMCBranch3c ρ aBar dt S₁ s_k m a)
      = (fun a ↦ IsFeasibleCMCBranch3c ρ aBar dt S₂ s_k m a) := by
    ext a; simp only [isFeasibleCMCBranch3c_def, hftocp]
  simp only [isCMCAlgorithmStep_def, isOptimalCMCBranch3a_iff, isOptimalCMCBranch3b_iff,
    isOptimalCMCBranch3c_iff, h3a, h3b, h3c]

private lemma eq_of_isMinOn_of_strictConvexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} (hD : Convex ℝ D) {f : E → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {a₁ a₂ : E} (ha₁ : a₁ ∈ D) (ha₂ : a₂ ∈ D)
    (hmin₁ : IsMinOn f D a₁) (hmin₂ : IsMinOn f D a₂) : a₁ = a₂ := by
  by_contra hne
  have hmid : ((1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • a₂) ∈ D :=
    hD ha₁ ha₂ (by norm_num) (by norm_num) (by norm_num)
  have hlt := hf.2 trivial trivial hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle₁ : f a₁ ≤ f ((1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • a₂) := hmin₁ hmid
  have hle₂ : f a₂ ≤ f a₁ := hmin₂ ha₁
  have hle₃ : f a₁ ≤ f a₂ := hmin₁ ha₂
  simp only [smul_eq_mul] at hlt
  linarith

/-- Uniqueness of the CMC algorithm step under a convex state constraint set `S m` and a
strictly convex objective `cost`: any two solutions `a₁`, `a₂` satisfying `IsCMCAlgorithmStep`
coincide. -/
theorem isCMCAlgorithmStep_eq_of_strictConvexOn {ρ aBar dt : ℝ} {N_tilde : ℕ}
    {S : M → Set (Fin d ⊕ Fin d → ℝ)} {s_k : M → Fin d ⊕ Fin d → ℝ} {m : M}
    {cost : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hS : Convex ℝ (S m)) (hcost : StrictConvexOn ℝ Set.univ cost)
    {a₁ a₂ : Fin N → EuclideanSpace ℝ (Fin d)}
    (h₁ : IsCMCAlgorithmStep ρ aBar dt N_tilde S s_k m cost a₁)
    (h₂ : IsCMCAlgorithmStep ρ aBar dt N_tilde S s_k m cost a₂) : a₁ = a₂ := by
  rcases h₁ with h1a | ⟨hn1a, h1b⟩ | ⟨hn1a, hn1b, h1c⟩ <;>
    rcases h₂ with h2a | ⟨hn2a, h2b⟩ | ⟨hn2a, hn2b, h2c⟩
  · exact eq_of_isMinOn_of_strictConvexOn (convex_setOf_isFeasibleCMCBranch3a ρ aBar dt S s_k m hS)
      hcost h1a.2.1 h2a.2.1 h1a.2.2.1 h2a.2.2.1
  · exact absurd ⟨a₁, h1a⟩ hn2a
  · exact absurd ⟨a₁, h1a⟩ hn2a
  · exact absurd ⟨a₂, h2a⟩ hn1a
  · exact eq_of_isMinOn_of_strictConvexOn (convex_setOf_isFeasibleCMCBranch3b ρ aBar dt S s_k m hS)
      hcost h1b.1 h2b.1 h1b.2.1 h2b.2.1
  · exact absurd ⟨a₁, h1b⟩ hn2b
  · exact absurd ⟨a₂, h2a⟩ hn1a
  · exact absurd ⟨a₂, h2b⟩ hn1b
  · exact eq_of_isMinOn_of_strictConvexOn (convex_setOf_isFeasibleCMCBranch3c ρ aBar dt S s_k m hS)
      hcost h1c.2.1 h2c.2.1 h1c.2.2 h2c.2.2

/-- Equivalence of `IsCMCAlgorithmStep` with the procedural three-branch cascade under a convex
state constraint set `S m` and a strictly convex objective `cost`: each branch has at most one
minimizer, and fallthrough from Branch `(3a)` (resp. `(3b)`) occurs precisely when the branch is
disabled/infeasible or its unique minimizer fails horizon confirmation (Eq. (27)). -/
theorem isCMCAlgorithmStep_iff_procedural_of_strictConvexOn {ρ aBar dt : ℝ} {N_tilde : ℕ}
    {S : M → Set (Fin d ⊕ Fin d → ℝ)} {s_k : M → Fin d ⊕ Fin d → ℝ} {m : M}
    {cost : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hS : Convex ℝ (S m)) (hcost : StrictConvexOn ℝ Set.univ cost)
    {a_star : Fin N → EuclideanSpace ℝ (Fin d)} :
    IsCMCAlgorithmStep ρ aBar dt N_tilde S s_k m cost a_star ↔
      (IsOptimalCMCBranch3a ρ aBar dt N_tilde S s_k m cost a_star ∨
        ((contingencyHorizon aBar dt (cmcVel (s_k m)) < N_tilde →
          ∀ a, IsFeasibleCMCBranch3a ρ aBar dt S s_k m a →
            IsMinOn cost {a' | IsFeasibleCMCBranch3a ρ aBar dt S s_k m a'} a →
            ¬ IsConfirmedHorizon aBar dt (s_k m)
                (contingencyHorizon aBar dt (cmcVel (s_k m)) + 1) a) ∧
          IsOptimalCMCBranch3b ρ aBar dt S s_k m cost a_star) ∨
        ((contingencyHorizon aBar dt (cmcVel (s_k m)) < N_tilde →
          ∀ a, IsFeasibleCMCBranch3a ρ aBar dt S s_k m a →
            IsMinOn cost {a' | IsFeasibleCMCBranch3a ρ aBar dt S s_k m a'} a →
            ¬ IsConfirmedHorizon aBar dt (s_k m)
                (contingencyHorizon aBar dt (cmcVel (s_k m)) + 1) a) ∧
          (∀ a, IsFeasibleCMCBranch3b ρ aBar dt S s_k m a →
            IsMinOn cost {a' | IsFeasibleCMCBranch3b ρ aBar dt S s_k m a'} a →
            ¬ IsConfirmedHorizon aBar dt (s_k m)
                (contingencyHorizon aBar dt (cmcVel (s_k m))) a) ∧
          IsOptimalCMCBranch3c ρ aBar dt S s_k m cost a_star)) ∧
      (∀ a₁ a₂,
        IsFeasibleCMCBranch3a ρ aBar dt S s_k m a₁ →
          IsMinOn cost {a' | IsFeasibleCMCBranch3a ρ aBar dt S s_k m a'} a₁ →
          IsFeasibleCMCBranch3a ρ aBar dt S s_k m a₂ →
          IsMinOn cost {a' | IsFeasibleCMCBranch3a ρ aBar dt S s_k m a'} a₂ → a₁ = a₂) ∧
      (∀ a₁ a₂,
        IsFeasibleCMCBranch3b ρ aBar dt S s_k m a₁ →
          IsMinOn cost {a' | IsFeasibleCMCBranch3b ρ aBar dt S s_k m a'} a₁ →
          IsFeasibleCMCBranch3b ρ aBar dt S s_k m a₂ →
          IsMinOn cost {a' | IsFeasibleCMCBranch3b ρ aBar dt S s_k m a'} a₂ → a₁ = a₂) ∧
      (∀ a₁ a₂,
        IsFeasibleCMCBranch3c ρ aBar dt S s_k m a₁ →
          IsMinOn cost {a' | IsFeasibleCMCBranch3c ρ aBar dt S s_k m a'} a₁ →
          IsFeasibleCMCBranch3c ρ aBar dt S s_k m a₂ →
          IsMinOn cost {a' | IsFeasibleCMCBranch3c ρ aBar dt S s_k m a'} a₂ → a₁ = a₂) := by
  have huniq3a : ∀ a₁ a₂,
      IsFeasibleCMCBranch3a ρ aBar dt S s_k m a₁ →
        IsMinOn cost {a' | IsFeasibleCMCBranch3a ρ aBar dt S s_k m a'} a₁ →
        IsFeasibleCMCBranch3a ρ aBar dt S s_k m a₂ →
        IsMinOn cost {a' | IsFeasibleCMCBranch3a ρ aBar dt S s_k m a'} a₂ → a₁ = a₂ :=
    fun a₁ a₂ ha₁ hm₁ ha₂ hm₂ ↦ eq_of_isMinOn_of_strictConvexOn
      (convex_setOf_isFeasibleCMCBranch3a ρ aBar dt S s_k m hS) hcost ha₁ ha₂ hm₁ hm₂
  have huniq3b : ∀ a₁ a₂,
      IsFeasibleCMCBranch3b ρ aBar dt S s_k m a₁ →
        IsMinOn cost {a' | IsFeasibleCMCBranch3b ρ aBar dt S s_k m a'} a₁ →
        IsFeasibleCMCBranch3b ρ aBar dt S s_k m a₂ →
        IsMinOn cost {a' | IsFeasibleCMCBranch3b ρ aBar dt S s_k m a'} a₂ → a₁ = a₂ :=
    fun a₁ a₂ ha₁ hm₁ ha₂ hm₂ ↦ eq_of_isMinOn_of_strictConvexOn
      (convex_setOf_isFeasibleCMCBranch3b ρ aBar dt S s_k m hS) hcost ha₁ ha₂ hm₁ hm₂
  have huniq3c : ∀ a₁ a₂,
      IsFeasibleCMCBranch3c ρ aBar dt S s_k m a₁ →
        IsMinOn cost {a' | IsFeasibleCMCBranch3c ρ aBar dt S s_k m a'} a₁ →
        IsFeasibleCMCBranch3c ρ aBar dt S s_k m a₂ →
        IsMinOn cost {a' | IsFeasibleCMCBranch3c ρ aBar dt S s_k m a'} a₂ → a₁ = a₂ :=
    fun a₁ a₂ ha₁ hm₁ ha₂ hm₂ ↦ eq_of_isMinOn_of_strictConvexOn
      (convex_setOf_isFeasibleCMCBranch3c ρ aBar dt S s_k m hS) hcost ha₁ ha₂ hm₁ hm₂
  have h3a_iff : (¬ ∃ a, IsOptimalCMCBranch3a ρ aBar dt N_tilde S s_k m cost a) ↔
      (contingencyHorizon aBar dt (cmcVel (s_k m)) < N_tilde →
        ∀ a, IsFeasibleCMCBranch3a ρ aBar dt S s_k m a →
          IsMinOn cost {a' | IsFeasibleCMCBranch3a ρ aBar dt S s_k m a'} a →
          ¬ IsConfirmedHorizon aBar dt (s_k m)
              (contingencyHorizon aBar dt (cmcVel (s_k m)) + 1) a) := by
    simp only [isOptimalCMCBranch3a_iff, not_exists, not_and]; exact forall_comm
  have h3b_iff : (¬ ∃ a, IsOptimalCMCBranch3b ρ aBar dt S s_k m cost a) ↔
      (∀ a, IsFeasibleCMCBranch3b ρ aBar dt S s_k m a →
        IsMinOn cost {a' | IsFeasibleCMCBranch3b ρ aBar dt S s_k m a'} a →
        ¬ IsConfirmedHorizon aBar dt (s_k m)
            (contingencyHorizon aBar dt (cmcVel (s_k m))) a) := by
    simp only [isOptimalCMCBranch3b_iff, not_exists, not_and]
  refine ⟨fun h ↦ ⟨?_, huniq3a, huniq3b, huniq3c⟩, fun h ↦ ?_⟩
  · rwa [isCMCAlgorithmStep_def, h3a_iff, h3b_iff] at h
  · rw [isCMCAlgorithmStep_def, h3a_iff, h3b_iff]
    exact h.1

end CMCAlgorithm

/-! ### Limited sensor range and redundant collision-avoidance threshold -/

section SensorRange
variable {d : ℕ}

/-- Maximum braking displacement bound $\frac{1}{2}\,\Delta t\,\tilde{N}_{\max}\,\bar{v}$ under
velocity bound `vBar`. -/
@[nolint defsWithUnderscore]
noncomputable def maxBrakingBound (vBar aBar dt : ℝ) : ℝ :=
  dt * (maxContingencyHorizon vBar aBar dt : ℝ) / 2 * vBar

theorem maxBrakingBound_def (vBar aBar dt : ℝ) :
    maxBrakingBound vBar aBar dt = dt * (maxContingencyHorizon vBar aBar dt : ℝ) / 2 * vBar := by
  rfl

private lemma dist_contingencyStepTraj_self_le {dt vBar : ℝ} {K : ℕ} (hdt : 0 < dt)
    {s : Fin d ⊕ Fin d → ℝ} (hv : ‖cmcVel s‖ ≤ vBar) (hK : 0 < K ∨ cmcVel s = 0) (i : ℕ) :
    dist (cmcPos (contingencyStepTraj dt K s i)) (cmcPos s) ≤ dt * (K : ℝ) / 2 * vBar := by
  have hvBar : 0 ≤ vBar := (norm_nonneg _).trans hv
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · rw [contingencyStepTraj_zero_horizon_of_vel_eq_zero dt (hK.resolve_left (Nat.lt_irrefl 0)) i,
      dist_self]; positivity
  · set m := min i K; have hm_le : m ≤ K := Nat.min_le_right i K
    have hst : contingencyStepTraj dt K s i = contingencyStepTraj dt K s m := by
      by_cases hi : i ≤ K
      · simp [m, Nat.min_eq_left hi]
      · simp [m, Nat.min_eq_right (Nat.le_of_not_ge hi),
          contingencyStepTraj_eq_of_le hdt hKpos (Nat.le_of_not_ge hi)]
    rw [hst, cmcPos_contingencyStepTraj_of_le hdt hKpos hm_le, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
    have hmK : (m : ℝ) ≤ K := Nat.cast_le.mpr hm_le
    have h2Km : 0 ≤ 2 * (K : ℝ) - m := by linarith
    have hcoef_le : dt * (m : ℝ) * (2 * (K : ℝ) - m) / (2 * (K : ℝ)) ≤ dt * (K : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg ((K : ℝ) - m)]
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul hcoef_le hv (norm_nonneg _) (by positivity)

/-- Every canonical contingency position `contingencyPos aBar dt s i` stays within
`maxBrakingBound vBar aBar dt` of `cmcPos s` when `‖cmcVel s‖ ≤ vBar` (`0 < aBar`, `0 < dt`). -/
theorem dist_contingencyPos_self_le_maxBrakingBound {vBar aBar dt : ℝ} (ha : 0 < aBar)
    (hdt : 0 < dt) {s : Fin d ⊕ Fin d → ℝ} (hv : ‖cmcVel s‖ ≤ vBar) (i : ℕ) :
    dist (contingencyPos aBar dt s i) (cmcPos s) ≤ maxBrakingBound vBar aBar dt := by
  have hvBar : 0 ≤ vBar := (norm_nonneg _).trans hv
  set K := contingencyHorizon aBar dt (cmcVel s)
  have hK_max : (K : ℝ) ≤ maxContingencyHorizon vBar aBar dt :=
    Nat.cast_le.mpr (contingencyHorizon_le_maxContingencyHorizon ha hdt hv)
  have hor : 0 < K ∨ cmcVel s = 0 := by
    rcases Nat.eq_zero_or_pos K with h0 | hpos
    · exact Or.inr ((contingencyHorizon_eq_zero_iff ha hdt _).mp h0)
    · exact Or.inl hpos
  rw [contingencyPos_def, contingencyTraj_def]
  exact (dist_contingencyStepTraj_self_le hdt hv hor i).trans (by rw [maxBrakingBound_def]; gcongr)

/-- Sensor-range collision-avoidance omission criterion: when both agents satisfy velocity bound
`vBar`, agent `m` satisfies `‖a₀‖ ≤ aBar`, one-step velocity bound `vBar`, and candidate horizon
`N_hat ≤ maxContingencyHorizon vBar aBar dt`, and `dist (cmcPos s_m) (cmcPos s_j)` is at least
`2 * ρ + 2 * (dt * vBar + dt ^ 2 / 2 * aBar) + 6 * maxBrakingBound vBar aBar dt` (`ρ > 0`), the
bisecting half-space constraint at step `i` holds automatically. -/
theorem mem_ctgAvoidanceHalfSpace_of_sensor_range_threshold {ρ vBar aBar dt : ℝ} {N_hat : ℕ}
    {s_m s_j : Fin d ⊕ Fin d → ℝ} {a₀ : EuclideanSpace ℝ (Fin d)} (hρ : 0 < ρ) (ha : 0 < aBar)
    (hdt : 0 < dt) (hvm : ‖cmcVel s_m‖ ≤ vBar) (hvj : ‖cmcVel s_j‖ ≤ vBar) (ha₀ : ‖a₀‖ ≤ aBar)
    (hv₁ : ‖cmcVel (ftocpCtgState dt N_hat s_m a₀ 1)‖ ≤ vBar)
    (hN_le : N_hat ≤ maxContingencyHorizon vBar aBar dt)
    (hN_or : 0 < N_hat ∨ cmcVel (ftocpCtgState dt N_hat s_m a₀ 1) = 0)
    (hdist : 2 * ρ + 2 * (dt * vBar + dt ^ 2 / 2 * aBar) + 6 * maxBrakingBound vBar aBar dt ≤
      dist (cmcPos s_m) (cmcPos s_j)) (i : ℕ) :
    cmcPos (ftocpCtgState dt N_hat s_m a₀ i) ∈ ctgAvoidanceHalfSpace ρ aBar dt s_m s_j i := by
  have hvBar : 0 ≤ vBar := (norm_nonneg _).trans hvm
  have hB : 0 ≤ maxBrakingBound vBar aBar dt := by rw [maxBrakingBound_def]; positivity
  have hstep_nn : 0 ≤ dt * vBar + dt ^ 2 / 2 * aBar := by positivity
  have hpm := dist_contingencyPos_self_le_maxBrakingBound ha hdt hvm i
  have hpj := dist_contingencyPos_self_le_maxBrakingBound ha hdt hvj i
  have hxm : dist (cmcPos (ftocpCtgState dt N_hat s_m a₀ i)) (cmcPos s_m) ≤
      dt * vBar + dt ^ 2 / 2 * aBar + maxBrakingBound vBar aBar dt := by
    rcases i with _ | j
    · simp only [ftocpCtgState_zero, dist_self]; positivity
    · rw [ftocpCtgState_succ_eq_contingencyStepTraj hdt hN_or j]
      have hd1 : dist (cmcPos (ftocpCtgState dt N_hat s_m a₀ 1)) (cmcPos s_m) ≤
          dt * vBar + dt ^ 2 / 2 * aBar := by
        rw [cmcPos_ftocpCtgState_one, add_assoc, dist_eq_norm, add_sub_cancel_left]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hdt.le, abs_of_nonneg (by positivity)]; gcongr
      have hd2 : dist (cmcPos (contingencyStepTraj dt N_hat (ftocpCtgState dt N_hat s_m a₀ 1) j))
          (cmcPos (ftocpCtgState dt N_hat s_m a₀ 1)) ≤ maxBrakingBound vBar aBar dt := by
        refine (dist_contingencyStepTraj_self_le hdt hv₁ hN_or j).trans ?_
        have hNcast : (N_hat : ℝ) ≤ maxContingencyHorizon vBar aBar dt := Nat.cast_le.mpr hN_le
        rw [maxBrakingBound_def]; gcongr
      exact (dist_triangle _ _ _).trans (add_le_add hd2 hd1) |>.trans_eq (add_comm _ _)
  set p_m := contingencyPos aBar dt s_m i; set p_j := contingencyPos aBar dt s_j i
  set x_m := cmcPos (ftocpCtgState dt N_hat s_m a₀ i)
  have htri1 := dist_triangle (cmcPos s_m) p_m (cmcPos s_j)
  have htri2 := dist_triangle p_m p_j (cmcPos s_j)
  have htri_xm := dist_triangle x_m (cmcPos s_m) p_m
  rw [dist_comm (cmcPos s_m) p_m] at htri1 htri_xm
  have hp_ne : p_m ≠ p_j := dist_pos.mp (by linarith)
  rw [ctgAvoidanceHalfSpace_def, mem_bisectorHalfSpace_iff, bisectorBound_def, bisectorDist_eq_dist]
  have hcs : inner ℝ (bisectorNormal p_m p_j) (x_m - p_m) ≤ dist x_m p_m := by
    calc
      inner ℝ (bisectorNormal p_m p_j) (x_m - p_m)
        ≤ ‖bisectorNormal p_m p_j‖ * ‖x_m - p_m‖ := real_inner_le_norm _ _
      _ = dist x_m p_m := by rw [norm_bisectorNormal hp_ne, one_mul, dist_eq_norm]
  rw [inner_sub_right] at hcs; linarith

end SensorRange

end Papers.arxiv_2512_20391
