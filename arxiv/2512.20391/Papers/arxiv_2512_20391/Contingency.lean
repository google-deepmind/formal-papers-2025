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

public import Papers.arxiv_2512_20391.Defs
public import Mathlib.Geometry.Euclidean.PerpBisector

/-!
# Contingency Plans and Perpendicular Bisecting Hyperplane Collision Avoidance

Formalization of Section IV of Georg Schildbach, *Contingency Model-based Control (CMC) for
Communicationless Cooperative Collision Avoidance in Robot Swarms* (`arXiv:2512.20391v3`), proved
under standard Lean axioms:

1. **Contingency horizon and constant-deceleration contingency trajectories**: stopping horizon
   `contingencyHorizon` and uniform upper bound `maxContingencyHorizon`, scalar and vector
   deceleration profiles `contingencySignedAccel`, `contingencyStepAccel`, and `contingencyAccel`,
   rolled-out contingency trajectories `contingencyStepTraj` and `contingencyTraj` with closed-form
   linear velocity decrease and quadratic position evaluations, post-horizon stationarity, and the
   one-step horizon-shift identity `contingencyStepTraj_succ_eq`.
2. **Perpendicular bisecting hyperplane collision avoidance**: inter-agent distance `bisectorDist`,
   unit normal `bisectorNormal`, tightened scalar offset `bisectorBound`, convex half-space
   `bisectorHalfSpace`, exact geometric identification of the untightened boundary ($\rho = 0$) with
   Mathlib's `AffineSubspace.perpBisector` (`mem_perpBisector_iff_inner_bisectorNormal_eq`) and
   Voronoi proximity (`mem_bisectorHalfSpace_zero_iff_dist_le`), mutual $2\rho$-separation soundness
   `isCollisionFreePair_of_mem_bisectorHalfSpace`, and contingency-indexed avoidance constraints
   `ctgAgentDist`, `ctgBisectorNormal`, `ctgBisectorBound`, and `ctgAvoidanceHalfSpace`.

## Main declarations

- `Papers.arxiv_2512_20391.contingencyHorizon`,
  `Papers.arxiv_2512_20391.maxContingencyHorizon`,
  `Papers.arxiv_2512_20391.contingencySignedAccel`,
  `Papers.arxiv_2512_20391.contingencyStepAccel`, `Papers.arxiv_2512_20391.contingencyAccel`,
  `Papers.arxiv_2512_20391.norm_contingencyAccel_le`,
  `Papers.arxiv_2512_20391.contingencyStepTraj`, `Papers.arxiv_2512_20391.contingencyTraj`,
  `Papers.arxiv_2512_20391.contingencyPos`, `Papers.arxiv_2512_20391.contingencyVel`,
  `Papers.arxiv_2512_20391.cmcVel_contingencyStepTraj_of_le`,
  `Papers.arxiv_2512_20391.cmcPos_contingencyStepTraj_of_le`,
  `Papers.arxiv_2512_20391.contingencyStepTraj_eq_of_le`,
  `Papers.arxiv_2512_20391.contingencyStepTraj_succ_eq`.
- `Papers.arxiv_2512_20391.bisectorDist`, `Papers.arxiv_2512_20391.bisectorNormal`,
  `Papers.arxiv_2512_20391.bisectorBound`, `Papers.arxiv_2512_20391.bisectorHalfSpace`,
  `Papers.arxiv_2512_20391.mem_perpBisector_iff_inner_bisectorNormal_eq`,
  `Papers.arxiv_2512_20391.mem_bisectorHalfSpace_zero_iff_dist_le`,
  `Papers.arxiv_2512_20391.isCollisionFreePair_of_mem_bisectorHalfSpace`,
  `Papers.arxiv_2512_20391.convex_bisectorHalfSpace`,
  `Papers.arxiv_2512_20391.ctgAgentDist`, `Papers.arxiv_2512_20391.ctgBisectorNormal`,
  `Papers.arxiv_2512_20391.ctgBisectorBound`,
  `Papers.arxiv_2512_20391.ctgAvoidanceHalfSpace`,
  `Papers.arxiv_2512_20391.ctgAvoidanceHalfSpace_eq_of_le_maxContingencyHorizon`.

## Source correspondence

In `MultiAgentMPC_vf.tex` (`arXiv:2512.20391v3`):
- Section IV (`MultiAgentMPC_vf.tex:329-384`) and Remark 6 (`MultiAgentMPC_vf.tex:381-383`):
  `contingencyHorizon`, `maxContingencyHorizon`, `contingencySignedAccel`, `contingencyStepAccel`,
  `contingencyAccel`, `contingencySignedAccel_div_norm_smul_eq`, `norm_contingencyStepAccel_le`,
  `norm_contingencyAccel_le`, `contingencyStepTraj`, `contingencyTraj`, `contingencyPos`,
  `contingencyVel`, `cmcVel_contingencyStepTraj_of_le`, `cmcPos_contingencyStepTraj_of_le`,
  `contingencyStepTraj_eq_of_le`, `contingencyTraj_eq_of_le`, `contingencyStepTraj_succ_eq`.
- Section IV-B (`MultiAgentMPC_vf.tex:385-437`) and Eq. (15) (`MultiAgentMPC_vf.tex:418-427`):
  `bisectorDist`, `bisectorNormal`, `bisectorBound`, `bisectorHalfSpace`,
  `mem_perpBisector_iff_inner_bisectorNormal_eq`, `mem_bisectorHalfSpace_zero_iff_dist_le`,
  `isCollisionFreePair_of_mem_bisectorHalfSpace`, `self_mem_bisectorHalfSpace_iff`,
  `convex_bisectorHalfSpace`, `ctgAgentDist`, `ctgBisectorNormal`, `ctgBisectorBound`,
  `ctgAvoidanceHalfSpace`, `ctgAvoidanceHalfSpace_eq_of_le_maxContingencyHorizon`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_20391

/-! ### Contingency horizon and constant-deceleration contingency trajectories -/

section ContingencyPlan

/-- Contingency stopping horizon $\tilde{N} = \lceil \|\mathbf{v}\|_2 / (\bar{a}\,\Delta t) \rceil$
for velocity `v`, acceleration bound `aBar`, and sampling time `dt`. -/
@[nolint defsWithUnderscore]
noncomputable def contingencyHorizon {d : ℕ} (aBar dt : ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℕ :=
  ⌈‖v‖ / (aBar * dt)⌉₊

theorem contingencyHorizon_def {d : ℕ} (aBar dt : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    contingencyHorizon aBar dt v = ⌈‖v‖ / (aBar * dt)⌉₊ := by rfl

/-- Uniform upper bound $\tilde{N}_{\max} = \lceil \bar{v} / (\bar{a}\,\Delta t) \rceil$ on the
contingency horizon under velocity bound `vBar`. -/
@[nolint defsWithUnderscore]
noncomputable def maxContingencyHorizon (vBar aBar dt : ℝ) : ℕ :=
  ⌈vBar / (aBar * dt)⌉₊

theorem maxContingencyHorizon_def (vBar aBar dt : ℝ) :
    maxContingencyHorizon vBar aBar dt = ⌈vBar / (aBar * dt)⌉₊ := by rfl

@[simp, grind =]
lemma contingencyHorizon_zero {d : ℕ} (aBar dt : ℝ) :
    contingencyHorizon aBar dt (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [contingencyHorizon_def]

/-- For `aBar > 0` and `dt > 0`, the contingency horizon vanishes if and only if the velocity is
zero. -/
theorem contingencyHorizon_eq_zero_iff {d : ℕ} {aBar dt : ℝ} (ha : 0 < aBar) (hdt : 0 < dt)
    (v : EuclideanSpace ℝ (Fin d)) :
    contingencyHorizon aBar dt v = 0 ↔ v = 0 := by
  rw [contingencyHorizon_def, Nat.ceil_eq_zero, div_le_iff₀ (mul_pos ha hdt), zero_mul]
  exact ⟨fun h ↦ norm_le_zero_iff.mp h, fun h ↦ by simp [h]⟩

/-- For `aBar > 0`, `dt > 0`, and `‖v‖ ≤ vBar`, the contingency horizon is bounded above by
`maxContingencyHorizon vBar aBar dt`. -/
theorem contingencyHorizon_le_maxContingencyHorizon {d : ℕ} {vBar aBar dt : ℝ}
    {v : EuclideanSpace ℝ (Fin d)} (ha : 0 < aBar) (hdt : 0 < dt) (hv : ‖v‖ ≤ vBar) :
    contingencyHorizon aBar dt v ≤ maxContingencyHorizon vBar aBar dt := by
  rw [contingencyHorizon_def, maxContingencyHorizon_def]
  exact Nat.ceil_mono (div_le_div_of_nonneg_right hv (mul_pos ha hdt).le)

/-- Upper-bound characterization of `contingencyHorizon` for `aBar > 0` and `dt > 0`. -/
theorem contingencyHorizon_le_iff {d : ℕ} {aBar dt : ℝ} (ha : 0 < aBar) (hdt : 0 < dt)
    (v : EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    contingencyHorizon aBar dt v ≤ K ↔ ‖v‖ ≤ aBar * (K : ℝ) * dt := by
  rw [contingencyHorizon_def, Nat.ceil_le, div_le_iff₀ (mul_pos ha hdt)]
  ring_nf

/-- Exact equality characterization of `contingencyHorizon` at a positive integer horizon `K > 0`
when `aBar > 0` and `dt > 0`. -/
theorem contingencyHorizon_eq_iff_of_pos {d : ℕ} {aBar dt : ℝ} {K : ℕ} (ha : 0 < aBar)
    (hdt : 0 < dt) (hK : 0 < K) (v : EuclideanSpace ℝ (Fin d)) :
    contingencyHorizon aBar dt v = K ↔
      aBar * ((K - 1 : ℕ) : ℝ) * dt < ‖v‖ ∧ ‖v‖ ≤ aBar * (K : ℝ) * dt := by
  have hle : ∀ M : ℕ, contingencyHorizon aBar dt v ≤ M ↔ ‖v‖ ≤ aBar * (M : ℝ) * dt :=
    contingencyHorizon_le_iff ha hdt v
  refine ⟨fun h ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · refine ⟨?_, (hle K).mp h.le⟩
    by_contra! hnot
    have hle1 : contingencyHorizon aBar dt v ≤ K - 1 := (hle (K - 1)).mpr hnot
    omega
  · have hhi' : contingencyHorizon aBar dt v ≤ K := (hle K).mpr hhi
    have hnot : ¬ contingencyHorizon aBar dt v ≤ K - 1 := by
      rw [hle (K - 1)]
      linarith
    omega

/-- Signed scalar deceleration $\tilde{a} = -\|\mathbf{v}\|_2 / (K\,\Delta t)$ along the velocity
direction over an integer horizon `K`. -/
@[nolint defsWithUnderscore]
noncomputable def contingencySignedAccel {d : ℕ} (dt : ℝ) (K : ℕ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -‖v‖ / ((K : ℝ) * dt)

theorem contingencySignedAccel_def {d : ℕ} (dt : ℝ) (K : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    contingencySignedAccel dt K v = -‖v‖ / ((K : ℝ) * dt) := by rfl

/-- Constant-deceleration input profile $\tilde{\mathbf{a}}_i = -(1 / (K\,\Delta t)) \mathbf{v}$
for $i < K$ and $0$ for $i \ge K$. -/
@[nolint defsWithUnderscore]
noncomputable def contingencyStepAccel {d : ℕ} (dt : ℝ) (K : ℕ) (v : EuclideanSpace ℝ (Fin d))
    (i : ℕ) : EuclideanSpace ℝ (Fin d) :=
  if i < K then (-(1 / ((K : ℝ) * dt))) • v else 0

theorem contingencyStepAccel_def {d : ℕ} (dt : ℝ) (K : ℕ) (v : EuclideanSpace ℝ (Fin d))
    (i : ℕ) :
    contingencyStepAccel dt K v i = if i < K then (-(1 / ((K : ℝ) * dt))) • v else 0 := by rfl

@[simp, grind =]
lemma contingencyStepAccel_of_lt {d : ℕ} {dt : ℝ} {K i : ℕ} (hi : i < K)
    (v : EuclideanSpace ℝ (Fin d)) :
    contingencyStepAccel dt K v i = (-(1 / ((K : ℝ) * dt))) • v := by
  simp [contingencyStepAccel_def, hi]

@[simp, grind =]
lemma contingencyStepAccel_of_le {d : ℕ} {dt : ℝ} {K i : ℕ} (hi : K ≤ i)
    (v : EuclideanSpace ℝ (Fin d)) :
    contingencyStepAccel dt K v i = 0 := by
  simp [contingencyStepAccel_def, Nat.not_lt.mpr hi]

/-- At zero deceleration horizon `K = 0`, `contingencyStepAccel` is identically zero. -/
lemma contingencyStepAccel_zero_horizon {d : ℕ} (dt : ℝ) (v : EuclideanSpace ℝ (Fin d)) (i : ℕ) :
    contingencyStepAccel dt 0 v i = 0 :=
  contingencyStepAccel_of_le (Nat.zero_le i) v

@[simp, grind =]
lemma contingencyStepAccel_zero_vel {d : ℕ} (dt : ℝ) (K i : ℕ) :
    contingencyStepAccel dt K (0 : EuclideanSpace ℝ (Fin d)) i = 0 := by
  simp [contingencyStepAccel_def]

/-- Contingency deceleration sequence $\tilde{\mathbf{a}}_{i|k}$ using the agent's canonical
contingency horizon `contingencyHorizon aBar dt v`. -/
@[nolint defsWithUnderscore]
noncomputable def contingencyAccel {d : ℕ} (aBar dt : ℝ) (v : EuclideanSpace ℝ (Fin d)) (i : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  contingencyStepAccel dt (contingencyHorizon aBar dt v) v i

theorem contingencyAccel_def {d : ℕ} (aBar dt : ℝ) (v : EuclideanSpace ℝ (Fin d)) (i : ℕ) :
    contingencyAccel aBar dt v i = contingencyStepAccel dt (contingencyHorizon aBar dt v) v i := by
  rfl

/-- Compatibility between the unit-direction scalar formula
$\tilde{a} (\mathbf{v} / \|\mathbf{v}\|)$ and `contingencyStepAccel` for nonzero velocity `v ≠ 0`
and `i < K`. -/
theorem contingencySignedAccel_div_norm_smul_eq {d : ℕ} {dt : ℝ} {K i : ℕ}
    {v : EuclideanSpace ℝ (Fin d)} (hi : i < K) (hv : v ≠ 0) :
    (contingencySignedAccel dt K v / ‖v‖) • v = contingencyStepAccel dt K v i := by
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [contingencyStepAccel_of_lt hi, contingencySignedAccel_def]
  congr 1
  field_simp [hnorm]

/-- Input norm bound for `contingencyStepAccel`: whenever `0 ≤ aBar`, `0 < dt`, and
`‖v‖ ≤ aBar * K * dt`, every step satisfies `‖contingencyStepAccel dt K v i‖ ≤ aBar`. -/
theorem norm_contingencyStepAccel_le {d : ℕ} {aBar dt : ℝ} {K : ℕ}
    {v : EuclideanSpace ℝ (Fin d)} (ha : 0 ≤ aBar) (hdt : 0 < dt)
    (hv : ‖v‖ ≤ aBar * (K : ℝ) * dt) (i : ℕ) :
    ‖contingencyStepAccel dt K v i‖ ≤ aBar := by
  rw [contingencyStepAccel_def]
  split_ifs with hi
  · have hKpos : (0 : ℝ) < (K : ℝ) * dt := mul_pos (Nat.cast_pos.mpr (by omega)) hdt
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hKpos), one_div,
      inv_mul_eq_div, div_le_iff₀ hKpos]
    linarith
  · simpa using ha

/-- Input feasibility of the canonical contingency acceleration `contingencyAccel`: for
`aBar > 0` and `dt > 0`, `‖contingencyAccel aBar dt v i‖ ≤ aBar` holds for all `i`. -/
theorem norm_contingencyAccel_le {d : ℕ} {aBar dt : ℝ} (ha : 0 < aBar) (hdt : 0 < dt)
    (v : EuclideanSpace ℝ (Fin d)) (i : ℕ) :
    ‖contingencyAccel aBar dt v i‖ ≤ aBar :=
  norm_contingencyStepAccel_le ha.le hdt
    ((contingencyHorizon_le_iff ha hdt v _).mp le_rfl) i

/-- Contingency state trajectory rolled out over an arbitrary integer deceleration horizon `K` from
initial state `s₀`. -/
@[nolint defsWithUnderscore]
noncomputable def contingencyStepTraj {d : ℕ} (dt : ℝ) (K : ℕ) (s₀ : Fin d ⊕ Fin d → ℝ) :
    ℕ → Fin d ⊕ Fin d → ℝ :=
  doubleIntegratorRollout dt s₀ (contingencyStepAccel dt K (cmcVel s₀))

theorem contingencyStepTraj_def {d : ℕ} (dt : ℝ) (K : ℕ) (s₀ : Fin d ⊕ Fin d → ℝ) :
    contingencyStepTraj dt K s₀ =
      doubleIntegratorRollout dt s₀ (contingencyStepAccel dt K (cmcVel s₀)) := by rfl

@[simp, grind =]
lemma contingencyStepTraj_zero {d : ℕ} (dt : ℝ) (K : ℕ) (s₀ : Fin d ⊕ Fin d → ℝ) :
    contingencyStepTraj dt K s₀ 0 = s₀ := by
  simp [contingencyStepTraj_def]

/-- Canonical contingency state trajectory rolled out from initial state `s₀` using
`contingencyHorizon aBar dt (cmcVel s₀)`. -/
@[nolint defsWithUnderscore]
noncomputable def contingencyTraj {d : ℕ} (aBar dt : ℝ) (s₀ : Fin d ⊕ Fin d → ℝ) :
    ℕ → Fin d ⊕ Fin d → ℝ :=
  contingencyStepTraj dt (contingencyHorizon aBar dt (cmcVel s₀)) s₀

theorem contingencyTraj_def {d : ℕ} (aBar dt : ℝ) (s₀ : Fin d ⊕ Fin d → ℝ) :
    contingencyTraj aBar dt s₀ =
      contingencyStepTraj dt (contingencyHorizon aBar dt (cmcVel s₀)) s₀ := by rfl

@[simp, grind =]
lemma contingencyTraj_zero {d : ℕ} (aBar dt : ℝ) (s₀ : Fin d ⊕ Fin d → ℝ) :
    contingencyTraj aBar dt s₀ 0 = s₀ := by
  simp [contingencyTraj_def]

/-- Predicted position $\tilde{\mathbf{p}}_{i|k}$ along the canonical contingency trajectory. -/
@[nolint defsWithUnderscore]
noncomputable def contingencyPos {d : ℕ} (aBar dt : ℝ) (s₀ : Fin d ⊕ Fin d → ℝ) (i : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  cmcPos (contingencyTraj aBar dt s₀ i)

theorem contingencyPos_def {d : ℕ} (aBar dt : ℝ) (s₀ : Fin d ⊕ Fin d → ℝ) (i : ℕ) :
    contingencyPos aBar dt s₀ i = cmcPos (contingencyTraj aBar dt s₀ i) := by rfl

@[simp, grind =]
lemma contingencyPos_zero {d : ℕ} (aBar dt : ℝ) (s₀ : Fin d ⊕ Fin d → ℝ) :
    contingencyPos aBar dt s₀ 0 = cmcPos s₀ := by
  simp [contingencyPos_def]

/-- Predicted velocity $\tilde{\mathbf{v}}_{i|k}$ along the canonical contingency trajectory. -/
@[nolint defsWithUnderscore]
noncomputable def contingencyVel {d : ℕ} (aBar dt : ℝ) (s₀ : Fin d ⊕ Fin d → ℝ) (i : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  cmcVel (contingencyTraj aBar dt s₀ i)

theorem contingencyVel_def {d : ℕ} (aBar dt : ℝ) (s₀ : Fin d ⊕ Fin d → ℝ) (i : ℕ) :
    contingencyVel aBar dt s₀ i = cmcVel (contingencyTraj aBar dt s₀ i) := by rfl

@[simp, grind =]
lemma contingencyVel_zero {d : ℕ} (aBar dt : ℝ) (s₀ : Fin d ⊕ Fin d → ℝ) :
    contingencyVel aBar dt s₀ 0 = cmcVel s₀ := by
  simp [contingencyVel_def]

/-- Closed-form linearly decreasing velocity along `contingencyStepTraj` for `0 < dt`, `0 < K`,
and `i ≤ K`: $\tilde{\mathbf{v}}_i = (1 - i / K)\,\mathbf{v}_0$. -/
theorem cmcVel_contingencyStepTraj_of_le {d : ℕ} {dt : ℝ} {K i : ℕ} (hdt : 0 < dt) (hK : 0 < K)
    (hi : i ≤ K) (s₀ : Fin d ⊕ Fin d → ℝ) :
    cmcVel (contingencyStepTraj dt K s₀ i) = (1 - (i : ℝ) / (K : ℝ)) • cmcVel s₀ := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hdtne : dt ≠ 0 := hdt.ne'
  induction i with
  | zero => simp
  | succ i ih =>
    have hiK : i < K := Nat.lt_of_succ_le hi
    rw [contingencyStepTraj_def, cmcVel_doubleIntegratorRollout_succ,
      ← contingencyStepTraj_def, ih hiK.le, contingencyStepAccel_of_lt hiK, smul_smul, ← add_smul]
    congr 1
    push_cast
    field_simp [hKne, hdtne]
    ring

/-- Closed-form quadratic position along `contingencyStepTraj` for `0 < dt`, `0 < K`, and
`i ≤ K`: $\tilde{\mathbf{p}}_i = \mathbf{p}_0 + \frac{\Delta t\, i (2K - i)}{2K} \mathbf{v}_0$. -/
theorem cmcPos_contingencyStepTraj_of_le {d : ℕ} {dt : ℝ} {K i : ℕ} (hdt : 0 < dt) (hK : 0 < K)
    (hi : i ≤ K) (s₀ : Fin d ⊕ Fin d → ℝ) :
    cmcPos (contingencyStepTraj dt K s₀ i) =
      cmcPos s₀ + (dt * (i : ℝ) * (2 * (K : ℝ) - (i : ℝ)) / (2 * (K : ℝ))) • cmcVel s₀ := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hdtne : dt ≠ 0 := hdt.ne'
  induction i with
  | zero => simp
  | succ i ih =>
    have hiK : i < K := Nat.lt_of_succ_le hi
    rw [contingencyStepTraj_def, cmcPos_doubleIntegratorRollout_succ,
      ← contingencyStepTraj_def, ih hiK.le, cmcVel_contingencyStepTraj_of_le hdt hK hiK.le,
      contingencyStepAccel_of_lt hiK, smul_smul, smul_smul, add_assoc, ← add_smul, add_assoc,
      ← add_smul]
    congr 2
    push_cast
    field_simp [hKne, hdtne]
    ring

/-- At and beyond a positive deceleration horizon `K ≤ i`, `contingencyStepTraj` has zero velocity
and remains stationary at `contingencyStepTraj dt K s₀ K`. -/
theorem cmcVel_contingencyStepTraj_eq_zero_of_le {d : ℕ} {dt : ℝ} {K i : ℕ} (hdt : 0 < dt)
    (hK : 0 < K) (hi : K ≤ i) (s₀ : Fin d ⊕ Fin d → ℝ) :
    cmcVel (contingencyStepTraj dt K s₀ i) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction m with
  | zero =>
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    simp [cmcVel_contingencyStepTraj_of_le hdt hK le_rfl, div_self hKne]
  | succ m ih =>
    rw [Nat.add_succ, contingencyStepTraj_def, cmcVel_doubleIntegratorRollout_succ,
      ← contingencyStepTraj_def, ih (Nat.le_add_right K m),
      contingencyStepAccel_of_le (Nat.le_add_right K m)]
    simp

/-- Post-horizon stationarity of `contingencyStepTraj` for `0 < dt`, `0 < K`, and `K ≤ i`. -/
theorem contingencyStepTraj_eq_of_le {d : ℕ} {dt : ℝ} {K i : ℕ} (hdt : 0 < dt) (hK : 0 < K)
    (hi : K ≤ i) (s₀ : Fin d ⊕ Fin d → ℝ) :
    contingencyStepTraj dt K s₀ i = contingencyStepTraj dt K s₀ K := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction m with
  | zero => simp
  | succ m ih =>
    have hKm : K ≤ K + m := Nat.le_add_right K m
    have hstep : contingencyStepTraj dt K s₀ (K + m + 1) = contingencyStepTraj dt K s₀ (K + m) := by
      rw [← cmcStateVec_cmcPos_cmcVel (contingencyStepTraj dt K s₀ (K + m + 1)),
        ← cmcStateVec_cmcPos_cmcVel (contingencyStepTraj dt K s₀ (K + m)),
        contingencyStepTraj_def, cmcPos_doubleIntegratorRollout_succ,
        cmcVel_doubleIntegratorRollout_succ, ← contingencyStepTraj_def,
        cmcVel_contingencyStepTraj_eq_zero_of_le hdt hK hKm,
        contingencyStepAccel_of_le hKm]
      simp
    rw [Nat.add_succ, hstep, ih hKm]

/-- At rest (`cmcVel s₀ = 0`) with horizon `K = 0`, `contingencyStepTraj` stays at `s₀` for all
steps `i`. -/
theorem contingencyStepTraj_zero_horizon_of_vel_eq_zero {d : ℕ} (dt : ℝ)
    {s₀ : Fin d ⊕ Fin d → ℝ} (hv : cmcVel s₀ = 0) (i : ℕ) :
    contingencyStepTraj dt 0 s₀ i = s₀ := by
  induction i with
  | zero => exact contingencyStepTraj_zero dt 0 s₀
  | succ i ih =>
    have hstep : contingencyStepTraj dt 0 s₀ (i + 1) = contingencyStepTraj dt 0 s₀ i := by
      rw [← cmcStateVec_cmcPos_cmcVel (contingencyStepTraj dt 0 s₀ (i + 1)),
        ← cmcStateVec_cmcPos_cmcVel (contingencyStepTraj dt 0 s₀ i),
        contingencyStepTraj_def, cmcPos_doubleIntegratorRollout_succ,
        cmcVel_doubleIntegratorRollout_succ, ← contingencyStepTraj_def, ih, hv,
        contingencyStepAccel_zero_horizon]
      simp
    rw [hstep, ih]

/-- At rest (`cmcVel s₀ = 0`) with horizon `K = 0`, the velocity along `contingencyStepTraj` is
identically zero. -/
theorem cmcVel_contingencyStepTraj_zero_horizon_of_vel_eq_zero {d : ℕ} (dt : ℝ)
    {s₀ : Fin d ⊕ Fin d → ℝ} (hv : cmcVel s₀ = 0) (i : ℕ) :
    cmcVel (contingencyStepTraj dt 0 s₀ i) = 0 := by
  rw [contingencyStepTraj_zero_horizon_of_vel_eq_zero dt hv i, hv]

/-- Beyond the canonical contingency horizon, `contingencyVel` vanishes (`0 < aBar`, `0 < dt`). -/
theorem contingencyVel_eq_zero_of_le {d : ℕ} {aBar dt : ℝ} {s₀ : Fin d ⊕ Fin d → ℝ} {i : ℕ}
    (ha : 0 < aBar) (hdt : 0 < dt) (hi : contingencyHorizon aBar dt (cmcVel s₀) ≤ i) :
    contingencyVel aBar dt s₀ i = 0 := by
  rw [contingencyVel_def, contingencyTraj_def]
  rcases Nat.eq_zero_or_pos (contingencyHorizon aBar dt (cmcVel s₀)) with h0 | hpos
  · have hv : cmcVel s₀ = 0 := (contingencyHorizon_eq_zero_iff ha hdt _).mp h0
    rw [h0]
    exact cmcVel_contingencyStepTraj_zero_horizon_of_vel_eq_zero dt hv i
  · exact cmcVel_contingencyStepTraj_eq_zero_of_le hdt hpos hi s₀

/-- Post-horizon stationarity of the canonical contingency state trajectory `contingencyTraj`
(`0 < aBar`, `0 < dt`). -/
theorem contingencyTraj_eq_of_le {d : ℕ} {aBar dt : ℝ} {s₀ : Fin d ⊕ Fin d → ℝ} {i : ℕ}
    (ha : 0 < aBar) (hdt : 0 < dt) (hi : contingencyHorizon aBar dt (cmcVel s₀) ≤ i) :
    contingencyTraj aBar dt s₀ i =
      contingencyTraj aBar dt s₀ (contingencyHorizon aBar dt (cmcVel s₀)) := by
  rw [contingencyTraj_def]
  rcases Nat.eq_zero_or_pos (contingencyHorizon aBar dt (cmcVel s₀)) with h0 | hpos
  · have hv : cmcVel s₀ = 0 := (contingencyHorizon_eq_zero_iff ha hdt _).mp h0
    rw [h0, contingencyStepTraj_zero_horizon_of_vel_eq_zero dt hv i,
      contingencyStepTraj_zero]
  · exact contingencyStepTraj_eq_of_le hdt hpos hi s₀

/-- Post-horizon stationarity of the canonical contingency position `contingencyPos` (`0 < aBar`,
`0 < dt`). -/
theorem contingencyPos_eq_of_le {d : ℕ} {aBar dt : ℝ} {s₀ : Fin d ⊕ Fin d → ℝ} {i : ℕ}
    (ha : 0 < aBar) (hdt : 0 < dt) (hi : contingencyHorizon aBar dt (cmcVel s₀) ≤ i) :
    contingencyPos aBar dt s₀ i =
      contingencyPos aBar dt s₀ (contingencyHorizon aBar dt (cmcVel s₀)) := by
  rw [contingencyPos_def, contingencyPos_def, contingencyTraj_eq_of_le ha hdt hi]

/-- One-step horizon-shift consistency of `contingencyStepTraj`: for `0 < dt` and `0 < K`,
shifting `contingencyStepTraj dt K s₀` forward by one step coincides with rolling out
`contingencyStepTraj` over horizon `K - 1` from the one-step state `contingencyStepTraj dt K s₀ 1`.
-/
theorem contingencyStepTraj_succ_eq {d : ℕ} {dt : ℝ} {K : ℕ} (hdt : 0 < dt) (hK : 0 < K)
    (s₀ : Fin d ⊕ Fin d → ℝ) (i : ℕ) :
    contingencyStepTraj dt K s₀ (i + 1) =
      contingencyStepTraj dt (K - 1) (contingencyStepTraj dt K s₀ 1) i := by
  rw [contingencyStepTraj_def dt K s₀, Nat.add_comm i 1, doubleIntegratorRollout_add_time,
    ← contingencyStepTraj_def dt K s₀, contingencyStepTraj_def dt (K - 1)]
  refine doubleIntegratorRollout_congr fun j _ ↦ ?_
  have h1le : 1 ≤ K := hK
  have hv₁ : cmcVel (contingencyStepTraj dt K s₀ 1) = (1 - (1 : ℝ) / (K : ℝ)) • cmcVel s₀ := by
    simpa using cmcVel_contingencyStepTraj_of_le hdt hK h1le s₀
  rcases eq_or_lt_of_le h1le with rfl | hK2
  · simp
  · by_cases hj : j < K - 1
    · have hj1 : 1 + j < K := by omega
      have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hK1ne : (K : ℝ) - 1 ≠ 0 := by
        have hgt : (1 : ℝ) < (K : ℝ) := by exact_mod_cast hK2
        linarith
      have hdtne : dt ≠ 0 := hdt.ne'
      rw [contingencyStepAccel_of_lt hj1, contingencyStepAccel_of_lt hj, hv₁, smul_smul]
      congr 1
      rw [Nat.cast_sub h1le, Nat.cast_one]
      field_simp [hKne, hK1ne, hdtne]
    · have hj1 : K ≤ 1 + j := by omega
      rw [contingencyStepAccel_of_le hj1, contingencyStepAccel_of_le (Nat.not_lt.mp hj)]

end ContingencyPlan

/-! ### Perpendicular bisecting hyperplane collision avoidance -/

section BisectorAvoidance

/-- Euclidean distance $d^{(j,m)} = \|\mathbf{p}_j - \mathbf{p}_m\|_2$ between agents `m` and
`j`. -/
@[nolint defsWithUnderscore]
noncomputable def bisectorDist {d : ℕ} (p_m p_j : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖p_j - p_m‖

theorem bisectorDist_def {d : ℕ} (p_m p_j : EuclideanSpace ℝ (Fin d)) :
    bisectorDist p_m p_j = ‖p_j - p_m‖ := by rfl

/-- `bisectorDist` agrees with `dist p_m p_j`. -/
theorem bisectorDist_eq_dist {d : ℕ} (p_m p_j : EuclideanSpace ℝ (Fin d)) :
    bisectorDist p_m p_j = dist p_m p_j := by
  rw [bisectorDist_def, dist_comm, dist_eq_norm]

/-- Symmetry of `bisectorDist`. -/
theorem bisectorDist_comm {d : ℕ} (p_m p_j : EuclideanSpace ℝ (Fin d)) :
    bisectorDist p_m p_j = bisectorDist p_j p_m := by
  rw [bisectorDist_eq_dist, bisectorDist_eq_dist, dist_comm]

@[simp, grind =]
lemma bisectorDist_pos_iff {d : ℕ} {p_m p_j : EuclideanSpace ℝ (Fin d)} :
    0 < bisectorDist p_m p_j ↔ p_m ≠ p_j := by
  rw [bisectorDist_eq_dist, dist_pos]

/-- Normalized direction vector $\mathbf{g}^{(j,m)} = (\mathbf{p}_j - \mathbf{p}_m) /
\|\mathbf{p}_j - \mathbf{p}_m\|_2$ pointing from `p_m` to `p_j`. -/
@[nolint defsWithUnderscore]
noncomputable def bisectorNormal {d : ℕ} (p_m p_j : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (bisectorDist p_m p_j)⁻¹ • (p_j - p_m)

theorem bisectorNormal_def {d : ℕ} (p_m p_j : EuclideanSpace ℝ (Fin d)) :
    bisectorNormal p_m p_j = (bisectorDist p_m p_j)⁻¹ • (p_j - p_m) := by rfl

/-- Antisymmetry of the bisecting hyperplane normal under swapping agents `m` and `j`. -/
theorem bisectorNormal_swap {d : ℕ} (p_m p_j : EuclideanSpace ℝ (Fin d)) :
    bisectorNormal p_j p_m = -bisectorNormal p_m p_j := by
  rw [bisectorNormal_def, bisectorNormal_def, bisectorDist_comm p_j p_m, ← smul_neg, neg_sub]

/-- Unit Euclidean norm of `bisectorNormal` whenever `p_m ≠ p_j`. -/
theorem norm_bisectorNormal {d : ℕ} {p_m p_j : EuclideanSpace ℝ (Fin d)} (hp : p_m ≠ p_j) :
    ‖bisectorNormal p_m p_j‖ = 1 := by
  have hd : 0 < bisectorDist p_m p_j := bisectorDist_pos_iff.mpr hp
  rw [bisectorNormal_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd),
    ← bisectorDist_def, inv_mul_cancel₀ hd.ne']

/-- Tightened perpendicular bisector scalar bound
$h^{(j,m)} = \langle \mathbf{g}^{(j,m)}, \mathbf{p}_m \rangle + (\frac{1}{2} d^{(j,m)} - \rho)$. -/
@[nolint defsWithUnderscore]
noncomputable def bisectorBound {d : ℕ} (ρ : ℝ) (p_m p_j : EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ (bisectorNormal p_m p_j) p_m + (bisectorDist p_m p_j / 2 - ρ)

theorem bisectorBound_def {d : ℕ} (ρ : ℝ) (p_m p_j : EuclideanSpace ℝ (Fin d)) :
    bisectorBound ρ p_m p_j =
      inner ℝ (bisectorNormal p_m p_j) p_m + (bisectorDist p_m p_j / 2 - ρ) := by rfl

/-- Sum of mutual tightened bisector bounds equals `-2 * ρ` whenever `p_m ≠ p_j`, reflecting a
separation of `2 * ρ` between the two parallel hyperplanes. -/
theorem bisectorBound_add_swap {d : ℕ} {p_m p_j : EuclideanSpace ℝ (Fin d)} (hp : p_m ≠ p_j)
    (ρ : ℝ) :
    bisectorBound ρ p_m p_j + bisectorBound ρ p_j p_m = -2 * ρ := by
  have hd : 0 < bisectorDist p_m p_j := bisectorDist_pos_iff.mpr hp
  rw [bisectorBound_def, bisectorBound_def, bisectorNormal_swap p_m p_j, bisectorDist_comm p_j p_m,
    inner_neg_left]
  have hdiff : inner ℝ (bisectorNormal p_m p_j) p_m - inner ℝ (bisectorNormal p_m p_j) p_j =
      -bisectorDist p_m p_j := by
    rw [← inner_sub_right, show p_m - p_j = -(p_j - p_m) by abel, inner_neg_right,
      bisectorNormal_def, real_inner_smul_left, real_inner_self_eq_norm_sq, ← bisectorDist_def]
    field_simp [hd.ne']
  linarith

/-- Closed affine half-space $\{x \in \mathbb{R}^d \mid \langle \mathbf{g}^{(j,m)}, x \rangle \le
h^{(j,m)}\}$ assigned to agent `m` with respect to agent `j`. -/
@[nolint defsWithUnderscore]
noncomputable def bisectorHalfSpace {d : ℕ} (ρ : ℝ)
    (p_m p_j : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | inner ℝ (bisectorNormal p_m p_j) x ≤ bisectorBound ρ p_m p_j}

theorem bisectorHalfSpace_def {d : ℕ} (ρ : ℝ) (p_m p_j : EuclideanSpace ℝ (Fin d)) :
    bisectorHalfSpace ρ p_m p_j =
      {x | inner ℝ (bisectorNormal p_m p_j) x ≤ bisectorBound ρ p_m p_j} := by rfl

@[simp, grind =]
lemma mem_bisectorHalfSpace_iff {d : ℕ} {ρ : ℝ} {p_m p_j x : EuclideanSpace ℝ (Fin d)} :
    x ∈ bisectorHalfSpace ρ p_m p_j ↔
      inner ℝ (bisectorNormal p_m p_j) x ≤ bisectorBound ρ p_m p_j := Iff.rfl

/-- Exact bridge to `AffineSubspace.perpBisector`: for distinct points `p_m ≠ p_j`, the untightened
hyperplane `inner ℝ (bisectorNormal p_m p_j) x = bisectorBound 0 p_m p_j` coincides with the
perpendicular bisecting hyperplane `AffineSubspace.perpBisector p_m p_j`. -/
theorem mem_perpBisector_iff_inner_bisectorNormal_eq {d : ℕ} {p_m p_j x : EuclideanSpace ℝ (Fin d)}
    (hp : p_m ≠ p_j) :
    x ∈ AffineSubspace.perpBisector p_m p_j ↔
      inner ℝ (bisectorNormal p_m p_j) x = bisectorBound 0 p_m p_j := by
  have hd : 0 < bisectorDist p_m p_j := bisectorDist_pos_iff.mpr hp
  rw [AffineSubspace.mem_perpBisector_iff_inner_eq, vsub_eq_sub, vsub_eq_sub, bisectorBound_def,
    bisectorNormal_def, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm (p_j - p_m) (x - p_m), inner_sub_right, ← bisectorDist_eq_dist, sub_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · field_simp [hd.ne'] at h ⊢
    linarith
  · field_simp [hd.ne'] at h ⊢
    linarith

/-- Voronoi half-space characterization at zero tightening (`ρ = 0`): for `p_m ≠ p_j`, `x` belongs
to `bisectorHalfSpace 0 p_m p_j` if and only if `dist x p_m ≤ dist x p_j`. -/
theorem mem_bisectorHalfSpace_zero_iff_dist_le {d : ℕ} {p_m p_j x : EuclideanSpace ℝ (Fin d)}
    (hp : p_m ≠ p_j) :
    x ∈ bisectorHalfSpace 0 p_m p_j ↔ dist x p_m ≤ dist x p_j := by
  have hd : 0 < bisectorDist p_m p_j := bisectorDist_pos_iff.mpr hp
  rw [mem_bisectorHalfSpace_iff, bisectorBound_def, sub_zero,
    ← sq_le_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm]
  have hsq : ‖x - p_j‖ ^ 2 - ‖x - p_m‖ ^ 2 =
      bisectorDist p_m p_j ^ 2 - 2 * inner ℝ (p_j - p_m) (x - p_m) := by
    rw [show x - p_j = (x - p_m) - (p_j - p_m) by abel, norm_sub_sq_real, bisectorDist_def,
      real_inner_comm (p_j - p_m) (x - p_m)]
    ring
  have hinner : inner ℝ (bisectorNormal p_m p_j) x - inner ℝ (bisectorNormal p_m p_j) p_m =
      (bisectorDist p_m p_j)⁻¹ * inner ℝ (p_j - p_m) (x - p_m) := by
    rw [← inner_sub_right, bisectorNormal_def, real_inner_smul_left]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hle : (bisectorDist p_m p_j)⁻¹ * inner ℝ (p_j - p_m) (x - p_m) ≤
        bisectorDist p_m p_j / 2 := by linarith
    rw [inv_mul_le_iff₀ hd] at hle
    linarith
  · have hle : 2 * inner ℝ (p_j - p_m) (x - p_m) ≤ bisectorDist p_m p_j ^ 2 := by linarith
    have hdiv : (bisectorDist p_m p_j)⁻¹ * inner ℝ (p_j - p_m) (x - p_m) ≤
        bisectorDist p_m p_j / 2 := by
      rw [inv_mul_le_iff₀ hd]
      linarith
    linarith

/-- For strictly positive agent radius `ρ > 0`, the degenerate coincident half-space (`p_m = p_j`)
is empty, so any nonempty tightened half-space automatically has distinct reference points. -/
theorem bisectorHalfSpace_self_of_pos {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (p : EuclideanSpace ℝ (Fin d)) :
    bisectorHalfSpace ρ p p = ∅ := by
  ext x
  simp only [mem_bisectorHalfSpace_iff, bisectorNormal_def, bisectorBound_def, bisectorDist_def,
    sub_self, norm_zero, inv_zero, zero_smul, inner_zero_left, zero_div, zero_sub, zero_add,
    Set.mem_empty_iff_false, iff_false]
  linarith

/-- Nonemptiness of `bisectorHalfSpace ρ p_m p_j` with `0 < ρ` implies `p_m ≠ p_j`. -/
theorem ne_of_mem_bisectorHalfSpace_of_pos {d : ℕ} {ρ : ℝ} {p_m p_j x : EuclideanSpace ℝ (Fin d)}
    (hρ : 0 < ρ) (hx : x ∈ bisectorHalfSpace ρ p_m p_j) : p_m ≠ p_j := by
  rintro rfl
  rw [bisectorHalfSpace_self_of_pos hρ] at hx
  exact hx

/-- Mutual collision-avoidance soundness: if `p_m ≠ p_j`, `x_m ∈ bisectorHalfSpace ρ p_m p_j`, and
`x_j ∈ bisectorHalfSpace ρ p_j p_m`, then `x_m` and `x_j` are separated by at least `2 * ρ`. -/
theorem isCollisionFreePair_of_mem_bisectorHalfSpace {d : ℕ} {ρ : ℝ}
    {p_m p_j x_m x_j : EuclideanSpace ℝ (Fin d)} (hp : p_m ≠ p_j)
    (hxm : x_m ∈ bisectorHalfSpace ρ p_m p_j) (hxj : x_j ∈ bisectorHalfSpace ρ p_j p_m) :
    IsCollisionFreePair ρ x_m x_j := by
  rw [mem_bisectorHalfSpace_iff] at hxm hxj
  rw [bisectorNormal_swap, inner_neg_left] at hxj
  have hsum := bisectorBound_add_swap hp ρ
  have hinner : 2 * ρ ≤ inner ℝ (bisectorNormal p_m p_j) (x_j - x_m) := by
    rw [inner_sub_right]
    linarith
  have hcs : inner ℝ (bisectorNormal p_m p_j) (x_j - x_m) ≤
      ‖bisectorNormal p_m p_j‖ * ‖x_j - x_m‖ := real_inner_le_norm _ _
  rw [norm_bisectorNormal hp, one_mul, ← dist_eq_norm, dist_comm] at hcs
  exact isCollisionFreePair_iff.mpr (hinner.trans hcs)

/-- Reference-point self-membership: `p_m` belongs to `bisectorHalfSpace ρ p_m p_j` if and only if
`p_m` and `p_j` are themselves collision-free (`2 * ρ ≤ dist p_m p_j`). -/
theorem self_mem_bisectorHalfSpace_iff {d : ℕ} {ρ : ℝ} {p_m p_j : EuclideanSpace ℝ (Fin d)} :
    p_m ∈ bisectorHalfSpace ρ p_m p_j ↔ IsCollisionFreePair ρ p_m p_j := by
  rw [mem_bisectorHalfSpace_iff, bisectorBound_def, isCollisionFreePair_iff,
    ← bisectorDist_eq_dist]
  constructor <;> intro h <;> linarith

/-- Every bisecting collision-avoidance half-space is convex over `ℝ`. -/
theorem convex_bisectorHalfSpace {d : ℕ} (ρ : ℝ) (p_m p_j : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (bisectorHalfSpace ρ p_m p_j) := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  rw [mem_bisectorHalfSpace_iff] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc
    a * inner ℝ (bisectorNormal p_m p_j) x + b * inner ℝ (bisectorNormal p_m p_j) y
      ≤ a * bisectorBound ρ p_m p_j + b * bisectorBound ρ p_m p_j :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = (a + b) * bisectorBound ρ p_m p_j := by ring
    _ = bisectorBound ρ p_m p_j := by rw [hab, one_mul]

/-- Contingency inter-agent distance $d_{i|k}^{(j,m)} = \|\tilde{\mathbf{p}}_{i|k}^{(j)} -
\tilde{\mathbf{p}}_{i|k}^{(m)}\|_2$ at prediction step `i`. -/
@[nolint defsWithUnderscore]
noncomputable def ctgAgentDist {d : ℕ} (aBar dt : ℝ) (s_m s_j : Fin d ⊕ Fin d → ℝ) (i : ℕ) : ℝ :=
  bisectorDist (contingencyPos aBar dt s_m i) (contingencyPos aBar dt s_j i)

theorem ctgAgentDist_def {d : ℕ} (aBar dt : ℝ) (s_m s_j : Fin d ⊕ Fin d → ℝ) (i : ℕ) :
    ctgAgentDist aBar dt s_m s_j i =
      bisectorDist (contingencyPos aBar dt s_m i) (contingencyPos aBar dt s_j i) := by rfl

/-- Contingency bisecting hyperplane normal $\mathbf{g}_{i|k}^{(j,m)}$ at prediction step `i`. -/
@[nolint defsWithUnderscore]
noncomputable def ctgBisectorNormal {d : ℕ} (aBar dt : ℝ) (s_m s_j : Fin d ⊕ Fin d → ℝ)
    (i : ℕ) : EuclideanSpace ℝ (Fin d) :=
  bisectorNormal (contingencyPos aBar dt s_m i) (contingencyPos aBar dt s_j i)

theorem ctgBisectorNormal_def {d : ℕ} (aBar dt : ℝ) (s_m s_j : Fin d ⊕ Fin d → ℝ) (i : ℕ) :
    ctgBisectorNormal aBar dt s_m s_j i =
      bisectorNormal (contingencyPos aBar dt s_m i) (contingencyPos aBar dt s_j i) := by rfl

/-- Contingency tightened bisector offset $h_{i|k}^{(j,m)}$ at prediction step `i`. -/
@[nolint defsWithUnderscore]
noncomputable def ctgBisectorBound {d : ℕ} (ρ aBar dt : ℝ) (s_m s_j : Fin d ⊕ Fin d → ℝ)
    (i : ℕ) : ℝ :=
  bisectorBound ρ (contingencyPos aBar dt s_m i) (contingencyPos aBar dt s_j i)

theorem ctgBisectorBound_def {d : ℕ} (ρ aBar dt : ℝ) (s_m s_j : Fin d ⊕ Fin d → ℝ) (i : ℕ) :
    ctgBisectorBound ρ aBar dt s_m s_j i =
      bisectorBound ρ (contingencyPos aBar dt s_m i) (contingencyPos aBar dt s_j i) := by rfl

/-- Contingency collision-avoidance half-space assigned to agent `m` with respect to agent `j` at
prediction step `i`. -/
@[nolint defsWithUnderscore]
noncomputable def ctgAvoidanceHalfSpace {d : ℕ} (ρ aBar dt : ℝ) (s_m s_j : Fin d ⊕ Fin d → ℝ)
    (i : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  bisectorHalfSpace ρ (contingencyPos aBar dt s_m i) (contingencyPos aBar dt s_j i)

theorem ctgAvoidanceHalfSpace_def {d : ℕ} (ρ aBar dt : ℝ) (s_m s_j : Fin d ⊕ Fin d → ℝ)
    (i : ℕ) :
    ctgAvoidanceHalfSpace ρ aBar dt s_m s_j i =
      bisectorHalfSpace ρ (contingencyPos aBar dt s_m i) (contingencyPos aBar dt s_j i) := by rfl

@[simp, grind =]
lemma mem_ctgAvoidanceHalfSpace_iff {d : ℕ} {ρ aBar dt : ℝ} {s_m s_j : Fin d ⊕ Fin d → ℝ}
    {i : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ ctgAvoidanceHalfSpace ρ aBar dt s_m s_j i ↔
      inner ℝ (ctgBisectorNormal aBar dt s_m s_j i) x ≤ ctgBisectorBound ρ aBar dt s_m s_j i := by
  simp [ctgAvoidanceHalfSpace_def, ctgBisectorNormal_def, ctgBisectorBound_def]

/-- Stationarity of `ctgAvoidanceHalfSpace` at and beyond `maxContingencyHorizon`: when both agents
satisfy the velocity bound `‖cmcVel s‖ ≤ vBar` (`0 < aBar`, `0 < dt`), the avoidance half-space at
any step `i ≥ maxContingencyHorizon vBar aBar dt` equals that at
`maxContingencyHorizon vBar aBar dt`. -/
theorem ctgAvoidanceHalfSpace_eq_of_le_maxContingencyHorizon {d : ℕ} {ρ vBar aBar dt : ℝ}
    {s_m s_j : Fin d ⊕ Fin d → ℝ} {i : ℕ} (ha : 0 < aBar) (hdt : 0 < dt)
    (hvm : ‖cmcVel s_m‖ ≤ vBar) (hvj : ‖cmcVel s_j‖ ≤ vBar)
    (hi : maxContingencyHorizon vBar aBar dt ≤ i) :
    ctgAvoidanceHalfSpace ρ aBar dt s_m s_j i =
      ctgAvoidanceHalfSpace ρ aBar dt s_m s_j (maxContingencyHorizon vBar aBar dt) := by
  have hm_max := contingencyHorizon_le_maxContingencyHorizon ha hdt hvm
  have hj_max := contingencyHorizon_le_maxContingencyHorizon ha hdt hvj
  have hpm : contingencyPos aBar dt s_m i =
      contingencyPos aBar dt s_m (maxContingencyHorizon vBar aBar dt) := by
    rw [contingencyPos_eq_of_le ha hdt (hm_max.trans hi),
      contingencyPos_eq_of_le ha hdt hm_max]
  have hpj : contingencyPos aBar dt s_j i =
      contingencyPos aBar dt s_j (maxContingencyHorizon vBar aBar dt) := by
    rw [contingencyPos_eq_of_le ha hdt (hj_max.trans hi),
      contingencyPos_eq_of_le ha hdt hj_max]
  rw [ctgAvoidanceHalfSpace_def, ctgAvoidanceHalfSpace_def, hpm, hpj]

end BisectorAvoidance

end Papers.arxiv_2512_20391
