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

public import Papers.arxiv_2512_20391.Algorithm

/-!
# System-Theoretical Analysis: Collision Avoidance, Recursive Feasibility, and Plug-and-Play

Formalization of Section VI of Georg Schildbach, *Contingency Model-based Control (CMC) for
Communicationless Cooperative Collision Avoidance in Robot Swarms* (`arXiv:2512.20391v3`), proved
under standard Lean axioms:

1. **Mutual collision avoidance**: pairwise separation `isCollisionFreePair_ftocpCtgState`,
   swarm-wide contingency collision avoidance `isSwarmCollisionFree_ftocpCtgState` across all
   prediction steps $1 \le i \le N$, one-step closed-loop collision avoidance
   `isSwarmCollisionFree_nominalPredState_one`, and combined guarantee `collision_avoidance`
   (together with pairwise open-ball disjointness `pairwise_disjoint_ball_nominalPredState_one`).
2. **Shifted contingency candidate and recursive feasibility**: the time-shifted contingency
   control candidate `shiftedContingencyInput`, swarm-wide separation of next-step canonical
   contingency trajectories `isSwarmCollisionFree_contingencyPos_next_step`, feasibility of
   `shiftedContingencyInput` in Branch (3c) when $\tilde{N}_{k+1}^{(m)} \ge 1$
   (`isFeasibleCMCBranch3c_shiftedContingencyInput`) and in Branch (3b) when
   $\tilde{N}_{k+1}^{(m)} = 0$ (`isFeasibleCMCBranch3b_shiftedContingencyInput`), pure feasibility
   closed-loop recursion `exists_confirmedFTOCPTrajectory`, universal one-step closed-loop CMC
   invariance `recursive_feasibility_step`, and infinite-horizon closed-loop CMC recursive
   feasibility and collision avoidance `recursive_feasibility`.
3. **Plug-and-play swarm reconfiguration**: sub-swarm preservation under agent removal
   (`isFeasibleFTOCP_subswarm`, `plug_and_play_leave`) and recursive feasibility of dynamically
   augmented swarms `M ⊕ M_new` upon feasible entry (`plug_and_play_join`).

## Main declarations

- `Papers.arxiv_2512_20391.isCollisionFreePair_ftocpCtgState`,
  `Papers.arxiv_2512_20391.isCollisionFreePair_ftocpCtgState_of_truncated`,
  `Papers.arxiv_2512_20391.isSwarmCollisionFree_ftocpCtgState`,
  `Papers.arxiv_2512_20391.isSwarmCollisionFree_nominalPredState_one`,
  `Papers.arxiv_2512_20391.isSwarmCollisionFree_nominalPredState_one_of_truncated`,
  `Papers.arxiv_2512_20391.collision_avoidance`.
- `Papers.arxiv_2512_20391.shiftedContingencyInput`,
  `Papers.arxiv_2512_20391.isSwarmCollisionFree_contingencyPos_next_step`,
  `Papers.arxiv_2512_20391.isFeasibleCMCBranch3c_shiftedContingencyInput`,
  `Papers.arxiv_2512_20391.isFeasibleCMCBranch3b_shiftedContingencyInput`,
  `Papers.arxiv_2512_20391.exists_confirmedFTOCPTrajectory`,
  `Papers.arxiv_2512_20391.IsCMCClosedLoopStep`,
  `Papers.arxiv_2512_20391.IsCMCClosedLoopTrajectory`,
  `Papers.arxiv_2512_20391.recursive_feasibility_step`,
  `Papers.arxiv_2512_20391.recursive_feasibility`.
- `Papers.arxiv_2512_20391.isFeasibleFTOCP_subswarm`,
  `Papers.arxiv_2512_20391.plug_and_play_leave`,
  `Papers.arxiv_2512_20391.plug_and_play_join`.

## Source correspondence

In `MultiAgentMPC_vf.tex` (`arXiv:2512.20391v3`):
- Section VI, Lemma 11 (`MultiAgentMPC_vf.tex:669-692`):
  `isCollisionFreePair_ftocpCtgState`, `isCollisionFreePair_ftocpCtgState_of_truncated`,
  `isSwarmCollisionFree_ftocpCtgState`, `isSwarmCollisionFree_nominalPredState_one`,
  `isSwarmCollisionFree_nominalPredState_one_of_truncated`,
  `pairwise_disjoint_ball_nominalPredState_one`, `collision_avoidance`.
- Theorem 12 (`MultiAgentMPC_vf.tex:694-745`) and Eqs. (33)–(34) (`MultiAgentMPC_vf.tex:718-731`):
  `shiftedContingencyInput`, `shiftedContingencyInput_eq_ftocpCtgInput`,
  `ftocpCtgState_shiftedContingencyInput_eq_contingencyTraj`,
  `isSwarmCollisionFree_contingencyPos_next_step`,
  `isFeasibleCMCBranch3c_shiftedContingencyInput`,
  `isFeasibleCMCBranch3b_shiftedContingencyInput`, `exists_confirmedFTOCPTrajectory`,
  `IsCMCClosedLoopStep`, `IsCMCClosedLoopTrajectory`, `recursive_feasibility_step`,
  `recursive_feasibility`.
- Remark 13 (`MultiAgentMPC_vf.tex:747-749`):
  `isFeasibleFTOCP_subswarm`, `isConfirmedFTOCPStep_subswarm`, `plug_and_play_leave`,
  `plug_and_play_join`.

## Formalization Notes

See `README.md#formalization-notes` regarding the full-horizon collision-avoidance index range
$1 \le i \le N$ (`IsFeasibleFTOCP`), the `IsClosed`/`Continuous` Weierstrass minimizer-attainment
hypotheses, and the existential confirmed-minimizer branch fallthrough convention in
`IsCMCAlgorithmStep`.
-/

public section

namespace Papers.arxiv_2512_20391

open Matrix

/-! ### Mutual collision avoidance of contingency predictions and one-step states -/

section CollisionAvoidance
variable {M : Type*} {d N : ℕ}

/-- Pairwise contingency collision avoidance: if `0 < ρ` and two distinct agents `m ≠ j` satisfy
`IsFeasibleFTOCP` at step `k`, then their candidate contingency positions at any prediction step
`1 ≤ i ≤ N` are separated by at least `2 * ρ`. -/
theorem isCollisionFreePair_ftocpCtgState {ρ aBar dt : ℝ} {S : M → Set (Fin d ⊕ Fin d → ℝ)}
    {s_k : M → Fin d ⊕ Fin d → ℝ} {m j : M} {N_hat_m N_hat_j i : ℕ}
    {a_m a_j : Fin N → EuclideanSpace ℝ (Fin d)} (hρ : 0 < ρ) (hmj : m ≠ j)
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ N)
    (hfeas_m : IsFeasibleFTOCP ρ aBar dt S s_k m N_hat_m a_m)
    (hfeas_j : IsFeasibleFTOCP ρ aBar dt S s_k j N_hat_j a_j) :
    IsCollisionFreePair ρ
      (cmcPos (ftocpCtgState dt N_hat_m (s_k m) (ftocpFirstInput a_m) i))
      (cmcPos (ftocpCtgState dt N_hat_j (s_k j) (ftocpFirstInput a_j) i)) := by
  have hp_ne : contingencyPos aBar dt (s_k m) i ≠ contingencyPos aBar dt (s_k j) i :=
    contingencyPos_ne_of_isFeasibleFTOCP hρ hfeas_m hi₁ hi₂ hmj.symm
  have hxm := (isFeasibleFTOCP_iff.mp hfeas_m).2.2.2 i hi₁ hi₂ j hmj.symm
  have hxj := (isFeasibleFTOCP_iff.mp hfeas_j).2.2.2 i hi₁ hi₂ m hmj
  rw [ctgAvoidanceHalfSpace_def] at hxm hxj
  exact isCollisionFreePair_of_mem_bisectorHalfSpace hp_ne hxm hxj

/-- Swarm-wide contingency collision avoidance across all prediction steps `1 ≤ i ≤ N` when every
agent's FTOCP is feasible (`0 < ρ`). -/
theorem isSwarmCollisionFree_ftocpCtgState {ρ aBar dt : ℝ} {S : M → Set (Fin d ⊕ Fin d → ℝ)}
    {s_k : M → Fin d ⊕ Fin d → ℝ} {N_hat : M → ℕ}
    {a_star : M → Fin N → EuclideanSpace ℝ (Fin d)} (hρ : 0 < ρ)
    (hfeas : ∀ m : M, IsFeasibleFTOCP ρ aBar dt S s_k m (N_hat m) (a_star m))
    {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ N) :
    IsSwarmCollisionFree ρ
      (fun m ↦ cmcPos (ftocpCtgState dt (N_hat m) (s_k m) (ftocpFirstInput (a_star m)) i)) :=
  isSwarmCollisionFree_iff.mpr fun _ _ hmj ↦
    isCollisionFreePair_ftocpCtgState hρ hmj hi₁ hi₂ (hfeas _) (hfeas _)

/-- One-step closed-loop collision avoidance: if `0 < ρ`, `1 ≤ N`, and every agent's FTOCP is
feasible at step `k`, then the resulting one-step states `nominalPredState dt (s_k m) (a_star m) 1`
are swarm-wide collision-free. -/
theorem isSwarmCollisionFree_nominalPredState_one {ρ aBar dt : ℝ}
    {S : M → Set (Fin d ⊕ Fin d → ℝ)} {s_k : M → Fin d ⊕ Fin d → ℝ} {N_hat : M → ℕ}
    {a_star : M → Fin N → EuclideanSpace ℝ (Fin d)} (hρ : 0 < ρ) (hN : 1 ≤ N)
    (hfeas : ∀ m : M, IsFeasibleFTOCP ρ aBar dt S s_k m (N_hat m) (a_star m)) :
    IsSwarmCollisionFree ρ (fun m ↦ cmcPos (nominalPredState dt (s_k m) (a_star m) 1)) := by
  have heq : (fun m ↦ cmcPos (nominalPredState dt (s_k m) (a_star m) 1)) =
      fun m ↦ cmcPos (ftocpCtgState dt (N_hat m) (s_k m) (ftocpFirstInput (a_star m)) 1) := by
    ext m c; rw [nominalPredState_one_eq_ftocpCtgState_one dt (N_hat m)]
  rw [heq]
  exact isSwarmCollisionFree_ftocpCtgState hρ hfeas le_rfl hN

/-- Pairwise disjointness of open spherical agent hulls of radius `ρ > 0` at step `k + 1` whenever
all agents' FTOCPs are feasible at step `k` (`1 ≤ N`). -/
theorem pairwise_disjoint_ball_nominalPredState_one {ρ aBar dt : ℝ}
    {S : M → Set (Fin d ⊕ Fin d → ℝ)} {s_k : M → Fin d ⊕ Fin d → ℝ} {N_hat : M → ℕ}
    {a_star : M → Fin N → EuclideanSpace ℝ (Fin d)} (hρ : 0 < ρ) (hN : 1 ≤ N)
    (hfeas : ∀ m : M, IsFeasibleFTOCP ρ aBar dt S s_k m (N_hat m) (a_star m)) :
    Pairwise fun m j ↦ Disjoint
      (Metric.ball (cmcPos (nominalPredState dt (s_k m) (a_star m) 1)) ρ)
      (Metric.ball (cmcPos (nominalPredState dt (s_k j) (a_star j) 1)) ρ) :=
  (pairwise_disjoint_ball_iff_isSwarmCollisionFree hρ _).mpr
    (isSwarmCollisionFree_nominalPredState_one hρ hN hfeas)

/-- Combined collision-avoidance guarantee: if the FTOCPs for all agents are feasible at step `k`
(`0 < ρ`, `1 ≤ N`), then (a) applying the first inputs causes no collisions in step `k + 1`, and
(b) the augmented contingency trajectories are collision-free across all prediction steps
`1 ≤ i ≤ N`. -/
theorem collision_avoidance {ρ aBar dt : ℝ} {S : M → Set (Fin d ⊕ Fin d → ℝ)}
    {s_k : M → Fin d ⊕ Fin d → ℝ} {N_hat : M → ℕ}
    {a_star : M → Fin N → EuclideanSpace ℝ (Fin d)} (hρ : 0 < ρ) (hN : 1 ≤ N)
    (hfeas : ∀ m : M, IsFeasibleFTOCP ρ aBar dt S s_k m (N_hat m) (a_star m)) :
    IsSwarmCollisionFree ρ (fun m ↦ cmcPos
        (doubleIntegratorA d dt *ᵥ s_k m +
          doubleIntegratorB d dt *ᵥ (ftocpFirstInput (a_star m) : Fin d → ℝ))) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ N → IsSwarmCollisionFree ρ
        (fun m ↦ cmcPos (ftocpCtgState dt (N_hat m) (s_k m) (ftocpFirstInput (a_star m)) i)) := by
  refine ⟨?_, fun i hi₁ hi₂ ↦ isSwarmCollisionFree_ftocpCtgState hρ hfeas hi₁ hi₂⟩
  have hstep : (fun m ↦ cmcPos (doubleIntegratorA d dt *ᵥ s_k m +
        doubleIntegratorB d dt *ᵥ (ftocpFirstInput (a_star m) : Fin d → ℝ))) =
      fun m ↦ cmcPos (nominalPredState dt (s_k m) (a_star m) 1) := by
    ext m c; rw [nominalPredState_one]
  rw [hstep]
  exact isSwarmCollisionFree_nominalPredState_one hρ hN hfeas

/-- Pairwise contingency collision avoidance over the common truncated horizon
`1 ≤ i ≤ min N_hat_m N_hat_j + 1` under the literal truncated FTOCP constraint
`IsFeasibleTruncatedFTOCP`. -/
theorem isCollisionFreePair_ftocpCtgState_of_truncated {ρ aBar dt : ℝ}
    {S : M → Set (Fin d ⊕ Fin d → ℝ)} {s_k : M → Fin d ⊕ Fin d → ℝ} {m j : M}
    {N_hat_m N_hat_j i : ℕ} {a_m a_j : Fin N → EuclideanSpace ℝ (Fin d)}
    (hρ : 0 < ρ) (hmj : m ≠ j) (hi₁ : 1 ≤ i) (hi₂ : i ≤ min N_hat_m N_hat_j + 1)
    (hfeas_m : IsFeasibleTruncatedFTOCP ρ aBar dt S s_k m N_hat_m a_m)
    (hfeas_j : IsFeasibleTruncatedFTOCP ρ aBar dt S s_k j N_hat_j a_j) :
    IsCollisionFreePair ρ
      (cmcPos (ftocpCtgState dt N_hat_m (s_k m) (ftocpFirstInput a_m) i))
      (cmcPos (ftocpCtgState dt N_hat_j (s_k j) (ftocpFirstInput a_j) i)) := by
  have hm_le : i ≤ N_hat_m + 1 := le_trans hi₂ (Nat.add_le_add_right (Nat.min_le_left _ _) 1)
  have hj_le : i ≤ N_hat_j + 1 := le_trans hi₂ (Nat.add_le_add_right (Nat.min_le_right _ _) 1)
  have hxm := (isFeasibleTruncatedFTOCP_iff.mp hfeas_m).2.2.2 i hi₁ hm_le j hmj.symm
  have hxj := (isFeasibleTruncatedFTOCP_iff.mp hfeas_j).2.2.2 i hi₁ hj_le m hmj
  rw [ctgAvoidanceHalfSpace_def] at hxm hxj
  have hp_ne : contingencyPos aBar dt (s_k m) i ≠ contingencyPos aBar dt (s_k j) i :=
    ne_of_mem_bisectorHalfSpace_of_pos hρ hxm
  exact isCollisionFreePair_of_mem_bisectorHalfSpace hp_ne hxm hxj

/-- One-step closed-loop collision avoidance (Lemma 11(a)) under literal Eq. (26h): even under
`IsFeasibleTruncatedFTOCP`, the one-step states `nominalPredState dt (s_k m) (a_star m) 1` are
swarm-wide collision-free (`0 < ρ`), whereas multi-step contingency separation (Lemma 11(b)) and
recursive feasibility (Theorem 12) require `IsFeasibleFTOCP`. -/
theorem isSwarmCollisionFree_nominalPredState_one_of_truncated {ρ aBar dt : ℝ}
    {S : M → Set (Fin d ⊕ Fin d → ℝ)} {s_k : M → Fin d ⊕ Fin d → ℝ} {N_hat : M → ℕ}
    {a_star : M → Fin N → EuclideanSpace ℝ (Fin d)} (hρ : 0 < ρ)
    (hfeas : ∀ m : M, IsFeasibleTruncatedFTOCP ρ aBar dt S s_k m (N_hat m) (a_star m)) :
    IsSwarmCollisionFree ρ (fun m ↦ cmcPos (nominalPredState dt (s_k m) (a_star m) 1)) := by
  rw [isSwarmCollisionFree_iff]
  intro m j hmj
  rw [nominalPredState_one_eq_ftocpCtgState_one dt (N_hat m),
    nominalPredState_one_eq_ftocpCtgState_one dt (N_hat j)]
  exact isCollisionFreePair_ftocpCtgState_of_truncated hρ hmj le_rfl (by omega)
    (hfeas m) (hfeas j)

end CollisionAvoidance

/-! ### Shifted contingency candidate and recursive feasibility -/

section RecursiveFeasibility
variable {M : Type*} {d N : ℕ}

/-- Canonical contingency acceleration sequence sampled over `Fin N` from state `s`, serving as the
time-shifted candidate nominal control sequence in the recursive-feasibility construction. -/
@[nolint defsWithUnderscore]
noncomputable def shiftedContingencyInput (aBar dt : ℝ) (s : Fin d ⊕ Fin d → ℝ) (l : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  contingencyAccel aBar dt (cmcVel s) l.1

theorem shiftedContingencyInput_def (aBar dt : ℝ) (s : Fin d ⊕ Fin d → ℝ) (l : Fin N) :
    shiftedContingencyInput aBar dt s l = contingencyAccel aBar dt (cmcVel s) l.1 := by rfl

@[simp, grind =]
lemma shiftedContingencyInput_of_vel_eq_zero (aBar dt : ℝ) {s : Fin d ⊕ Fin d → ℝ}
    (hv : cmcVel s = 0) :
    shiftedContingencyInput (N := N) aBar dt s = 0 := by
  ext l c; simp [shiftedContingencyInput_def, contingencyAccel_def, hv]

/-- Under `IsConfirmedHorizon` (`0 < dt`), `shiftedContingencyInput` from the one-step nominal
state equals the time-shifted step-$k$ contingency input sequence `ftocpCtgInput ... (l + 1)`. -/
theorem shiftedContingencyInput_eq_ftocpCtgInput {aBar dt : ℝ} (hdt : 0 < dt)
    {s_k : Fin d ⊕ Fin d → ℝ} {N_hat : ℕ} {a_star : Fin N → EuclideanSpace ℝ (Fin d)}
    (hconf : IsConfirmedHorizon aBar dt s_k N_hat a_star) (l : Fin N) :
    shiftedContingencyInput aBar dt (nominalPredState dt s_k a_star 1) l =
      ftocpCtgInput dt N_hat s_k (ftocpFirstInput a_star) (l.1 + 1) := by
  rw [ftocpCtgInput_eq_contingencyStepAccel hdt N_hat s_k (ftocpFirstInput a_star)
    (Nat.succ_pos l.1), Nat.succ_sub_one, shiftedContingencyInput_def, contingencyAccel_def]
  rw [isConfirmedHorizon_iff] at hconf
  rw [hconf, cmcVel_nominalPredState_one]

/-- Rolling out `nominalPredState` under `shiftedContingencyInput` for `i ≤ N` coincides with the
canonical contingency trajectory `contingencyTraj`. -/
theorem nominalPredState_shiftedContingencyInput_eq_contingencyTraj (aBar dt : ℝ)
    (s : Fin d ⊕ Fin d → ℝ) {i : ℕ} (hi : i ≤ N) :
    nominalPredState dt s (shiftedContingencyInput (N := N) aBar dt s) i =
      contingencyTraj aBar dt s i := by
  rw [nominalPredState_def, contingencyTraj_def, contingencyStepTraj_def]
  refine doubleIntegratorRollout_congr fun l hl ↦ ?_
  have hlN : l < N := lt_of_lt_of_le hl hi
  simp [hlN, shiftedContingencyInput_def, contingencyAccel_def]

/-- When `1 ≤ N`, `0 < dt`, and `1 ≤ contingencyHorizon aBar dt (cmcVel s)`, the candidate
contingency rollout `ftocpCtgState` over `K - 1` under `shiftedContingencyInput` coincides with
`contingencyTraj` across all positive prediction steps `j + 1`. -/
theorem ftocpCtgState_shiftedContingencyInput_eq_contingencyTraj {aBar dt : ℝ} (hdt : 0 < dt)
    (hN : 1 ≤ N) {s : Fin d ⊕ Fin d → ℝ}
    (hK : 1 ≤ contingencyHorizon aBar dt (cmcVel s)) (j : ℕ) :
    ftocpCtgState dt (contingencyHorizon aBar dt (cmcVel s) - 1) s
        (ftocpFirstInput (shiftedContingencyInput (N := N) aBar dt s)) (j + 1) =
      contingencyTraj aBar dt s (j + 1) := by
  set K := contingencyHorizon aBar dt (cmcVel s)
  have hs1 : ftocpCtgState dt (K - 1) s
      (ftocpFirstInput (shiftedContingencyInput (N := N) aBar dt s)) 1 =
      contingencyStepTraj dt K s 1 := by
    rw [← nominalPredState_one_eq_ftocpCtgState_one,
      nominalPredState_shiftedContingencyInput_eq_contingencyTraj aBar dt s hN,
      contingencyTraj_def]
  have hN_or : 0 < K - 1 ∨ cmcVel (ftocpCtgState dt (K - 1) s
      (ftocpFirstInput (shiftedContingencyInput (N := N) aBar dt s)) 1) = 0 := by
    rcases eq_or_lt_of_le hK with hK1 | hK2
    · right
      rw [hs1, ← hK1]
      exact cmcVel_contingencyStepTraj_eq_zero_of_le hdt Nat.one_pos le_rfl s
    · exact Or.inl (by omega)
  rw [ftocpCtgState_succ_eq_contingencyStepTraj hdt hN_or j, hs1, contingencyTraj_def,
    ← contingencyStepTraj_succ_eq hdt hK s j]

/-- Swarm-wide collision avoidance of the new canonical contingency positions at step `k + 1`
across all steps `r ∈ ℕ`, whenever step `k` is horizon-confirmed and `N_hat m + 1 ≤ N` holds for
every agent (`0 < ρ`, `0 < aBar`, `0 < dt`). -/
theorem isSwarmCollisionFree_contingencyPos_next_step {ρ aBar dt : ℝ}
    {S : M → Set (Fin d ⊕ Fin d → ℝ)} {s_k : M → Fin d ⊕ Fin d → ℝ} {N_hat : M → ℕ}
    {a_star : M → Fin N → EuclideanSpace ℝ (Fin d)} (hρ : 0 < ρ) (ha : 0 < aBar) (hdt : 0 < dt)
    (hconf : ∀ m : M, IsConfirmedFTOCPStep ρ aBar dt S s_k m (N_hat m) (a_star m))
    (hhor : ∀ m : M, N_hat m + 1 ≤ N) (r : ℕ) :
    IsSwarmCollisionFree ρ
      (fun m ↦ contingencyPos aBar dt (nominalPredState dt (s_k m) (a_star m) 1) r) := by
  rw [isSwarmCollisionFree_iff]
  intro m j hmj
  have hN : 1 ≤ N := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (hhor m)
  set idx := min (r + 1) N
  have hidx₁ : 1 ≤ idx := le_min (Nat.succ_pos r) hN
  have hidx₂ : idx ≤ N := min_le_right (r + 1) N
  have hpos_eq : ∀ q : M,
      contingencyPos aBar dt (nominalPredState dt (s_k q) (a_star q) 1) r =
        cmcPos (ftocpCtgState dt (N_hat q) (s_k q) (ftocpFirstInput (a_star q)) idx) := by
    intro q
    rw [contingencyPos_def, ← ftocpCtgState_succ_eq_contingencyTraj_of_isConfirmedHorizon ha hdt
      (isConfirmedFTOCPStep_iff.mp (hconf q)).2 r]
    by_cases hr : r + 1 ≤ N
    · simp [idx, Nat.min_eq_left hr]
    · have hNq : N_hat q + 1 ≤ N := hhor q
      have hNr : N ≤ r + 1 := by omega
      simp only [idx, Nat.min_eq_right hNr]
      rw [ftocpCtgState_eq_of_succ_le dt (hNq.trans hNr), ftocpCtgState_eq_of_succ_le dt hNq]
  rw [hpos_eq m, hpos_eq j]
  exact isCollisionFreePair_ftocpCtgState hρ hmj hidx₁ hidx₂
    (isConfirmedFTOCPStep_iff.mp (hconf m)).1 (isConfirmedFTOCPStep_iff.mp (hconf j)).1

/-- Feasibility of `shiftedContingencyInput` in Branch (3c) at step `k + 1` whenever agent `m` has
positive next-step contingency horizon `1 ≤ contingencyHorizon aBar dt (cmcVel (s_next m))`. -/
theorem isFeasibleCMCBranch3c_shiftedContingencyInput {ρ aBar dt : ℝ}
    {S : M → Set (Fin d ⊕ Fin d → ℝ)} {s_k : M → Fin d ⊕ Fin d → ℝ} {N_hat : M → ℕ}
    {a_star : M → Fin N → EuclideanSpace ℝ (Fin d)} (hρ : 0 < ρ) (ha : 0 < aBar) (hdt : 0 < dt)
    (hconf : ∀ q : M, IsConfirmedFTOCPStep ρ aBar dt S s_k q (N_hat q) (a_star q))
    (hhor : ∀ q : M, N_hat q + 1 ≤ N) {m : M}
    (hK : 1 ≤ contingencyHorizon aBar dt (cmcVel (nominalPredState dt (s_k m) (a_star m) 1))) :
    IsFeasibleCMCBranch3c ρ aBar dt S (fun q ↦ nominalPredState dt (s_k q) (a_star q) 1) m
      (shiftedContingencyInput (N := N) aBar dt (nominalPredState dt (s_k m) (a_star m) 1)) := by
  set s_next : M → Fin d ⊕ Fin d → ℝ := fun q ↦ nominalPredState dt (s_k q) (a_star q) 1
  set K := contingencyHorizon aBar dt (cmcVel (s_next m))
  have hN : 1 ≤ N := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (hhor m)
  have hconf_m := isConfirmedFTOCPStep_iff.mp (hconf m)
  have hNhat_m : N_hat m = K := isConfirmedHorizon_iff.mp hconf_m.2
  rw [isFeasibleCMCBranch3c_iff]
  refine ⟨isFeasibleFTOCP_iff.mpr ⟨fun l ↦ ?_, fun i hi₁ hi₂ ↦ ?_, fun i hi₁ hi₂ ↦ ?_,
    fun i hi₁ _ j hjm ↦ ?_⟩, ?_⟩
  · exact norm_contingencyAccel_le ha hdt _ l.1
  · rw [nominalPredState_shiftedContingencyInput_eq_contingencyTraj aBar dt (s_next m) hi₂,
      ← ftocpCtgState_succ_eq_contingencyTraj_of_isConfirmedHorizon ha hdt hconf_m.2 i]
    by_cases hle : i + 1 ≤ N_hat m + 1
    · exact (isFeasibleFTOCP_iff.mp hconf_m.1).2.2.1 (i + 1) (by omega) hle
    · rw [ftocpCtgState_eq_of_succ_le dt (by omega)]
      exact (isFeasibleFTOCP_iff.mp hconf_m.1).2.2.1 (N_hat m + 1) (by omega) le_rfl
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i by omega)
    rw [Nat.add_comm 1 r,
      ftocpCtgState_shiftedContingencyInput_eq_contingencyTraj hdt hN hK r,
      ← ftocpCtgState_succ_eq_contingencyTraj_of_isConfirmedHorizon ha hdt hconf_m.2 (r + 1)]
    exact (isFeasibleFTOCP_iff.mp hconf_m.1).2.2.1 (r + 2) (by omega) (by omega)
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi₁
    rw [Nat.add_comm 1 r,
      ftocpCtgState_shiftedContingencyInput_eq_contingencyTraj hdt hN hK r,
      ← contingencyPos_def, ctgAvoidanceHalfSpace_def, self_mem_bisectorHalfSpace_iff]
    exact isSwarmCollisionFree_iff.mp
      (isSwarmCollisionFree_contingencyPos_next_step hρ ha hdt hconf hhor (r + 1)) hjm.symm
  · rw [nominalPredState_shiftedContingencyInput_eq_contingencyTraj aBar dt (s_next m) hN,
      contingencyTraj_def, cmcVel_contingencyStepTraj_of_le hdt hK hK (s_next m), norm_smul,
      Real.norm_eq_abs]
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hcoef_eq : 1 - (1 : ℝ) / (K : ℝ) = ((K - 1 : ℕ) : ℝ) / (K : ℝ) := by
      rw [Nat.cast_sub hK, Nat.cast_one, sub_div, div_self hK_pos.ne']
    have hcoef_nn : 0 ≤ ((K - 1 : ℕ) : ℝ) / (K : ℝ) := by positivity
    have hv_le : ‖cmcVel (s_next m)‖ ≤ aBar * (K : ℝ) * dt :=
      (contingencyHorizon_le_iff ha hdt _ K).mp le_rfl
    change |1 - ((1 : ℕ) : ℝ) / (K : ℝ)| * ‖cmcVel (s_next m)‖ ≤ aBar * ((K - 1 : ℕ) : ℝ) * dt
    rw [Nat.cast_one, hcoef_eq, abs_of_nonneg hcoef_nn]
    calc
      ((K - 1 : ℕ) : ℝ) / (K : ℝ) * ‖cmcVel (s_next m)‖
        ≤ ((K - 1 : ℕ) : ℝ) / (K : ℝ) * (aBar * (K : ℝ) * dt) :=
          mul_le_mul_of_nonneg_left hv_le hcoef_nn
      _ = aBar * ((K - 1 : ℕ) : ℝ) * dt := by field_simp [hK_pos.ne']

/-- Feasibility of the zero input (`shiftedContingencyInput = 0`) in Branch (3b) at step `k + 1`
whenever agent `m` is at rest (`contingencyHorizon aBar dt (cmcVel (s_next m)) = 0`). -/
theorem isFeasibleCMCBranch3b_shiftedContingencyInput {ρ aBar dt : ℝ}
    {S : M → Set (Fin d ⊕ Fin d → ℝ)} {s_k : M → Fin d ⊕ Fin d → ℝ} {N_hat : M → ℕ}
    {a_star : M → Fin N → EuclideanSpace ℝ (Fin d)} (hρ : 0 < ρ) (ha : 0 < aBar) (hdt : 0 < dt)
    (hconf : ∀ q : M, IsConfirmedFTOCPStep ρ aBar dt S s_k q (N_hat q) (a_star q))
    (hhor : ∀ q : M, N_hat q + 1 ≤ N) {m : M}
    (hK0 : contingencyHorizon aBar dt (cmcVel (nominalPredState dt (s_k m) (a_star m) 1)) = 0) :
    IsFeasibleCMCBranch3b ρ aBar dt S (fun q ↦ nominalPredState dt (s_k q) (a_star q) 1) m
      (shiftedContingencyInput (N := N) aBar dt (nominalPredState dt (s_k m) (a_star m) 1)) := by
  set s_next : M → Fin d ⊕ Fin d → ℝ := fun q ↦ nominalPredState dt (s_k q) (a_star q) 1
  have hN : 1 ≤ N := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (hhor m)
  have hv0 : cmcVel (s_next m) = 0 := (contingencyHorizon_eq_zero_iff ha hdt _).mp hK0
  have hs_mem : s_next m ∈ S m :=
    (isFeasibleFTOCP_iff.mp (isConfirmedFTOCPStep_iff.mp (hconf m)).1).2.1 1 le_rfl hN
  have hstat_traj : ∀ i : ℕ, contingencyTraj aBar dt (s_next m) i = s_next m := fun i ↦ by
    rw [contingencyTraj_def, hK0, contingencyStepTraj_zero_horizon_of_vel_eq_zero dt hv0 i]
  have hstat_ctg : ∀ i : ℕ, ftocpCtgState dt 0 (s_next m) 0 i = s_next m := fun i ↦ by
    rcases i with _ | j
    · simp
    · rw [ftocpCtgState_eq_of_succ_le dt (Nat.succ_le_succ (Nat.zero_le j)), ftocpCtgState_one,
        ← cmcStateVec_cmcPos_cmcVel (s_next m), doubleIntegrator_step, hv0]
      simp
  rw [isFeasibleCMCBranch3b_iff, hK0, shiftedContingencyInput_of_vel_eq_zero aBar dt hv0]
  have hfirst0 : ftocpFirstInput (0 : Fin N → EuclideanSpace ℝ (Fin d)) = 0 := by
    simp [ftocpFirstInput_def]
  have hnom0 : ∀ i : ℕ, i ≤ N →
      nominalPredState dt (s_next m) (0 : Fin N → EuclideanSpace ℝ (Fin d)) i = s_next m := by
    intro i hi
    rw [← shiftedContingencyInput_of_vel_eq_zero (N := N) aBar dt hv0,
      nominalPredState_shiftedContingencyInput_eq_contingencyTraj aBar dt (s_next m) hi,
      hstat_traj i]
  refine ⟨isFeasibleFTOCP_iff.mpr ⟨fun _ ↦ by simp [ha.le],
    fun i _ hi₂ ↦ by rw [hnom0 i hi₂]; exact hs_mem,
    fun i hi₁ hi₂ ↦ by omega, fun i _ _ j hjm ↦ ?_⟩, ?_⟩
  · rw [hfirst0, hstat_ctg i, ctgAvoidanceHalfSpace_def]
    have hpos_m : cmcPos (s_next m) = contingencyPos aBar dt (s_next m) i := by
      rw [contingencyPos_def, hstat_traj i]
    rw [hpos_m, self_mem_bisectorHalfSpace_iff]
    exact isSwarmCollisionFree_iff.mp
      (isSwarmCollisionFree_contingencyPos_next_step hρ ha hdt hconf hhor i) hjm.symm
  · rw [hnom0 1 hN, hv0]; simp

/-- Pure FTOCP one-step recursive feasibility (requiring neither closedness of `S` nor any cost
function): if every agent executes a confirmed feasible FTOCP step at step `k` under velocity bound
`vBar` and `maxContingencyHorizon vBar aBar dt + 1 ≤ N`, then every agent admits a confirmed
feasible FTOCP step (`shiftedContingencyInput`) at step `k + 1`. -/
theorem exists_isConfirmedFTOCPStep_next_step {ρ vBar aBar dt : ℝ}
    {S : M → Set (Fin d ⊕ Fin d → ℝ)} {s_k : M → Fin d ⊕ Fin d → ℝ} {N_hat : M → ℕ}
    {a_star : M → Fin N → EuclideanSpace ℝ (Fin d)} (hρ : 0 < ρ) (ha : 0 < aBar) (hdt : 0 < dt)
    (hN : maxContingencyHorizon vBar aBar dt + 1 ≤ N)
    (hvel : ∀ q s, s ∈ S q → ‖cmcVel s‖ ≤ vBar)
    (hconf : ∀ q : M, IsConfirmedFTOCPStep ρ aBar dt S s_k q (N_hat q) (a_star q)) (m : M) :
    ∃ (N_hat' : ℕ) (a' : Fin N → EuclideanSpace ℝ (Fin d)),
      IsConfirmedFTOCPStep ρ aBar dt S (fun q ↦ nominalPredState dt (s_k q) (a_star q) 1) m
        N_hat' a' := by
  have hN1 : 1 ≤ N := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hN
  have hhor : ∀ q : M, N_hat q + 1 ≤ N := fun q ↦ by
    have hconf_q := isConfirmedFTOCPStep_iff.mp (hconf q)
    have hmem : nominalPredState dt (s_k q) (a_star q) 1 ∈ S q :=
      (isFeasibleFTOCP_iff.mp hconf_q.1).2.1 1 le_rfl hN1
    have hle := contingencyHorizon_le_maxContingencyHorizon ha hdt (hvel q _ hmem)
    rw [← isConfirmedHorizon_iff.mp hconf_q.2] at hle
    exact (Nat.add_le_add_right hle 1).trans hN
  set s_next : M → Fin d ⊕ Fin d → ℝ := fun q ↦ nominalPredState dt (s_k q) (a_star q) 1
  rcases Nat.eq_zero_or_pos (contingencyHorizon aBar dt (cmcVel (s_next m))) with hK0 | hKpos
  · have hb := isFeasibleCMCBranch3b_shiftedContingencyInput hρ ha hdt hconf hhor hK0
    have hc := (isConfirmedHorizon_of_branch3b_zero hK0 hb).2
    rw [isFeasibleCMCBranch3b_def, hK0] at hb
    exact ⟨0, shiftedContingencyInput aBar dt (s_next m), isConfirmedFTOCPStep_iff.mpr ⟨hb.1, hc⟩⟩
  · have hc := isFeasibleCMCBranch3c_shiftedContingencyInput hρ ha hdt hconf hhor hKpos
    have hfirst_le : ‖ftocpFirstInput (shiftedContingencyInput (N := N) aBar dt (s_next m))‖ ≤
        aBar := by
      rw [ftocpFirstInput_of_pos hN1]
      exact norm_contingencyAccel_le ha hdt _ 0
    rw [isFeasibleCMCBranch3c_def] at hc
    exact ⟨_, shiftedContingencyInput aBar dt (s_next m), isConfirmedFTOCPStep_iff.mpr
      ⟨hc.1, isConfirmedHorizon_of_branch3c ha hdt hKpos hfirst_le hc.2⟩⟩

/-- Pure FTOCP infinite-horizon recursive feasibility: if every agent has a confirmed feasible
FTOCP step at `k = 0`, then there exists an infinite closed-loop trajectory `(s, N_hat, a)` from
`s 0 = s₀` that remains feasible, horizon-confirmed, state-feasible, and collision-free across all
steps `k ∈ ℕ`. -/
theorem exists_confirmedFTOCPTrajectory {ρ vBar aBar dt : ℝ} {S : M → Set (Fin d ⊕ Fin d → ℝ)}
    {s₀ : M → Fin d ⊕ Fin d → ℝ} (hρ : 0 < ρ) (ha : 0 < aBar) (hdt : 0 < dt)
    (hN : maxContingencyHorizon vBar aBar dt + 1 ≤ N)
    (hvel : ∀ m s, s ∈ S m → ‖cmcVel s‖ ≤ vBar)
    (h₀ : ∀ m : M, ∃ (N_hat₀ : ℕ) (a₀ : Fin N → EuclideanSpace ℝ (Fin d)),
      IsConfirmedFTOCPStep ρ aBar dt S s₀ m N_hat₀ a₀) :
    ∃ (s : ℕ → M → Fin d ⊕ Fin d → ℝ) (N_hat : ℕ → M → ℕ)
      (a : ℕ → M → Fin N → EuclideanSpace ℝ (Fin d)),
      s 0 = s₀ ∧
        (∀ k m, IsConfirmedFTOCPStep ρ aBar dt S (s k) m (N_hat k m) (a k m)) ∧
        (∀ k m, s (k + 1) m = doubleIntegratorA d dt *ᵥ s k m +
          doubleIntegratorB d dt *ᵥ (ftocpFirstInput (a k m) : Fin d → ℝ)) ∧
        (∀ k m, s (k + 1) m ∈ S m) ∧
        ∀ k, IsSwarmCollisionFree ρ (fun m ↦ cmcPos (s (k + 1) m)) := by
  classical
  have hN1 : 1 ≤ N := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hN
  let Inv (s_k : M → Fin d ⊕ Fin d → ℝ) : Prop :=
    ∀ m : M, ∃ (N_hat : ℕ) (a : Fin N → EuclideanSpace ℝ (Fin d)),
      IsConfirmedFTOCPStep ρ aBar dt S s_k m N_hat a
  let chooseN (st : {s_k // Inv s_k}) (m : M) : ℕ := (st.2 m).choose
  let chooseA (st : {s_k // Inv s_k}) (m : M) : Fin N → EuclideanSpace ℝ (Fin d) :=
    (st.2 m).choose_spec.choose
  have hchoose (st : {s_k // Inv s_k}) (m : M) :
      IsConfirmedFTOCPStep ρ aBar dt S st.1 m (chooseN st m) (chooseA st m) :=
    (st.2 m).choose_spec.choose_spec
  let seq : ℕ → {s_k // Inv s_k} :=
    Nat.rec ⟨s₀, h₀⟩ fun _ st ↦
      ⟨fun m ↦ nominalPredState dt (st.1 m) (chooseA st m) 1,
        fun m ↦ exists_isConfirmedFTOCPStep_next_step hρ ha hdt hN hvel (hchoose st) m⟩
  refine ⟨fun k ↦ (seq k).1, fun k m ↦ chooseN (seq k) m, fun k m ↦ chooseA (seq k) m,
    rfl, fun k m ↦ hchoose (seq k) m, fun k m ↦ ?_, fun k m ↦ ?_, fun k ↦ ?_⟩
  · exact nominalPredState_one dt ((seq k).1 m) (chooseA (seq k) m)
  · exact (isFeasibleFTOCP_iff.mp (isConfirmedFTOCPStep_iff.mp (hchoose (seq k) m)).1).2.1 1
      le_rfl hN1
  · exact isSwarmCollisionFree_nominalPredState_one hρ hN1
      fun m ↦ (isConfirmedFTOCPStep_iff.mp (hchoose (seq k) m)).1

/-- One-step closed-loop CMC transition from swarm state `s_k` to `s_next` under optimal CMC
cascade decisions `a_star`. -/
@[nolint defsWithUnderscore]
def IsCMCClosedLoopStep (ρ aBar dt : ℝ) (N_tilde : ℕ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k s_next : M → Fin d ⊕ Fin d → ℝ)
    (cost_k : M → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (a_star : M → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ m : M, IsCMCAlgorithmStep ρ aBar dt N_tilde S s_k m (cost_k m) (a_star m)) ∧
    ∀ m : M, s_next m = doubleIntegratorA d dt *ᵥ s_k m +
      doubleIntegratorB d dt *ᵥ (ftocpFirstInput (a_star m) : Fin d → ℝ)

theorem isCMCClosedLoopStep_def (ρ aBar dt : ℝ) (N_tilde : ℕ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (s_k s_next : M → Fin d ⊕ Fin d → ℝ)
    (cost_k : M → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (a_star : M → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsCMCClosedLoopStep ρ aBar dt N_tilde S s_k s_next cost_k a_star =
      ((∀ m : M, IsCMCAlgorithmStep ρ aBar dt N_tilde S s_k m (cost_k m) (a_star m)) ∧
        ∀ m : M, s_next m = doubleIntegratorA d dt *ᵥ s_k m +
          doubleIntegratorB d dt *ᵥ (ftocpFirstInput (a_star m) : Fin d → ℝ)) := by rfl

@[simp, grind =]
lemma isCMCClosedLoopStep_iff {ρ aBar dt : ℝ} {N_tilde : ℕ} {S : M → Set (Fin d ⊕ Fin d → ℝ)}
    {s_k s_next : M → Fin d ⊕ Fin d → ℝ}
    {cost_k : M → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {a_star : M → Fin N → EuclideanSpace ℝ (Fin d)} :
    IsCMCClosedLoopStep ρ aBar dt N_tilde S s_k s_next cost_k a_star ↔
      (∀ m : M, IsCMCAlgorithmStep ρ aBar dt N_tilde S s_k m (cost_k m) (a_star m)) ∧
        ∀ m : M, s_next m = doubleIntegratorA d dt *ᵥ s_k m +
          doubleIntegratorB d dt *ᵥ (ftocpFirstInput (a_star m) : Fin d → ℝ) := Iff.rfl

/-- Infinite-horizon closed-loop CMC trajectory predicate under state-dependent step objectives
`cost k m (s k m)` (such as `ftocpObjective dt (s k m) (J k m)`). -/
@[nolint defsWithUnderscore]
def IsCMCClosedLoopTrajectory (ρ aBar dt : ℝ) (N_tilde : ℕ) (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (cost : ℕ → M → (Fin d ⊕ Fin d → ℝ) → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (s : ℕ → M → Fin d ⊕ Fin d → ℝ)
    (a_star : ℕ → M → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ k : ℕ, IsCMCClosedLoopStep ρ aBar dt N_tilde S (s k) (s (k + 1))
    (fun m ↦ cost k m (s k m)) (a_star k)

theorem isCMCClosedLoopTrajectory_def (ρ aBar dt : ℝ) (N_tilde : ℕ)
    (S : M → Set (Fin d ⊕ Fin d → ℝ))
    (cost : ℕ → M → (Fin d ⊕ Fin d → ℝ) → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (s : ℕ → M → Fin d ⊕ Fin d → ℝ)
    (a_star : ℕ → M → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsCMCClosedLoopTrajectory ρ aBar dt N_tilde S cost s a_star =
      ∀ k : ℕ, IsCMCClosedLoopStep ρ aBar dt N_tilde S (s k) (s (k + 1))
        (fun m ↦ cost k m (s k m)) (a_star k) := by rfl

@[simp, grind =]
lemma isCMCClosedLoopTrajectory_iff {ρ aBar dt : ℝ} {N_tilde : ℕ}
    {S : M → Set (Fin d ⊕ Fin d → ℝ)}
    {cost : ℕ → M → (Fin d ⊕ Fin d → ℝ) → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {s : ℕ → M → Fin d ⊕ Fin d → ℝ}
    {a_star : ℕ → M → Fin N → EuclideanSpace ℝ (Fin d)} :
    IsCMCClosedLoopTrajectory ρ aBar dt N_tilde S cost s a_star ↔
      ∀ k : ℕ, IsCMCClosedLoopStep ρ aBar dt N_tilde S (s k) (s (k + 1))
        (fun m ↦ cost k m (s k m)) (a_star k) :=
  Iff.rfl

/-- Universal one-step recursive feasibility and safety of the CMC algorithm: for *every* choice of
optimal CMC decisions `a_star` advancing `s_k` to `s_next`, the next state `s_next` satisfies all
state constraints, avoids all inter-agent collisions, and admits optimal confirmed CMC steps for
every agent at the next time step. -/
theorem recursive_feasibility_step {ρ vBar aBar dt : ℝ} {N_tilde : ℕ}
    {S : M → Set (Fin d ⊕ Fin d → ℝ)} {s_k s_next : M → Fin d ⊕ Fin d → ℝ}
    {cost_k cost_next : M → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {a_star : M → Fin N → EuclideanSpace ℝ (Fin d)} (hρ : 0 < ρ) (ha : 0 < aBar) (hdt : 0 < dt)
    (hN : maxContingencyHorizon vBar aBar dt + 1 ≤ N)
    (hvel : ∀ m s, s ∈ S m → ‖cmcVel s‖ ≤ vBar)
    (hS : ∀ m : M, IsClosed (S m)) (hcost_next : ∀ m : M, Continuous (cost_next m))
    (hstep : IsCMCClosedLoopStep ρ aBar dt N_tilde S s_k s_next cost_k a_star) :
    (∀ m : M, s_next m ∈ S m) ∧
      IsSwarmCollisionFree ρ (fun m ↦ cmcPos (s_next m)) ∧
      ∀ m : M, ∃ a_next, IsCMCAlgorithmStep ρ aBar dt N_tilde S s_next m (cost_next m) a_next := by
  have hN1 : 1 ≤ N := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hN
  have hs_eq : s_next = fun m ↦ nominalPredState dt (s_k m) (a_star m) 1 := by
    ext m c; rw [hstep.2 m, nominalPredState_one]
  subst hs_eq
  have hconf : ∀ m : M, IsConfirmedFTOCPStep ρ aBar dt S s_k m
      (contingencyHorizon aBar dt (cmcVel (nominalPredState dt (s_k m) (a_star m) 1)))
      (a_star m) := fun m ↦ (hstep.1 m).isConfirmedFTOCPStep ha hdt
  have hhor : ∀ m : M,
      contingencyHorizon aBar dt (cmcVel (nominalPredState dt (s_k m) (a_star m) 1)) + 1 ≤ N := by
    intro m
    have hmem : nominalPredState dt (s_k m) (a_star m) 1 ∈ S m :=
      (isFeasibleFTOCP_iff.mp (isConfirmedFTOCPStep_iff.mp (hconf m)).1).2.1 1 le_rfl hN1
    exact (Nat.add_le_add_right (contingencyHorizon_le_maxContingencyHorizon ha hdt
      (hvel m _ hmem)) 1).trans hN
  refine ⟨fun m ↦
      (isFeasibleFTOCP_iff.mp (isConfirmedFTOCPStep_iff.mp (hconf m)).1).2.1 1 le_rfl hN1,
    isSwarmCollisionFree_nominalPredState_one hρ hN1
      (fun m ↦ (isConfirmedFTOCPStep_iff.mp (hconf m)).1), fun m ↦ ?_⟩
  refine exists_isCMCAlgorithmStep N_tilde (hS m) (hcost_next m) ?_
  rcases Nat.eq_zero_or_pos
      (contingencyHorizon aBar dt (cmcVel (nominalPredState dt (s_k m) (a_star m) 1))) with
    hK0 | hKpos
  · exact Or.inr ⟨hK0, ⟨shiftedContingencyInput aBar dt _,
      isFeasibleCMCBranch3b_shiftedContingencyInput hρ ha hdt hconf hhor hK0⟩⟩
  · exact Or.inl ⟨hKpos, ⟨shiftedContingencyInput aBar dt _,
      isFeasibleCMCBranch3c_shiftedContingencyInput hρ ha hdt hconf hhor hKpos⟩⟩

/-- Recursive feasibility of the CMC regime: if all agents operate under the CMC algorithm and
their step-`0` CMC FTOCPs are solvable from `s₀`, then (1) along *every* closed-loop CMC trajectory
prefix of any length `K ∈ ℕ`, every agent's CMC FTOCP remains solvable at step `K` and all states
at steps `1 ≤ k ≤ K` satisfy `S` and are collision-free, and (2) an infinite-horizon closed-loop
CMC trajectory `(s, a_star)` with `s 0 = s₀` exists in which all agents' FTOCPs remain feasible,
confirmed, constraint-satisfying, and collision-free across all time steps `k ∈ ℕ`. -/
theorem recursive_feasibility {ρ vBar aBar dt : ℝ} {N_tilde : ℕ}
    {S : M → Set (Fin d ⊕ Fin d → ℝ)} {s₀ : M → Fin d ⊕ Fin d → ℝ}
    {cost : ℕ → M → (Fin d ⊕ Fin d → ℝ) → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hρ : 0 < ρ) (ha : 0 < aBar) (hdt : 0 < dt)
    (hN : maxContingencyHorizon vBar aBar dt + 1 ≤ N)
    (hvel : ∀ m s, s ∈ S m → ‖cmcVel s‖ ≤ vBar)
    (hS : ∀ m : M, IsClosed (S m)) (hcost : ∀ k m s_m, Continuous (cost k m s_m))
    (h₀ : ∀ m : M, ∃ a₀, IsCMCAlgorithmStep ρ aBar dt N_tilde S s₀ m (cost 0 m (s₀ m)) a₀) :
    (∀ (K : ℕ) (s : ℕ → M → Fin d ⊕ Fin d → ℝ)
        (a_star : ℕ → M → Fin N → EuclideanSpace ℝ (Fin d)),
        s 0 = s₀ →
        (∀ k < K, IsCMCClosedLoopStep ρ aBar dt N_tilde S (s k) (s (k + 1))
          (fun m ↦ cost k m (s k m)) (a_star k)) →
        (∀ m : M, ∃ a_K, IsCMCAlgorithmStep ρ aBar dt N_tilde S (s K) m (cost K m (s K m)) a_K) ∧
          (∀ m : M, ∃ (N_hat : ℕ) (a_K : Fin N → EuclideanSpace ℝ (Fin d)),
            IsFeasibleFTOCP ρ aBar dt S (s K) m N_hat a_K) ∧
          (∀ k, 1 ≤ k → k ≤ K → (∀ m : M, s k m ∈ S m) ∧
            IsSwarmCollisionFree ρ (fun m ↦ cmcPos (s k m)))) ∧
      ∃ (s : ℕ → M → Fin d ⊕ Fin d → ℝ)
        (a_star : ℕ → M → Fin N → EuclideanSpace ℝ (Fin d)),
        s 0 = s₀ ∧ IsCMCClosedLoopTrajectory ρ aBar dt N_tilde S cost s a_star ∧
          (∀ k m, ∃ N_hat, IsConfirmedFTOCPStep ρ aBar dt S (s k) m N_hat (a_star k m)) ∧
          (∀ k m, s (k + 1) m ∈ S m) ∧
          ∀ k, IsSwarmCollisionFree ρ (fun m ↦ cmcPos (s (k + 1) m)) := by
  classical
  have hprefix : ∀ (K : ℕ) (s : ℕ → M → Fin d ⊕ Fin d → ℝ)
      (a_star : ℕ → M → Fin N → EuclideanSpace ℝ (Fin d)),
      s 0 = s₀ →
      (∀ k < K, IsCMCClosedLoopStep ρ aBar dt N_tilde S (s k) (s (k + 1))
        (fun m ↦ cost k m (s k m)) (a_star k)) →
      (∀ m : M, ∃ a_K, IsCMCAlgorithmStep ρ aBar dt N_tilde S (s K) m (cost K m (s K m)) a_K) ∧
        (∀ m : M, ∃ (N_hat : ℕ) (a_K : Fin N → EuclideanSpace ℝ (Fin d)),
          IsFeasibleFTOCP ρ aBar dt S (s K) m N_hat a_K) ∧
        (∀ k, 1 ≤ k → k ≤ K → (∀ m : M, s k m ∈ S m) ∧
          IsSwarmCollisionFree ρ (fun m ↦ cmcPos (s k m))) := by
    intro K s a_star hs₀ hsteps
    induction K with
    | zero =>
      subst hs₀
      refine ⟨h₀, fun m ↦ ?_, fun k hk₁ hk₂ ↦ by omega⟩
      obtain ⟨a₀, ha₀⟩ := h₀ m
      exact ⟨_, a₀, (isConfirmedFTOCPStep_iff.mp (ha₀.isConfirmedFTOCPStep ha hdt)).1⟩
    | succ K ih =>
      have hlast : IsCMCClosedLoopStep ρ aBar dt N_tilde S (s K) (s (K + 1))
          (fun m ↦ cost K m (s K m)) (a_star K) := hsteps K (Nat.lt_succ_self K)
      obtain ⟨hmem_next, hcf_next, hcmc_next⟩ :=
        recursive_feasibility_step hρ ha hdt hN hvel hS
          (fun m ↦ hcost (K + 1) m (s (K + 1) m)) hlast
      have hprev := ih fun k hk ↦ hsteps k (Nat.lt_succ_of_lt hk)
      refine ⟨hcmc_next, fun m ↦ ?_, fun k hk₁ hk₂ ↦ ?_⟩
      · obtain ⟨a_next, ha_next⟩ := hcmc_next m
        exact ⟨_, a_next, (isConfirmedFTOCPStep_iff.mp (ha_next.isConfirmedFTOCPStep ha hdt)).1⟩
      · rcases eq_or_lt_of_le hk₂ with rfl | hlt
        · exact ⟨hmem_next, hcf_next⟩
        · exact hprev.2.2 k hk₁ (Nat.lt_succ_iff.mp hlt)
  refine ⟨hprefix, ?_⟩
  let Inv (k : ℕ) (s_k : M → Fin d ⊕ Fin d → ℝ) : Prop :=
    ∀ m : M, ∃ a, IsCMCAlgorithmStep ρ aBar dt N_tilde S s_k m (cost k m (s_k m)) a
  let chooseA {k : ℕ} (st : {s_k // Inv k s_k}) (m : M) : Fin N → EuclideanSpace ℝ (Fin d) :=
    (st.2 m).choose
  have hchoose {k : ℕ} (st : {s_k // Inv k s_k}) (m : M) :
      IsCMCAlgorithmStep ρ aBar dt N_tilde S st.1 m (cost k m (st.1 m)) (chooseA st m) :=
    (st.2 m).choose_spec
  let seq : (k : ℕ) → {s_k // Inv k s_k} :=
    Nat.rec ⟨s₀, h₀⟩ fun k st ↦
      let s_next : M → Fin d ⊕ Fin d → ℝ := fun m ↦
        doubleIntegratorA d dt *ᵥ st.1 m +
          doubleIntegratorB d dt *ᵥ (ftocpFirstInput (chooseA st m) : Fin d → ℝ)
      have hstep : IsCMCClosedLoopStep ρ aBar dt N_tilde S st.1 s_next
          (fun m ↦ cost k m (st.1 m)) (chooseA st) :=
        ⟨fun m ↦ hchoose st m, fun _ ↦ rfl⟩
      ⟨s_next, (recursive_feasibility_step hρ ha hdt hN hvel hS
        (fun m ↦ hcost (k + 1) m (s_next m)) hstep).2.2⟩
  let s_traj : ℕ → M → Fin d ⊕ Fin d → ℝ := fun k ↦ (seq k).1
  let a_traj : ℕ → M → Fin N → EuclideanSpace ℝ (Fin d) := fun k m ↦ chooseA (seq k) m
  have htraj : IsCMCClosedLoopTrajectory ρ aBar dt N_tilde S cost s_traj a_traj := fun k ↦
    ⟨fun m ↦ hchoose (seq k) m, fun _ ↦ rfl⟩
  refine ⟨s_traj, a_traj, rfl, htraj,
    fun k m ↦ ⟨_, (hchoose (seq k) m).isConfirmedFTOCPStep ha hdt⟩, fun k m ↦ ?_, fun k ↦ ?_⟩
  · exact (recursive_feasibility_step hρ ha hdt hN hvel hS
      (fun m' ↦ hcost (k + 1) m' (s_traj (k + 1) m')) (htraj k)).1 m
  · exact (recursive_feasibility_step hρ ha hdt hN hvel hS
      (fun m' ↦ hcost (k + 1) m' (s_traj (k + 1) m')) (htraj k)).2.1

/-- Specialization of `recursive_feasibility` to generic nominal state-input stage/terminal costs
`J : ℕ → M → ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → Fin d ⊕ Fin d → ℝ)) → ℝ` evaluated via
`ftocpObjective dt (s k m) (J k m)`. -/
theorem recursive_feasibility_ftocpObjective {ρ vBar aBar dt : ℝ} {N_tilde : ℕ}
    {S : M → Set (Fin d ⊕ Fin d → ℝ)} {s₀ : M → Fin d ⊕ Fin d → ℝ}
    {J : ℕ → M → ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → Fin d ⊕ Fin d → ℝ)) → ℝ}
    (hρ : 0 < ρ) (ha : 0 < aBar) (hdt : 0 < dt)
    (hN : maxContingencyHorizon vBar aBar dt + 1 ≤ N)
    (hvel : ∀ m s, s ∈ S m → ‖cmcVel s‖ ≤ vBar)
    (hS : ∀ m : M, IsClosed (S m)) (hJ : ∀ k m, Continuous (J k m))
    (h₀ : ∀ m : M, ∃ a₀, IsCMCAlgorithmStep ρ aBar dt N_tilde S s₀ m
      (ftocpObjective dt (s₀ m) (J 0 m)) a₀) :
    ∃ (s : ℕ → M → Fin d ⊕ Fin d → ℝ)
      (a_star : ℕ → M → Fin N → EuclideanSpace ℝ (Fin d)),
      s 0 = s₀ ∧
        IsCMCClosedLoopTrajectory ρ aBar dt N_tilde S
          (fun k m s_m ↦ ftocpObjective dt s_m (J k m)) s a_star ∧
        (∀ k m, ∃ N_hat, IsConfirmedFTOCPStep ρ aBar dt S (s k) m N_hat (a_star k m)) ∧
        (∀ k m, s (k + 1) m ∈ S m) ∧
        ∀ k, IsSwarmCollisionFree ρ (fun m ↦ cmcPos (s (k + 1) m)) := by
  have hcost : ∀ k m (s_m : Fin d ⊕ Fin d → ℝ), Continuous (ftocpObjective dt s_m (J k m)) := by
    intro k m s_m
    rw [funext (ftocpObjective_def dt s_m (J k m))]
    exact (hJ k m).comp (continuous_id.prodMk (continuous_pi fun i ↦
      continuous_nominalPredState dt s_m (i.1 + 1)))
  exact (recursive_feasibility hρ ha hdt hN hvel hS hcost h₀).2

end RecursiveFeasibility

/-! ### Plug-and-play dynamic agent removal and entry -/

section PlugAndPlay
variable {d N : ℕ}

/-- Sub-swarm monotonicity of `IsFeasibleFTOCP`: removing agents via an injective sub-swarm
embedding `ι : M' → M` preserves FTOCP feasibility for every remaining agent. -/
theorem isFeasibleFTOCP_subswarm {M M' : Type*} {ρ aBar dt : ℝ}
    {S : M → Set (Fin d ⊕ Fin d → ℝ)} {s_k : M → Fin d ⊕ Fin d → ℝ} {ι : M' → M}
    (hι : Function.Injective ι) {m' : M'} {N_hat : ℕ} {a : Fin N → EuclideanSpace ℝ (Fin d)}
    (hfeas : IsFeasibleFTOCP ρ aBar dt S s_k (ι m') N_hat a) :
    IsFeasibleFTOCP ρ aBar dt (S ∘ ι) (s_k ∘ ι) m' N_hat a := by
  rw [isFeasibleFTOCP_iff] at hfeas ⊢
  exact ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1,
    fun i hi₁ hi₂ j' hj' ↦ hfeas.2.2.2 i hi₁ hi₂ (ι j') (fun heq ↦ hj' (hι heq))⟩

/-- Sub-swarm monotonicity of `IsConfirmedFTOCPStep` under an injective sub-swarm embedding `ι`. -/
theorem isConfirmedFTOCPStep_subswarm {M M' : Type*} {ρ aBar dt : ℝ}
    {S : M → Set (Fin d ⊕ Fin d → ℝ)} {s_k : M → Fin d ⊕ Fin d → ℝ} {ι : M' → M}
    (hι : Function.Injective ι) {m' : M'} {N_hat : ℕ} {a : Fin N → EuclideanSpace ℝ (Fin d)}
    (hconf : IsConfirmedFTOCPStep ρ aBar dt S s_k (ι m') N_hat a) :
    IsConfirmedFTOCPStep ρ aBar dt (S ∘ ι) (s_k ∘ ι) m' N_hat a := by
  rw [isConfirmedFTOCPStep_iff] at hconf ⊢
  exact ⟨isFeasibleFTOCP_subswarm hι hconf.1, hconf.2⟩

/-- Plug-and-play agent removal: if a swarm `M` admits confirmed feasible FTOCP steps at the moment
a subset of agents leaves (retaining injective sub-swarm `ι : M' → M`), then after that step every
remaining agent in `M'` continues to enjoy infinite-horizon CMC recursive feasibility and collision
avoidance. -/
theorem plug_and_play_leave {M M' : Type*} {ρ vBar aBar dt : ℝ} {N_tilde : ℕ}
    {S : M → Set (Fin d ⊕ Fin d → ℝ)} {s_k : M → Fin d ⊕ Fin d → ℝ} {ι : M' → M}
    {N_hat : M → ℕ} {a_star : M → Fin N → EuclideanSpace ℝ (Fin d)}
    {cost : ℕ → M' → (Fin d ⊕ Fin d → ℝ) → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hι : Function.Injective ι) (hρ : 0 < ρ) (ha : 0 < aBar) (hdt : 0 < dt)
    (hN : maxContingencyHorizon vBar aBar dt + 1 ≤ N)
    (hvel : ∀ m' s, s ∈ S (ι m') → ‖cmcVel s‖ ≤ vBar)
    (hS : ∀ m' : M', IsClosed (S (ι m'))) (hcost : ∀ t m' s_m, Continuous (cost t m' s_m))
    (hconf : ∀ m' : M', IsConfirmedFTOCPStep ρ aBar dt S s_k (ι m') (N_hat (ι m'))
      (a_star (ι m'))) :
    ∃ (s : ℕ → M' → Fin d ⊕ Fin d → ℝ)
      (a_traj : ℕ → M' → Fin N → EuclideanSpace ℝ (Fin d)),
      s 0 = (fun m' ↦ nominalPredState dt (s_k (ι m')) (a_star (ι m')) 1) ∧
        IsCMCClosedLoopTrajectory ρ aBar dt N_tilde (S ∘ ι) cost s a_traj ∧
        (∀ t m', s (t + 1) m' ∈ S (ι m')) ∧
        ∀ t, IsSwarmCollisionFree ρ (fun m' ↦ cmcPos (s (t + 1) m')) := by
  have hN1 : 1 ≤ N := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hN
  have hconf_sub : ∀ m' : M',
      IsConfirmedFTOCPStep ρ aBar dt (S ∘ ι) (s_k ∘ ι) m' (N_hat (ι m')) (a_star (ι m')) :=
    fun m' ↦ isConfirmedFTOCPStep_subswarm hι (hconf m')
  have hhor_sub : ∀ m' : M', N_hat (ι m') + 1 ≤ N := fun m' ↦ by
    have hconf_m' := isConfirmedFTOCPStep_iff.mp (hconf_sub m')
    have hmem := (isFeasibleFTOCP_iff.mp hconf_m'.1).2.1 1 le_rfl hN1
    have hle := contingencyHorizon_le_maxContingencyHorizon ha hdt (hvel m' _ hmem)
    rw [← isConfirmedHorizon_iff.mp hconf_m'.2] at hle
    exact (Nat.add_le_add_right hle 1).trans hN
  set s₀' : M' → Fin d ⊕ Fin d → ℝ :=
    fun q ↦ nominalPredState dt (s_k (ι q)) (a_star (ι q)) 1
  have h₀ : ∀ m' : M', ∃ a₀, IsCMCAlgorithmStep ρ aBar dt N_tilde (S ∘ ι) s₀' m'
      (cost 0 m' (s₀' m')) a₀ := fun m' ↦ by
    refine exists_isCMCAlgorithmStep N_tilde (hS m') (hcost 0 m' (s₀' m')) ?_
    rcases Nat.eq_zero_or_pos (contingencyHorizon aBar dt (cmcVel (s₀' m'))) with hK0 | hKpos
    · exact Or.inr ⟨hK0, ⟨shiftedContingencyInput aBar dt _,
        isFeasibleCMCBranch3b_shiftedContingencyInput hρ ha hdt hconf_sub hhor_sub hK0⟩⟩
    · exact Or.inl ⟨hKpos, ⟨shiftedContingencyInput aBar dt _,
        isFeasibleCMCBranch3c_shiftedContingencyInput hρ ha hdt hconf_sub hhor_sub hKpos⟩⟩
  obtain ⟨_, s, a_traj, hs₀, htraj, _, hmem, hcf⟩ :=
    recursive_feasibility hρ ha hdt hN hvel hS hcost h₀
  exact ⟨s, a_traj, hs₀, htraj, hmem, hcf⟩

/-- Plug-and-play dynamic agent entry: if new agent(s) `M_new` join an existing swarm `M` at state
`Sum.elim s_existing s_new` without breaking step-`0` CMC solvability of any existing or joining
agent in `M ⊕ M_new`, then recursive feasibility, persistent constraint satisfaction, and
collision avoidance hold for the entire enlarged swarm `M ⊕ M_new` across all future time steps. -/
theorem plug_and_play_join {M M_new : Type*} {ρ vBar aBar dt : ℝ} {N_tilde : ℕ}
    {S_existing : M → Set (Fin d ⊕ Fin d → ℝ)} {S_new : M_new → Set (Fin d ⊕ Fin d → ℝ)}
    {s_existing : M → Fin d ⊕ Fin d → ℝ} {s_new : M_new → Fin d ⊕ Fin d → ℝ}
    {cost_existing : ℕ → M → (Fin d ⊕ Fin d → ℝ) → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {cost_new : ℕ → M_new → (Fin d ⊕ Fin d → ℝ) → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hρ : 0 < ρ) (ha : 0 < aBar) (hdt : 0 < dt)
    (hN : maxContingencyHorizon vBar aBar dt + 1 ≤ N)
    (hvel_ex : ∀ m s, s ∈ S_existing m → ‖cmcVel s‖ ≤ vBar)
    (hvel_new : ∀ m s, s ∈ S_new m → ‖cmcVel s‖ ≤ vBar)
    (hS_ex : ∀ m : M, IsClosed (S_existing m)) (hS_new : ∀ m : M_new, IsClosed (S_new m))
    (hcost_ex : ∀ k m s_m, Continuous (cost_existing k m s_m))
    (hcost_new : ∀ k m s_m, Continuous (cost_new k m s_m))
    (h_entry : ∀ x : M ⊕ M_new, ∃ a₀,
      IsCMCAlgorithmStep ρ aBar dt N_tilde (Sum.elim S_existing S_new)
        (Sum.elim s_existing s_new) x
        (Sum.elim (cost_existing 0) (cost_new 0) x (Sum.elim s_existing s_new x)) a₀) :
    ∃ (s : ℕ → M ⊕ M_new → Fin d ⊕ Fin d → ℝ)
      (a_star : ℕ → M ⊕ M_new → Fin N → EuclideanSpace ℝ (Fin d)),
      s 0 = Sum.elim s_existing s_new ∧
        IsCMCClosedLoopTrajectory ρ aBar dt N_tilde (Sum.elim S_existing S_new)
          (fun k ↦ Sum.elim (cost_existing k) (cost_new k)) s a_star ∧
        (∀ k x, s (k + 1) x ∈ Sum.elim S_existing S_new x) ∧
        ∀ k, IsSwarmCollisionFree ρ (fun x ↦ cmcPos (s (k + 1) x)) := by
  have hvel : ∀ x s, s ∈ Sum.elim S_existing S_new x → ‖cmcVel s‖ ≤ vBar := by
    rintro (m | m) s hs
    · exact hvel_ex m s hs
    · exact hvel_new m s hs
  have hS : ∀ x : M ⊕ M_new, IsClosed (Sum.elim S_existing S_new x) := by
    rintro (m | m)
    · exact hS_ex m
    · exact hS_new m
  have hcost : ∀ k (x : M ⊕ M_new) s_x,
      Continuous (Sum.elim (cost_existing k) (cost_new k) x s_x) := by
    intro k; rintro (m | m) s_x
    · exact hcost_ex k m s_x
    · exact hcost_new k m s_x
  obtain ⟨_, s, a_star, hs₀, htraj, _, hmem, hcf⟩ :=
    recursive_feasibility hρ ha hdt hN hvel hS hcost h_entry
  exact ⟨s, a_star, hs₀, htraj, hmem, hcf⟩

end PlugAndPlay

end Papers.arxiv_2512_20391
