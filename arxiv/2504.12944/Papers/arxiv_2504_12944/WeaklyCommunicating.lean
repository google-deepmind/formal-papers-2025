module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Fairley, Rob Shone, Peter Jacko,
   Jefferson Huang, "A Bi-Objective Markov Decision Process Design approach to redundancy
   allocation with dynamic maintenance for a parallel system", arXiv:2504.12944 (v2),
   https://arxiv.org/abs/2504.12944. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.Unichain
public import TauCeti.Probability.MarkovChain.Recurrence
public import Papers.arxiv_2504_12944.Dynamics

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Weakly Communicating Structure and Non-Unichain Counterexample for DMP

This module formalizes the Markov-chain classification of the Dynamic Maintenance Problem:

1. **Weakly communicating property (`IsWeaklyCommunicatingDMP`, `isWeaklyCommunicatingDMP`)**:
   - Whenever at least one component type has positive installed copy count
     (`∃ i, 0 < P.copies i`), the all-repairing state `s_2 = allRepairingState P.copies` cannot be
     entered from any distinct state and exits in one repair completion, so `s_2` is transient
     under every deterministic stationary policy (`isTransient_allRepairingState`,
     `isTransient_allRepairingState_of_pos`).
   - Every state `s' ≠ allRepairingState P.copies` is globally reachable from all states under a
     single deterministic stationary policy that idles outside `allDamagedState P.copies` and
     plays a tailored impulsive repair action at `allDamagedState P.copies`
     (`exists_policy_forall_reaches_of_ne_allRepairingState`), making `allRepairingState P.copies`
     uniquely transient under all policies (`forall_isTransient_iff_eq_allRepairingState`).
   - Combining the degenerate zero-copy case (`T = ∅`, `C = Set.univ`) with the positive-copy case
     (`T = {allRepairingState P.copies}`, `C = {allRepairingState P.copies}ᶜ`) establishes
     `isWeaklyCommunicatingDMP` for every `P : DMPParams N`.
2. **Failure of the unichain property (`exists_dmp_not_isUnichain`)**:
   - For the two-component configuration `N = 2`, `M = (1, 2)` and the policy `nonUnichainPolicy`,
     we exhibit two disjoint closed communicating classes `nonUnichainClassOne` (of size `2`) and
     `nonUnichainClassTwo` (of size `4`), proving `¬ (dmpKernel P μ).IsUnichain`,
     `¬ (dmpUniformized P μ).IsUnichain`, and `¬ IsUnichainDMP nonUnichainParams`.

These results rely only on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_12944.IsWeaklyCommunicatingDMP`,
  `Papers.arxiv_2504_12944.IsUnichainDMP`: weakly communicating and unichain predicates on DMP.
* `Papers.arxiv_2504_12944.isTransient_allRepairingState`,
  `Papers.arxiv_2504_12944.isTransient_allRepairingState_of_pos`,
  `Papers.arxiv_2504_12944.exists_policy_forall_reaches_of_ne_allRepairingState`,
  `Papers.arxiv_2504_12944.forall_isTransient_iff_eq_allRepairingState`,
  `Papers.arxiv_2504_12944.isWeaklyCommunicatingDMP`: universal transience of `s_2`, global
  reachability of every `s' ≠ s_2`, and the weakly communicating theorem.
* `Papers.arxiv_2504_12944.nonUnichainCopies`, `Papers.arxiv_2504_12944.nonUnichainParams`,
  `Papers.arxiv_2504_12944.nonUnichainPolicy`, `Papers.arxiv_2504_12944.nonUnichainClassOne`,
  `Papers.arxiv_2504_12944.nonUnichainClassTwo`,
  `Papers.arxiv_2504_12944.not_isUnichain_dmpKernel_nonUnichain`,
  `Papers.arxiv_2504_12944.not_isUnichain_dmpUniformized_nonUnichain`,
  `Papers.arxiv_2504_12944.exists_dmp_not_isUnichain`: explicit non-unichain counterexample.

## Source correspondence

Corresponds to Theorem 1 (`\label{theorem:communicat}`, Section 2.1 lines 275–278) and its proof
in Appendix A.1 (lines 936–967) of `arXiv:2504.12944v2`
(`main_short.tex`).

## Formalization Notes

None at the theorem level. Note a minor prose slip in Appendix A.1 line 966: under impulsive
post-decision rates (`q(s, a, s ⊕ a) = 0`), state `((0, 1), (2, 0))` is leapfrogged by
`((0, 1), (1, 1)) ⊕ (0, 1) = ((0, 1), (2, 0))` and transitions into `((0, 1), (1, 0))`, so the
second closed communicating (recurrent) class is the `4`-state set
`{((0, 1), (1, 0)), ((0, 1), (1, 1)), ((0, 1), (0, 1)), ((0, 1), (0, 0))}` while the `5`-state set
including `((0, 1), (2, 0))` is closed with `((0, 1), (2, 0))` transient; the existence of two
disjoint recurrent classes under the exact Appendix A.1 policy holds unchanged.
-/

public section

open ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2504_12944

/-! ### 1. Weakly Communicating and Unichain Predicates and Kernel-Matrix Step Bridges -/

/-- A Dynamic Maintenance Problem `P : DMPParams N` is **weakly communicating** if the state space
admits a partition `C ∪ T = Set.univ` (`Disjoint C T`, `C.Nonempty`) such that every state in `T`
is transient under every deterministic stationary policy and every ordered pair of states in `C`
is connected by a finite-step positive-probability path under some deterministic stationary
policy. -/
def IsWeaklyCommunicatingDMP {N : ℕ} (P : DMPParams N) : Prop :=
  ∃ C T : Set (DMPState P.copies),
    Disjoint C T ∧ C ∪ T = Set.univ ∧ C.Nonempty ∧
    (∀ s ∈ T, ∀ μ : DSPolicy P.copies, (dmpKernel P μ).IsTransient s) ∧
    (∀ s ∈ C, ∀ s' ∈ C, ∃ μ : DSPolicy P.copies, (dmpKernel P μ).Reaches s s')

/-- Definitional equality for `IsWeaklyCommunicatingDMP`. -/
lemma isWeaklyCommunicatingDMP_def {N : ℕ} (P : DMPParams N) :
    IsWeaklyCommunicatingDMP P =
      ∃ C T : Set (DMPState P.copies),
        Disjoint C T ∧ C ∪ T = Set.univ ∧ C.Nonempty ∧
        (∀ s ∈ T, ∀ μ : DSPolicy P.copies, (dmpKernel P μ).IsTransient s) ∧
        (∀ s ∈ C, ∀ s' ∈ C, ∃ μ : DSPolicy P.copies, (dmpKernel P μ).Reaches s s') := by
  dsimp only [IsWeaklyCommunicatingDMP]

/-- Unfolding equivalence for `IsWeaklyCommunicatingDMP`. -/
@[simp, grind =]
lemma isWeaklyCommunicatingDMP_iff {N : ℕ} (P : DMPParams N) :
    IsWeaklyCommunicatingDMP P ↔
      ∃ C T : Set (DMPState P.copies),
        Disjoint C T ∧ C ∪ T = Set.univ ∧ C.Nonempty ∧
        (∀ s ∈ T, ∀ μ : DSPolicy P.copies, (dmpKernel P μ).IsTransient s) ∧
        (∀ s ∈ C, ∀ s' ∈ C, ∃ μ : DSPolicy P.copies, (dmpKernel P μ).Reaches s s') := by
  rw [isWeaklyCommunicatingDMP_def]

/-- A Dynamic Maintenance Problem `P : DMPParams N` is **unichain** if every deterministic
stationary policy induces a unichain Markov kernel. -/
def IsUnichainDMP {N : ℕ} (P : DMPParams N) : Prop :=
  ∀ μ : DSPolicy P.copies, (dmpKernel P μ).IsUnichain

/-- Definitional equality for `IsUnichainDMP`. -/
lemma isUnichainDMP_def {N : ℕ} (P : DMPParams N) :
    IsUnichainDMP P = ∀ μ : DSPolicy P.copies, (dmpKernel P μ).IsUnichain := by
  dsimp only [IsUnichainDMP]

/-- Unfolding equivalence for `IsUnichainDMP`. -/
@[simp, grind =]
lemma isUnichainDMP_iff {N : ℕ} (P : DMPParams N) :
    IsUnichainDMP P ↔ ∀ μ : DSPolicy P.copies, (dmpKernel P μ).IsUnichain := by
  rw [isUnichainDMP_def]

/-- Equivalence between kernel-level and matrix-level unichain properties for a fixed policy. -/
lemma isUnichain_dmpUniformized_iff {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies) :
    (dmpUniformized P μ).IsUnichain ↔ (dmpKernel P μ).IsUnichain := by
  rw [dmpKernel_def]
  exact Matrix.isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix
    (isStochasticMatrix_dmpUniformized P μ)

/-- `IsUnichainDMP P` is equivalent to every uniformized policy matrix being unichain. -/
lemma isUnichainDMP_iff_dmpUniformized {N : ℕ} (P : DMPParams N) :
    IsUnichainDMP P ↔ ∀ μ : DSPolicy P.copies, (dmpUniformized P μ).IsUnichain := by
  rw [isUnichainDMP_iff]
  exact forall_congr' fun μ ↦ (isUnichain_dmpUniformized_iff P μ).symm

private lemma dmpKernel_apply_singleton_pos_iff {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies)
    (s s' : DMPState P.copies) :
    0 < dmpKernel P μ s {s'} ↔ 0 < dmpUniformized P μ s s' := by
  rw [dmpKernel_def, Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_pos,
    ← NNReal.coe_pos,
    IsStochasticMatrix.coe_toRowStochastic_apply (isStochasticMatrix_dmpUniformized P μ)]

private lemma dmpKernel_apply_singleton_eq_zero_iff {N : ℕ} (P : DMPParams N)
    (μ : DSPolicy P.copies) (s s' : DMPState P.copies) :
    dmpKernel P μ s {s'} = 0 ↔ dmpUniformized P μ s s' = 0 := by
  rw [dmpKernel_def, Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_eq_zero,
    ← NNReal.coe_eq_zero,
    IsStochasticMatrix.coe_toRowStochastic_apply (isStochasticMatrix_dmpUniformized P μ)]

private lemma reaches_of_dmpRate_pos {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies)
    {s s' : DMPState P.copies} (hne : s' ≠ s) (hrate : 0 < dmpRate P s (μ s) s') :
    (dmpKernel P μ).Reaches s s' := by
  apply Kernel.reaches_of_pos
  rw [dmpKernel_apply_singleton_pos_iff, dmpUniformized_of_ne P μ hne.symm]
  exact mul_pos (inv_pos.mpr (dmpUniformizationRate_pos P)) hrate

private lemma reaches_failStep_postDecision {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies)
    (s : DMPState P.copies) (i : Fin N) (h : 0 < (postDecision s (μ s) i).healthy) :
    (dmpKernel P μ).Reaches s (failStep (postDecision s (μ s)) i h) := by
  refine reaches_of_dmpRate_pos P μ (failStep_postDecision_ne_self s (μ s) i h) ?_
  rw [dmpRate_failStep]
  have hs : 0 < (s i).healthy := by rwa [postDecision_healthy] at h
  exact mul_pos (Nat.cast_pos.mpr hs) (P.failRate_pos i)

private lemma reaches_repairStep_postDecision {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies)
    (s : DMPState P.copies) (i : Fin N) (h : 0 < (postDecision s (μ s) i).repairing) :
    (dmpKernel P μ).Reaches s (repairStep (postDecision s (μ s)) i h) := by
  refine reaches_of_dmpRate_pos P μ (repairStep_postDecision_ne_self s (μ s) i h) ?_
  rw [dmpRate_repairStep]
  have hs : 0 < (s i).repairing + (μ s).start i := by rwa [postDecision_repairing] at h
  exact mul_pos (Nat.cast_pos.mpr hs) (P.repairRate_pos i)

private lemma isClosedSet_dmpKernel_iff {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies)
    (C : Set (DMPState P.copies)) :
    (dmpKernel P μ).IsClosedSet C ↔
      ∀ s ∈ C, ∀ s' ∉ C, dmpRate P s (μ s) s' = 0 := by
  rw [Kernel.isClosedSet_def]
  refine forall₂_congr fun s hs ↦ ?_
  rw [MeasureTheory.measure_null_iff_singleton (Set.to_countable Cᶜ)]
  refine forall₂_congr fun s' hs' ↦ ?_
  have hne : s ≠ s' := fun heq ↦ hs' (heq ▸ hs)
  rw [dmpKernel_apply_singleton_eq_zero_iff, dmpUniformized_of_ne P μ hne, mul_eq_zero,
    inv_eq_zero]
  simp [ne_of_gt (dmpUniformizationRate_pos P)]

/-! ### 2. Transience of the All-Repairing State `s_2` Under Every Policy -/

/-- No distinct state has positive transition rate into `allRepairingState P.copies`. -/
lemma dmpRate_allRepairingState_eq_zero {N : ℕ} (P : DMPParams N) {s : DMPState P.copies}
    (a : FeasibleAction s) (hs : s ≠ allRepairingState P.copies) :
    dmpRate P s a (allRepairingState P.copies) = 0 := by
  by_contra hne0
  have hpos : 0 < dmpRate P s a (allRepairingState P.copies) :=
    lt_of_le_of_ne (dmpRate_nonneg_of_ne P a hs.symm) (Ne.symm hne0)
  rcases eq_failStep_or_repairStep_of_dmpRate_pos P a hs.symm hpos with
    ⟨i, h, heq⟩ | ⟨i, h, heq⟩
  · have hd := congrArg (fun u : DMPState P.copies ↦ (u i).damaged) heq
    simp only [allRepairingState_apply, CompState.allRepairing_damaged, failStep_same,
      CompState.fail_damaged] at hd
    omega
  · have hh := congrArg (fun u : DMPState P.copies ↦ (u i).healthy) heq
    simp only [allRepairingState_apply, CompState.allRepairing_healthy, repairStep_same,
      CompState.completeRepair_healthy] at hh
    omega

/-- The complement `{allRepairingState P.copies}ᶜ` is closed under `dmpKernel P μ` for every
policy `μ`. -/
lemma isClosedSet_compl_allRepairingState {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies) :
    (dmpKernel P μ).IsClosedSet {allRepairingState P.copies}ᶜ := by
  rw [isClosedSet_dmpKernel_iff]
  intro s hs s' hs'
  have hs'_eq : s' = allRepairingState P.copies := by simpa using hs'
  subst hs'_eq
  exact dmpRate_allRepairingState_eq_zero P (μ s) hs

/-- Whenever at least one component type has positive installed copy count, the all-repairing
state `allRepairingState P.copies` is transient under every deterministic stationary policy. -/
theorem isTransient_allRepairingState {N : ℕ} (P : DMPParams N) (hM : ∃ i, 0 < P.copies i)
    (μ : DSPolicy P.copies) :
    (dmpKernel P μ).IsTransient (allRepairingState P.copies) := by
  obtain ⟨i₀, hi₀⟩ := hM
  set s₂ := allRepairingState P.copies
  have hrep : 0 < (postDecision s₂ (μ s₂) i₀).repairing := by
    simp only [postDecision_repairing, s₂, allRepairingState_apply,
      CompState.allRepairing_repairing]
    omega
  set u := repairStep (postDecision s₂ (μ s₂)) i₀ hrep
  have hreach_u : (dmpKernel P μ).Reaches s₂ u := reaches_repairStep_postDecision P μ s₂ i₀ hrep
  have hu_ne : u ≠ s₂ := repairStep_postDecision_ne_self s₂ (μ s₂) i₀ hrep
  rw [Kernel.isTransient_iff]
  intro hrec
  have hret : (dmpKernel P μ).Reaches u s₂ := hrec.reaches_of_reaches hreach_u
  have hclosed := isClosedSet_compl_allRepairingState P μ
  have hmem : s₂ ∈ ({s₂}ᶜ : Set (DMPState P.copies)) :=
    hclosed.mem_of_reaches (Set.to_countable _).measurableSet hu_ne hret
  exact hmem rfl

/-- When `0 < N` and every component type has positive copy count, `allRepairingState P.copies` is
transient under every deterministic stationary policy. -/
theorem isTransient_allRepairingState_of_pos {N : ℕ} (hN : 0 < N) (P : DMPParams N)
    (hM : ∀ i, 0 < P.copies i) (μ : DSPolicy P.copies) :
    (dmpKernel P μ).IsTransient (allRepairingState P.copies) :=
  isTransient_allRepairingState P ⟨⟨0, hN⟩, hM ⟨0, hN⟩⟩ μ

/-! ### 3. Global Reachability of Non-`s_2` States and Weakly Communicating Theorem -/

private def damagePotential {N : ℕ} {M : Fin N → ℕ} (s : DMPState M) : ℕ :=
  ∑ i : Fin N, ((s i).healthy + 2 * (s i).repairing)

private lemma eq_allDamagedState_of_damagePotential_eq_zero {N : ℕ} {M : Fin N → ℕ}
    {s : DMPState M} (h0 : damagePotential s = 0) :
    s = allDamagedState M := by
  have hall : ∀ i : Fin N, (s i).healthy + 2 * (s i).repairing = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp h0 i (Finset.mem_univ i)
  funext i
  have hi := hall i
  have hsum := (s i).healthy_add_repairing_add_damaged
  ext
  · simp only [allDamagedState_apply, CompState.allDamaged_repairing]
    omega
  · simp only [allDamagedState_apply, CompState.allDamaged_damaged]
    omega

private lemma reaches_allDamagedState_aux {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies)
    (hμ : ∀ u, u ≠ allDamagedState P.copies → μ u = FeasibleAction.zero u) :
    ∀ (k : ℕ) (s : DMPState P.copies), damagePotential s ≤ k →
      (dmpKernel P μ).Reaches s (allDamagedState P.copies)
  | 0, s, hk => by
      have h0 : damagePotential s = 0 := Nat.eq_zero_of_le_zero hk
      rw [eq_allDamagedState_of_damagePotential_eq_zero h0]
      exact Kernel.Reaches.refl _
  | k + 1, s, hk => by
      by_cases hs : s = allDamagedState P.copies
      · rw [hs]; exact Kernel.Reaches.refl _
      · have hpos : 0 < damagePotential s :=
          Nat.pos_of_ne_zero fun h0 ↦ hs (eq_allDamagedState_of_damagePotential_eq_zero h0)
        obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
        have hμs : μ s = FeasibleAction.zero s := hμ s hs
        by_cases hh : 0 < (s i).healthy
        · have hh' : 0 < (postDecision s (μ s) i).healthy := by rwa [postDecision_healthy]
          set u := failStep (postDecision s (μ s)) i hh'
          have hstep : (dmpKernel P μ).Reaches s u := reaches_failStep_postDecision P μ s i hh'
          have hu_eq : u = failStep s i hh := by
            funext j
            by_cases hji : j = i
            · subst hji; ext <;> simp [u, hμs]
            · simp [u, hji, hμs]
          have hpot : damagePotential u < damagePotential s := by
            rw [hu_eq]
            dsimp only [damagePotential]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ (fun j ↦ (s j).healthy + 2 * (s j).repairing)
                (Finset.mem_univ i)]
            have herase :
                ∑ j ∈ Finset.univ.erase i,
                    ((failStep s i hh j).healthy + 2 * (failStep s i hh j).repairing) =
                  ∑ j ∈ Finset.univ.erase i, ((s j).healthy + 2 * (s j).repairing) :=
              Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
            rw [herase, failStep_same, CompState.fail_healthy, CompState.fail_repairing]
            omega
          exact hstep.trans (reaches_allDamagedState_aux P μ hμ k u (by omega))
        · have hr : 0 < (s i).repairing := by omega
          have hr' : 0 < (postDecision s (μ s) i).repairing := by
            rw [hμs, postDecision_zero]; exact hr
          set u := repairStep (postDecision s (μ s)) i hr'
          have hstep : (dmpKernel P μ).Reaches s u := reaches_repairStep_postDecision P μ s i hr'
          have hu_eq : u = repairStep s i hr := by
            funext j
            by_cases hji : j = i
            · subst hji; ext <;> simp [u, hμs]
            · simp [u, hji, hμs]
          have hpot : damagePotential u < damagePotential s := by
            rw [hu_eq]
            dsimp only [damagePotential]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ (fun j ↦ (s j).healthy + 2 * (s j).repairing)
                (Finset.mem_univ i)]
            have herase :
                ∑ j ∈ Finset.univ.erase i,
                    ((repairStep s i hr j).healthy + 2 * (repairStep s i hr j).repairing) =
                  ∑ j ∈ Finset.univ.erase i, ((s j).healthy + 2 * (s j).repairing) :=
              Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
            rw [herase, repairStep_same, CompState.completeRepair_healthy,
              CompState.completeRepair_repairing]
            omega
          exact hstep.trans (reaches_allDamagedState_aux P μ hμ k u (by omega))

/-- Under any policy that idles outside `allDamagedState P.copies`, every state reaches
`allDamagedState P.copies`. -/
lemma reaches_allDamagedState_of_zero_off {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies)
    (hμ : ∀ u, u ≠ allDamagedState P.copies → μ u = FeasibleAction.zero u)
    (s : DMPState P.copies) :
    (dmpKernel P μ).Reaches s (allDamagedState P.copies) :=
  reaches_allDamagedState_aux P μ hμ (damagePotential s) s le_rfl

private def singleStatePolicy {N : ℕ} {M : Fin N → ℕ} (s₀ : DMPState M)
    (a : FeasibleAction s₀) : DSPolicy M :=
  fun s ↦ if h : s = s₀ then h ▸ a else FeasibleAction.zero s

@[simp]
private lemma singleStatePolicy_same {N : ℕ} {M : Fin N → ℕ} (s₀ : DMPState M)
    (a : FeasibleAction s₀) :
    singleStatePolicy s₀ a s₀ = a := by
  simp [singleStatePolicy]

private lemma singleStatePolicy_of_ne {N : ℕ} {M : Fin N → ℕ} {s₀ s : DMPState M}
    (a : FeasibleAction s₀) (h : s ≠ s₀) :
    singleStatePolicy s₀ a s = FeasibleAction.zero s := by
  simp [singleStatePolicy, h]

private def repairExcess {N : ℕ} {M : Fin N → ℕ} (u s' : DMPState M) : ℕ :=
  ∑ i : Fin N, ((u i).repairing - (s' i).repairing)

private lemma reaches_target_from_repair_chain {N : ℕ} (P : DMPParams N)
    {s' : DMPState P.copies} {i₀ : Fin N} (μ : DSPolicy P.copies)
    (hμ : ∀ u, u ≠ allDamagedState P.copies → μ u = FeasibleAction.zero u) :
    ∀ (k : ℕ) (u : DMPState P.copies),
      0 < (u i₀).healthy →
      (∀ i, (u i).damaged = (s' i).damaged) →
      (∀ i, (s' i).repairing ≤ (u i).repairing) →
      repairExcess u s' ≤ k →
      (dmpKernel P μ).Reaches u s'
  | 0, u, _, hdam, hrep, hk => by
      have h0 : repairExcess u s' = 0 := Nat.eq_zero_of_le_zero hk
      have hall : ∀ i : Fin N, (u i).repairing - (s' i).repairing = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp h0 i (Finset.mem_univ i)
      have heq : u = s' := by
        funext i
        have hi := hall i
        have hle := hrep i
        have hd := hdam i
        ext <;> omega
      rw [heq]
      exact Kernel.Reaches.refl _
  | k + 1, u, hhlth, hdam, hrep, hk => by
      by_cases hex0 : repairExcess u s' = 0
      · exact reaches_target_from_repair_chain P μ hμ 0 u hhlth hdam hrep (by omega)
      · obtain ⟨j, _, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hex0
        have hj_lt : (s' j).repairing < (u j).repairing := by omega
        have hj_pos : 0 < (u j).repairing := by omega
        have hu_ne : u ≠ allDamagedState P.copies := by
          intro heq
          have h1 := congrArg (fun w : DMPState P.copies ↦ (w i₀).healthy) heq
          simp only [allDamagedState_apply, CompState.allDamaged_healthy] at h1
          omega
        have hμu : μ u = FeasibleAction.zero u := hμ u hu_ne
        have hj_pos' : 0 < (postDecision u (μ u) j).repairing := by
          rw [hμu, postDecision_zero]; exact hj_pos
        set u' := repairStep (postDecision u (μ u)) j hj_pos'
        have hstep : (dmpKernel P μ).Reaches u u' :=
          reaches_repairStep_postDecision P μ u j hj_pos'
        have hu'_eq : u' = repairStep u j hj_pos := by
          funext i
          by_cases hij : i = j
          · subst hij; ext <;> simp [u', hμu]
          · simp [u', hij, hμu]
        have hhlth' : 0 < (u' i₀).healthy := by
          rw [hu'_eq]
          by_cases hij : i₀ = j
          · subst hij; simp only [repairStep_same, CompState.completeRepair_healthy]; omega
          · simpa [repairStep_ne _ _ hij] using hhlth
        have hdam' : ∀ i, (u' i).damaged = (s' i).damaged := fun i ↦ by
          rw [hu'_eq]
          by_cases hij : i = j
          · subst hij
            simp only [repairStep_same, CompState.completeRepair_damaged, hdam]
          · simp only [repairStep_ne _ _ hij, hdam]
        have hrep' : ∀ i, (s' i).repairing ≤ (u' i).repairing := fun i ↦ by
          rw [hu'_eq]
          by_cases hij : i = j
          · subst hij
            simp only [repairStep_same, CompState.completeRepair_repairing]
            omega
          · simpa [repairStep_ne _ _ hij] using hrep i
        have hex' : repairExcess u' s' < repairExcess u s' := by
          rw [hu'_eq]
          dsimp only [repairExcess]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ (fun i ↦ (u i).repairing - (s' i).repairing)
              (Finset.mem_univ j)]
          have herase :
              ∑ i ∈ Finset.univ.erase j,
                  ((repairStep u j hj_pos i).repairing - (s' i).repairing) =
                ∑ i ∈ Finset.univ.erase j, ((u i).repairing - (s' i).repairing) :=
            Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
          rw [herase, repairStep_same, CompState.completeRepair_repairing]
          omega
        exact hstep.trans
          (reaches_target_from_repair_chain P μ hμ k u' hhlth' hdam' hrep' (by omega))

/-- Every state `s' ≠ allRepairingState P.copies` is reachable from **every** state `s` under a
single deterministic stationary policy depending only on `s'`. -/
theorem exists_policy_forall_reaches_of_ne_allRepairingState {N : ℕ} (P : DMPParams N)
    {s' : DMPState P.copies} (hs' : s' ≠ allRepairingState P.copies) :
    ∃ μ : DSPolicy P.copies, ∀ s : DMPState P.copies, (dmpKernel P μ).Reaches s s' := by
  set s₃ := allDamagedState P.copies
  by_cases hhlth_ex : ∃ i₀ : Fin N, 0 < (s' i₀).healthy
  · obtain ⟨i₀, hi₀⟩ := hhlth_ex
    let a : FeasibleAction s₃ :=
      ⟨fun i ↦ P.copies i - (s' i).damaged, fun i ↦ by
        simp only [s₃, allDamagedState_apply, CompState.allDamaged_damaged]
        omega⟩
    let μ : DSPolicy P.copies := singleStatePolicy s₃ a
    have hμ_off : ∀ u, u ≠ s₃ → μ u = FeasibleAction.zero u :=
      fun u hu ↦ singleStatePolicy_of_ne a hu
    refine ⟨μ, fun s ↦ (reaches_allDamagedState_of_zero_off P μ hμ_off s).trans ?_⟩
    have hμ_s₃ : μ s₃ = a := singleStatePolicy_same s₃ a
    have ha_eq : ∀ i, a.start i = (s' i).healthy + (s' i).repairing := fun i ↦ by
      have hsum := (s' i).healthy_add_repairing_add_damaged
      dsimp only [a]
      omega
    have hrep₀ : 0 < (postDecision s₃ (μ s₃) i₀).repairing := by
      simp only [hμ_s₃, postDecision_repairing, ha_eq i₀, s₃, allDamagedState_apply,
        CompState.allDamaged_repairing]
      omega
    set v₁ := repairStep (postDecision s₃ (μ s₃)) i₀ hrep₀
    have hstep₀ : (dmpKernel P μ).Reaches s₃ v₁ :=
      reaches_repairStep_postDecision P μ s₃ i₀ hrep₀
    have hv₁_hlth : 0 < (v₁ i₀).healthy := by
      simp only [v₁, repairStep_same, CompState.completeRepair_healthy, postDecision_healthy,
        s₃, allDamagedState_apply, CompState.allDamaged_healthy]
      omega
    have hv₁_dam : ∀ i, (v₁ i).damaged = (s' i).damaged := fun i ↦ by
      have hle := (s' i).damaged_le
      by_cases hij : i = i₀
      · subst i
        simp only [v₁, repairStep_same, CompState.completeRepair_damaged, postDecision_damaged,
          hμ_s₃, s₃, allDamagedState_apply, CompState.allDamaged_damaged]
        dsimp only [a]
        omega
      · simp only [v₁, repairStep_ne _ _ hij, postDecision_damaged, hμ_s₃, s₃,
          allDamagedState_apply, CompState.allDamaged_damaged]
        dsimp only [a]
        omega
    have hv₁_rep : ∀ i, (s' i).repairing ≤ (v₁ i).repairing := fun i ↦ by
      by_cases hij : i = i₀
      · subst i
        simp only [v₁, repairStep_same, CompState.completeRepair_repairing,
          postDecision_repairing, hμ_s₃, ha_eq i₀, s₃, allDamagedState_apply,
          CompState.allDamaged_repairing]
        omega
      · simp only [v₁, repairStep_ne _ _ hij, postDecision_repairing, hμ_s₃, ha_eq i, s₃,
          allDamagedState_apply, CompState.allDamaged_repairing]
        omega
    exact hstep₀.trans (reaches_target_from_repair_chain P μ hμ_off (repairExcess v₁ s') v₁
      hv₁_hlth hv₁_dam hv₁_rep le_rfl)
  · push Not at hhlth_ex
    have hzero_hlth : ∀ i : Fin N, (s' i).healthy = 0 :=
      fun i ↦ Nat.eq_zero_of_le_zero (hhlth_ex i)
    have hdam_ex : ∃ i₀ : Fin N, 0 < (s' i₀).damaged := by
      by_contra hno
      push Not at hno
      apply hs'
      funext i
      have h0d : (s' i).damaged = 0 := Nat.eq_zero_of_le_zero (hno i)
      have h0h := hzero_hlth i
      have hsum := (s' i).healthy_add_repairing_add_damaged
      ext
      · simp only [allRepairingState_apply, CompState.allRepairing_repairing]; omega
      · simp only [allRepairingState_apply, CompState.allRepairing_damaged]; omega
    obtain ⟨i₀, hi₀⟩ := hdam_ex
    let a : FeasibleAction s₃ :=
      ⟨fun i ↦ if i = i₀ then (s' i₀).repairing + 1 else (s' i).repairing, fun i ↦ by
        simp only [s₃, allDamagedState_apply, CompState.allDamaged_damaged]
        split_ifs with hij
        · subst hij
          have hsum := (s' i).healthy_add_repairing_add_damaged
          have h0h := hzero_hlth i
          omega
        · exact CompState.repairing_le (s' i)⟩
    let μ : DSPolicy P.copies := singleStatePolicy s₃ a
    have hμ_off : ∀ u, u ≠ s₃ → μ u = FeasibleAction.zero u :=
      fun u hu ↦ singleStatePolicy_of_ne a hu
    refine ⟨μ, fun s ↦ (reaches_allDamagedState_of_zero_off P μ hμ_off s).trans ?_⟩
    have hμ_s₃ : μ s₃ = a := singleStatePolicy_same s₃ a
    have hrep₀ : 0 < (postDecision s₃ (μ s₃) i₀).repairing := by
      simp [hμ_s₃, a, s₃]
    set w := repairStep (postDecision s₃ (μ s₃)) i₀ hrep₀
    have hstep₁ : (dmpKernel P μ).Reaches s₃ w :=
      reaches_repairStep_postDecision P μ s₃ i₀ hrep₀
    have hw_hlth : 0 < (w i₀).healthy := by
      simp [w, s₃]
    have hw_ne_s₃ : w ≠ s₃ := by
      intro heq
      have h1 := congrArg (fun u : DMPState P.copies ↦ (u i₀).healthy) heq
      simp only [s₃, allDamagedState_apply, CompState.allDamaged_healthy] at h1
      omega
    have hμ_w : μ w = FeasibleAction.zero w := hμ_off w hw_ne_s₃
    have hhlth' : 0 < (postDecision w (μ w) i₀).healthy := by
      rw [postDecision_healthy]; exact hw_hlth
    have hstep₂ : (dmpKernel P μ).Reaches w (failStep (postDecision w (μ w)) i₀ hhlth') :=
      reaches_failStep_postDecision P μ w i₀ hhlth'
    have htarget : failStep (postDecision w (μ w)) i₀ hhlth' = s' := by
      funext i
      have hsum := (s' i).healthy_add_repairing_add_damaged
      have h0h := hzero_hlth i
      by_cases hij : i = i₀
      · subst hij
        ext
        · simp [hμ_w, w, hμ_s₃, a, s₃]
        · simp only [hμ_w, postDecision_zero, failStep_same, CompState.fail_damaged, w,
            repairStep_same, CompState.completeRepair_damaged, postDecision_damaged, hμ_s₃, a,
            ↓reduceIte, s₃, allDamagedState_apply, CompState.allDamaged_damaged]
          omega
      · ext
        · simp [hij, hμ_w, w, hμ_s₃, a, s₃]
        · simp only [hμ_w, postDecision_zero, failStep_ne _ _ hij, w, repairStep_ne _ _ hij,
            postDecision_damaged, hμ_s₃, a, hij, ↓reduceIte, s₃, allDamagedState_apply,
            CompState.allDamaged_damaged]
          omega
    rw [htarget] at hstep₂
    exact hstep₁.trans hstep₂

/-- Whenever at least one component type has positive copy count, `allRepairingState P.copies` is
the **unique** state that is transient under every deterministic stationary policy. -/
theorem forall_isTransient_iff_eq_allRepairingState {N : ℕ} (P : DMPParams N)
    (hM : ∃ i, 0 < P.copies i) (s : DMPState P.copies) :
    (∀ μ : DSPolicy P.copies, (dmpKernel P μ).IsTransient s) ↔
      s = allRepairingState P.copies := by
  refine ⟨fun htr ↦ ?_, fun hs ↦ hs ▸ isTransient_allRepairingState P hM⟩
  by_contra hne
  obtain ⟨μ, hreach⟩ := exists_policy_forall_reaches_of_ne_allRepairingState P hne
  obtain ⟨z, hrec⟩ := (dmpKernel P μ).exists_isRecurrent
  have hs_rec : (dmpKernel P μ).IsRecurrent s := hrec.of_reaches (hreach z)
  exact (Kernel.isTransient_iff.mp (htr μ)) hs_rec

/-- Every Dynamic Maintenance Problem is weakly communicating. -/
theorem isWeaklyCommunicatingDMP {N : ℕ} (P : DMPParams N) :
    IsWeaklyCommunicatingDMP P := by
  by_cases hM : ∃ i : Fin N, 0 < P.copies i
  · obtain ⟨i₀, hi₀⟩ := hM
    set s₂ := allRepairingState P.copies
    have hs₃_ne : allDamagedState P.copies ≠ s₂ := by
      intro heq
      have h1 := congrArg (fun u : DMPState P.copies ↦ (u i₀).damaged) heq
      simp only [allDamagedState_apply, CompState.allDamaged_damaged, s₂,
        allRepairingState_apply, CompState.allRepairing_damaged] at h1
      omega
    refine ⟨{s₂}ᶜ, {s₂}, disjoint_compl_left, Set.compl_union_self _,
      ⟨allDamagedState P.copies, hs₃_ne⟩, ?_, ?_⟩
    · intro s hs μ
      rw [Set.mem_singleton_iff.mp hs]
      exact isTransient_allRepairingState P ⟨i₀, hi₀⟩ μ
    · intro s _ s' hs'
      obtain ⟨μ, hμ⟩ := exists_policy_forall_reaches_of_ne_allRepairingState P hs'
      exact ⟨μ, hμ s⟩
  · push Not at hM
    have hall : ∀ s : DMPState P.copies, s = allDamagedState P.copies := fun s ↦ by
      funext i
      have hi : P.copies i = 0 := Nat.eq_zero_of_le_zero (hM i)
      have hle := (s i).sum_le
      ext
      · simp only [allDamagedState_apply, CompState.allDamaged_repairing]; omega
      · simp only [allDamagedState_apply, CompState.allDamaged_damaged]; omega
    refine ⟨Set.univ, ∅, Set.disjoint_empty _, Set.union_empty _,
      ⟨allDamagedState P.copies, trivial⟩, fun _ hs ↦ hs.elim, fun s _ s' _ ↦ ?_⟩
    refine ⟨zeroPolicy P.copies, ?_⟩
    rw [hall s, hall s']
    exact Kernel.Reaches.refl _

/-! ### 4. Two-Component Counterexample to the Unichain Property -/

/-- Installed copy counts `M = (1, 2)` for the two-component non-unichain DMP instance. -/
def nonUnichainCopies : Fin 2 → ℕ := ![1, 2]

/-- Definitional equality for `nonUnichainCopies`. -/
lemma nonUnichainCopies_def : nonUnichainCopies = ![1, 2] := by
  dsimp only [nonUnichainCopies]

@[simp]
lemma nonUnichainCopies_zero : nonUnichainCopies 0 = 1 := by
  dsimp only [nonUnichainCopies]; rfl

@[simp]
lemma nonUnichainCopies_one : nonUnichainCopies 1 = 2 := by
  dsimp only [nonUnichainCopies]; rfl

/-- Explicit `N = 2` DMP parameter configuration with `M = (1, 2)` and unit rates/costs. -/
def nonUnichainParams : DMPParams 2 where
  copies := nonUnichainCopies
  failRate := ![1, 1]
  repairRate := ![1, 1]
  usageCost := ![1, 1]
  repairCost := ![1, 1]
  failRate_pos i := by fin_cases i <;> norm_num
  repairRate_pos i := by fin_cases i <;> norm_num

@[simp]
lemma nonUnichainParams_copies : nonUnichainParams.copies = nonUnichainCopies := by
  dsimp only [nonUnichainParams]

private def mkState2 (r₀ d₀ : ℕ) (h₀ : r₀ + d₀ ≤ 1) (r₁ d₁ : ℕ) (h₁ : r₁ + d₁ ≤ 2) :
    DMPState nonUnichainParams.copies :=
  fun i ↦ Fin.cases (⟨r₀, d₀, h₀⟩ : CompState 1)
    (fun j ↦ Fin.cases (⟨r₁, d₁, h₁⟩ : CompState 2) (fun k ↦ k.elim0) j) i

@[simp]
private lemma mkState2_zero (r₀ d₀ : ℕ) (h₀ : r₀ + d₀ ≤ 1) (r₁ d₁ : ℕ) (h₁ : r₁ + d₁ ≤ 2) :
    mkState2 r₀ d₀ h₀ r₁ d₁ h₁ 0 = (⟨r₀, d₀, h₀⟩ : CompState 1) := rfl

@[simp]
private lemma mkState2_one (r₀ d₀ : ℕ) (h₀ : r₀ + d₀ ≤ 1) (r₁ d₁ : ℕ) (h₁ : r₁ + d₁ ≤ 2) :
    mkState2 r₀ d₀ h₀ r₁ d₁ h₁ 1 = (⟨r₁, d₁, h₁⟩ : CompState 2) := rfl

/-- State `((0, 1), (0, 2))` in the first closed communicating class. -/
def nonUnichainS11 : DMPState nonUnichainParams.copies :=
  mkState2 0 1 (by decide) 0 2 (by decide)

/-- State `((0, 0), (0, 2))` in the first closed communicating class. -/
def nonUnichainS12 : DMPState nonUnichainParams.copies :=
  mkState2 0 0 (by decide) 0 2 (by decide)

/-- State `((0, 1), (0, 0))` in the second closed communicating class. -/
def nonUnichainS2_00 : DMPState nonUnichainParams.copies :=
  mkState2 0 1 (by decide) 0 0 (by decide)

/-- State `((0, 1), (0, 1))` in the second closed communicating class. -/
def nonUnichainS2_01 : DMPState nonUnichainParams.copies :=
  mkState2 0 1 (by decide) 0 1 (by decide)

/-- State `((0, 1), (1, 0))` in the second closed communicating class. -/
def nonUnichainS2_10 : DMPState nonUnichainParams.copies :=
  mkState2 0 1 (by decide) 1 0 (by decide)

/-- State `((0, 1), (1, 1))` in the second closed communicating class. -/
def nonUnichainS2_11 : DMPState nonUnichainParams.copies :=
  mkState2 0 1 (by decide) 1 1 (by decide)

/-- Leapfrogged post-decision state `((0, 1), (2, 0))` that transitions into
`nonUnichainClassTwo`. -/
def nonUnichainS2_20 : DMPState nonUnichainParams.copies :=
  mkState2 0 1 (by decide) 2 0 (by decide)

/-- Action vector `(a_1, a_2)` started at state `s` by `nonUnichainPolicy`. -/
def nonUnichainActionStart (s : DMPState nonUnichainParams.copies) : Fin 2 → ℕ :=
  if (s 0).damaged = 1 ∧ (s 1).damaged = 2 then ![1, 0]
  else if (s 0).damaged = 1 ∧ (s 1).damaged = 1 then ![0, 1]
  else 0

/-- Definitional equality for `nonUnichainActionStart`. -/
lemma nonUnichainActionStart_def (s : DMPState nonUnichainParams.copies) :
    nonUnichainActionStart s =
      if (s 0).damaged = 1 ∧ (s 1).damaged = 2 then ![1, 0]
      else if (s 0).damaged = 1 ∧ (s 1).damaged = 1 then ![0, 1]
      else 0 := by
  dsimp only [nonUnichainActionStart]

@[simp]
lemma nonUnichainActionStart_apply (s : DMPState nonUnichainParams.copies) (i : Fin 2) :
    nonUnichainActionStart s i =
      if (s 0).damaged = 1 ∧ (s 1).damaged = 2 then (![1, 0] : Fin 2 → ℕ) i
      else if (s 0).damaged = 1 ∧ (s 1).damaged = 1 then (![0, 1] : Fin 2 → ℕ) i
      else 0 := by
  rw [nonUnichainActionStart_def]
  split_ifs <;> rfl

/-- Deterministic stationary policy on `M = (1, 2)` inducing two disjoint closed communicating
classes:
* `μ ((0, 1), (0, 2)) = (1, 0)`,
* `μ ((0, 1), (1, 1)) = μ ((0, 1), (0, 1)) = (0, 1)`,
* `μ s = (0, 0)` on `((0, 0), (0, 2))`, `((0, 1), (1, 0))`, `((0, 1), (0, 0))`,
  `((0, 1), (2, 0))`, and all remaining states. -/
def nonUnichainPolicy : DSPolicy nonUnichainParams.copies :=
  fun s ↦
    ⟨nonUnichainActionStart s, fun i ↦ by
      rw [nonUnichainActionStart_apply]
      split_ifs with hs11 hs2
      · fin_cases i
        · exact le_of_eq hs11.1.symm
        · exact Nat.zero_le _
      · fin_cases i
        · exact Nat.zero_le _
        · exact le_of_eq hs2.2.symm
      · exact Nat.zero_le _⟩

@[simp]
lemma nonUnichainPolicy_start (s : DMPState nonUnichainParams.copies) :
    (nonUnichainPolicy s).start = nonUnichainActionStart s := by
  dsimp only [nonUnichainPolicy]

/-- Explicit action values of `nonUnichainPolicy` on all seven states listed in the counterexample
specification. -/
lemma nonUnichainPolicy_spec :
    (nonUnichainPolicy nonUnichainS11).start = ![1, 0] ∧
    nonUnichainPolicy nonUnichainS12 = FeasibleAction.zero nonUnichainS12 ∧
    nonUnichainPolicy nonUnichainS2_10 = FeasibleAction.zero nonUnichainS2_10 ∧
    (nonUnichainPolicy nonUnichainS2_11).start = ![0, 1] ∧
    (nonUnichainPolicy nonUnichainS2_01).start = ![0, 1] ∧
    nonUnichainPolicy nonUnichainS2_00 = FeasibleAction.zero nonUnichainS2_00 ∧
    nonUnichainPolicy nonUnichainS2_20 = FeasibleAction.zero nonUnichainS2_20 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [nonUnichainS11]
  · ext i; fin_cases i <;> simp [nonUnichainS12]
  · ext i; fin_cases i <;> simp [nonUnichainS2_10]
  · ext i; fin_cases i <;> simp [nonUnichainS2_11]
  · ext i; fin_cases i <;> simp [nonUnichainS2_01]
  · ext i; fin_cases i <;> simp [nonUnichainS2_00]
  · ext i; fin_cases i <;> simp [nonUnichainS2_20]

/-- First closed communicating class `C₁ = {((0, 1), (0, 2)), ((0, 0), (0, 2))}`. -/
def nonUnichainClassOne : Set (DMPState nonUnichainParams.copies) :=
  {nonUnichainS11, nonUnichainS12}

/-- Definitional equality for `nonUnichainClassOne`. -/
lemma nonUnichainClassOne_def :
    nonUnichainClassOne = {nonUnichainS11, nonUnichainS12} := by
  dsimp only [nonUnichainClassOne]

/-- Second closed communicating class
`C₂ = {((0, 1), (0, 0)), ((0, 1), (0, 1)), ((0, 1), (1, 0)), ((0, 1), (1, 1))}`. -/
def nonUnichainClassTwo : Set (DMPState nonUnichainParams.copies) :=
  {nonUnichainS2_00, nonUnichainS2_01, nonUnichainS2_10, nonUnichainS2_11}

/-- Definitional equality for `nonUnichainClassTwo`. -/
lemma nonUnichainClassTwo_def :
    nonUnichainClassTwo =
      {nonUnichainS2_00, nonUnichainS2_01, nonUnichainS2_10, nonUnichainS2_11} := by
  dsimp only [nonUnichainClassTwo]

private lemma communicatingClass_eq_of_isClosedSet {S : Type*} [MeasurableSpace S]
    [Countable S] [MeasurableSingletonClass S] {κ : Kernel S S}
    {C : Set S} {s₀ : S} (hs₀ : s₀ ∈ C) (hClosed : κ.IsClosedSet C)
    (hComm : ∀ z ∈ C, κ.Communicates s₀ z) :
    C = κ.communicatingClass s₀ := by
  ext z
  rw [Kernel.mem_communicatingClass_iff]
  refine ⟨hComm z, fun hz ↦ ?_⟩
  exact hClosed.mem_of_reaches (Set.to_countable C).measurableSet hs₀
    ((Kernel.communicates_def s₀ z).mp hz).1

private lemma state2_ext {u v : DMPState nonUnichainParams.copies}
    (hr0 : (u 0).repairing = (v 0).repairing) (hd0 : (u 0).damaged = (v 0).damaged)
    (hr1 : (u 1).repairing = (v 1).repairing) (hd1 : (u 1).damaged = (v 1).damaged) :
    u = v := by
  funext i
  fin_cases i
  · ext <;> assumption
  · ext <;> assumption

/-- `nonUnichainClassOne` is closed under `dmpKernel nonUnichainParams nonUnichainPolicy`. -/
lemma isClosedSet_nonUnichainClassOne :
    (dmpKernel nonUnichainParams nonUnichainPolicy).IsClosedSet nonUnichainClassOne := by
  rw [isClosedSet_dmpKernel_iff]
  intro s hs z hz
  have hne : z ≠ s := fun heq ↦ hz (heq ▸ hs)
  by_contra h0
  have hpos : 0 < dmpRate nonUnichainParams s (nonUnichainPolicy s) z :=
    lt_of_le_of_ne (dmpRate_nonneg_of_ne _ _ hne) (Ne.symm h0)
  rcases hs with rfl | rfl
  · rcases eq_failStep_or_repairStep_of_dmpRate_pos _ _ hne hpos with ⟨i, h, rfl⟩ | ⟨i, h, rfl⟩
    · fin_cases i
      · simp [CompState.healthy_def, nonUnichainS11] at h
      · simp [CompState.healthy_def, nonUnichainS11] at h
    · fin_cases i
      · apply hz; right
        apply state2_ext <;> simp [nonUnichainS11, nonUnichainS12]
      · simp [nonUnichainS11] at h
  · rcases eq_failStep_or_repairStep_of_dmpRate_pos _ _ hne hpos with ⟨i, h, rfl⟩ | ⟨i, h, rfl⟩
    · fin_cases i
      · apply hz; left
        apply state2_ext <;> simp [nonUnichainS11, nonUnichainS12]
      · simp [CompState.healthy_def, nonUnichainS12] at h
    · fin_cases i
      · simp [nonUnichainS12] at h
      · simp [nonUnichainS12] at h

/-- `nonUnichainClassOne` is the communicating class of `nonUnichainS11`. -/
lemma nonUnichainClassOne_eq_communicatingClass :
    nonUnichainClassOne =
      (dmpKernel nonUnichainParams nonUnichainPolicy).communicatingClass nonUnichainS11 := by
  refine communicatingClass_eq_of_isClosedSet (by simp [nonUnichainClassOne_def])
    isClosedSet_nonUnichainClassOne ?_
  have h12 : (dmpKernel nonUnichainParams nonUnichainPolicy).Reaches
      nonUnichainS11 nonUnichainS12 := by
    have hrep : 0 < (postDecision nonUnichainS11
        (nonUnichainPolicy nonUnichainS11) 0).repairing := by
      simp [nonUnichainS11]
    have heq : repairStep (postDecision nonUnichainS11 (nonUnichainPolicy nonUnichainS11))
        0 hrep = nonUnichainS12 := by
      apply state2_ext <;> simp [nonUnichainS11, nonUnichainS12]
    exact heq ▸ reaches_repairStep_postDecision nonUnichainParams nonUnichainPolicy
      nonUnichainS11 0 hrep
  have h21 : (dmpKernel nonUnichainParams nonUnichainPolicy).Reaches
      nonUnichainS12 nonUnichainS11 := by
    have hhlth : 0 < (postDecision nonUnichainS12
        (nonUnichainPolicy nonUnichainS12) 0).healthy := by
      simp [CompState.healthy_def, nonUnichainS12]
    have heq : failStep (postDecision nonUnichainS12 (nonUnichainPolicy nonUnichainS12))
        0 hhlth = nonUnichainS11 := by
      apply state2_ext <;> simp [nonUnichainS11, nonUnichainS12]
    exact heq ▸ reaches_failStep_postDecision nonUnichainParams nonUnichainPolicy
      nonUnichainS12 0 hhlth
  rintro z (rfl | rfl)
  · exact Kernel.Communicates.refl _
  · exact (Kernel.communicates_def _ _).mpr ⟨h12, h21⟩

/-- `nonUnichainClassTwo` is closed under `dmpKernel nonUnichainParams nonUnichainPolicy`. -/
lemma isClosedSet_nonUnichainClassTwo :
    (dmpKernel nonUnichainParams nonUnichainPolicy).IsClosedSet nonUnichainClassTwo := by
  rw [isClosedSet_dmpKernel_iff]
  intro s hs z hz
  have hne : z ≠ s := fun heq ↦ hz (heq ▸ hs)
  by_contra h0
  have hpos : 0 < dmpRate nonUnichainParams s (nonUnichainPolicy s) z :=
    lt_of_le_of_ne (dmpRate_nonneg_of_ne _ _ hne) (Ne.symm h0)
  rcases hs with rfl | rfl | rfl | rfl
  · rcases eq_failStep_or_repairStep_of_dmpRate_pos _ _ hne hpos with ⟨i, h, rfl⟩ | ⟨i, h, rfl⟩
    · fin_cases i
      · simp [CompState.healthy_def, nonUnichainS2_00] at h
      · apply hz; right; left
        apply state2_ext <;> simp [nonUnichainS2_00, nonUnichainS2_01]
    · fin_cases i <;> simp [nonUnichainS2_00] at h
  · rcases eq_failStep_or_repairStep_of_dmpRate_pos _ _ hne hpos with ⟨i, h, rfl⟩ | ⟨i, h, rfl⟩
    · fin_cases i
      · simp [CompState.healthy_def, nonUnichainS2_01] at h
      · apply hz; right; right; right
        apply state2_ext <;> simp [nonUnichainS2_01, nonUnichainS2_11]
    · fin_cases i
      · simp [nonUnichainS2_01] at h
      · apply hz; left
        apply state2_ext <;> simp [nonUnichainS2_01, nonUnichainS2_00]
  · rcases eq_failStep_or_repairStep_of_dmpRate_pos _ _ hne hpos with ⟨i, h, rfl⟩ | ⟨i, h, rfl⟩
    · fin_cases i
      · simp [CompState.healthy_def, nonUnichainS2_10] at h
      · apply hz; right; right; right
        apply state2_ext <;> simp [nonUnichainS2_10, nonUnichainS2_11]
    · fin_cases i
      · simp [nonUnichainS2_10] at h
      · apply hz; left
        apply state2_ext <;> simp [nonUnichainS2_10, nonUnichainS2_00]
  · rcases eq_failStep_or_repairStep_of_dmpRate_pos _ _ hne hpos with ⟨i, h, rfl⟩ | ⟨i, h, rfl⟩
    · fin_cases i <;> simp [CompState.healthy_def, nonUnichainS2_11] at h
    · fin_cases i
      · simp [nonUnichainS2_11] at h
      · apply hz; right; right; left
        apply state2_ext <;> simp [nonUnichainS2_11, nonUnichainS2_10]

/-- `nonUnichainClassTwo` is the communicating class of `nonUnichainS2_00`. -/
lemma nonUnichainClassTwo_eq_communicatingClass :
    nonUnichainClassTwo =
      (dmpKernel nonUnichainParams nonUnichainPolicy).communicatingClass nonUnichainS2_00 := by
  refine communicatingClass_eq_of_isClosedSet (by simp [nonUnichainClassTwo_def])
    isClosedSet_nonUnichainClassTwo ?_
  have h00_01 : (dmpKernel nonUnichainParams nonUnichainPolicy).Reaches
      nonUnichainS2_00 nonUnichainS2_01 := by
    have h : 0 < (postDecision nonUnichainS2_00
        (nonUnichainPolicy nonUnichainS2_00) 1).healthy := by
      simp [CompState.healthy_def, nonUnichainS2_00]
    have heq : failStep (postDecision nonUnichainS2_00 (nonUnichainPolicy nonUnichainS2_00))
        1 h = nonUnichainS2_01 := by
      apply state2_ext <;> simp [nonUnichainS2_00, nonUnichainS2_01]
    exact heq ▸ reaches_failStep_postDecision nonUnichainParams nonUnichainPolicy
      nonUnichainS2_00 1 h
  have h01_11 : (dmpKernel nonUnichainParams nonUnichainPolicy).Reaches
      nonUnichainS2_01 nonUnichainS2_11 := by
    have h : 0 < (postDecision nonUnichainS2_01
        (nonUnichainPolicy nonUnichainS2_01) 1).healthy := by
      simp [CompState.healthy_def, nonUnichainS2_01]
    have heq : failStep (postDecision nonUnichainS2_01 (nonUnichainPolicy nonUnichainS2_01))
        1 h = nonUnichainS2_11 := by
      apply state2_ext <;> simp [nonUnichainS2_01, nonUnichainS2_11]
    exact heq ▸ reaches_failStep_postDecision nonUnichainParams nonUnichainPolicy
      nonUnichainS2_01 1 h
  have h11_10 : (dmpKernel nonUnichainParams nonUnichainPolicy).Reaches
      nonUnichainS2_11 nonUnichainS2_10 := by
    have h : 0 < (postDecision nonUnichainS2_11
        (nonUnichainPolicy nonUnichainS2_11) 1).repairing := by
      simp [nonUnichainS2_11]
    have heq : repairStep (postDecision nonUnichainS2_11 (nonUnichainPolicy nonUnichainS2_11))
        1 h = nonUnichainS2_10 := by
      apply state2_ext <;> simp [nonUnichainS2_11, nonUnichainS2_10]
    exact heq ▸ reaches_repairStep_postDecision nonUnichainParams nonUnichainPolicy
      nonUnichainS2_11 1 h
  have h10_00 : (dmpKernel nonUnichainParams nonUnichainPolicy).Reaches
      nonUnichainS2_10 nonUnichainS2_00 := by
    have h : 0 < (postDecision nonUnichainS2_10
        (nonUnichainPolicy nonUnichainS2_10) 1).repairing := by
      simp [nonUnichainS2_10]
    have heq : repairStep (postDecision nonUnichainS2_10 (nonUnichainPolicy nonUnichainS2_10))
        1 h = nonUnichainS2_00 := by
      apply state2_ext <;> simp [nonUnichainS2_10, nonUnichainS2_00]
    exact heq ▸ reaches_repairStep_postDecision nonUnichainParams nonUnichainPolicy
      nonUnichainS2_10 1 h
  rintro z (rfl | rfl | rfl | rfl)
  · exact Kernel.Communicates.refl _
  · exact (Kernel.communicates_def _ _).mpr ⟨h00_01, h01_11.trans (h11_10.trans h10_00)⟩
  · exact (Kernel.communicates_def _ _).mpr ⟨h00_01.trans (h01_11.trans h11_10), h10_00⟩
  · exact (Kernel.communicates_def _ _).mpr ⟨h00_01.trans h01_11, h11_10.trans h10_00⟩

/-- `nonUnichainClassOne` and `nonUnichainClassTwo` are disjoint. -/
lemma disjoint_nonUnichainClasses :
    Disjoint nonUnichainClassOne nonUnichainClassTwo := by
  rw [Set.disjoint_iff]
  rintro s ⟨hs1, hs2⟩
  have hd1 : (s 1).damaged = 2 := by
    rcases hs1 with rfl | rfl <;> rfl
  have hd2 : (s 1).damaged ≤ 1 := by
    rcases hs2 with rfl | rfl | rfl | rfl <;> decide
  omega

/-- The leapfrogged state `((0, 1), (2, 0))` transitions into `nonUnichainClassTwo` in one step
and is therefore transient under `nonUnichainPolicy`. -/
lemma isTransient_nonUnichainS2_20 :
    (dmpKernel nonUnichainParams nonUnichainPolicy).IsTransient nonUnichainS2_20 := by
  have h : 0 < (postDecision nonUnichainS2_20
      (nonUnichainPolicy nonUnichainS2_20) 1).repairing := by
    simp [nonUnichainS2_20]
  have heq : repairStep (postDecision nonUnichainS2_20 (nonUnichainPolicy nonUnichainS2_20))
      1 h = nonUnichainS2_10 := by
    apply state2_ext <;> simp [nonUnichainS2_20, nonUnichainS2_10]
  have hreach : (dmpKernel nonUnichainParams nonUnichainPolicy).Reaches
      nonUnichainS2_20 nonUnichainS2_10 :=
    heq ▸ reaches_repairStep_postDecision nonUnichainParams nonUnichainPolicy
      nonUnichainS2_20 1 h
  have hnotMem : nonUnichainS2_20 ∉ nonUnichainClassTwo := by
    rintro (h1 | h2 | h3 | h4)
    · have hc := congrArg (fun u : DMPState nonUnichainParams.copies ↦ (u 1).repairing) h1
      revert hc; decide
    · have hc := congrArg (fun u : DMPState nonUnichainParams.copies ↦ (u 1).repairing) h2
      revert hc; decide
    · have hc := congrArg (fun u : DMPState nonUnichainParams.copies ↦ (u 1).repairing) h3
      revert hc; decide
    · have hc := congrArg (fun u : DMPState nonUnichainParams.copies ↦ (u 1).repairing) h4
      revert hc; decide
  rw [Kernel.isTransient_iff]
  intro hrec
  have hret := hrec.reaches_of_reaches hreach
  have hmem : nonUnichainS2_20 ∈ nonUnichainClassTwo :=
    isClosedSet_nonUnichainClassTwo.mem_of_reaches
      (Set.to_countable _).measurableSet (by simp [nonUnichainClassTwo_def]) hret
  exact hnotMem hmem

/-- `nonUnichainS2_20` does not belong to `nonUnichainClassTwo`. -/
lemma nonUnichainS2_20_not_mem_classTwo :
    nonUnichainS2_20 ∉ nonUnichainClassTwo := by
  rintro (h1 | h2 | h3 | h4)
  · have hc := congrArg (fun u : DMPState nonUnichainParams.copies ↦ (u 1).repairing) h1
    revert hc; decide
  · have hc := congrArg (fun u : DMPState nonUnichainParams.copies ↦ (u 1).repairing) h2
    revert hc; decide
  · have hc := congrArg (fun u : DMPState nonUnichainParams.copies ↦ (u 1).repairing) h3
    revert hc; decide
  · have hc := congrArg (fun u : DMPState nonUnichainParams.copies ↦ (u 1).repairing) h4
    revert hc; decide

/-- The five-state set `insert nonUnichainS2_20 nonUnichainClassTwo` is closed under
`dmpKernel nonUnichainParams nonUnichainPolicy`, even though `nonUnichainS2_20` is transient. -/
lemma isClosedSet_insert_nonUnichainS2_20_classTwo :
    (dmpKernel nonUnichainParams nonUnichainPolicy).IsClosedSet
      (insert nonUnichainS2_20 nonUnichainClassTwo) := by
  rw [isClosedSet_dmpKernel_iff]
  rintro s (rfl | hs2) z hz
  · by_contra h0
    have hne : z ≠ nonUnichainS2_20 := fun heq ↦ hz (heq ▸ Set.mem_insert _ _)
    have hpos : 0 < dmpRate nonUnichainParams nonUnichainS2_20
        (nonUnichainPolicy nonUnichainS2_20) z :=
      lt_of_le_of_ne (dmpRate_nonneg_of_ne _ _ hne) (Ne.symm h0)
    rcases eq_failStep_or_repairStep_of_dmpRate_pos _ _ hne hpos with ⟨i, h, rfl⟩ | ⟨i, h, rfl⟩
    · fin_cases i <;> simp [CompState.healthy_def, nonUnichainS2_20] at h
    · fin_cases i
      · simp [nonUnichainS2_20] at h
      · apply hz
        simp only [nonUnichainClassTwo_def, Set.mem_insert_iff, Set.mem_singleton_iff]
        right; right; right; left
        apply state2_ext <;> simp [nonUnichainS2_20, nonUnichainS2_10]
  · have hclosed := isClosedSet_nonUnichainClassTwo
    rw [isClosedSet_dmpKernel_iff] at hclosed
    exact hclosed s hs2 z fun hmem ↦ hz (Set.mem_insert_of_mem _ hmem)

/-- `dmpKernel nonUnichainParams nonUnichainPolicy` is not unichain because it possesses two
disjoint closed communicating classes `nonUnichainClassOne` and `nonUnichainClassTwo`. -/
theorem not_isUnichain_dmpKernel_nonUnichain :
    ¬ (dmpKernel nonUnichainParams nonUnichainPolicy).IsUnichain := by
  intro hU
  have h1 : nonUnichainClassOne = hU.uniqueClosedClass :=
    hU.uniqueClosedClass_eq ⟨⟨nonUnichainS11, nonUnichainClassOne_eq_communicatingClass⟩,
      isClosedSet_nonUnichainClassOne⟩
  have h2 : nonUnichainClassTwo = hU.uniqueClosedClass :=
    hU.uniqueClosedClass_eq ⟨⟨nonUnichainS2_00, nonUnichainClassTwo_eq_communicatingClass⟩,
      isClosedSet_nonUnichainClassTwo⟩
  have heq : nonUnichainClassOne = nonUnichainClassTwo := h1.trans h2.symm
  have hmem : nonUnichainS11 ∈ nonUnichainClassOne := by simp [nonUnichainClassOne_def]
  exact Set.disjoint_left.mp disjoint_nonUnichainClasses hmem (heq ▸ hmem)

/-- `dmpUniformized nonUnichainParams nonUnichainPolicy` is not unichain. -/
theorem not_isUnichain_dmpUniformized_nonUnichain :
    ¬ (dmpUniformized nonUnichainParams nonUnichainPolicy).IsUnichain := by
  rw [isUnichain_dmpUniformized_iff]
  exact not_isUnichain_dmpKernel_nonUnichain

/-- `nonUnichainParams` is not a unichain DMP. -/
theorem not_isUnichainDMP_nonUnichainParams :
    ¬ IsUnichainDMP nonUnichainParams := by
  rw [isUnichainDMP_iff]
  intro hall
  exact not_isUnichain_dmpKernel_nonUnichain (hall nonUnichainPolicy)

/-- There exist `N > 0`, DMP parameters `P : DMPParams N`, and a deterministic stationary policy
`μ : DSPolicy P.copies` such that neither `dmpKernel P μ` nor `dmpUniformized P μ` is unichain
(and hence `¬ IsUnichainDMP P`). -/
theorem exists_dmp_not_isUnichain :
    ∃ (N : ℕ) (P : DMPParams N) (μ : DSPolicy P.copies),
      0 < N ∧ ¬ (dmpKernel P μ).IsUnichain ∧ ¬ (dmpUniformized P μ).IsUnichain :=
  ⟨2, nonUnichainParams, nonUnichainPolicy, Nat.two_pos,
    not_isUnichain_dmpKernel_nonUnichain, not_isUnichain_dmpUniformized_nonUnichain⟩

/-- Combined statement of both parts: DMP is weakly communicating for every component count, while
there exist `N > 0` and DMP parameters `P : DMPParams N` that fail to be unichain. -/
theorem weaklyCommunicating_and_exists_not_isUnichain :
    (∀ {N : ℕ} (P : DMPParams N), IsWeaklyCommunicatingDMP P) ∧
      ∃ (N : ℕ) (P : DMPParams N), 0 < N ∧ ¬ IsUnichainDMP P :=
  ⟨fun P ↦ isWeaklyCommunicatingDMP P,
    ⟨2, nonUnichainParams, Nat.two_pos, not_isUnichainDMP_nonUnichainParams⟩⟩

end Papers.arxiv_2504_12944
