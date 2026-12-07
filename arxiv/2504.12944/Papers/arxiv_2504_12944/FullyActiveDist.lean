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

public import PaperLib.Probability.Decision.MarkovDecisionProcess.AverageCost
public import Papers.arxiv_2504_12944.DOP

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stationary Distribution of the Impulsive Fully Active Policy

This module constructs the exact product binomial distribution `fullyActivePostStatDist` on
post-decision states and the exact stationary state distribution `fullyActiveStatDist` of the
continuous-time DMP under `fullyActivePolicy P.copies`, proves both are valid probability
distributions, and verifies the continuous-time global balance equations for
`dmpGenerator P (fullyActivePolicy P.copies)`.

## Main declarations

* `Papers.arxiv_2504_12944.fullyActivePostStatDist`,
  `Papers.arxiv_2504_12944.isProbWeight_fullyActivePostStatDist`: exact product binomial law on
  post-decision states under fully active maintenance.
* `Papers.arxiv_2504_12944.fullyActiveStatDist`,
  `Papers.arxiv_2504_12944.sum_fullyActiveStatDist_postDecision_eq`,
  `Papers.arxiv_2504_12944.isProbWeight_fullyActiveStatDist`: exact stationary state
  distribution and its post-decision pushforward identity.
* `Papers.arxiv_2504_12944.isCTMCGlobalBalance_fullyActiveStatDist`: global balance proof for
  `dmpGenerator P (fullyActivePolicy P.copies)`.

## Source correspondence

Corresponds to Section 3.2 and Section 3.3
(`\label{paper1:methodology:dop}`, Eq. 14–15) of `arXiv:2504.12944v2`
(`main_short.tex`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2504_12944

/-- Binomial factor `\binom{M_i}{h} p_i^h q_i^{M_i - h}` for component type `i`. -/
noncomputable def binomFactor {N : ℕ} (P : DMPParams N) (i : Fin N) (h : ℕ) : ℝ :=
  (Nat.choose (P.copies i) h : ℝ) *
    fullyActiveProb P i ^ h *
    fullyActiveFailProb P i ^ (P.copies i - h)

/-- Definitional equality for `binomFactor`. -/
lemma binomFactor_def {N : ℕ} (P : DMPParams N) (i : Fin N) (h : ℕ) :
    binomFactor P i h =
      (Nat.choose (P.copies i) h : ℝ) *
        fullyActiveProb P i ^ h *
        fullyActiveFailProb P i ^ (P.copies i - h) := by
  rfl

/-- Binomial product stationary weight on post-decision states (`∀ i, (v i).damaged = 0`) under
fully active maintenance. -/
noncomputable def fullyActivePostStatDist {N : ℕ} (P : DMPParams N)
    (v : DMPState P.copies) : ℝ :=
  if ∀ i : Fin N, (v i).damaged = 0 then
    ∏ i : Fin N,
      (Nat.choose (P.copies i) (v i).healthy : ℝ) *
        fullyActiveProb P i ^ (v i).healthy *
        fullyActiveFailProb P i ^ (v i).repairing
  else 0

/-- Definitional equality for `fullyActivePostStatDist`. -/
lemma fullyActivePostStatDist_def {N : ℕ} (P : DMPParams N) (v : DMPState P.copies) :
    fullyActivePostStatDist P v =
      if ∀ i : Fin N, (v i).damaged = 0 then
        ∏ i : Fin N,
          (Nat.choose (P.copies i) (v i).healthy : ℝ) *
            fullyActiveProb P i ^ (v i).healthy *
            fullyActiveFailProb P i ^ (v i).repairing
      else 0 := by
  rfl

/-- Exact stationary distribution of the impulsive CTMDP under `fullyActivePolicy P.copies`. -/
noncomputable def fullyActiveStatDist {N : ℕ} (P : DMPParams N)
    (t : DMPState P.copies) : ℝ :=
  if dmpTotalExitRate P (postDecision t (FeasibleAction.fullyActive t)) = 0 then
    fullyActivePostStatDist P t
  else
    (∑ v : DMPState P.copies,
      fullyActivePostStatDist P v * dmpOffDiagRate P v t) /
      dmpTotalExitRate P (postDecision t (FeasibleAction.fullyActive t))

/-- Definitional equality for `fullyActiveStatDist`. -/
lemma fullyActiveStatDist_def {N : ℕ} (P : DMPParams N) (t : DMPState P.copies) :
    fullyActiveStatDist P t =
      if dmpTotalExitRate P (postDecision t (FeasibleAction.fullyActive t)) = 0 then
        fullyActivePostStatDist P t
      else
        (∑ v : DMPState P.copies,
          fullyActivePostStatDist P v * dmpOffDiagRate P v t) /
          dmpTotalExitRate P (postDecision t (FeasibleAction.fullyActive t)) := by
  rfl

lemma fullyActivePostStatDist_eq_prod {N : ℕ} (P : DMPParams N)
    {v : DMPState P.copies} (hv : ∀ i, (v i).damaged = 0) :
    fullyActivePostStatDist P v = ∏ i : Fin N, binomFactor P i (v i).healthy := by
  rw [fullyActivePostStatDist_def]
  have h1 : (if ∀ i : Fin N, (v i).damaged = 0 then
      ∏ i : Fin N, (Nat.choose (P.copies i) (v i).healthy : ℝ) *
        fullyActiveProb P i ^ (v i).healthy *
        fullyActiveFailProb P i ^ (v i).repairing
      else 0) =
      ∏ i : Fin N, (Nat.choose (P.copies i) (v i).healthy : ℝ) *
        fullyActiveProb P i ^ (v i).healthy *
        fullyActiveFailProb P i ^ (v i).repairing := by
    rw [ite_eq_left_iff]
    intro h
    exact absurd hv h
  rw [h1]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hp := CompState.healthy_add_repairing_add_damaged (v i)
  have hd := hv i
  have hr : (v i).repairing = P.copies i - (v i).healthy := by omega
  rw [hr, binomFactor_def]

lemma fullyActivePostStatDist_of_not {N : ℕ} (P : DMPParams N)
    {v : DMPState P.copies} (hv : ¬ ∀ i, (v i).damaged = 0) :
    fullyActivePostStatDist P v = 0 := by
  rw [fullyActivePostStatDist_def, ite_eq_right_iff]
  intro h
  exact absurd h hv

/-- Post-decision state (`damaged = 0` everywhere) indexed by healthy component counts `h`. -/
def healthyTupleState {N : ℕ} {M : Fin N → ℕ}
    (h : (i : Fin N) → Fin (M i + 1)) : DMPState M :=
  fun i ↦ ⟨M i - (h i).val, 0, by have := (h i).isLt; omega⟩

@[simp] lemma healthyTupleState_repairing {N : ℕ} {M : Fin N → ℕ}
    (h : (i : Fin N) → Fin (M i + 1)) (i : Fin N) :
    (healthyTupleState h i).repairing = M i - (h i).val := by
  rfl

@[simp] lemma healthyTupleState_damaged {N : ℕ} {M : Fin N → ℕ}
    (h : (i : Fin N) → Fin (M i + 1)) (i : Fin N) :
    (healthyTupleState h i).damaged = 0 := by
  rfl

@[simp] lemma healthyTupleState_healthy {N : ℕ} {M : Fin N → ℕ}
    (h : (i : Fin N) → Fin (M i + 1)) (i : Fin N) :
    (healthyTupleState h i).healthy = (h i).val := by
  have hlt := (h i).isLt
  rw [CompState.healthy_def, healthyTupleState_repairing, healthyTupleState_damaged]
  omega

lemma sum_postDecision_zero_eq_sum_healthyTuple {N : ℕ} {M : Fin N → ℕ}
    (f : DMPState M → ℝ) (hf : ∀ v, (¬ ∀ i, (v i).damaged = 0) → f v = 0) :
    ∑ v : DMPState M, f v =
      ∑ h : (i : Fin N) → Fin (M i + 1), f (healthyTupleState h) := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun v : DMPState M ↦ ∀ i, (v i).damaged = 0)]
  · refine (Finset.sum_bij (fun h _ ↦ healthyTupleState h) ?_ ?_ ?_ ?_).symm
    · intro h _
      simp [healthyTupleState_damaged]
    · intro h₁ _ h₂ _ heq
      funext i
      have hi := congrArg (fun u : DMPState M ↦ (u i).healthy) heq
      simp only [healthyTupleState_healthy] at hi
      exact Fin.ext hi
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨fun i ↦ ⟨(v i).healthy, Nat.lt_succ_of_le (CompState.healthy_le _)⟩,
        Finset.mem_univ _, ?_⟩
      funext i
      have hpart := CompState.healthy_add_repairing_add_damaged (v i)
      have hd := hv i
      ext
      · simp only [healthyTupleState_repairing]
        omega
      · simp only [healthyTupleState_damaged, hd]
    · intro _ _
      rfl
  · intro v _ hfnz
    by_contra hnot
    exact hfnz (hf v hnot)

lemma sum_binomFactor {N : ℕ} (P : DMPParams N) (i : Fin N) :
    (∑ h : Fin (P.copies i + 1), binomFactor P i h.val) = 1 := by
  simp_rw [binomFactor_def]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (Nat.choose (P.copies i) k : ℝ) *
    fullyActiveProb P i ^ k * fullyActiveFailProb P i ^ (P.copies i - k))]
  have hpow := add_pow (fullyActiveProb P i) (fullyActiveFailProb P i) (P.copies i)
  rw [fullyActiveProb_add_failProb, one_pow] at hpow
  exact (Finset.sum_congr rfl fun k _ ↦ by ring).trans hpow.symm

lemma sum_binomFactor_repairing {N : ℕ} (P : DMPParams N) (i : Fin N) :
    (∑ h : Fin (P.copies i + 1),
      binomFactor P i h.val * ((P.copies i - h.val : ℕ) : ℝ)) =
      (P.copies i : ℝ) * fullyActiveFailProb P i := by
  simp_rw [binomFactor_def]
  rcases Nat.eq_zero_or_pos (P.copies i) with hM0 | hMpos
  · rw [Fin.sum_univ_eq_sum_range (fun k ↦ (Nat.choose (P.copies i) k : ℝ) *
      fullyActiveProb P i ^ k * fullyActiveFailProb P i ^ (P.copies i - k) *
      ((P.copies i - k : ℕ) : ℝ))]
    simp [hM0]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hMpos)
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (Nat.choose (P.copies i) k : ℝ) *
      fullyActiveProb P i ^ k * fullyActiveFailProb P i ^ (P.copies i - k) *
      ((P.copies i - k : ℕ) : ℝ)), hm, ← Finset.sum_range_reflect]
    simp only [Nat.add_succ_sub_one, add_zero]
    have hrefl : ∀ k ∈ Finset.range (m + 1 + 1),
        (Nat.choose (m + 1) (m + 1 - k) : ℝ) *
          fullyActiveProb P i ^ (m + 1 - k) *
          fullyActiveFailProb P i ^ (m + 1 - (m + 1 - k)) *
          ((m + 1 - (m + 1 - k) : ℕ) : ℝ) =
        (Nat.choose (m + 1) k : ℝ) *
          fullyActiveFailProb P i ^ k *
          fullyActiveProb P i ^ (m + 1 - k) * (k : ℝ) := fun k hk ↦ by
      have hkle : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : m + 1 - (m + 1 - k) = k := by omega
      rw [hsub, Nat.choose_symm hkle]
      ring
    rw [Finset.sum_congr rfl hrefl, Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hstep : ∀ k ∈ Finset.range (m + 1),
        (Nat.choose (m + 1) (k + 1) : ℝ) *
          fullyActiveFailProb P i ^ (k + 1) *
          fullyActiveProb P i ^ (m + 1 - (k + 1)) * ((k + 1 : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * fullyActiveFailProb P i *
          ((Nat.choose m k : ℝ) * fullyActiveFailProb P i ^ k *
            fullyActiveProb P i ^ (m - k)) := fun k _ ↦ by
      have hidR : ((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ) =
          (Nat.choose (m + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq m k
      rw [Nat.succ_sub_succ_eq_sub, pow_succ]
      calc
        (Nat.choose (m + 1) (k + 1) : ℝ) *
            (fullyActiveFailProb P i ^ k * fullyActiveFailProb P i) *
            fullyActiveProb P i ^ (m - k) * ((k + 1 : ℕ) : ℝ)
          = ((Nat.choose (m + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
              fullyActiveFailProb P i *
              (fullyActiveFailProb P i ^ k * fullyActiveProb P i ^ (m - k)) := by ring
        _ = ((m + 1 : ℕ) : ℝ) * fullyActiveFailProb P i *
              ((Nat.choose m k : ℝ) * fullyActiveFailProb P i ^ k *
                fullyActiveProb P i ^ (m - k)) := by rw [← hidR]; ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
    have hpow := add_pow (fullyActiveFailProb P i) (fullyActiveProb P i) m
    have h1 : fullyActiveFailProb P i + fullyActiveProb P i = 1 := by
      linarith [fullyActiveProb_add_failProb P i]
    rw [h1, one_pow] at hpow
    have hsum1 :
        (∑ k ∈ Finset.range (m + 1),
          (Nat.choose m k : ℝ) * fullyActiveFailProb P i ^ k *
            fullyActiveProb P i ^ (m - k)) = 1 :=
      (Finset.sum_congr rfl fun k _ ↦ by ring).trans hpow.symm
    rw [hsum1, mul_one]

/-- `fullyActivePostStatDist P` is a valid probability distribution on `DMPState P.copies`. -/
theorem isProbWeight_fullyActivePostStatDist {N : ℕ} (P : DMPParams N) :
    ProbabilityTheory.IsProbWeight (fullyActivePostStatDist P) := by
  rw [ProbabilityTheory.isProbWeight_iff]
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [fullyActivePostStatDist_def]
    split_ifs
    · exact Finset.prod_nonneg fun i _ ↦ mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt (fullyActiveProb_pos P i)) _))
        (pow_nonneg (le_of_lt (fullyActiveFailProb_pos P i)) _)
    · exact le_rfl
  · rw [sum_postDecision_zero_eq_sum_healthyTuple (fullyActivePostStatDist P)
      (fun _ hv ↦ fullyActivePostStatDist_of_not P hv)]
    have heval : ∀ h : (i : Fin N) → Fin (P.copies i + 1),
        fullyActivePostStatDist P (healthyTupleState h) =
          ∏ i : Fin N, binomFactor P i (h i).val := fun h ↦ by
      rw [fullyActivePostStatDist_eq_prod P (healthyTupleState_damaged h)]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [healthyTupleState_healthy]
    simp_rw [heval]
    rw [← Fintype.prod_sum (fun i (k : Fin (P.copies i + 1)) ↦ binomFactor P i k.val)]
    exact Finset.prod_eq_one fun i _ ↦ sum_binomFactor P i

private lemma dmpTotalExitRate_fullyActive_eq_zero_iff {N : ℕ} (P : DMPParams N)
    (t : DMPState P.copies) :
    dmpTotalExitRate P (postDecision t (FeasibleAction.fullyActive t)) = 0 ↔
      ∀ i : Fin N, P.copies i = 0 := by
  rw [dmpTotalExitRate_def]
  constructor
  · intro hsum i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        0 ≤ ((postDecision t (FeasibleAction.fullyActive t) j).healthy : ℝ) * P.failRate j +
          ((postDecision t (FeasibleAction.fullyActive t) j).repairing : ℝ) * P.repairRate j :=
      fun j _ ↦ add_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (P.failRate_pos j)))
        (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (P.repairRate_pos j)))
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
    have hh0 : (postDecision t (FeasibleAction.fullyActive t) i).healthy = 0 := by
      by_contra hne
      have hpos := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) (P.failRate_pos i)
      have hr := mul_nonneg (Nat.cast_nonneg (α := ℝ)
        (postDecision t (FeasibleAction.fullyActive t) i).repairing)
        (le_of_lt (P.repairRate_pos i))
      linarith
    have hr0 : (postDecision t (FeasibleAction.fullyActive t) i).repairing = 0 := by
      by_contra hne
      have hpos := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) (P.repairRate_pos i)
      have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ)
        (postDecision t (FeasibleAction.fullyActive t) i).healthy)
        (le_of_lt (P.failRate_pos i))
      linarith
    have hd0 : (postDecision t (FeasibleAction.fullyActive t) i).damaged = 0 := by
      simp [postDecision_damaged]
    have hpart := CompState.healthy_add_repairing_add_damaged
      (postDecision t (FeasibleAction.fullyActive t) i)
    omega
  · intro hM
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h1 : (postDecision t (FeasibleAction.fullyActive t) i).healthy ≤ 0 :=
      (CompState.healthy_le _).trans_eq (hM i)
    have h2 : (postDecision t (FeasibleAction.fullyActive t) i).repairing ≤ 0 :=
      (CompState.repairing_le _).trans_eq (hM i)
    have hh0 : (postDecision t (FeasibleAction.fullyActive t) i).healthy = 0 := by omega
    have hr0 : (postDecision t (FeasibleAction.fullyActive t) i).repairing = 0 := by omega
    rw [hh0, hr0]
    norm_num

private lemma dmpTotalExitRate_fullyActive_nonneg {N : ℕ} (P : DMPParams N)
    (t : DMPState P.copies) :
    0 ≤ dmpTotalExitRate P (postDecision t (FeasibleAction.fullyActive t)) := by
  rw [dmpTotalExitRate_def]
  exact Finset.sum_nonneg fun i _ ↦ add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (P.failRate_pos i)))
    (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (P.repairRate_pos i)))

private lemma postDecision_fullyActive_eq_self_of_damaged_zero {N : ℕ} {M : Fin N → ℕ}
    {w : DMPState M} (hw : ∀ i, (w i).damaged = 0) :
    postDecision w (FeasibleAction.fullyActive w) = w := by
  funext i
  ext <;> simp [hw i]

private lemma binomFactor_step {N : ℕ} (P : DMPParams N) (i : Fin N) {h : ℕ}
    (hh : h + 1 ≤ P.copies i) :
    binomFactor P i (h + 1) * (((h + 1 : ℕ) : ℝ) * P.failRate i) =
      binomFactor P i h * (((P.copies i - h : ℕ) : ℝ) * P.repairRate i) := by
  rw [binomFactor_def, binomFactor_def]
  have hchooseR :
      (Nat.choose (P.copies i) (h + 1) : ℝ) * ((h + 1 : ℕ) : ℝ) =
        (Nat.choose (P.copies i) h : ℝ) * ((P.copies i - h : ℕ) : ℝ) := by
    have hc : Nat.choose (P.copies i) (h + 1) * (h + 1) =
        Nat.choose (P.copies i) h * (P.copies i - h) :=
      Nat.choose_succ_right_eq (P.copies i) h
    exact_mod_cast hc
  have hsub : P.copies i - h = (P.copies i - (h + 1)) + 1 := by omega
  have hpos : P.repairRate i + P.failRate i ≠ 0 :=
    ne_of_gt (add_pos (P.repairRate_pos i) (P.failRate_pos i))
  have hpq : fullyActiveProb P i * P.failRate i = fullyActiveFailProb P i * P.repairRate i := by
    rw [fullyActiveProb_def, fullyActiveFailProb_def]
    field_simp [hpos]
  rw [hsub, pow_succ (fullyActiveProb P i) h,
    pow_succ (fullyActiveFailProb P i) (P.copies i - (h + 1))]
  calc
    (Nat.choose (P.copies i) (h + 1) : ℝ) *
        (fullyActiveProb P i ^ h * fullyActiveProb P i) *
        fullyActiveFailProb P i ^ (P.copies i - (h + 1)) *
        (((h + 1 : ℕ) : ℝ) * P.failRate i)
      = ((Nat.choose (P.copies i) (h + 1) : ℝ) * ((h + 1 : ℕ) : ℝ)) *
          fullyActiveProb P i ^ h *
          fullyActiveFailProb P i ^ (P.copies i - (h + 1)) *
          (fullyActiveProb P i * P.failRate i) := by ring
    _ = ((Nat.choose (P.copies i) h : ℝ) * ((P.copies i - h : ℕ) : ℝ)) *
          fullyActiveProb P i ^ h *
          fullyActiveFailProb P i ^ (P.copies i - (h + 1)) *
          (fullyActiveFailProb P i * P.repairRate i) := by rw [hchooseR, hpq]
    _ = (Nat.choose (P.copies i) h : ℝ) * fullyActiveProb P i ^ h *
          (fullyActiveFailProb P i ^ (P.copies i - (h + 1)) * fullyActiveFailProb P i) *
          (((P.copies i - (h + 1) + 1 : ℕ) : ℝ) * P.repairRate i) := by rw [← hsub]; ring

private lemma sum_postStatDist_lumped_inflow {N : ℕ} (P : DMPParams N)
    {w : DMPState P.copies} (hw : ∀ i, (w i).damaged = 0) :
    (∑ t ∈ Finset.univ.filter (fun t ↦ postDecision t (FeasibleAction.fullyActive t) = w),
      ∑ v : DMPState P.copies, fullyActivePostStatDist P v * dmpOffDiagRate P v t) =
      fullyActivePostStatDist P w * dmpTotalExitRate P w := by
  rw [Finset.sum_comm]
  have hinner : ∀ v : DMPState P.copies,
      (∑ t ∈ Finset.univ.filter (fun t ↦ postDecision t (FeasibleAction.fullyActive t) = w),
        fullyActivePostStatDist P v * dmpOffDiagRate P v t) =
      fullyActivePostStatDist P v *
        ∑ i : Fin N,
          ((if h : 0 < (v i).healthy then
              if postDecision (failStep v i h) (FeasibleAction.fullyActive (failStep v i h)) = w
              then ((v i).healthy : ℝ) * P.failRate i else 0
            else 0) +
           (if h : 0 < (v i).repairing then
              if postDecision (repairStep v i h)
                  (FeasibleAction.fullyActive (repairStep v i h)) = w
              then ((v i).repairing : ℝ) * P.repairRate i else 0
            else 0)) := fun v ↦ by
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [dmpOffDiagRate_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_add_distrib]
    congr 1
    · by_cases h : 0 < (v i).healthy
      · simp only [h, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ,
          true_and]
      · simp [h]
    · by_cases h : 0 < (v i).repairing
      · simp only [h, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ,
          true_and]
      · simp [h]
  simp_rw [hinner, Finset.mul_sum]
  rw [Finset.sum_comm, dmpTotalExitRate_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hterm1 :
      (∑ v : DMPState P.copies,
        fullyActivePostStatDist P v *
          (if h : 0 < (v i).healthy then
            if postDecision (failStep v i h) (FeasibleAction.fullyActive (failStep v i h)) = w
            then ((v i).healthy : ℝ) * P.failRate i else 0
          else 0)) =
        fullyActivePostStatDist P w * (((w i).repairing : ℝ) * P.repairRate i) := by
    by_cases hwr : 0 < (w i).repairing
    · let vStar : DMPState P.copies := repairStep w i hwr
      have hvStar_d : ∀ j, (vStar j).damaged = 0 := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp [vStar, hw j]
        · simp [vStar, hji, hw j]
      have hvStar_h : 0 < (vStar i).healthy := by simp [vStar]
      have hvStar_match :
          postDecision (failStep vStar i hvStar_h)
            (FeasibleAction.fullyActive (failStep vStar i hvStar_h)) = w := by
        funext j
        by_cases hji : j = i
        · subst hji
          ext
          · simp [vStar, hw j]; omega
          · simp [hw j]
        · ext <;> simp [vStar, hji, hw j]
      rw [Finset.sum_eq_single vStar]
      · simp only [hvStar_h, ↓reduceDIte, hvStar_match, ↓reduceIte]
        rw [fullyActivePostStatDist_eq_prod P hvStar_d, fullyActivePostStatDist_eq_prod P hw,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have herase :
            (∏ j ∈ Finset.univ.erase i, binomFactor P j (vStar j).healthy) =
              ∏ j ∈ Finset.univ.erase i, binomFactor P j (w j).healthy :=
          Finset.prod_congr rfl fun j hj ↦ by simp [vStar, Finset.ne_of_mem_erase hj]
        have hv_h : (vStar i).healthy = (w i).healthy + 1 := by simp [vStar]
        have hrep_w : (w i).repairing = P.copies i - (w i).healthy := by
          have hp := CompState.healthy_add_repairing_add_damaged (w i)
          have hd := hw i
          omega
        have hbound : (w i).healthy + 1 ≤ P.copies i := by
          have hp := CompState.healthy_add_repairing_add_damaged (w i)
          omega
        have hdb := binomFactor_step P i hbound
        rw [herase, hv_h, hrep_w]
        linarith [congrArg (· * ∏ j ∈ Finset.univ.erase i, binomFactor P j (w j).healthy) hdb]
      · intro v _ hne
        by_cases hvd : ∀ j, (v j).damaged = 0
        · split_ifs with hv_h heq
          · exfalso
            apply hne
            funext j
            by_cases hji : j = i
            · subst hji
              have hr := congrArg (fun u : DMPState P.copies ↦ (u j).repairing) heq
              simp only [postDecision_repairing, FeasibleAction.fullyActive_start, failStep_same,
                CompState.fail_repairing, CompState.fail_damaged, hvd j, zero_add] at hr
              ext
              · simp [vStar]; omega
              · simp [vStar, hvd j, hw j]
            · have hr := congrArg (fun u : DMPState P.copies ↦ (u j).repairing) heq
              simp only [postDecision_repairing, FeasibleAction.fullyActive_start,
                failStep_ne _ _ hji, hvd j, add_zero] at hr
              ext
              · simp [vStar, hji, hr]
              · simp [vStar, hji, hvd j, hw j]
          · ring
          · ring
        · rw [fullyActivePostStatDist_of_not P hvd, zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ _) hi
    · have hwr0 : (w i).repairing = 0 := Nat.eq_zero_of_not_pos hwr
      rw [hwr0, Nat.cast_zero, zero_mul, mul_zero]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases hvd : ∀ j, (v j).damaged = 0
      · split_ifs with hv_h heq
        · exfalso
          have hr := congrArg (fun u : DMPState P.copies ↦ (u i).repairing) heq
          simp only [postDecision_repairing, FeasibleAction.fullyActive_start, failStep_same,
            CompState.fail_repairing, CompState.fail_damaged, hvd i, hwr0] at hr
          omega
        · ring
        · ring
      · rw [fullyActivePostStatDist_of_not P hvd, zero_mul]
  have hterm2 :
      (∑ v : DMPState P.copies,
        fullyActivePostStatDist P v *
          (if h : 0 < (v i).repairing then
            if postDecision (repairStep v i h) (FeasibleAction.fullyActive (repairStep v i h)) = w
            then ((v i).repairing : ℝ) * P.repairRate i else 0
          else 0)) =
        fullyActivePostStatDist P w * (((w i).healthy : ℝ) * P.failRate i) := by
    by_cases hwh : 0 < (w i).healthy
    · let vStar : DMPState P.copies :=
        postDecision (failStep w i hwh) (FeasibleAction.fullyActive (failStep w i hwh))
      have hvStar_d : ∀ j, (vStar j).damaged = 0 := fun j ↦ by simp [vStar, postDecision_damaged]
      have hvStar_r : 0 < (vStar i).repairing := by simp [vStar, hw i]
      have hvStar_match :
          postDecision (repairStep vStar i hvStar_r)
            (FeasibleAction.fullyActive (repairStep vStar i hvStar_r)) = w := by
        funext j
        by_cases hji : j = i
        · subst hji
          ext <;> simp [vStar, hw j]
        · ext <;> simp [vStar, hji, hw j]
      rw [Finset.sum_eq_single vStar]
      · simp only [hvStar_r, ↓reduceDIte, hvStar_match, ↓reduceIte]
        rw [fullyActivePostStatDist_eq_prod P hvStar_d, fullyActivePostStatDist_eq_prod P hw,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have herase :
            (∏ j ∈ Finset.univ.erase i, binomFactor P j (vStar j).healthy) =
              ∏ j ∈ Finset.univ.erase i, binomFactor P j (w j).healthy :=
          Finset.prod_congr rfl fun j hj ↦ by simp [vStar, Finset.ne_of_mem_erase hj]
        obtain ⟨h, hh_eq⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hwh)
        have hbound : h + 1 ≤ P.copies i := by
          have hp := CompState.healthy_add_repairing_add_damaged (w i)
          omega
        have hv_h : (vStar i).healthy = h := by simp [vStar, hh_eq]
        have hv_r : (vStar i).repairing = P.copies i - h := by
          have hp := CompState.healthy_add_repairing_add_damaged (w i)
          have hd := hw i
          simp only [vStar, postDecision_repairing, FeasibleAction.fullyActive_start,
            failStep_same, CompState.fail_repairing, CompState.fail_damaged, hd, zero_add]
          omega
        have hdb := binomFactor_step P i hbound
        rw [herase, hv_h, hv_r, hh_eq]
        linarith [congrArg (· * ∏ j ∈ Finset.univ.erase i, binomFactor P j (w j).healthy) hdb]
      · intro v _ hne
        by_cases hvd : ∀ j, (v j).damaged = 0
        · split_ifs with hv_r heq
          · exfalso
            apply hne
            funext j
            by_cases hji : j = i
            · subst hji
              have hr := congrArg (fun u : DMPState P.copies ↦ (u j).repairing) heq
              simp only [postDecision_repairing, FeasibleAction.fullyActive_start, repairStep_same,
                CompState.completeRepair_repairing, CompState.completeRepair_damaged, hvd j,
                add_zero] at hr
              ext
              · simp [vStar, hw j]; omega
              · simp [vStar, hvd j]
            · have hr := congrArg (fun u : DMPState P.copies ↦ (u j).repairing) heq
              simp only [postDecision_repairing, FeasibleAction.fullyActive_start,
                repairStep_ne _ _ hji, hvd j, add_zero] at hr
              ext
              · simp [vStar, hji, hr, hw j]
              · simp [vStar, hji, hvd j, hw j]
          · ring
          · ring
        · rw [fullyActivePostStatDist_of_not P hvd, zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ _) hi
    · have hwh0 : (w i).healthy = 0 := Nat.eq_zero_of_not_pos hwh
      rw [hwh0, Nat.cast_zero, zero_mul, mul_zero]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases hvd : ∀ j, (v j).damaged = 0
      · split_ifs with hv_r heq
        · exfalso
          have hh := congrArg (fun u : DMPState P.copies ↦ (u i).healthy) heq
          simp only [postDecision_healthy, repairStep_same, CompState.completeRepair_healthy,
            hwh0] at hh
          omega
        · ring
        · ring
      · rw [fullyActivePostStatDist_of_not P hvd, zero_mul]
  rw [hterm1, hterm2]
  ring

/-- Pushing `fullyActiveStatDist P` forward along impulsive post-decision `s ↦ s ⊕ fullyActive s`
recovers the exact binomial product distribution `fullyActivePostStatDist P`. -/
theorem sum_fullyActiveStatDist_postDecision_eq {N : ℕ} (P : DMPParams N)
    (w : DMPState P.copies) :
    (∑ t ∈ Finset.univ.filter (fun t ↦ postDecision t (FeasibleAction.fullyActive t) = w),
      fullyActiveStatDist P t) =
      fullyActivePostStatDist P w := by
  by_cases hwd : ∀ i, (w i).damaged = 0
  · by_cases hM0 : ∀ i, P.copies i = 0
    · have hsub : ∀ s : DMPState P.copies, s = w := fun s ↦ by
        funext i
        have h1 : (s i).repairing + (s i).damaged ≤ 0 := (s i).sum_le.trans_eq (hM0 i)
        have h2 : (w i).repairing + (w i).damaged ≤ 0 := (w i).sum_le.trans_eq (hM0 i)
        ext <;> omega
      have hfilt :
          Finset.univ.filter (fun t ↦ postDecision t (FeasibleAction.fullyActive t) = w) =
            {w} := by
        ext t
        simp [hsub t, postDecision_fullyActive_eq_self_of_damaged_zero hwd]
      have hz0 := (dmpTotalExitRate_fullyActive_eq_zero_iff P w).mpr hM0
      rw [hfilt, Finset.sum_singleton, fullyActiveStatDist_def]
      simp only [hz0, ↓reduceIte]
    · have hexit : ∀ t ∈ Finset.univ.filter
          (fun t ↦ postDecision t (FeasibleAction.fullyActive t) = w),
          fullyActiveStatDist P t =
            (∑ v : DMPState P.copies,
              fullyActivePostStatDist P v * dmpOffDiagRate P v t) /
              dmpTotalExitRate P w := fun t ht ↦ by
        have htw : postDecision t (FeasibleAction.fullyActive t) = w :=
          (Finset.mem_filter.mp ht).2
        have hnez : dmpTotalExitRate P (postDecision t (FeasibleAction.fullyActive t)) ≠ 0 :=
          fun hz ↦ hM0 ((dmpTotalExitRate_fullyActive_eq_zero_iff P t).mp hz)
        rw [fullyActiveStatDist_def]
        split_ifs with hz
        · exact absurd hz hnez
        · rw [htw]
      have hwnez : dmpTotalExitRate P w ≠ 0 := fun hz ↦ by
        rw [← postDecision_fullyActive_eq_self_of_damaged_zero hwd] at hz
        exact hM0 ((dmpTotalExitRate_fullyActive_eq_zero_iff P w).mp hz)
      rw [Finset.sum_congr rfl hexit, ← Finset.sum_div,
        sum_postStatDist_lumped_inflow P hwd, mul_div_cancel_right₀ _ hwnez]
  · have hempty :
        Finset.univ.filter (fun t ↦ postDecision t (FeasibleAction.fullyActive t) = w) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t _ heq
      apply hwd
      intro i
      have hd := congrArg (fun u : DMPState P.copies ↦ (u i).damaged) heq
      simp only [postDecision_damaged, FeasibleAction.fullyActive_start, Nat.sub_self] at hd
      exact hd.symm
    rw [hempty, Finset.sum_empty, fullyActivePostStatDist_of_not P hwd]

/-- Expectation of any post-decision observable `g` under `fullyActiveStatDist P` reduces to
expectation under `fullyActivePostStatDist P`. -/
theorem sum_mul_fullyActiveStatDist_postDecision {N : ℕ} (P : DMPParams N)
    (g : DMPState P.copies → ℝ) :
    (∑ s : DMPState P.copies,
      fullyActiveStatDist P s * g (postDecision s (FeasibleAction.fullyActive s))) =
      ∑ w : DMPState P.copies, fullyActivePostStatDist P w * g w := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun s ↦ postDecision s (FeasibleAction.fullyActive s))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hcongr :
      (∑ s ∈ Finset.univ.filter (fun s ↦ postDecision s (FeasibleAction.fullyActive s) = w),
        fullyActiveStatDist P s * g (postDecision s (FeasibleAction.fullyActive s))) =
      (∑ s ∈ Finset.univ.filter (fun s ↦ postDecision s (FeasibleAction.fullyActive s) = w),
        fullyActiveStatDist P s) * g w := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
  rw [hcongr, sum_fullyActiveStatDist_postDecision_eq]

/-- `fullyActiveStatDist P` is a valid probability distribution on `DMPState P.copies`. -/
theorem isProbWeight_fullyActiveStatDist {N : ℕ} (P : DMPParams N) :
    ProbabilityTheory.IsProbWeight (fullyActiveStatDist P) := by
  have hpost := isProbWeight_fullyActivePostStatDist P
  rw [ProbabilityTheory.isProbWeight_iff] at hpost ⊢
  refine ⟨fun t ↦ ?_, ?_⟩
  · rw [fullyActiveStatDist_def]
    split_ifs with hz
    · exact hpost.1 t
    · exact div_nonneg
        (Finset.sum_nonneg fun v _ ↦ mul_nonneg (hpost.1 v) (dmpOffDiagRate_nonneg P v t))
        (dmpTotalExitRate_fullyActive_nonneg P t)
  · have h1 := sum_mul_fullyActiveStatDist_postDecision P (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at h1
    rw [h1, hpost.2]

/-- `fullyActiveStatDist P` satisfies the continuous-time global balance equations for
`dmpGenerator P (fullyActivePolicy P.copies)`. -/
theorem isCTMCGlobalBalance_fullyActiveStatDist {N : ℕ} (P : DMPParams N) :
    ProbabilityTheory.IsCTMCGlobalBalance
      (dmpGenerator P (fullyActivePolicy P.copies)) (fullyActiveStatDist P) := by
  let Q : DMPState P.copies → DMPState P.copies → ℝ :=
    fun s s' ↦ dmpGenerator P (fullyActivePolicy P.copies) s s'
  change ProbabilityTheory.IsCTMCGlobalBalance Q (fullyActiveStatDist P)
  rw [ProbabilityTheory.isCTMCGlobalBalance_def]
  refine ⟨isProbWeight_fullyActiveStatDist P, fun t ↦ ?_⟩
  have hlhs :
      (∑ s ∈ Finset.univ.erase t, fullyActiveStatDist P s * Q s t) =
      ∑ s : DMPState P.copies,
        fullyActiveStatDist P s *
          dmpOffDiagRate P (postDecision s (FeasibleAction.fullyActive s)) t := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t),
      dmpOffDiagRate_postDecision_self, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    change fullyActiveStatDist P s * dmpGenerator P (fullyActivePolicy P.copies) s t = _
    rw [dmpGenerator_apply, fullyActivePolicy_apply,
      dmpRate_of_ne P _ (Finset.ne_of_mem_erase hs).symm]
  have hout :
      ProbabilityTheory.outgoingRate Q t =
        dmpTotalExitRate P (postDecision t (FeasibleAction.fullyActive t)) := by
    rw [ProbabilityTheory.outgoingRate_def]
    have herase :
        (∑ s' ∈ Finset.univ.erase t, Q t s') =
        ∑ s' : DMPState P.copies,
          dmpOffDiagRate P (postDecision t (FeasibleAction.fullyActive t)) s' := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t),
        dmpOffDiagRate_postDecision_self, zero_add]
      refine Finset.sum_congr rfl fun s' hs' ↦ ?_
      change dmpGenerator P (fullyActivePolicy P.copies) t s' = _
      rw [dmpGenerator_apply, fullyActivePolicy_apply,
        dmpRate_of_ne P _ (Finset.ne_of_mem_erase hs')]
    rw [herase, sum_dmpOffDiagRate]
  rw [hlhs, sum_mul_fullyActiveStatDist_postDecision P (fun v ↦ dmpOffDiagRate P v t), hout,
    fullyActiveStatDist_def]
  split_ifs with hz
  · have hM0 := (dmpTotalExitRate_fullyActive_eq_zero_iff P t).mp hz
    rw [hz, mul_zero]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hvt : v = t := by
      funext i
      have h1 : (v i).repairing + (v i).damaged ≤ 0 := (v i).sum_le.trans_eq (hM0 i)
      have h2 : (t i).repairing + (t i).damaged ≤ 0 := (t i).sum_le.trans_eq (hM0 i)
      ext <;> omega
    rw [hvt, dmpOffDiagRate_self, mul_zero]
  · exact (div_mul_cancel₀ _ hz).symm

end Papers.arxiv_2504_12944
