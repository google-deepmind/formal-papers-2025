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
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Papers.arxiv_2504_12944.Defs

import Mathlib.Tactic.Linarith

/-!
# Continuous-Time Markov Generator, Uniformization, and Cost Rates for DMP

This module constructs the repaired continuous-time transition rate matrix `dmpRate` with
impulsive post-decision semantics, proves that every deterministic stationary policy induces a
valid `Matrix.IsMarkovGenerator`, builds the policy-independent uniformized stochastic matrix
`dmpUniformized` and canonical Markov kernel `dmpKernel`, and defines the utilization, repair,
operational, failure, and penalty-scalarized cost rates.

## Main declarations

* `Papers.arxiv_2504_12944.dmpTotalExitRate`, `Papers.arxiv_2504_12944.dmpOffDiagRate`,
  `Papers.arxiv_2504_12944.dmpRate`: repaired transition rates with impulsive action laws.
* `Papers.arxiv_2504_12944.dmpGenerator`,
  `Papers.arxiv_2504_12944.isMarkovGenerator_dmpGenerator`: policy-induced Markov generator.
* `Papers.arxiv_2504_12944.dmpUniformizationRate`, `Papers.arxiv_2504_12944.dmpUniformized`,
  `Papers.arxiv_2504_12944.isStochasticMatrix_dmpUniformized`,
  `Papers.arxiv_2504_12944.dmpKernel`: uniformized discrete-time chain and Markov kernel.
* `Papers.arxiv_2504_12944.usageCostRate`, `Papers.arxiv_2504_12944.repairCostRate`,
  `Papers.arxiv_2504_12944.opCostRate`, `Papers.arxiv_2504_12944.failCostRate`,
  `Papers.arxiv_2504_12944.pCostRate`: cost rates of BO-DMP and `p`-DMP.

## Source correspondence

Corresponds to Section 2.1 of `arXiv:2504.12944v2`
(`main_short.tex`).

## Formalization Notes

Line 254 of `arXiv:2504.12944v2` writes `-\sum_i (s_{i1}(\tau_i + \alpha_i) + s_{i0}\alpha_i)`
on the zero-action diagonal, leaving an unmatched `-s_{i1}\alpha_i` term whose row sum fails to
vanish whenever `s_{i1} > 0`; `dmpRate` uses the repaired diagonal
`-\sum_i (s_{i1}\tau_i + s_{i0}\alpha_i)` so `isMarkovGenerator_dmpGenerator` holds for every
policy (see `ErrataCounterexamples.lean`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2504_12944

/-! ### 1. Transition Rates and Impulsive Action Semantics -/

/-- Total outgoing transition rate from state `v` under the zero action:
`\sum_i (v_{i0} \alpha_i + v_{i1} \tau_i)`. -/
def dmpTotalExitRate {N : ℕ} (P : DMPParams N) (v : DMPState P.copies) : ℝ :=
  ∑ i : Fin N, (((v i).healthy : ℝ) * P.failRate i + ((v i).repairing : ℝ) * P.repairRate i)

/-- Definitional equality for `dmpTotalExitRate`. -/
lemma dmpTotalExitRate_def {N : ℕ} (P : DMPParams N) (v : DMPState P.copies) :
    dmpTotalExitRate P v =
      ∑ i : Fin N,
        (((v i).healthy : ℝ) * P.failRate i + ((v i).repairing : ℝ) * P.repairRate i) := by
  dsimp only [dmpTotalExitRate]

/-- Off-diagonal transition rate from state `v` to `s'` under the zero action (equals `0` when
`s' = v` or `s'` is neither a single failure nor a single repair completion from `v`). -/
def dmpOffDiagRate {N : ℕ} (P : DMPParams N) (v s' : DMPState P.copies) : ℝ :=
  ∑ i : Fin N,
    ((if h : 0 < (v i).healthy then
        if s' = failStep v i h then ((v i).healthy : ℝ) * P.failRate i else 0
      else 0) +
     (if h : 0 < (v i).repairing then
        if s' = repairStep v i h then ((v i).repairing : ℝ) * P.repairRate i else 0
      else 0))

/-- Definitional equality for `dmpOffDiagRate`. -/
lemma dmpOffDiagRate_def {N : ℕ} (P : DMPParams N) (v s' : DMPState P.copies) :
    dmpOffDiagRate P v s' =
      ∑ i : Fin N,
        ((if h : 0 < (v i).healthy then
            if s' = failStep v i h then ((v i).healthy : ℝ) * P.failRate i else 0
          else 0) +
         (if h : 0 < (v i).repairing then
            if s' = repairStep v i h then ((v i).repairing : ℝ) * P.repairRate i else 0
          else 0)) := by
  dsimp only [dmpOffDiagRate]

lemma dmpOffDiagRate_nonneg {N : ℕ} (P : DMPParams N) (v s' : DMPState P.copies) :
    0 ≤ dmpOffDiagRate P v s' := by
  rw [dmpOffDiagRate_def]
  refine Finset.sum_nonneg fun i _ ↦ add_nonneg ?_ ?_
  · split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (P.failRate_pos i))
    · exact le_rfl
    · exact le_rfl
  · split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (P.repairRate_pos i))
    · exact le_rfl
    · exact le_rfl

@[simp] lemma dmpOffDiagRate_self {N : ℕ} (P : DMPParams N) (v : DMPState P.copies) :
    dmpOffDiagRate P v v = 0 := by
  rw [dmpOffDiagRate_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h1 : (if h : 0 < (v i).healthy then
      if v = failStep v i h then ((v i).healthy : ℝ) * P.failRate i else 0
    else 0) = 0 := by
    split_ifs with h heq
    · exact absurd heq.symm (failStep_ne_self v i h)
    · rfl
    · rfl
  have h2 : (if h : 0 < (v i).repairing then
      if v = repairStep v i h then ((v i).repairing : ℝ) * P.repairRate i else 0
    else 0) = 0 := by
    split_ifs with h heq
    · exact absurd heq.symm (repairStep_ne_self v i h)
    · rfl
    · rfl
  rw [h1, h2, add_zero]

/-- Off-diagonal rate to a failure successor `failStep v i h` equals `v_{i0} \alpha_i`. -/
lemma dmpOffDiagRate_failStep {N : ℕ} (P : DMPParams N) (v : DMPState P.copies) (i : Fin N)
    (h : 0 < (v i).healthy) :
    dmpOffDiagRate P v (failStep v i h) = ((v i).healthy : ℝ) * P.failRate i := by
  rw [dmpOffDiagRate_def, Finset.sum_eq_single i]
  · have h2 : (if hr : 0 < (v i).repairing then
        if failStep v i h = repairStep v i hr then ((v i).repairing : ℝ) * P.repairRate i else 0
      else 0) = 0 := by
      split_ifs with hr heq
      · exact absurd heq (failStep_ne_repairStep v i i h hr)
      · rfl
      · rfl
    simp only [h, ↓reduceDIte, ↓reduceIte, h2, add_zero]
  · intro j _ hji
    have h1 : (if hj : 0 < (v j).healthy then
        if failStep v i h = failStep v j hj then ((v j).healthy : ℝ) * P.failRate j else 0
      else 0) = 0 := by
      split_ifs with hj heq
      · exact absurd (failStep_inj_index v h hj heq).symm hji
      · rfl
      · rfl
    have h2 : (if hj : 0 < (v j).repairing then
        if failStep v i h = repairStep v j hj then ((v j).repairing : ℝ) * P.repairRate j else 0
      else 0) = 0 := by
      split_ifs with hj heq
      · exact absurd heq (failStep_ne_repairStep v i j h hj)
      · rfl
      · rfl
    rw [h1, h2, add_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Off-diagonal rate to a repair-completion successor `repairStep v i h` equals `v_{i1} \tau_i`. -/
lemma dmpOffDiagRate_repairStep {N : ℕ} (P : DMPParams N) (v : DMPState P.copies) (i : Fin N)
    (h : 0 < (v i).repairing) :
    dmpOffDiagRate P v (repairStep v i h) = ((v i).repairing : ℝ) * P.repairRate i := by
  rw [dmpOffDiagRate_def, Finset.sum_eq_single i]
  · have h1 : (if hh : 0 < (v i).healthy then
        if repairStep v i h = failStep v i hh then ((v i).healthy : ℝ) * P.failRate i else 0
      else 0) = 0 := by
      split_ifs with hh heq
      · exact absurd heq.symm (failStep_ne_repairStep v i i hh h)
      · rfl
      · rfl
    simp only [h1, zero_add, h, ↓reduceDIte, ↓reduceIte]
  · intro j _ hji
    have h1 : (if hj : 0 < (v j).healthy then
        if repairStep v i h = failStep v j hj then ((v j).healthy : ℝ) * P.failRate j else 0
      else 0) = 0 := by
      split_ifs with hj heq
      · exact absurd heq.symm (failStep_ne_repairStep v j i hj h)
      · rfl
      · rfl
    have h2 : (if hj : 0 < (v j).repairing then
        if repairStep v i h = repairStep v j hj then ((v j).repairing : ℝ) * P.repairRate j else 0
      else 0) = 0 := by
      split_ifs with hj heq
      · exact absurd (repairStep_inj_index v h hj heq).symm hji
      · rfl
      · rfl
    rw [h1, h2, add_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Off-diagonal rate at `s` from `postDecision s a` is always `0`. -/
lemma dmpOffDiagRate_postDecision_self {N : ℕ} (P : DMPParams N) (s : DMPState P.copies)
    (a : FeasibleAction s) :
    dmpOffDiagRate P (postDecision s a) s = 0 := by
  rw [dmpOffDiagRate_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h1 : (if h : 0 < (postDecision s a i).healthy then
      if s = failStep (postDecision s a) i h then
        ((postDecision s a i).healthy : ℝ) * P.failRate i
      else 0
    else 0) = 0 := by
    split_ifs with h heq
    · exact absurd heq.symm (failStep_postDecision_ne_self s a i h)
    · rfl
    · rfl
  have h2 : (if h : 0 < (postDecision s a i).repairing then
      if s = repairStep (postDecision s a) i h then
        ((postDecision s a i).repairing : ℝ) * P.repairRate i
      else 0
    else 0) = 0 := by
    split_ifs with h heq
    · exact absurd heq.symm (repairStep_postDecision_ne_self s a i h)
    · rfl
    · rfl
  rw [h1, h2, add_zero]

/-- Sum of all off-diagonal rates from `v` equals `dmpTotalExitRate P v`. -/
lemma sum_dmpOffDiagRate {N : ℕ} (P : DMPParams N) (v : DMPState P.copies) :
    ∑ s' : DMPState P.copies, dmpOffDiagRate P v s' = dmpTotalExitRate P v := by
  simp_rw [dmpOffDiagRate_def]
  rw [Finset.sum_comm, dmpTotalExitRate_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases h : 0 < (v i).healthy
    · simp only [h, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [h, ↓reduceDIte, Finset.sum_const_zero]
      have h0 : (v i).healthy = 0 := Nat.eq_zero_of_not_pos h
      simp [h0]
  · by_cases h : 0 < (v i).repairing
    · simp only [h, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [h, ↓reduceDIte, Finset.sum_const_zero]
      have h0 : (v i).repairing = 0 := Nat.eq_zero_of_not_pos h
      simp [h0]

/-- Repaired DMP transition rate `q(s, a, s')` with impulsive action semantics:
for `s' ≠ s`, `q(s, a, s')` equals the zero-action off-diagonal rate from `s ⊕ a` to `s'`, and
`q(s, a, s) = -dmpTotalExitRate P (s ⊕ a)`. -/
def dmpRate {N : ℕ} (P : DMPParams N) (s : DMPState P.copies) (a : FeasibleAction s)
    (s' : DMPState P.copies) : ℝ :=
  if s' = s then -dmpTotalExitRate P (postDecision s a)
  else dmpOffDiagRate P (postDecision s a) s'

/-- Definitional equality for `dmpRate`. -/
lemma dmpRate_def {N : ℕ} (P : DMPParams N) (s : DMPState P.copies) (a : FeasibleAction s)
    (s' : DMPState P.copies) :
    dmpRate P s a s' =
      if s' = s then -dmpTotalExitRate P (postDecision s a)
      else dmpOffDiagRate P (postDecision s a) s' := by
  dsimp only [dmpRate]

@[simp] lemma dmpRate_self {N : ℕ} (P : DMPParams N) (s : DMPState P.copies)
    (a : FeasibleAction s) :
    dmpRate P s a s = -dmpTotalExitRate P (postDecision s a) := by
  simp [dmpRate_def]

lemma dmpRate_of_ne {N : ℕ} (P : DMPParams N) {s s' : DMPState P.copies}
    (a : FeasibleAction s) (h : s' ≠ s) :
    dmpRate P s a s' = dmpOffDiagRate P (postDecision s a) s' := by
  simp [dmpRate_def, h]

/-- Impulsive action law `q(s, a, s ⊕ a) = 0` for any nonzero action `a ≠ 0`. -/
lemma dmpRate_postDecision_of_ne_zero {N : ℕ} (P : DMPParams N) (s : DMPState P.copies)
    (a : FeasibleAction s) (ha : a ≠ FeasibleAction.zero s) :
    dmpRate P s a (postDecision s a) = 0 := by
  have hne : postDecision s a ≠ s := by
    intro h; exact ha ((postDecision_eq_self_iff s a).mp h)
  rw [dmpRate_of_ne P a hne, dmpOffDiagRate_self]

/-- Impulsive action law `q(s, a, s') = q(s ⊕ a, 0, s')` whenever `s' ≠ s` and `s' ≠ s ⊕ a`. -/
lemma dmpRate_eq_zeroAction_postDecision {N : ℕ} (P : DMPParams N) (s s' : DMPState P.copies)
    (a : FeasibleAction s) (hs : s' ≠ s) (hsa : s' ≠ postDecision s a) :
    dmpRate P s a s' = dmpRate P (postDecision s a) (FeasibleAction.zero _) s' := by
  rw [dmpRate_of_ne P a hs, dmpRate_of_ne P _ hsa, postDecision_zero]

/-- Transition rate to a failure successor from `s ⊕ a`. -/
lemma dmpRate_failStep {N : ℕ} (P : DMPParams N) (s : DMPState P.copies)
    (a : FeasibleAction s) (i : Fin N) (h : 0 < (postDecision s a i).healthy) :
    dmpRate P s a (failStep (postDecision s a) i h) = ((s i).healthy : ℝ) * P.failRate i := by
  rw [dmpRate_of_ne P a (failStep_postDecision_ne_self s a i h), dmpOffDiagRate_failStep,
    postDecision_healthy]

/-- Transition rate to a repair-completion successor from `s ⊕ a`. -/
lemma dmpRate_repairStep {N : ℕ} (P : DMPParams N) (s : DMPState P.copies)
    (a : FeasibleAction s) (i : Fin N) (h : 0 < (postDecision s a i).repairing) :
    dmpRate P s a (repairStep (postDecision s a) i h) =
      (((s i).repairing + a.start i : ℕ) : ℝ) * P.repairRate i := by
  rw [dmpRate_of_ne P a (repairStep_postDecision_ne_self s a i h), dmpOffDiagRate_repairStep,
    postDecision_repairing]

/-- Nonnegativity of off-diagonal DMP transition rates. -/
lemma dmpRate_nonneg_of_ne {N : ℕ} (P : DMPParams N) {s s' : DMPState P.copies}
    (a : FeasibleAction s) (h : s' ≠ s) : 0 ≤ dmpRate P s a s' := by
  rw [dmpRate_of_ne P a h]
  exact dmpOffDiagRate_nonneg P (postDecision s a) s'

/-- Every row of `dmpRate P s a` sums to `0`. -/
lemma sum_dmpRate {N : ℕ} (P : DMPParams N) (s : DMPState P.copies) (a : FeasibleAction s) :
    ∑ s' : DMPState P.copies, dmpRate P s a s' = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), dmpRate_self]
  have herase :
      ∑ s' ∈ Finset.univ.erase s, dmpRate P s a s' =
        ∑ s' : DMPState P.copies, dmpOffDiagRate P (postDecision s a) s' := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
      dmpOffDiagRate_postDecision_self, zero_add]
    refine Finset.sum_congr rfl fun s' hs' ↦ dmpRate_of_ne P a (Finset.ne_of_mem_erase hs')
  rw [herase, sum_dmpOffDiagRate, neg_add_cancel]

/-- Strictly positive transition rate from `s` under `a` to `s' ≠ s` implies `s'` is either a
single failure or a single repair completion from `s ⊕ a`. -/
lemma eq_failStep_or_repairStep_of_dmpRate_pos {N : ℕ} (P : DMPParams N)
    {s s' : DMPState P.copies} (a : FeasibleAction s) (hne : s' ≠ s)
    (hpos : 0 < dmpRate P s a s') :
    (∃ (i : Fin N) (h : 0 < (postDecision s a i).healthy), s' = failStep (postDecision s a) i h) ∨
    (∃ (i : Fin N) (h : 0 < (postDecision s a i).repairing),
      s' = repairStep (postDecision s a) i h) := by
  rw [dmpRate_of_ne P a hne, dmpOffDiagRate_def] at hpos
  have hex : ∃ i : Fin N,
      0 < (if h : 0 < (postDecision s a i).healthy then
          if s' = failStep (postDecision s a) i h then
            ((postDecision s a i).healthy : ℝ) * P.failRate i
          else 0
        else 0) +
       (if h : 0 < (postDecision s a i).repairing then
          if s' = repairStep (postDecision s a) i h then
            ((postDecision s a i).repairing : ℝ) * P.repairRate i
          else 0
        else 0) := by
    by_contra hall
    push Not at hall
    have hle : ∑ i : Fin N,
        ((if h : 0 < (postDecision s a i).healthy then
            if s' = failStep (postDecision s a) i h then
              ((postDecision s a i).healthy : ℝ) * P.failRate i
            else 0
          else 0) +
         (if h : 0 < (postDecision s a i).repairing then
            if s' = repairStep (postDecision s a) i h then
              ((postDecision s a i).repairing : ℝ) * P.repairRate i
            else 0
          else 0)) ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
    linarith
  obtain ⟨i, hi⟩ := hex
  by_cases h1 : 0 < (if h : 0 < (postDecision s a i).healthy then
      if s' = failStep (postDecision s a) i h then
        ((postDecision s a i).healthy : ℝ) * P.failRate i
      else 0
    else 0)
  · split_ifs at h1 with h heq
    · exact Or.inl ⟨i, h, heq⟩
    · exact absurd h1 (lt_irrefl 0)
    · exact absurd h1 (lt_irrefl 0)
  · have h2 : 0 < (if h : 0 < (postDecision s a i).repairing then
        if s' = repairStep (postDecision s a) i h then
          ((postDecision s a i).repairing : ℝ) * P.repairRate i
        else 0
      else 0) := by linarith
    split_ifs at h2 with h heq
    · exact Or.inr ⟨i, h, heq⟩
    · exact absurd h2 (lt_irrefl 0)
    · exact absurd h2 (lt_irrefl 0)

/-! ### 2. Markov Generator, Uniformized Chain, and Kernel -/

/-- Generator matrix `Q_μ` induced by a deterministic stationary policy `μ`. -/
def dmpGenerator {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies) :
    Matrix (DMPState P.copies) (DMPState P.copies) ℝ :=
  Matrix.of fun s s' ↦ dmpRate P s (μ s) s'

/-- Definitional equality for `dmpGenerator`. -/
lemma dmpGenerator_def {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies) :
    dmpGenerator P μ = Matrix.of fun s s' ↦ dmpRate P s (μ s) s' := by
  dsimp only [dmpGenerator]

@[simp] lemma dmpGenerator_apply {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies)
    (s s' : DMPState P.copies) :
    dmpGenerator P μ s s' = dmpRate P s (μ s) s' := by
  rw [dmpGenerator_def, Matrix.of_apply]

/-- Every deterministic stationary policy induces a genuine continuous-time Markov generator. -/
theorem isMarkovGenerator_dmpGenerator {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies) :
    (dmpGenerator P μ).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff]
  refine ⟨fun s s' hne ↦ dmpRate_nonneg_of_ne P (μ s) hne.symm, fun s ↦ sum_dmpRate P s (μ s)⟩

/-- Policy-independent strict upper bound on departure rates used for uniformization:
`\Lambda = 1 + \sum_i M_i (\alpha_i + \tau_i) > 0`. -/
def dmpUniformizationRate {N : ℕ} (P : DMPParams N) : ℝ :=
  1 + ∑ i : Fin N, (P.copies i : ℝ) * (P.failRate i + P.repairRate i)

/-- Definitional equality for `dmpUniformizationRate`. -/
lemma dmpUniformizationRate_def {N : ℕ} (P : DMPParams N) :
    dmpUniformizationRate P =
      1 + ∑ i : Fin N, (P.copies i : ℝ) * (P.failRate i + P.repairRate i) := by
  dsimp only [dmpUniformizationRate]

/-- The uniformization rate is strictly positive. -/
lemma dmpUniformizationRate_pos {N : ℕ} (P : DMPParams N) :
    0 < dmpUniformizationRate P := by
  rw [dmpUniformizationRate_def]
  have hsum : 0 ≤ ∑ i : Fin N, (P.copies i : ℝ) * (P.failRate i + P.repairRate i) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt (add_pos (P.failRate_pos i) (P.repairRate_pos i)))
  linarith

/-- Every state's departure rate under any policy `μ` is strictly less than
`dmpUniformizationRate P`. -/
lemma departureRate_dmpGenerator_lt {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies)
    (s : DMPState P.copies) :
    Matrix.departureRate (dmpGenerator P μ) s < dmpUniformizationRate P := by
  rw [(isMarkovGenerator_dmpGenerator P μ).departureRate_eq_neg_diag s,
    dmpGenerator_apply, dmpRate_self, neg_neg, dmpTotalExitRate_def, dmpUniformizationRate_def]
  have hsum :
      ∑ i : Fin N, (((postDecision s (μ s) i).healthy : ℝ) * P.failRate i +
          ((postDecision s (μ s) i).repairing : ℝ) * P.repairRate i) ≤
        ∑ i : Fin N, (P.copies i : ℝ) * (P.failRate i + P.repairRate i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hh : ((postDecision s (μ s) i).healthy : ℝ) ≤ (P.copies i : ℝ) :=
      Nat.cast_le.mpr (CompState.healthy_le _)
    have hr : ((postDecision s (μ s) i).repairing : ℝ) ≤ (P.copies i : ℝ) :=
      Nat.cast_le.mpr (CompState.repairing_le _)
    have h1 := mul_le_mul_of_nonneg_right hh (le_of_lt (P.failRate_pos i))
    have h2 := mul_le_mul_of_nonneg_right hr (le_of_lt (P.repairRate_pos i))
    linarith
  linarith

/-- Uniformized discrete-time Markov transition matrix `P_μ = I + \Lambda^{-1} Q_μ`. -/
noncomputable def dmpUniformized {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies) :
    Matrix (DMPState P.copies) (DMPState P.copies) ℝ :=
  Matrix.uniformizedChain (dmpGenerator P μ) (dmpUniformizationRate P)

/-- Definitional equality for `dmpUniformized`. -/
lemma dmpUniformized_def {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies) :
    dmpUniformized P μ = Matrix.uniformizedChain (dmpGenerator P μ) (dmpUniformizationRate P) := by
  dsimp only [dmpUniformized]

/-- Every deterministic stationary policy yields a valid row-stochastic uniformized matrix. -/
theorem isStochasticMatrix_dmpUniformized {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies) :
    ProbabilityTheory.IsStochasticMatrix (dmpUniformized P μ) :=
  Matrix.isStochasticMatrix_uniformizedChain (isMarkovGenerator_dmpGenerator P μ)
    (dmpUniformizationRate_pos P)
    (fun s ↦ le_of_lt (departureRate_dmpGenerator_lt P μ s))

/-- Every diagonal entry of the uniformized transition matrix is strictly positive. -/
lemma dmpUniformized_diag_pos {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies)
    (s : DMPState P.copies) :
    0 < dmpUniformized P μ s s := by
  rw [dmpUniformized_def, Matrix.uniformizedChain_diag]
  have hdep := (isMarkovGenerator_dmpGenerator P μ).diag_eq_neg_departureRate s
  have hlt := departureRate_dmpGenerator_lt P μ s
  have hΛ := dmpUniformizationRate_pos P
  rw [hdep, mul_neg]
  have hdiv : Matrix.departureRate (dmpGenerator P μ) s / dmpUniformizationRate P < 1 :=
    (div_lt_one hΛ).mpr hlt
  rw [div_eq_inv_mul] at hdiv
  linarith

/-- Off-diagonal entries of `dmpUniformized P μ` equal `\Lambda^{-1} q(s, \mu(s), s')`. -/
lemma dmpUniformized_of_ne {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies)
    {s s' : DMPState P.copies} (hne : s ≠ s') :
    dmpUniformized P μ s s' = (dmpUniformizationRate P)⁻¹ * dmpRate P s (μ s) s' := by
  rw [dmpUniformized_def, Matrix.uniformizedChain_of_ne _ _ hne, dmpGenerator_apply]

/-- Canonical Markov kernel associated with the uniformized chain of policy `μ`. -/
noncomputable def dmpKernel {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies) :
    ProbabilityTheory.Kernel (DMPState P.copies) (DMPState P.copies) :=
  Matrix.rowStochastic.toKernel
    (ProbabilityTheory.IsStochasticMatrix.toRowStochastic (isStochasticMatrix_dmpUniformized P μ))

/-- Definitional equality for `dmpKernel`. -/
lemma dmpKernel_def {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies) :
    dmpKernel P μ =
      Matrix.rowStochastic.toKernel
        (ProbabilityTheory.IsStochasticMatrix.toRowStochastic
          (isStochasticMatrix_dmpUniformized P μ)) := by
  dsimp only [dmpKernel]

/-- `dmpKernel P μ` is a Markov kernel. -/
instance isMarkovKernel_dmpKernel {N : ℕ} (P : DMPParams N) (μ : DSPolicy P.copies) :
    ProbabilityTheory.IsMarkovKernel (dmpKernel P μ) := by
  rw [dmpKernel_def]
  infer_instance

/-! ### 3. Cost Rates -/

/-- Component utilization cost rate `c^u(s)`: the minimum usage cost `c_i` among types with at
least one healthy copy (`s_{i0} > 0`), or `0` when all components have failed. -/
def usageCostRate {N : ℕ} (P : DMPParams N) (s : DMPState P.copies) : ℝ :=
  let H := Finset.univ.filter fun i : Fin N ↦ 0 < (s i).healthy
  if hH : H.Nonempty then H.inf' hH P.usageCost else 0

/-- Definitional equality for `usageCostRate`. -/
lemma usageCostRate_def {N : ℕ} (P : DMPParams N) (s : DMPState P.copies) :
    usageCostRate P s =
      if hH : (Finset.univ.filter fun i : Fin N ↦ 0 < (s i).healthy).Nonempty then
        (Finset.univ.filter fun i : Fin N ↦ 0 < (s i).healthy).inf' hH P.usageCost
      else 0 := by
  dsimp only [usageCostRate]

/-- Repair cost rate `c^r(s) = \sum_{i=1}^N r_i s_{i1}`. -/
def repairCostRate {N : ℕ} (P : DMPParams N) (s : DMPState P.copies) : ℝ :=
  ∑ i : Fin N, P.repairCost i * ((s i).repairing : ℝ)

/-- Definitional equality for `repairCostRate`. -/
lemma repairCostRate_def {N : ℕ} (P : DMPParams N) (s : DMPState P.copies) :
    repairCostRate P s = ∑ i : Fin N, P.repairCost i * ((s i).repairing : ℝ) := by
  dsimp only [repairCostRate]

/-- Operational cost rate `c^o(s, a) = c^u(s ⊕ a) + c^r(s ⊕ a)` under impulsive action `a`. -/
def opCostRate {N : ℕ} (P : DMPParams N) (s : DMPState P.copies) (a : FeasibleAction s) : ℝ :=
  usageCostRate P (postDecision s a) + repairCostRate P (postDecision s a)

/-- Definitional equality for `opCostRate`. -/
lemma opCostRate_def {N : ℕ} (P : DMPParams N) (s : DMPState P.copies) (a : FeasibleAction s) :
    opCostRate P s a =
      usageCostRate P (postDecision s a) + repairCostRate P (postDecision s a) := by
  dsimp only [opCostRate]

/-- System failure indicator cost rate
`c^f(s, a) = \prod_{i=1}^N \mathbb{I}\{(s \oplus a)_{i0} = 0\}`
(equals `1` if no component is healthy and `0` otherwise). -/
def failCostRate {N : ℕ} (P : DMPParams N) (s : DMPState P.copies) (a : FeasibleAction s) : ℝ :=
  if ∀ i : Fin N, (postDecision s a i).healthy = 0 then 1 else 0

/-- Definitional equality for `failCostRate`. -/
lemma failCostRate_def {N : ℕ} (P : DMPParams N) (s : DMPState P.copies) (a : FeasibleAction s) :
    failCostRate P s a = if ∀ i : Fin N, (postDecision s a i).healthy = 0 then 1 else 0 := by
  dsimp only [failCostRate]

/-- `failCostRate` agrees with the indicator product `\prod_i \mathbb{I}\{s_{i0} = 0\}` and is
invariant under impulsive actions. -/
lemma failCostRate_eq_prod {N : ℕ} (P : DMPParams N) (s : DMPState P.copies)
    (a : FeasibleAction s) :
    failCostRate P s a = ∏ i : Fin N, (if (s i).healthy = 0 then (1 : ℝ) else 0) := by
  rw [failCostRate_def]
  simp only [postDecision_healthy]
  by_cases h : ∀ i : Fin N, (s i).healthy = 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

/-- Penalty-scalarized cost rate `c^o(s, a) + p c^f(s, a)` for `p`-DMP and `p`-IDDMP. -/
def pCostRate {N : ℕ} (P : DMPParams N) (p : ℝ) (s : DMPState P.copies)
    (a : FeasibleAction s) : ℝ :=
  opCostRate P s a + p * failCostRate P s a

/-- Definitional equality for `pCostRate`. -/
lemma pCostRate_def {N : ℕ} (P : DMPParams N) (p : ℝ) (s : DMPState P.copies)
    (a : FeasibleAction s) :
    pCostRate P p s a = opCostRate P s a + p * failCostRate P s a := by
  dsimp only [pCostRate]

end Papers.arxiv_2504_12944
