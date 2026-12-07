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

public import PaperLib.Optimization.Multiobjective.Basic
public import Papers.arxiv_2504_12944.DOP

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Probability Chain Exact MILP Linearization (`ε`-`δ`-DOP-PC) and `6-20` Benchmark

This module formalizes the probability-chain MILP linearization (`ε`-`δ`-DOP-PC) of `ε`-`δ`-DOP,
proves exact objective equivalence, global optimality equivalence, and exact attainment of the
canonical probability-chain formulas (`y = canonicalProbChainY`, `z = canonicalProbChainZ`) at
every optimal solution of `ε`-`δ`-DOP-PC (O'Hanley–Church Proposition 1 adapted to repeated
component slots), and verifies the `6-20` benchmark parameters and mutual non-dominance witness.

## Main declarations

* `Papers.arxiv_2504_12944.dopSlotType`, `Papers.arxiv_2504_12944.dopSlotCopy`,
  `Papers.arxiv_2504_12944.ProbChainSol`, `Papers.arxiv_2504_12944.IsProbChainFeasible`,
  `Papers.arxiv_2504_12944.probChainObj`: probability-chain variables, feasibility, and objective.
* `Papers.arxiv_2504_12944.canonicalProbChainY`,
  `Papers.arxiv_2504_12944.canonicalProbChainZ`,
  `Papers.arxiv_2504_12944.canonicalProbChainSol`,
  `Papers.arxiv_2504_12944.isProbChainFeasible_canonicalProbChainSol`,
  `Papers.arxiv_2504_12944.probChainObj_canonicalProbChainSol`: canonical `(y, z)` embedding.
* `Papers.arxiv_2504_12944.edopObjBin_le_probChainObj_of_isProbChainFeasible`,
  `Papers.arxiv_2504_12944.isMinOn_edopObjBin_iff_isMinOn_probChainObj`,
  `Papers.arxiv_2504_12944.isMinOn_edopObjBin_of_isMinOn_probChainObj`,
  `Papers.arxiv_2504_12944.eq_canonicalProbChain_of_probChainObj_eq`,
  `Papers.arxiv_2504_12944.eq_canonicalProbChain_of_isMinOn`: exact equivalence between
  `ε`-`δ`-DOP and `ε`-`δ`-DOP-PC and uniqueness of `(y, z)` at optimality.
* `Papers.arxiv_2504_12944.instance6_20Base`,
  `Papers.arxiv_2504_12944.instance6_20Knapsack`,
  `Papers.arxiv_2504_12944.instance6_20Repair300`,
  `Papers.arxiv_2504_12944.instance6_20Repair300_mutual_nonDominated`: `6-20` benchmark checks.

## Source correspondence

Corresponds to Section 3.3 (`\label{paper1:methodology:dop}`, Eqs. 16–22), Section 4.2, and
Section 4.3 of `arXiv:2504.12944v2`
(`main_short.tex`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2504_12944

/-! ### 1. Flattened Copy-Slot Indexing and Probability Chain MILP -/

/-- Component-type index `i(t)` of the `t`-th copy slot in lexicographic order. -/
def dopSlotType {N : ℕ} (M : Fin N → ℕ) (t : Fin (∑ i, M i)) : Fin N :=
  (finSigmaFinEquiv.symm t).1

/-- Copy index `j(t)` of the `t`-th copy slot in lexicographic order. -/
def dopSlotCopy {N : ℕ} (M : Fin N → ℕ) (t : Fin (∑ i, M i)) :
    Fin (M (dopSlotType M t)) :=
  (finSigmaFinEquiv.symm t).2

@[simp] lemma dopSlotType_finSigmaFinEquiv {N : ℕ} (M : Fin N → ℕ)
    (p : (i : Fin N) × Fin (M i)) :
    dopSlotType M (finSigmaFinEquiv p) = p.1 := by
  simp [dopSlotType]

private lemma sum_castLE_split {N : ℕ} (M : Fin N → ℕ) {a b : Fin N} (hab : a < b) :
    (∑ i : Fin b, M (Fin.castLE b.isLt.le i)) =
      (∑ i : Fin a, M (Fin.castLE a.isLt.le i)) + M a +
        ∑ i ∈ Finset.univ.filter (fun k : Fin b ↦ a.val < k.val),
          M (Fin.castLE b.isLt.le i) := by
  have habv : a.val < b.val := hab
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨a.val, habv⟩ : Fin b))]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase (⟨a.val, habv⟩ : Fin b))
    (fun k : Fin b ↦ k.val < a.val)]
  have hlow :
      (∑ i ∈ Finset.filter (fun k : Fin b ↦ k.val < a.val)
        (Finset.univ.erase (⟨a.val, habv⟩ : Fin b)), M (Fin.castLE b.isLt.le i)) =
      ∑ i : Fin a, M (Fin.castLE a.isLt.le i) := by
    refine Finset.sum_bij (fun k hk ↦ ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro k₁ _ k₂ _ heq
      exact Fin.ext (Fin.mk.inj heq)
    · intro i _
      refine ⟨⟨i.val, lt_trans i.isLt habv⟩, ?_, rfl⟩
      simp [Fin.ext_iff, ne_of_lt i.isLt, i.isLt]
    · intro _ _
      congr 1
  have hhigh :
      Finset.filter (fun k : Fin b ↦ ¬ k.val < a.val)
        (Finset.univ.erase (⟨a.val, habv⟩ : Fin b)) =
        Finset.filter (fun k : Fin b ↦ a.val < k.val) Finset.univ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
      ne_eq, Fin.ext_iff]
    omega
  have hmid : M (Fin.castLE b.isLt.le ⟨a.val, habv⟩) = M a := by congr 1
  rw [hlow, hhigh, hmid]
  ring

private lemma finSigmaFinEquiv_lt_iff {N : ℕ} {M : Fin N → ℕ}
    (p q : (i : Fin N) × Fin (M i)) :
    finSigmaFinEquiv p < finSigmaFinEquiv q ↔
      p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2.val < q.2.val) := by
  rw [Fin.lt_def, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
  · refine iff_of_true ?_ (Or.inl hlt)
    have hp2 := p.2.isLt
    rw [sum_castLE_split M hlt]
    omega
  · rcases p with ⟨i, jp⟩
    rcases q with ⟨i', jq⟩
    dsimp only at heq
    subst heq
    simp only [lt_self_iff_false, true_and, false_or]
    omega
  · refine iff_of_false ?_ ?_
    · have hq2 := q.2.isLt
      rw [sum_castLE_split M hgt]
      omega
    · rintro (h1 | ⟨h1, _⟩)
      · exact lt_asymm hgt h1
      · exact ne_of_gt hgt h1

/-- Monotonicity of `dopSlotType M` with respect to the flattened slot order. -/
lemma monotone_dopSlotType {N : ℕ} (M : Fin N → ℕ) : Monotone (dopSlotType M) := by
  intro t₁ t₂ ht
  by_contra hnot
  have hlt : dopSlotType M t₂ < dopSlotType M t₁ := lt_of_not_ge hnot
  have hfl : t₂ < t₁ := by
    simpa only [Equiv.apply_symm_apply] using
      (finSigmaFinEquiv_lt_iff (finSigmaFinEquiv.symm t₂) (finSigmaFinEquiv.symm t₁)).mpr
        (Or.inl hlt)
  exact not_lt_of_ge ht hfl

/-- Candidate solution `(x, y, z)` of the probability-chain MILP `ε`-`δ`-DOP-PC. -/
structure ProbChainSol {N : ℕ} (M : Fin N → ℕ) where
  /-- Binary installation decisions `x_{ij}`. -/
  x : (i : Fin N) → Fin (M i) → Bool
  /-- Continuous active-usage probability variables `y_{ij}` indexed by flattened copy slots. -/
  y : Fin (∑ i, M i) → ℝ
  /-- Continuous cumulative-failure probability variables `z_{ij}` indexed by flattened slots. -/
  z : Fin (∑ i, M i) → ℝ

/-- Feasibility predicate for the probability-chain MILP `ε`-`δ`-DOP-PC. -/
def IsProbChainFeasible {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (ε : ℝ) (sol : ProbChainSol P.copies) : Prop :=
  IsDOPSymmetryBroken sol.x ∧
  kc.Satisfies (dopCopyCount sol.x) ∧
  (∑ i : Fin N, ∑ j : Fin (P.copies i),
    Real.log (fullyActiveFailProb P i) * (if sol.x i j then (1 : ℝ) else 0)) ≤ ε ∧
  (∀ t : Fin (∑ i, P.copies i), 0 ≤ sol.y t) ∧
  (∀ t : Fin (∑ i, P.copies i), 0 ≤ sol.z t) ∧
  (∀ h0 : 0 < ∑ i, P.copies i, sol.y ⟨0, h0⟩ + sol.z ⟨0, h0⟩ = 1) ∧
  (∀ (k : ℕ) (hk : k + 1 < ∑ i, P.copies i),
    sol.y ⟨k + 1, hk⟩ + sol.z ⟨k + 1, hk⟩ = sol.z ⟨k, Nat.lt_of_succ_lt hk⟩) ∧
  (∀ t : Fin (∑ i, P.copies i),
    sol.y t ≤
      fullyActiveProb P (dopSlotType P.copies t) *
        (if sol.x (dopSlotType P.copies t) (dopSlotCopy P.copies t) then (1 : ℝ) else 0)) ∧
  (∀ (k : ℕ) (hk : k + 1 < ∑ i, P.copies i),
    sol.y ⟨k + 1, hk⟩ ≤
      fullyActiveProb P (dopSlotType P.copies ⟨k + 1, hk⟩) *
        sol.z ⟨k, Nat.lt_of_succ_lt hk⟩)

/-- Definitional equality for `IsProbChainFeasible`. -/
lemma isProbChainFeasible_def {N K : ℕ} (P : DMPParams N) (kc : KnapsackConstraint K N)
    (ε : ℝ) (sol : ProbChainSol P.copies) :
    IsProbChainFeasible P kc ε sol =
      (IsDOPSymmetryBroken sol.x ∧
      kc.Satisfies (dopCopyCount sol.x) ∧
      (∑ i : Fin N, ∑ j : Fin (P.copies i),
        Real.log (fullyActiveFailProb P i) * (if sol.x i j then (1 : ℝ) else 0)) ≤ ε ∧
      (∀ t : Fin (∑ i, P.copies i), 0 ≤ sol.y t) ∧
      (∀ t : Fin (∑ i, P.copies i), 0 ≤ sol.z t) ∧
      (∀ h0 : 0 < ∑ i, P.copies i, sol.y ⟨0, h0⟩ + sol.z ⟨0, h0⟩ = 1) ∧
      (∀ (k : ℕ) (hk : k + 1 < ∑ i, P.copies i),
        sol.y ⟨k + 1, hk⟩ + sol.z ⟨k + 1, hk⟩ = sol.z ⟨k, Nat.lt_of_succ_lt hk⟩) ∧
      (∀ t : Fin (∑ i, P.copies i),
        sol.y t ≤
          fullyActiveProb P (dopSlotType P.copies t) *
            (if sol.x (dopSlotType P.copies t) (dopSlotCopy P.copies t) then (1 : ℝ) else 0)) ∧
      (∀ (k : ℕ) (hk : k + 1 < ∑ i, P.copies i),
        sol.y ⟨k + 1, hk⟩ ≤
          fullyActiveProb P (dopSlotType P.copies ⟨k + 1, hk⟩) *
            sol.z ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
  rfl

/-- Every feasible probability-chain solution has an `ε`-`δ`-DOP-feasible binary design `sol.x`. -/
theorem isEDOPBinFeasible_of_isProbChainFeasible {N K : ℕ} {P : DMPParams N}
    {kc : KnapsackConstraint K N} {ε : ℝ} {sol : ProbChainSol P.copies}
    (hfeas : IsProbChainFeasible P kc ε sol) :
    IsEDOPBinFeasible P kc ε sol.x := by
  rw [isProbChainFeasible_def] at hfeas
  rw [isEDOPBinFeasible_iff, ← dopLogFailBin_eq_fdopObj P sol.x]
  exact ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1⟩

/-- Linear objective of `ε`-`δ`-DOP-PC. -/
noncomputable def probChainObj {N : ℕ} (P : DMPParams N) (δ : ℝ)
    (sol : ProbChainSol P.copies) : ℝ :=
  (∑ t : Fin (∑ i, P.copies i),
    (P.repairCost (dopSlotType P.copies t) *
        fullyActiveFailProb P (dopSlotType P.copies t) *
        binVal (sol.x (dopSlotType P.copies t) (dopSlotCopy P.copies t)) +
      P.usageCost (dopSlotType P.copies t) * sol.y t)) +
  (1 + δ) * dopLastUsageCost P *
    (if hL : 0 < ∑ i, P.copies i then
      sol.z ⟨(∑ i, P.copies i) - 1, Nat.sub_lt hL Nat.zero_lt_one⟩
    else 1)

/-- Definitional equality for `probChainObj`. -/
lemma probChainObj_def {N : ℕ} (P : DMPParams N) (δ : ℝ)
    (sol : ProbChainSol P.copies) :
    probChainObj P δ sol =
      (∑ t : Fin (∑ i, P.copies i),
        (P.repairCost (dopSlotType P.copies t) *
            fullyActiveFailProb P (dopSlotType P.copies t) *
            binVal (sol.x (dopSlotType P.copies t) (dopSlotCopy P.copies t)) +
          P.usageCost (dopSlotType P.copies t) * sol.y t)) +
      (1 + δ) * dopLastUsageCost P *
        (if hL : 0 < ∑ i, P.copies i then
          sol.z ⟨(∑ i, P.copies i) - 1, Nat.sub_lt hL Nat.zero_lt_one⟩
        else 1) := by
  rfl

private noncomputable def slotHealthyProb {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) (t : Fin (∑ i, P.copies i)) : ℝ :=
  fullyActiveProb P (dopSlotType P.copies t) *
    binVal (x (dopSlotType P.copies t) (dopSlotCopy P.copies t))

private lemma slotHealthyProb_nonneg {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) (t : Fin (∑ i, P.copies i)) :
    0 ≤ slotHealthyProb P x t :=
  mul_nonneg (le_of_lt (fullyActiveProb_pos P _)) (binVal_nonneg _)

private lemma slotHealthyProb_le_prob {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) (t : Fin (∑ i, P.copies i)) :
    slotHealthyProb P x t ≤ fullyActiveProb P (dopSlotType P.copies t) :=
  mul_le_of_le_one_right (le_of_lt (fullyActiveProb_pos P _)) (binVal_le_one _)

private lemma one_sub_slotHealthyProb_nonneg {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) (t : Fin (∑ i, P.copies i)) :
    0 ≤ 1 - slotHealthyProb P x t := by
  linarith [slotHealthyProb_le_prob P x t, fullyActiveProb_lt_one P (dopSlotType P.copies t)]

private lemma one_sub_slotHealthyProb_le_one {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) (t : Fin (∑ i, P.copies i)) :
    1 - slotHealthyProb P x t ≤ 1 := by
  linarith [slotHealthyProb_nonneg P x t]

/-! ### 2. Canonical Probability-Chain Embedding and Exact Optimality Equivalence -/

/-- Canonical probability-chain usage vector `y^*(x)` associated with a binary design `x`. -/
noncomputable def canonicalProbChainY {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) (t : Fin (∑ i, P.copies i)) : ℝ :=
  (∏ s ∈ Finset.univ.filter (· < t), (1 - slotHealthyProb P x s)) * slotHealthyProb P x t

/-- Canonical probability-chain cumulative-failure vector `z^*(x)` associated with `x`. -/
noncomputable def canonicalProbChainZ {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) (t : Fin (∑ i, P.copies i)) : ℝ :=
  ∏ s ∈ Finset.univ.filter (· ≤ t), (1 - slotHealthyProb P x s)

/-- Canonical probability-chain solution `(x, y^*(x), z^*(x))` associated with `x`. -/
noncomputable def canonicalProbChainSol {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) : ProbChainSol P.copies :=
  ⟨x, canonicalProbChainY P x, canonicalProbChainZ P x⟩

/-- Definitional equality for `canonicalProbChainY`. -/
lemma canonicalProbChainY_def {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) (t : Fin (∑ i, P.copies i)) :
    canonicalProbChainY P x t =
      (∏ s ∈ Finset.univ.filter (· < t),
        (1 - fullyActiveProb P (dopSlotType P.copies s) *
          binVal (x (dopSlotType P.copies s) (dopSlotCopy P.copies s)))) *
        (fullyActiveProb P (dopSlotType P.copies t) *
          binVal (x (dopSlotType P.copies t) (dopSlotCopy P.copies t))) := by
  rfl

/-- Definitional equality for `canonicalProbChainZ`. -/
lemma canonicalProbChainZ_def {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) (t : Fin (∑ i, P.copies i)) :
    canonicalProbChainZ P x t =
      ∏ s ∈ Finset.univ.filter (· ≤ t),
        (1 - fullyActiveProb P (dopSlotType P.copies s) *
          binVal (x (dopSlotType P.copies s) (dopSlotCopy P.copies s))) := by
  rfl

private lemma slotHealthyProb_finSigmaFinEquiv {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) (p : (i : Fin N) × Fin (P.copies i)) :
    slotHealthyProb P x (finSigmaFinEquiv p) =
      fullyActiveProb P p.1 * binVal (x p.1 p.2) := by
  dsimp only [slotHealthyProb, dopSlotType, dopSlotCopy]
  rw [Equiv.symm_apply_apply]

/-- Two-index formula for `canonicalProbChainY` at `(i, j)`. -/
theorem canonicalProbChainY_finSigmaFinEquiv {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) (i : Fin N) (j : Fin (P.copies i)) :
    canonicalProbChainY P x (finSigmaFinEquiv ⟨i, j⟩) =
      (∏ k ∈ Finset.univ.filter (· < i),
        ∏ l : Fin (P.copies k), (1 - fullyActiveProb P k * binVal (x k l))) *
      (∏ l ∈ Finset.univ.filter (· < j), (1 - fullyActiveProb P i * binVal (x i l))) *
      (fullyActiveProb P i * binVal (x i j)) := by
  dsimp only [canonicalProbChainY]
  rw [slotHealthyProb_finSigmaFinEquiv]
  congr 1
  have hbij :
      (∏ s ∈ Finset.univ.filter (· < finSigmaFinEquiv ⟨i, j⟩),
        (1 - slotHealthyProb P x s)) =
      ∏ p ∈ Finset.univ.filter
          (fun p : (k : Fin N) × Fin (P.copies k) ↦ p.1 < i ∨ (p.1 = i ∧ p.2.val < j.val)),
        (1 - fullyActiveProb P p.1 * binVal (x p.1 p.2)) := by
    refine Finset.prod_bij (fun s _ ↦ finSigmaFinEquiv.symm s) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      have hlt : finSigmaFinEquiv (finSigmaFinEquiv.symm s) < finSigmaFinEquiv ⟨i, j⟩ := by
        simpa using hs
      exact (finSigmaFinEquiv_lt_iff _ ⟨i, j⟩).mp hlt
    · intro s₁ _ s₂ _ heq
      exact finSigmaFinEquiv.symm.injective heq
    · intro p hp
      refine ⟨finSigmaFinEquiv p, ?_, Equiv.symm_apply_apply _ _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact (finSigmaFinEquiv_lt_iff p ⟨i, j⟩).mpr hp
    · intro s _
      rw [← slotHealthyProb_finSigmaFinEquiv P x (finSigmaFinEquiv.symm s),
        Equiv.apply_symm_apply]
  rw [hbij, ← Finset.prod_filter_mul_prod_filter_not _ (fun p ↦ p.1 < i)]
  congr 1
  · have h1 :
        Finset.filter (fun p : (k : Fin N) × Fin (P.copies k) ↦ p.1 < i)
          (Finset.filter
            (fun p : (k : Fin N) × Fin (P.copies k) ↦ p.1 < i ∨ (p.1 = i ∧ p.2.val < j.val))
            Finset.univ) =
        (Finset.univ.filter (· < i)).sigma (fun _ ↦ Finset.univ) := by
      ext ⟨k, l⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma, and_true]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inl h, h⟩⟩
    rw [h1, Finset.prod_sigma]
  · symm
    refine Finset.prod_bij (fun l _ ↦ (⟨i, l⟩ : (k : Fin N) × Fin (P.copies k))) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hl ⊢
      exact ⟨Or.inr hl, lt_irrefl _⟩
    · intro l₁ _ l₂ _ heq
      exact eq_of_heq (Sigma.mk.inj heq).2
    · intro ⟨k, l⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨(hlt | ⟨rfl, hlj⟩), hnlt⟩
      · exact absurd hlt hnlt
      · exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlj⟩, rfl⟩
    · intro _ _
      rfl

private lemma canonicalProbChainZ_eq_prev_mul {N : ℕ} (P : DMPParams N)
    (x : (i : Fin N) → Fin (P.copies i) → Bool)
    (k : ℕ) (hk : k + 1 < ∑ i, P.copies i) :
    canonicalProbChainZ P x ⟨k + 1, hk⟩ =
      canonicalProbChainZ P x ⟨k, Nat.lt_of_succ_lt hk⟩ *
        (1 - slotHealthyProb P x ⟨k + 1, hk⟩) ∧
    canonicalProbChainY P x ⟨k + 1, hk⟩ =
      canonicalProbChainZ P x ⟨k, Nat.lt_of_succ_lt hk⟩ *
        slotHealthyProb P x ⟨k + 1, hk⟩ := by
  dsimp only [canonicalProbChainZ, canonicalProbChainY]
  have hlt_eq :
      Finset.univ.filter (fun s : Fin (∑ i, P.copies i) ↦ s < ⟨k + 1, hk⟩) =
        Finset.univ.filter (fun s : Fin (∑ i, P.copies i) ↦ s ≤ ⟨k, Nat.lt_of_succ_lt hk⟩) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
    omega
  have hle_eq :
      Finset.univ.filter (fun s : Fin (∑ i, P.copies i) ↦ s ≤ ⟨k + 1, hk⟩) =
        insert (⟨k + 1, hk⟩ : Fin (∑ i, P.copies i))
          (Finset.univ.filter
            (fun s : Fin (∑ i, P.copies i) ↦ s ≤ ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_def, Fin.ext_iff]
    omega
  have hnotmem :
      (⟨k + 1, hk⟩ : Fin (∑ i, P.copies i)) ∉
        Finset.univ.filter (fun s : Fin (∑ i, P.copies i) ↦ s ≤ ⟨k, Nat.lt_of_succ_lt hk⟩) := by
    simp [Fin.le_def]
  rw [hle_eq, Finset.prod_insert hnotmem, hlt_eq]
  exact ⟨mul_comm _ _, rfl⟩

/-- Whenever a binary design `x` satisfies the DOP symmetry-breaking, knapsack, and `ε` log-failure
constraints, `canonicalProbChainSol P x` is feasible for `ε`-`δ`-DOP-PC. -/
theorem isProbChainFeasible_canonicalProbChainSol {N K : ℕ} (P : DMPParams N)
    (kc : KnapsackConstraint K N) (ε : ℝ)
    {x : (i : Fin N) → Fin (P.copies i) → Bool}
    (hfeas : IsEDOPBinFeasible P kc ε x) :
    IsProbChainFeasible P kc ε (canonicalProbChainSol P x) := by
  rw [isEDOPBinFeasible_iff, ← dopLogFailBin_eq_fdopObj P x] at hfeas
  rcases hfeas with ⟨hsym, hkc, hε⟩
  rw [isProbChainFeasible_def]
  refine ⟨hsym, hkc, hε, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    dsimp only [canonicalProbChainSol, canonicalProbChainY]
    exact mul_nonneg (Finset.prod_nonneg fun s _ ↦ one_sub_slotHealthyProb_nonneg P x s)
      (slotHealthyProb_nonneg P x t)
  · intro t
    dsimp only [canonicalProbChainSol, canonicalProbChainZ]
    exact Finset.prod_nonneg fun s _ ↦ one_sub_slotHealthyProb_nonneg P x s
  · intro h0
    dsimp only [canonicalProbChainSol, canonicalProbChainY, canonicalProbChainZ]
    have hlt0 : Finset.univ.filter (fun s : Fin (∑ i, P.copies i) ↦ s < ⟨0, h0⟩) = ∅ := by
      ext s
      simp [Fin.lt_def]
    have hle0 : Finset.univ.filter (fun s : Fin (∑ i, P.copies i) ↦ s ≤ ⟨0, h0⟩) =
        {⟨0, h0⟩} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_def, Fin.ext_iff]
      omega
    rw [hlt0, hle0, Finset.prod_empty, one_mul, Finset.prod_singleton]
    ring
  · intro k hk
    dsimp only [canonicalProbChainSol]
    obtain ⟨hz, hy⟩ := canonicalProbChainZ_eq_prev_mul P x k hk
    rw [hy, hz]
    ring
  · intro t
    dsimp only [canonicalProbChainSol, canonicalProbChainY]
    have hprod_le : (∏ s ∈ Finset.univ.filter (· < t), (1 - slotHealthyProb P x s)) ≤ 1 :=
      Finset.prod_le_one₀ (fun s _ ↦ one_sub_slotHealthyProb_nonneg P x s)
        (fun s _ ↦ one_sub_slotHealthyProb_le_one P x s)
    calc
      (∏ s ∈ Finset.univ.filter (· < t), (1 - slotHealthyProb P x s)) * slotHealthyProb P x t
        ≤ 1 * slotHealthyProb P x t :=
          mul_le_mul_of_nonneg_right hprod_le (slotHealthyProb_nonneg P x t)
      _ = fullyActiveProb P (dopSlotType P.copies t) *
            (if x (dopSlotType P.copies t) (dopSlotCopy P.copies t) then (1 : ℝ) else 0) := by
          rw [one_mul]
          dsimp only [slotHealthyProb]
          rw [binVal_def]
  · intro k hk
    dsimp only [canonicalProbChainSol]
    obtain ⟨_, hy⟩ := canonicalProbChainZ_eq_prev_mul P x k hk
    rw [hy, mul_comm]
    exact mul_le_mul_of_nonneg_right (slotHealthyProb_le_prob P x _)
      (Finset.prod_nonneg fun s _ ↦ one_sub_slotHealthyProb_nonneg P x s)

/-- Evaluated at `canonicalProbChainSol P x`, `probChainObj` equals `edopObjBin P δ x`. -/
theorem probChainObj_canonicalProbChainSol {N : ℕ} (P : DMPParams N) (δ : ℝ)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) :
    probChainObj P δ (canonicalProbChainSol P x) = edopObjBin P δ x := by
  rw [probChainObj_def, edopObjBin_def]
  dsimp only [canonicalProbChainSol]
  congr 1
  · rw [← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma, bodopOpObjBin_def,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have htype : dopSlotType P.copies (finSigmaFinEquiv ⟨i, j⟩) = i :=
      dopSlotType_finSigmaFinEquiv P.copies ⟨i, j⟩
    have hbin :
        binVal (x (dopSlotType P.copies (finSigmaFinEquiv ⟨i, j⟩))
          (dopSlotCopy P.copies (finSigmaFinEquiv ⟨i, j⟩))) = binVal (x i j) := by
      dsimp only [dopSlotType, dopSlotCopy]
      rw [Equiv.symm_apply_apply]
    rw [canonicalProbChainY_finSigmaFinEquiv, hbin, htype]
    ring
  · congr 1
    split_ifs with hL
    · dsimp only [canonicalProbChainZ]
      have hall :
          Finset.univ.filter
            (fun s : Fin (∑ i, P.copies i) ↦
              s ≤ ⟨(∑ i, P.copies i) - 1, Nat.sub_lt hL Nat.zero_lt_one⟩) =
            Finset.univ := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
        have hs := s.isLt
        omega
      rw [hall, ← finSigmaFinEquiv.prod_comp, Fintype.prod_sigma, bodopFailObjBin_def]
      exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by
        rw [slotHealthyProb_finSigmaFinEquiv]
    · have hM0 : ∀ i : Fin N, P.copies i = 0 := by
        have hsum0 : ∑ i : Fin N, P.copies i = 0 := by omega
        exact fun i ↦ (Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_univ i)
      rw [bodopFailObjBin_def]
      symm
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hempty : IsEmpty (Fin (P.copies i)) := by rw [hM0 i]; infer_instance
      exact Fintype.prod_empty _

/-- Every feasible probability-chain solution satisfies `canonicalProbChainZ P sol.x t ≤ sol.z t`
at every slot `t`. -/
theorem canonicalProbChainZ_le_of_isProbChainFeasible {N K : ℕ} {P : DMPParams N}
    {kc : KnapsackConstraint K N} {ε : ℝ} {sol : ProbChainSol P.copies}
    (hfeas : IsProbChainFeasible P kc ε sol) (t : Fin (∑ i, P.copies i)) :
    canonicalProbChainZ P sol.x t ≤ sol.z t := by
  rw [isProbChainFeasible_def] at hfeas
  rcases hfeas with ⟨_, _, _, _, _, hbal0, hbal_succ, hy_le_x, hy_le_z⟩
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero =>
    have hb0 := hbal0 hk
    have hy0 := hy_le_x ⟨0, hk⟩
    dsimp only [canonicalProbChainZ]
    have hle0 : Finset.univ.filter (fun s : Fin (∑ i, P.copies i) ↦ s ≤ ⟨0, hk⟩) =
        {⟨0, hk⟩} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_def, Fin.ext_iff]
      omega
    rw [hle0, Finset.prod_singleton]
    dsimp only [slotHealthyProb]
    rw [binVal_def]
    linarith
  | succ m ih =>
    have hm : m < ∑ i, P.copies i := Nat.lt_of_succ_lt hk
    have hprev := ih hm
    have hbs := hbal_succ m hk
    obtain ⟨hz_step, _⟩ := canonicalProbChainZ_eq_prev_mul P sol.x m hk
    rw [hz_step]
    by_cases hxm :
        sol.x (dopSlotType P.copies ⟨m + 1, hk⟩) (dopSlotCopy P.copies ⟨m + 1, hk⟩) = true
    · have hyz := hy_le_z m hk
      have hsl : slotHealthyProb P sol.x ⟨m + 1, hk⟩ =
          fullyActiveProb P (dopSlotType P.copies ⟨m + 1, hk⟩) := by
        dsimp only [slotHealthyProb]
        simp [hxm]
      rw [hsl]
      have hq_nonneg : 0 ≤ 1 - fullyActiveProb P (dopSlotType P.copies ⟨m + 1, hk⟩) :=
        le_of_lt (by linarith [fullyActiveProb_lt_one P (dopSlotType P.copies ⟨m + 1, hk⟩)])
      have hz_step_le := mul_le_mul_of_nonneg_right hprev hq_nonneg
      linarith
    · have hxf : sol.x (dopSlotType P.copies ⟨m + 1, hk⟩)
          (dopSlotCopy P.copies ⟨m + 1, hk⟩) = false := Bool.eq_false_iff.mpr hxm
      have hyx := hy_le_x ⟨m + 1, hk⟩
      rw [hxf] at hyx
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero] at hyx
      have hsl0 : slotHealthyProb P sol.x ⟨m + 1, hk⟩ = 0 := by
        dsimp only [slotHealthyProb]
        simp [hxf]
      rw [hsl0, sub_zero, mul_one]
      linarith

private lemma abel_chain_nat :
    ∀ (m : ℕ) (c y z : ℕ → ℝ) (cEnd : ℝ),
      y 0 + z 0 = 1 →
      (∀ k < m, y (k + 1) + z (k + 1) = z k) →
      (∑ k ∈ Finset.range (m + 1), c k * y k) + cEnd * z m =
        c 0 + (∑ k ∈ Finset.range m, (c (k + 1) - c k) * z k) + (cEnd - c m) * z m
  | 0, c, y, z, cEnd, h0, _ => by
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.sum_empty, add_zero]
    have hy0 : y 0 = 1 - z 0 := by linarith
    rw [hy0]
    ring
  | m + 1, c, y, z, cEnd, h0, hsucc => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun k ↦ (c (k + 1) - c k) * z k) m]
    have hprev := abel_chain_nat m c y z (c (m + 1)) h0 (fun k hk ↦ hsucc k (by omega))
    have hlast := hsucc m (Nat.lt_succ_self m)
    have hylast : y (m + 1) = z m - z (m + 1) := by linarith
    rw [hylast]
    linarith

private lemma probChainObj_sub_edopObjBin {N K : ℕ} (P : DMPParams N)
    {kc : KnapsackConstraint K N} {δ ε : ℝ} {sol : ProbChainSol P.copies}
    (hfeas : IsProbChainFeasible P kc ε sol) (hL : 0 < ∑ i, P.copies i) :
    let m := (∑ i, P.copies i) - 1
    let hm : m < ∑ i, P.copies i := Nat.sub_lt hL Nat.zero_lt_one
    probChainObj P δ sol - edopObjBin P δ sol.x =
      (∑ k : Fin m,
        (P.usageCost (dopSlotType P.copies ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩) -
          P.usageCost (dopSlotType P.copies ⟨k.val, lt_trans k.isLt hm⟩)) *
          (sol.z ⟨k.val, lt_trans k.isLt hm⟩ -
            canonicalProbChainZ P sol.x ⟨k.val, lt_trans k.isLt hm⟩)) +
      ((1 + δ) * dopLastUsageCost P - P.usageCost (dopSlotType P.copies ⟨m, hm⟩)) *
        (sol.z ⟨m, hm⟩ - canonicalProbChainZ P sol.x ⟨m, hm⟩) := by
  intro m hm
  have hfeas_can : IsProbChainFeasible P kc ε (canonicalProbChainSol P sol.x) :=
    isProbChainFeasible_canonicalProbChainSol P kc ε
      (isEDOPBinFeasible_of_isProbChainFeasible hfeas)
  rw [← probChainObj_canonicalProbChainSol P δ sol.x, probChainObj_def, probChainObj_def]
  dsimp only [canonicalProbChainSol]
  simp only [hL, ↓reduceDIte]
  let cNat : ℕ → ℝ := fun k ↦
    if hk : k < ∑ i, P.copies i then P.usageCost (dopSlotType P.copies ⟨k, hk⟩) else 0
  let ySol : ℕ → ℝ := fun k ↦ if hk : k < ∑ i, P.copies i then sol.y ⟨k, hk⟩ else 0
  let zSol : ℕ → ℝ := fun k ↦ if hk : k < ∑ i, P.copies i then sol.z ⟨k, hk⟩ else 0
  let yCan : ℕ → ℝ := fun k ↦
    if hk : k < ∑ i, P.copies i then canonicalProbChainY P sol.x ⟨k, hk⟩ else 0
  let zCan : ℕ → ℝ := fun k ↦
    if hk : k < ∑ i, P.copies i then canonicalProbChainZ P sol.x ⟨k, hk⟩ else 0
  let cEnd : ℝ := (1 + δ) * dopLastUsageCost P
  have hL_eq : ∑ i, P.copies i = m + 1 := by omega
  have hm_idx : (⟨(∑ i, P.copies i) - 1, Nat.sub_lt hL Nat.zero_lt_one⟩ :
      Fin (∑ i, P.copies i)) = ⟨m, hm⟩ := by
    ext
    rfl
  have hsum_sol :
      (∑ t : Fin (∑ i, P.copies i), P.usageCost (dopSlotType P.copies t) * sol.y t) +
        cEnd * sol.z ⟨(∑ i, P.copies i) - 1, Nat.sub_lt hL Nat.zero_lt_one⟩ =
      (∑ k ∈ Finset.range (m + 1), cNat k * ySol k) + cEnd * zSol m := by
    have hs :
        (∑ t : Fin (∑ i, P.copies i), P.usageCost (dopSlotType P.copies t) * sol.y t) =
          ∑ k ∈ Finset.range (m + 1), cNat k * ySol k := by
      rw [← hL_eq, ← Fin.sum_univ_eq_sum_range (fun k ↦ cNat k * ySol k) (∑ i, P.copies i)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [cNat, ySol, t.isLt]
    rw [hs, hm_idx]
    simp [zSol, hm]
  have hsum_can :
      (∑ t : Fin (∑ i, P.copies i),
        P.usageCost (dopSlotType P.copies t) * canonicalProbChainY P sol.x t) +
        cEnd * canonicalProbChainZ P sol.x
          ⟨(∑ i, P.copies i) - 1, Nat.sub_lt hL Nat.zero_lt_one⟩ =
      (∑ k ∈ Finset.range (m + 1), cNat k * yCan k) + cEnd * zCan m := by
    have hc :
        (∑ t : Fin (∑ i, P.copies i),
          P.usageCost (dopSlotType P.copies t) * canonicalProbChainY P sol.x t) =
            ∑ k ∈ Finset.range (m + 1), cNat k * yCan k := by
      rw [← hL_eq, ← Fin.sum_univ_eq_sum_range (fun k ↦ cNat k * yCan k) (∑ i, P.copies i)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [cNat, yCan, t.isLt]
    rw [hc, hm_idx]
    simp [zCan, hm]
  have hf_sol := hfeas
  have hf_can := hfeas_can
  rw [isProbChainFeasible_def] at hf_sol hf_can
  dsimp only [canonicalProbChainSol] at hf_can
  have habel_sol := abel_chain_nat m cNat ySol zSol cEnd
    (by simp [ySol, zSol, hL, hf_sol.2.2.2.2.2.1 hL])
    (fun k hk ↦ by
      have hk1 : k + 1 < ∑ i, P.copies i := by omega
      have hk0 : k < ∑ i, P.copies i := by omega
      simp [ySol, zSol, hk1, hk0, hf_sol.2.2.2.2.2.2.1 k hk1])
  have habel_can := abel_chain_nat m cNat yCan zCan cEnd
    (by simp [yCan, zCan, hL, hf_can.2.2.2.2.2.1 hL])
    (fun k hk ↦ by
      have hk1 : k + 1 < ∑ i, P.copies i := by omega
      have hk0 : k < ∑ i, P.copies i := by omega
      simp [yCan, zCan, hk1, hk0, hf_can.2.2.2.2.2.2.1 k hk1])
  have hsum_eq1 :
      (∑ t : Fin (∑ i, P.copies i),
        (P.repairCost (dopSlotType P.copies t) *
          fullyActiveFailProb P (dopSlotType P.copies t) *
          binVal (sol.x (dopSlotType P.copies t) (dopSlotCopy P.copies t)) +
          P.usageCost (dopSlotType P.copies t) * sol.y t)) +
        cEnd * sol.z ⟨(∑ i, P.copies i) - 1, Nat.sub_lt hL Nat.zero_lt_one⟩ -
      ((∑ t : Fin (∑ i, P.copies i),
        (P.repairCost (dopSlotType P.copies t) *
          fullyActiveFailProb P (dopSlotType P.copies t) *
          binVal (sol.x (dopSlotType P.copies t) (dopSlotCopy P.copies t)) +
          P.usageCost (dopSlotType P.copies t) * canonicalProbChainY P sol.x t)) +
        cEnd * canonicalProbChainZ P sol.x
          ⟨(∑ i, P.copies i) - 1, Nat.sub_lt hL Nat.zero_lt_one⟩) =
      ((∑ t : Fin (∑ i, P.copies i), P.usageCost (dopSlotType P.copies t) * sol.y t) +
        cEnd * sol.z ⟨(∑ i, P.copies i) - 1, Nat.sub_lt hL Nat.zero_lt_one⟩) -
      ((∑ t : Fin (∑ i, P.copies i),
        P.usageCost (dopSlotType P.copies t) * canonicalProbChainY P sol.x t) +
        cEnd * canonicalProbChainZ P sol.x
          ⟨(∑ i, P.copies i) - 1, Nat.sub_lt hL Nat.zero_lt_one⟩) := by
    simp_rw [Finset.sum_add_distrib]
    ring
  rw [show ((∑ t : Fin (∑ i, P.copies i),
      (P.repairCost (dopSlotType P.copies t) *
        fullyActiveFailProb P (dopSlotType P.copies t) *
        binVal (sol.x (dopSlotType P.copies t) (dopSlotCopy P.copies t)) +
        P.usageCost (dopSlotType P.copies t) * sol.y t)) +
      (1 + δ) * dopLastUsageCost P *
        sol.z ⟨(∑ i, P.copies i) - 1, Nat.sub_lt hL Nat.zero_lt_one⟩) -
    ((∑ t : Fin (∑ i, P.copies i),
      (P.repairCost (dopSlotType P.copies t) *
        fullyActiveFailProb P (dopSlotType P.copies t) *
        binVal (sol.x (dopSlotType P.copies t) (dopSlotCopy P.copies t)) +
        P.usageCost (dopSlotType P.copies t) * canonicalProbChainY P sol.x t)) +
      (1 + δ) * dopLastUsageCost P * canonicalProbChainZ P sol.x
        ⟨(∑ i, P.copies i) - 1, Nat.sub_lt hL Nat.zero_lt_one⟩) =
    (∑ t : Fin (∑ i, P.copies i), P.usageCost (dopSlotType P.copies t) * sol.y t) +
      cEnd * sol.z ⟨(∑ i, P.copies i) - 1, Nat.sub_lt hL Nat.zero_lt_one⟩ -
    ((∑ t : Fin (∑ i, P.copies i),
      P.usageCost (dopSlotType P.copies t) * canonicalProbChainY P sol.x t) +
      cEnd * canonicalProbChainZ P sol.x
        ⟨(∑ i, P.copies i) - 1, Nat.sub_lt hL Nat.zero_lt_one⟩) from hsum_eq1]
  rw [hsum_sol, hsum_can, habel_sol, habel_can]
  dsimp only [cEnd]
  have hd :
      (cNat 0 + (∑ k ∈ Finset.range m, (cNat (k + 1) - cNat k) * zSol k) +
          ((1 + δ) * dopLastUsageCost P - cNat m) * zSol m) -
        (cNat 0 + (∑ k ∈ Finset.range m, (cNat (k + 1) - cNat k) * zCan k) +
          ((1 + δ) * dopLastUsageCost P - cNat m) * zCan m) =
      (∑ k ∈ Finset.range m, (cNat (k + 1) - cNat k) * (zSol k - zCan k)) +
        ((1 + δ) * dopLastUsageCost P - cNat m) * (zSol m - zCan m) := by
    have hs :
        (∑ k ∈ Finset.range m, (cNat (k + 1) - cNat k) * zSol k) -
          (∑ k ∈ Finset.range m, (cNat (k + 1) - cNat k) * zCan k) =
        ∑ k ∈ Finset.range m, (cNat (k + 1) - cNat k) * (zSol k - zCan k) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  rw [hd]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (cNat (k + 1) - cNat k) * (zSol k - zCan k)) m]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : k.val + 1 < ∑ i, P.copies i := Nat.add_lt_of_lt_sub k.isLt
    have hk0 : k.val < ∑ i, P.copies i := lt_trans k.isLt hm
    simp [cNat, zSol, zCan, hk1, hk0]
  · simp [cNat, zSol, zCan, hm]

/-- Exact probability-chain lower bound: under `Monotone P.usageCost`, `0 ≤ δ`, and nonnegative
usage costs, every feasible solution `sol` of `ε`-`δ`-DOP-PC satisfies
`edopObjBin P δ sol.x ≤ probChainObj P δ sol`. -/
theorem edopObjBin_le_probChainObj_of_isProbChainFeasible {N K : ℕ} (P : DMPParams N)
    (kc : KnapsackConstraint K N) {δ ε : ℝ}
    (hc_mono : Monotone P.usageCost) (hδ : 0 ≤ δ) (hc_nonneg : ∀ i, 0 ≤ P.usageCost i)
    {sol : ProbChainSol P.copies} (hfeas : IsProbChainFeasible P kc ε sol) :
    edopObjBin P δ sol.x ≤ probChainObj P δ sol := by
  by_cases hL : 0 < ∑ i, P.copies i
  · have hN : 0 < N := by
      by_contra hN0
      have hN_eq : N = 0 := by omega
      subst hN_eq
      simp at hL
    have hdiff := probChainObj_sub_edopObjBin P (δ := δ) hfeas hL
    let m := (∑ i, P.copies i) - 1
    have hm : m < ∑ i, P.copies i := Nat.sub_lt hL Nat.zero_lt_one
    have hsum_nonneg :
        0 ≤ ∑ k : Fin m,
          (P.usageCost (dopSlotType P.copies ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩) -
            P.usageCost (dopSlotType P.copies ⟨k.val, lt_trans k.isLt hm⟩)) *
            (sol.z ⟨k.val, lt_trans k.isLt hm⟩ -
              canonicalProbChainZ P sol.x ⟨k.val, lt_trans k.isLt hm⟩) := by
      refine Finset.sum_nonneg fun k _ ↦ ?_
      refine mul_nonneg (sub_nonneg.mpr (hc_mono (monotone_dopSlotType P.copies
        (by simp [Fin.le_def])))) ?_
      exact sub_nonneg.mpr (canonicalProbChainZ_le_of_isProbChainFeasible hfeas _)
    have hlast_nonneg :
        0 ≤ ((1 + δ) * dopLastUsageCost P -
            P.usageCost (dopSlotType P.copies ⟨m, hm⟩)) *
          (sol.z ⟨m, hm⟩ - canonicalProbChainZ P sol.x ⟨m, hm⟩) := by
      refine mul_nonneg ?_ (sub_nonneg.mpr (canonicalProbChainZ_le_of_isProbChainFeasible hfeas _))
      rw [sub_nonneg, dopLastUsageCost_of_pos P hN]
      have hlt := (dopSlotType P.copies ⟨m, hm⟩).isLt
      have hc1 : P.usageCost (dopSlotType P.copies ⟨m, hm⟩) ≤
          P.usageCost ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ :=
        hc_mono (by simp only [Fin.le_def]; omega)
      have hc2 := hc_nonneg ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
      nlinarith
    linarith
  · rw [← probChainObj_canonicalProbChainSol P δ sol.x, probChainObj_def, probChainObj_def]
    have hsum_empty : ∀ f : Fin (∑ i, P.copies i) → ℝ, ∑ t, f t = 0 := fun f ↦ by
      have h0 : ∑ i, P.copies i = 0 := by omega
      have hempty : IsEmpty (Fin (∑ i, P.copies i)) := by rw [h0]; infer_instance
      exact Fintype.sum_empty f
    simp only [hL, ↓reduceDIte, hsum_empty]
    exact le_rfl

private lemma canonicalProbChainZ_lt_prop {N K : ℕ} {P : DMPParams N}
    {kc : KnapsackConstraint K N} {ε : ℝ} {sol : ProbChainSol P.copies}
    (hfeas : IsProbChainFeasible P kc ε sol) {k m : ℕ}
    (hkm : k ≤ m) (hm : m < ∑ i, P.copies i)
    (hlt : canonicalProbChainZ P sol.x ⟨k, lt_of_le_of_lt hkm hm⟩ <
      sol.z ⟨k, lt_of_le_of_lt hkm hm⟩) :
    canonicalProbChainZ P sol.x ⟨m, hm⟩ < sol.z ⟨m, hm⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simpa using hlt
  | succ d ih =>
    have hprev := ih (by omega) (by omega) hlt
    have hk1 : k + d + 1 < ∑ i, P.copies i := by omega
    have hfeas' := hfeas
    rw [isProbChainFeasible_def] at hfeas'
    rcases hfeas' with ⟨_, _, _, _, _, _, hbal_succ, hy_le_x, hy_le_z⟩
    have hbs := hbal_succ (k + d) hk1
    obtain ⟨hz_step, _⟩ := canonicalProbChainZ_eq_prev_mul P sol.x (k + d) hk1
    have hfin : (⟨k + (d + 1), hm⟩ : Fin (∑ i, P.copies i)) = ⟨k + d + 1, hk1⟩ := by
      ext; dsimp only; omega
    have hfin0 : (⟨k + d, by omega⟩ : Fin (∑ i, P.copies i)) =
        ⟨k + d, Nat.lt_of_succ_lt hk1⟩ := rfl
    rw [hfin, hz_step]
    by_cases hxm :
        sol.x (dopSlotType P.copies ⟨k + d + 1, hk1⟩) (dopSlotCopy P.copies ⟨k + d + 1, hk1⟩) =
          true
    · have hyz := hy_le_z (k + d) hk1
      have hsl : slotHealthyProb P sol.x ⟨k + d + 1, hk1⟩ =
          fullyActiveProb P (dopSlotType P.copies ⟨k + d + 1, hk1⟩) := by
        dsimp only [slotHealthyProb]
        simp [hxm]
      rw [hsl]
      have hq_pos : 0 < 1 - fullyActiveProb P (dopSlotType P.copies ⟨k + d + 1, hk1⟩) := by
        linarith [fullyActiveProb_lt_one P (dopSlotType P.copies ⟨k + d + 1, hk1⟩)]
      have hmul_lt := mul_lt_mul_of_pos_right hprev hq_pos
      linarith
    · have hxf : sol.x (dopSlotType P.copies ⟨k + d + 1, hk1⟩)
          (dopSlotCopy P.copies ⟨k + d + 1, hk1⟩) = false := Bool.eq_false_iff.mpr hxm
      have hyx := hy_le_x ⟨k + d + 1, hk1⟩
      rw [hxf] at hyx
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero] at hyx
      have hsl0 : slotHealthyProb P sol.x ⟨k + d + 1, hk1⟩ = 0 := by
        dsimp only [slotHealthyProb]
        simp [hxf]
      rw [hsl0, sub_zero, mul_one]
      linarith

/-- Whenever `0 < δ`, usage costs are nondecreasing and nonnegative, and `0 < dopLastUsageCost P`
when slots exist, any feasible probability-chain solution achieving `edopObjBin P δ sol.x` must
satisfy `sol.z = canonicalProbChainZ P sol.x` and `sol.y = canonicalProbChainY P sol.x`
(Equations 19–20 of `arXiv:2504.12944v2`). -/
theorem eq_canonicalProbChain_of_probChainObj_eq {N K : ℕ} (P : DMPParams N)
    (kc : KnapsackConstraint K N) {δ ε : ℝ}
    (hc_mono : Monotone P.usageCost) (hδ : 0 < δ) (hc_nonneg : ∀ i, 0 ≤ P.usageCost i)
    (hc_last : 0 < ∑ i, P.copies i → 0 < dopLastUsageCost P)
    {sol : ProbChainSol P.copies} (hfeas : IsProbChainFeasible P kc ε sol)
    (heq : probChainObj P δ sol = edopObjBin P δ sol.x) :
    sol.z = canonicalProbChainZ P sol.x ∧ sol.y = canonicalProbChainY P sol.x := by
  by_cases hL : 0 < ∑ i, P.copies i
  · have hN : 0 < N := by
      by_contra hN0
      have hN_eq : N = 0 := by omega
      subst hN_eq
      simp at hL
    have hdiff := probChainObj_sub_edopObjBin P (δ := δ) hfeas hL
    rw [heq, sub_self] at hdiff
    let m := (∑ i, P.copies i) - 1
    have hm : m < ∑ i, P.copies i := Nat.sub_lt hL Nat.zero_lt_one
    have hsum_nonneg :
        0 ≤ ∑ k : Fin m,
          (P.usageCost (dopSlotType P.copies ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩) -
            P.usageCost (dopSlotType P.copies ⟨k.val, lt_trans k.isLt hm⟩)) *
            (sol.z ⟨k.val, lt_trans k.isLt hm⟩ -
              canonicalProbChainZ P sol.x ⟨k.val, lt_trans k.isLt hm⟩) := by
      refine Finset.sum_nonneg fun k _ ↦ ?_
      exact mul_nonneg (sub_nonneg.mpr (hc_mono (monotone_dopSlotType P.copies
        (by simp [Fin.le_def]))))
        (sub_nonneg.mpr (canonicalProbChainZ_le_of_isProbChainFeasible hfeas _))
    have hc_gap : 0 < (1 + δ) * dopLastUsageCost P -
        P.usageCost (dopSlotType P.copies ⟨m, hm⟩) := by
      have hcN : 0 < P.usageCost ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := by
        simpa [dopLastUsageCost_of_pos P hN] using hc_last hL
      have hc1 : P.usageCost (dopSlotType P.copies ⟨m, hm⟩) ≤
          P.usageCost ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ :=
        hc_mono (by
          simp only [Fin.le_def]
          have := (dopSlotType P.copies ⟨m, hm⟩).isLt
          omega)
      rw [dopLastUsageCost_of_pos P hN]
      nlinarith
    have hzm_le :
        sol.z ⟨m, hm⟩ - canonicalProbChainZ P sol.x ⟨m, hm⟩ ≤ 0 := by
      have hz_diff_nonneg :
          0 ≤ sol.z ⟨m, hm⟩ - canonicalProbChainZ P sol.x ⟨m, hm⟩ :=
        sub_nonneg.mpr (canonicalProbChainZ_le_of_isProbChainFeasible hfeas _)
      by_contra hpos
      have hpos' : 0 < sol.z ⟨m, hm⟩ - canonicalProbChainZ P sol.x ⟨m, hm⟩ :=
        lt_of_not_ge hpos
      have hmul := mul_pos hc_gap hpos'
      linarith
    have hz_all : sol.z = canonicalProbChainZ P sol.x := by
      funext t
      have hle := canonicalProbChainZ_le_of_isProbChainFeasible hfeas t
      refine le_antisymm ?_ hle
      by_contra hgt
      have hlt : canonicalProbChainZ P sol.x t < sol.z t := lt_of_not_ge hgt
      have hlast_lt := canonicalProbChainZ_lt_prop hfeas (k := t.val)
        (m := m) (Nat.le_sub_one_of_lt t.isLt) hm (by simpa using hlt)
      linarith
    have hfeas_can := isProbChainFeasible_canonicalProbChainSol P kc ε
      (isEDOPBinFeasible_of_isProbChainFeasible hfeas)
    rw [isProbChainFeasible_def] at hfeas hfeas_can
    refine ⟨hz_all, funext fun t ↦ ?_⟩
    rcases t with ⟨k, hk⟩
    cases k with
    | zero =>
      have h1 := hfeas.2.2.2.2.2.1 hk
      have h2 := hfeas_can.2.2.2.2.2.1 hk
      dsimp only [canonicalProbChainSol] at h2
      have hzeq := congrFun hz_all ⟨0, hk⟩
      linarith
    | succ r =>
      have h1 := hfeas.2.2.2.2.2.2.1 r hk
      have h2 := hfeas_can.2.2.2.2.2.2.1 r hk
      dsimp only [canonicalProbChainSol] at h2
      have hzeq1 := congrFun hz_all ⟨r + 1, hk⟩
      have hzeq0 := congrFun hz_all ⟨r, Nat.lt_of_succ_lt hk⟩
      linarith
  · have hsum0 : ∑ i, P.copies i = 0 := by omega
    have hempty : IsEmpty (Fin (∑ i, P.copies i)) := by rw [hsum0]; infer_instance
    exact ⟨funext fun t ↦ (hempty.false t).elim, funext fun t ↦ (hempty.false t).elim⟩

/-- Global optimality equivalence (forward & converse): under `Monotone P.usageCost`, `0 ≤ δ`, and
nonnegative usage costs, a feasible binary design `x` minimizes `edopObjBin P δ` over
`{x | IsEDOPBinFeasible P kc ε x}` if and only if `canonicalProbChainSol P x` minimizes
`probChainObj P δ` over `{sol | IsProbChainFeasible P kc ε sol}`. -/
theorem isMinOn_edopObjBin_iff_isMinOn_probChainObj {N K : ℕ} (P : DMPParams N)
    (kc : KnapsackConstraint K N) {δ ε : ℝ}
    (hc_mono : Monotone P.usageCost) (hδ : 0 ≤ δ) (hc_nonneg : ∀ i, 0 ≤ P.usageCost i)
    (x : (i : Fin N) → Fin (P.copies i) → Bool) :
    (IsEDOPBinFeasible P kc ε x ∧
      IsMinOn (edopObjBin P δ) {x' | IsEDOPBinFeasible P kc ε x'} x) ↔
      (IsProbChainFeasible P kc ε (canonicalProbChainSol P x) ∧
        IsMinOn (probChainObj P δ) {sol | IsProbChainFeasible P kc ε sol}
          (canonicalProbChainSol P x)) := by
  simp only [isMinOn_iff, Set.mem_ofPred]
  constructor
  · rintro ⟨hxFeas, hmin⟩
    refine ⟨isProbChainFeasible_canonicalProbChainSol P kc ε hxFeas, fun sol hsol ↦ ?_⟩
    rw [probChainObj_canonicalProbChainSol]
    exact le_trans (hmin sol.x (isEDOPBinFeasible_of_isProbChainFeasible hsol))
      (edopObjBin_le_probChainObj_of_isProbChainFeasible P kc hc_mono hδ hc_nonneg hsol)
  · rintro ⟨hcanFeas, hmin⟩
    have hxFeas := isEDOPBinFeasible_of_isProbChainFeasible hcanFeas
    refine ⟨hxFeas, fun x' hx' ↦ ?_⟩
    rw [← probChainObj_canonicalProbChainSol P δ x, ← probChainObj_canonicalProbChainSol P δ x']
    exact hmin (canonicalProbChainSol P x') (isProbChainFeasible_canonicalProbChainSol P kc ε hx')

/-- Every optimal solution `sol` of `ε`-`δ`-DOP-PC projects to an optimal binary design `sol.x`
of `ε`-`δ`-DOP with identical objective value `probChainObj P δ sol = edopObjBin P δ sol.x`. -/
theorem isMinOn_edopObjBin_of_isMinOn_probChainObj {N K : ℕ} (P : DMPParams N)
    (kc : KnapsackConstraint K N) {δ ε : ℝ}
    (hc_mono : Monotone P.usageCost) (hδ : 0 ≤ δ) (hc_nonneg : ∀ i, 0 ≤ P.usageCost i)
    {sol : ProbChainSol P.copies} (hfeas : IsProbChainFeasible P kc ε sol)
    (hmin : IsMinOn (probChainObj P δ) {s | IsProbChainFeasible P kc ε s} sol) :
    IsMinOn (edopObjBin P δ) {x' | IsEDOPBinFeasible P kc ε x'} sol.x ∧
      probChainObj P δ sol = edopObjBin P δ sol.x := by
  have hxFeas := isEDOPBinFeasible_of_isProbChainFeasible hfeas
  have hcanFeas := isProbChainFeasible_canonicalProbChainSol P kc ε hxFeas
  have hle := edopObjBin_le_probChainObj_of_isProbChainFeasible P kc hc_mono hδ hc_nonneg hfeas
  have hge : probChainObj P δ sol ≤ edopObjBin P δ sol.x := by
    rw [← probChainObj_canonicalProbChainSol P δ sol.x]
    exact hmin hcanFeas
  have heq : probChainObj P δ sol = edopObjBin P δ sol.x := le_antisymm hge hle
  refine ⟨?_, heq⟩
  intro x' hx'
  change edopObjBin P δ sol.x ≤ edopObjBin P δ x'
  rw [← heq, ← probChainObj_canonicalProbChainSol P δ x']
  exact hmin (isProbChainFeasible_canonicalProbChainSol P kc ε hx')

/-- At every optimal solution `sol` of `ε`-`δ`-DOP-PC with `0 < δ` and positive final usage cost,
`sol.z` and `sol.y` are uniquely forced to `canonicalProbChainZ P sol.x` and
`canonicalProbChainY P sol.x`. -/
theorem eq_canonicalProbChain_of_isMinOn {N K : ℕ} (P : DMPParams N)
    (kc : KnapsackConstraint K N) {δ ε : ℝ}
    (hc_mono : Monotone P.usageCost) (hδ : 0 < δ) (hc_nonneg : ∀ i, 0 ≤ P.usageCost i)
    (hc_last : 0 < ∑ i, P.copies i → 0 < dopLastUsageCost P)
    {sol : ProbChainSol P.copies} (hfeas : IsProbChainFeasible P kc ε sol)
    (hmin : IsMinOn (probChainObj P δ) {s | IsProbChainFeasible P kc ε s} sol) :
    sol.z = canonicalProbChainZ P sol.x ∧ sol.y = canonicalProbChainY P sol.x :=
  eq_canonicalProbChain_of_probChainObj_eq P kc hc_mono hδ hc_nonneg hc_last hfeas
    (isMinOn_edopObjBin_of_isMinOn_probChainObj P kc hc_mono hδ.le hc_nonneg hfeas hmin).2

/-! ### 3. Benchmark Instance `6-20` Verification -/

/-- Base `6-20` benchmark parameters (`N = 4`, `p = ![0.99, 0.98, 0.97, 0.96]`, `τ = 1`, `c = 1`,
`r = 100`, and knapsack-derived copy bounds `![4, 5, 4, 5]`). -/
noncomputable def instance6_20Base : DMPParams 4 where
  copies := ![4, 5, 4, 5]
  failRate := ![1 / 99, 1 / 49, 3 / 97, 1 / 24]
  repairRate := ![1, 1, 1, 1]
  usageCost := ![1, 1, 1, 1]
  repairCost := ![100, 100, 100, 100]
  failRate_pos i := by fin_cases i <;> norm_num
  repairRate_pos i := by fin_cases i <;> norm_num

/-- Knapsack constraint `C x ≤ 20` and `w x ≤ 20` for benchmark instance `6-20` with
`C = ![3, 3, 2, 2]` and `w = ![5, 4, 5, 4]`. -/
def instance6_20Knapsack : KnapsackConstraint 2 4 where
  A := !![3, 3, 2, 2; 5, 4, 5, 4]
  b := ![20, 20]
  A_nonneg j i := by fin_cases j <;> fin_cases i <;> norm_num
  b_nonneg j := by fin_cases j <;> norm_num

/-- Heterogeneous repair-cost variant `(r_1, r_2) = (300, 300)` of benchmark instance `6-20`. -/
noncomputable def instance6_20Repair300 : DMPParams 4 where
  copies := ![4, 5, 4, 5]
  failRate := ![1 / 99, 1 / 49, 3 / 97, 1 / 24]
  repairRate := ![1, 1, 1, 1]
  usageCost := ![1, 1, 1, 1]
  repairCost := ![300, 300, 100, 100]
  failRate_pos i := by fin_cases i <;> norm_num
  repairRate_pos i := by fin_cases i <;> norm_num

@[simp] lemma instance6_20Base_copies : instance6_20Base.copies = ![4, 5, 4, 5] := by rfl

@[simp] lemma instance6_20Knapsack_A :
    instance6_20Knapsack.A = !![3, 3, 2, 2; 5, 4, 5, 4] := by rfl

@[simp] lemma instance6_20Knapsack_b : instance6_20Knapsack.b = ![20, 20] := by rfl

/-- Component healthy probabilities of `instance6_20Base` match `![0.99, 0.98, 0.97, 0.96]`. -/
theorem fullyActiveProb_instance6_20Base :
    fullyActiveProb instance6_20Base = ![99 / 100, 98 / 100, 97 / 100, 96 / 100] := by
  funext i
  rw [fullyActiveProb_def]
  fin_cases i <;> norm_num [instance6_20Base]

/-- Component non-healthy probabilities of `instance6_20Repair300` match
`![0.01, 0.02, 0.03, 0.04]`. -/
theorem fullyActiveFailProb_instance6_20Repair300 :
    fullyActiveFailProb instance6_20Repair300 = ![1 / 100, 2 / 100, 3 / 100, 4 / 100] := by
  funext i
  rw [fullyActiveFailProb_def]
  fin_cases i <;> norm_num [instance6_20Repair300]

/-- Both `![1, 0, 1, 0]` and `![2, 0, 0, 0]` satisfy the `6-20` knapsack constraints. -/
theorem instance6_20Knapsack_feasible_pair :
    instance6_20Knapsack.Satisfies ![1, 0, 1, 0] ∧
      instance6_20Knapsack.Satisfies ![2, 0, 0, 0] := by
  simp only [KnapsackConstraint.satisfies_iff, Fin.sum_univ_four]
  constructor <;> (intro j; fin_cases j <;> norm_num [instance6_20Knapsack])

/-- In `instance6_20Repair300`, component types `0` and `2` have identical stationary repair cost
rate `3`. -/
theorem instance6_20Repair300_equal_repair_rates :
    instance6_20Repair300.repairCost 0 * fullyActiveFailProb instance6_20Repair300 0 = 3 ∧
      instance6_20Repair300.repairCost 2 * fullyActiveFailProb instance6_20Repair300 2 = 3 := by
  rw [fullyActiveFailProb_instance6_20Repair300]
  norm_num [instance6_20Repair300]

/-- Exact BO-DOP objective values of designs `![1, 0, 1, 0]` and `![2, 0, 0, 0]` in
`instance6_20Repair300`. -/
theorem instance6_20Repair300_exact_values :
    bodopOpObjInt instance6_20Repair300 ![1, 0, 1, 0] = 69997 / 10000 ∧
      bodopOpObjInt instance6_20Repair300 ![2, 0, 0, 0] = 69999 / 10000 ∧
      bodopFailObjInt instance6_20Repair300 ![1, 0, 1, 0] = 3 / 10000 ∧
      bodopFailObjInt instance6_20Repair300 ![2, 0, 0, 0] = 1 / 10000 := by
  simp only [bodopOpObjInt_def, bodopFailObjInt_def, fullyActiveFailProb_instance6_20Repair300,
    Fin.sum_univ_four, Fin.prod_univ_four]
  have hf0 : Finset.univ.filter (· < (0 : Fin 4)) = ∅ := by decide
  have hf1 : Finset.univ.filter (· < (1 : Fin 4)) = {0} := by decide
  have hf2 : Finset.univ.filter (· < (2 : Fin 4)) = {0, 1} := by decide
  have hf3 : Finset.univ.filter (· < (3 : Fin 4)) = {0, 1, 2} := by decide
  rw [hf0, hf1, hf2, hf3]
  norm_num [instance6_20Repair300]

/-- Designs `![1, 0, 1, 0]` and `![2, 0, 0, 0]` exhibit strict opposite objective ordering and are
mutually Pareto non-dominated in `instance6_20Repair300`. -/
theorem instance6_20Repair300_mutual_nonDominated :
    bodopOpObjInt instance6_20Repair300 ![1, 0, 1, 0] <
        bodopOpObjInt instance6_20Repair300 ![2, 0, 0, 0] ∧
      bodopFailObjInt instance6_20Repair300 ![2, 0, 0, 0] <
        bodopFailObjInt instance6_20Repair300 ![1, 0, 1, 0] ∧
      Multiobjective.IsEfficient
        ({![1, 0, 1, 0], ![2, 0, 0, 0]} : Set (Fin 4 → ℕ))
        (bodopBiObjInt instance6_20Repair300) ![1, 0, 1, 0] ∧
      Multiobjective.IsEfficient
        ({![1, 0, 1, 0], ![2, 0, 0, 0]} : Set (Fin 4 → ℕ))
        (bodopBiObjInt instance6_20Repair300) ![2, 0, 0, 0] := by
  obtain ⟨hop1, hop2, hfail1, hfail2⟩ := instance6_20Repair300_exact_values
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [Multiobjective.isEfficient_iff_forall_lt]
    refine ⟨Set.mem_insert _ _, ?_⟩
    rintro u (rfl | hu) hle i
    · exact lt_irrefl _
    · rw [Set.mem_singleton_iff] at hu
      subst hu
      have h0 := hle 0
      simp only [bodopBiObjInt_zero] at h0
      linarith
  · rw [Multiobjective.isEfficient_iff_forall_lt]
    refine ⟨Set.mem_insert_of_mem _ (Set.mem_singleton _), ?_⟩
    rintro u (rfl | hu) hle i
    · have h1 := hle 1
      simp only [bodopBiObjInt_one] at h1
      linarith
    · rw [Set.mem_singleton_iff] at hu
      subst hu
      exact lt_irrefl _

end Papers.arxiv_2504_12944
