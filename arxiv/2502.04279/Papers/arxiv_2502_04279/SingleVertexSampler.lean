module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas C. Hull, Marcus Michelen, Corrine
   Yap, "On random locally flat-foldable origami", arXiv:2502.04279,
   https://arxiv.org/abs/2502.04279. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.OrigamiFlatFold.Basic
public import PaperLib.Combinatorics.OrigamiFlatFold.SingleVertex
public import PaperLib.Combinatorics.OrigamiFlatFold.SingleVertexBounds
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.GroupActionMixing
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Vertex Crease Pattern $C_{2n}$ and Linear-Time Perfect Sampler

Formalizes Section 4.1 (`\label{sec:single-vertex}`, `\label{pr:single-vertex-uniform}`,
`\label{fact:single-marginal}`) and Observation `\label{obs:number-mountains}` of Hull, Michelen,
and Yap (`arXiv:2502.04279v1`):

- **Valid configurations on $C_{2n}$ (`\label{obs:number-mountains}`)**: local flat-foldability on
  $C_{2n}$ with $2n$ equal sector angles reduces by Kawasaki's theorem and
  `OrigamiFlatFold.isFoldableFlatVertex_const_iff_satisfiesMaekawa` to `C2nValid n σ`, which for
  `1 ≤ n` holds iff `σ` has `n + 1` or `n - 1` mountain creases (`obs_number_mountains`), giving
  `2 * Nat.choose (2 * n) (n + 1)` valid configurations (`card_c2nValid`).
- **Prefix-extension counts and conditional marginals (`\label{fact:single-marginal}`)**:
  closed-form binomial count `seqSumCount m k`, prefix-extension count `validExtCount`, prefix-sum
  count `validPrefixCount`, and the exact conditional marginal probability of a mountain crease at
  step `j < 2 * n` given either `σ(0), ..., σ(j - 1)` or `r = ∑_{i < j} (σ i).toInt` whenever
  `0 < validPrefixCount n j r` (`fact_single_marginal`).
- **Linear-time sequential perfect sampler (`\label{pr:single-vertex-uniform}`)**: step transition
  probabilities `stepProb`, joint product distribution `seqSamplerDist`, step count
  `seqSamplerSteps n = 2 * n`, telescoping product identity `seqSamplerDist_eq_ite`, `IsProbDist`,
  and exact agreement with `uniformDist (Subtype (C2nValid n))` (`pr_single_vertex_uniform`).

## Main declarations

- `Papers.arxiv_2502_04279.C2nValid`, `Papers.arxiv_2502_04279.obs_number_mountains`,
  `Papers.arxiv_2502_04279.card_c2nValid`.
- `Papers.arxiv_2502_04279.seqSumCount`, `Papers.arxiv_2502_04279.prefixSum`,
  `Papers.arxiv_2502_04279.validSuffixCount`, `Papers.arxiv_2502_04279.validExtCount`,
  `Papers.arxiv_2502_04279.validPrefixCount`, `Papers.arxiv_2502_04279.uniformCondProb`,
  `Papers.arxiv_2502_04279.fact_single_marginal`.
- `Papers.arxiv_2502_04279.mountainMarginalProb`, `Papers.arxiv_2502_04279.stepProb`,
  `Papers.arxiv_2502_04279.seqSamplerDist`, `Papers.arxiv_2502_04279.seqSamplerSteps`,
  `Papers.arxiv_2502_04279.seqSamplerDist_eq_ite`,
  `Papers.arxiv_2502_04279.isProbDist_seqSamplerDist`,
  `Papers.arxiv_2502_04279.seqSamplerDist_subtype_eq_uniformDist`,
  `Papers.arxiv_2502_04279.pr_single_vertex_uniform`.

## Formalization notes

- In `\label{fact:single-marginal}` (`main.tex:548-550`), `r ∈ [-2n, 2n]` must equal the prefix
  sum `∑_{i < j} σ(i)` and have positive prefix probability `0 < validPrefixCount n j r`
  (see `fact_single_marginal_unconstrained_r_counterexample`, where at `n = 2, j = 0, r = 2` the
  binomial denominator is `7 > 0` and the binomial ratio is `3 / 7 ≠ 1 / 2`, and
  `validPrefixCount_eq_zero_counterexamples` for unreachable prefix `n = 3, j = 5, r = 5`).
-/

public section

namespace Papers.arxiv_2502_04279

open Finset OrigamiFlatFold ProbabilityTheory
open scoped BigOperators

/-! ### 4.1.1 Valid MV assignments on $C_{2n}$ (`\label{obs:number-mountains}`) -/

/-- Local flat-foldability predicate on the single-vertex crease pattern $C_{2n}$ with $2n$ equally
spaced creases. -/
@[expose] def C2nValid (n : ℕ) (σ : MVAssignment (Fin (2 * n))) : Prop := σ.SatisfiesMaekawa

lemma c2nValid_def (n : ℕ) : C2nValid n = MVAssignment.SatisfiesMaekawa := rfl

@[simp, grind =]
lemma c2nValid_iff {n : ℕ} (σ : MVAssignment (Fin (2 * n))) :
    C2nValid n σ ↔ σ.SatisfiesMaekawa := Iff.rfl

/-- Decidability of `C2nValid n`. -/
instance instDecidablePredC2nValid (n : ℕ) : DecidablePred (C2nValid n) :=
  fun σ ↦ inferInstanceAs (Decidable σ.SatisfiesMaekawa)

/-- For `0 < n` and any constant positive sector angle `c > 0`, geometric flat-foldability on
`Fin (2 * n)` is equivalent to `C2nValid n`. -/
theorem isFoldableFlatVertex_const_iff_c2nValid {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {n : ℕ} (hn : 0 < n) {c : R} (hc : 0 < c)
    (σ : MVAssignment (Fin (2 * n))) :
    IsFoldableFlatVertex hn (fun _ ↦ c) σ ↔ C2nValid n σ :=
  isFoldableFlatVertex_const_iff_satisfiesMaekawa hn hc σ

/-- For `n = 0`, no MV assignment on `Fin 0` satisfies `C2nValid 0`. -/
theorem not_c2nValid_zero (σ : MVAssignment (Fin (2 * 0))) : ¬ C2nValid 0 σ := fun h ↦ by
  have hle := MVAssignment.two_le_card_of_satisfiesMaekawa h; simp at hle

/-- Pointing-up (`M - V = 2`) on `Fin (2 * n)` is equivalent to having `n + 1` mountains. -/
theorem isPointingUp_iff_mountainCount_eq {n : ℕ} (σ : MVAssignment (Fin (2 * n))) :
    σ.IsPointingUp ↔ σ.mountainCount = n + 1 := by
  rw [MVAssignment.isPointingUp_iff, MVAssignment.mvDiff_eq_two_mul_mountainCount_sub_card,
    Fintype.card_fin]; omega

/-- For `1 ≤ n`, pointing-down (`M - V = -2`) on `Fin (2 * n)` is equivalent to having `n - 1`
mountains. -/
theorem isPointingDown_iff_mountainCount_eq {n : ℕ} (hn : 1 ≤ n)
    (σ : MVAssignment (Fin (2 * n))) :
    σ.IsPointingDown ↔ σ.mountainCount = n - 1 := by
  rw [MVAssignment.isPointingDown_iff, MVAssignment.mvDiff_eq_two_mul_mountainCount_sub_card,
    Fintype.card_fin]; omega

/-- **Observation on mountain counts in $C_{2n}$** (`\label{obs:number-mountains}`): for `1 ≤ n`,
`σ` satisfies Maekawa's condition iff `σ` has `n + 1` or `n - 1` mountain creases. -/
theorem obs_number_mountains {n : ℕ} (hn : 1 ≤ n) (σ : MVAssignment (Fin (2 * n))) :
    σ.SatisfiesMaekawa ↔ σ.mountainCount = n + 1 ∨ σ.mountainCount = n - 1 := by
  rw [MVAssignment.satisfiesMaekawa_iff_isPointingUp_or_isPointingDown,
    isPointingUp_iff_mountainCount_eq, isPointingDown_iff_mountainCount_eq hn]

/-- Restatement of `obs_number_mountains` in terms of `C2nValid n`. -/
theorem c2nValid_iff_mountainCount_eq {n : ℕ} (hn : 1 ≤ n) (σ : MVAssignment (Fin (2 * n))) :
    C2nValid n σ ↔ σ.mountainCount = n + 1 ∨ σ.mountainCount = n - 1 :=
  obs_number_mountains hn σ

/-- Exact cardinality of `Subtype (C2nValid n)` on $C_{2n}$ for `1 ≤ n`. -/
theorem card_c2nValid {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Subtype (C2nValid n)) = 2 * Nat.choose (2 * n) (n + 1) := by
  rw [Fintype.card_subtype, show Finset.univ.filter (C2nValid n) =
      Finset.univ.filter (fun σ : MVAssignment (Fin (2 * n)) ↦ σ.SatisfiesMaekawa) by ext σ; rfl,
    MVAssignment.card_satisfiesMaekawa_eq_two_mul_choose (Fintype.card_fin (2 * n)) hn,
    show n - 1 = 2 * n - (n + 1) by omega, Nat.choose_symm (by omega : n + 1 ≤ 2 * n)]

/-- For `1 ≤ n`, `Subtype (C2nValid n)` has strictly positive cardinality. -/
theorem card_c2nValid_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Fintype.card (Subtype (C2nValid n)) := by
  rw [card_c2nValid hn]; have := Nat.choose_pos (by omega : n + 1 ≤ 2 * n); omega

/-- For `1 ≤ n`, `Subtype (C2nValid n)` is nonempty. -/
theorem nonempty_c2nValid {n : ℕ} (hn : 1 ≤ n) : Nonempty (Subtype (C2nValid n)) :=
  Fintype.card_pos_iff.mp (card_c2nValid_pos hn)

/-! ### 4.1.2 Sign-sum binomial counts and prefix-extension formulas -/

/-- Closed-form binomial count of `{-1, +1}^m` sequences whose entries sum to `k : ℤ`. -/
def seqSumCount (m : ℕ) (k : ℤ) : ℕ :=
  if Even ((m : ℤ) + k).toNat ∧ -(m : ℤ) ≤ k ∧ k ≤ (m : ℤ) then
    Nat.choose m (((m : ℤ) + k).toNat / 2)
  else 0

lemma seqSumCount_def : seqSumCount = fun (m : ℕ) (k : ℤ) ↦
    if Even ((m : ℤ) + k).toNat ∧ -(m : ℤ) ≤ k ∧ k ≤ (m : ℤ) then
      Nat.choose m (((m : ℤ) + k).toNat / 2)
    else 0 := by rfl

lemma seqSumCount_apply (m : ℕ) (k : ℤ) : seqSumCount m k =
    if Even ((m : ℤ) + k).toNat ∧ -(m : ℤ) ≤ k ∧ k ≤ (m : ℤ) then
      Nat.choose m (((m : ℤ) + k).toNat / 2)
    else 0 := by rfl

/-- Closed-form binomial reduction when `(m : ℤ) + k` is even and `k ∈ [-m, m]`. -/
theorem seqSumCount_eq_choose {m : ℕ} {k : ℤ}
    (heven : Even ((m : ℤ) + k).toNat) (hlo : -(m : ℤ) ≤ k) (hhi : k ≤ (m : ℤ)) :
    seqSumCount m k = Nat.choose m (((m : ℤ) + k).toNat / 2) := by
  rw [seqSumCount_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨heven, hlo, hhi⟩ h]

/-- `0 < seqSumCount m k` iff `Even ((m : ℤ) + k).toNat` and `|k| ≤ m`. -/
theorem seqSumCount_pos_iff (m : ℕ) (k : ℤ) :
    0 < seqSumCount m k ↔ Even ((m : ℤ) + k).toNat ∧ |k| ≤ (m : ℤ) := by
  rw [seqSumCount_apply, abs_le]
  split_ifs with h
  · exact ⟨fun _ ↦ ⟨h.1, h.2.1, h.2.2⟩, fun _ ↦ Nat.choose_pos (by omega)⟩
  · exact ⟨fun hp ↦ absurd hp (Nat.not_lt_zero 0), fun ⟨he, h1, h2⟩ ↦ absurd ⟨he, h1, h2⟩ h⟩

@[simp]
lemma seqSumCount_zero (k : ℤ) : seqSumCount 0 k = if k = 0 then 1 else 0 := by
  rw [seqSumCount_apply]
  by_cases hk : k = 0
  · subst hk; simp
  · split_ifs with h <;> [omega; rfl]

/-- The number of `τ : MVAssignment (Fin m)` summing to `k` equals `seqSumCount m k`. -/
theorem card_mvAssignment_sum_toInt_eq_seqSumCount (m : ℕ) (k : ℤ) :
    (Finset.univ.filter fun τ : MVAssignment (Fin m) ↦ ∑ i : Fin m, (τ i).toInt = k).card =
      seqSumCount m k := by
  rw [seqSumCount_apply]; split_ifs with h
  · rcases h with ⟨⟨v, hv⟩, hlo, hhi⟩
    let u : ℕ := ((m : ℤ) + k).toNat / 2
    have hk_eq : k = 2 * (u : ℤ) - (m : ℤ) := by dsimp [u]; omega
    rw [show (Finset.univ.filter fun τ : MVAssignment (Fin m) ↦ ∑ i : Fin m, (τ i).toInt = k) =
        Finset.univ.filter fun τ : MVAssignment (Fin m) ↦ τ.mountainCount = u by
      ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        ← MVAssignment.mvDiff_eq_sum_toInt, MVAssignment.mvDiff_eq_two_mul_mountainCount_sub_card,
        Fintype.card_fin, hk_eq]; omega,
      MVAssignment.card_mvAssignment_mountainCount_eq, Fintype.card_fin]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro τ _ hsum
    have hdiff : ∑ i : Fin m, (τ i).toInt = 2 * (τ.mountainCount : ℤ) - (m : ℤ) := by
      rw [← MVAssignment.mvDiff_eq_sum_toInt,
        MVAssignment.mvDiff_eq_two_mul_mountainCount_sub_card, Fintype.card_fin]
    have hm_le : τ.mountainCount ≤ m := by
      have htot := MVAssignment.mountainCount_add_valleyCount τ
      rw [Fintype.card_fin] at htot; omega
    have hk : k = 2 * (τ.mountainCount : ℤ) - (m : ℤ) := hsum.symm.trans hdiff
    exact h ⟨⟨τ.mountainCount, by omega⟩, by omega, by omega⟩

private lemma card_mvAssignment_zero_eq_and_sum_toInt_eq (m : ℕ) (s : CreaseSign) (k : ℤ) :
    (Finset.univ.filter fun β : MVAssignment (Fin (m + 1)) ↦
      β 0 = s ∧ ∑ i : Fin (m + 1), (β i).toInt = k).card = seqSumCount m (k - s.toInt) := by
  rw [← card_mvAssignment_sum_toInt_eq_seqSumCount]
  refine Finset.card_bij (fun β _ ↦ Fin.tail β)
    (fun β hβ ↦ by
      rcases (Finset.mem_filter.mp hβ).2 with ⟨h0, hsum⟩; rw [Fin.sum_univ_succ, h0] at hsum
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [Fin.tail]; omega⟩)
    (fun β₁ h₁ β₂ h₂ htail ↦ by
      rw [← Fin.cons_self_tail β₁, ← Fin.cons_self_tail β₂,
        (Finset.mem_filter.mp h₁).2.1, (Finset.mem_filter.mp h₂).2.1, htail])
    (fun γ hγ ↦ ⟨Fin.cons s γ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, by
      have := (Finset.mem_filter.mp hγ).2
      rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; omega⟩, by simp⟩)

/-- Pascal step recurrence for `seqSumCount`. -/
theorem seqSumCount_succ (m : ℕ) (k : ℤ) :
    seqSumCount (m + 1) k = seqSumCount m (k - 1) + seqSumCount m (k + 1) := by
  have hm := card_mvAssignment_zero_eq_and_sum_toInt_eq m .mountain k
  have hv := card_mvAssignment_zero_eq_and_sum_toInt_eq m .valley k
  simp only [CreaseSign.toInt_mountain, CreaseSign.toInt_valley, sub_neg_eq_add] at hm hv
  rw [← card_mvAssignment_sum_toInt_eq_seqSumCount (m + 1) k, ← hm, ← hv,
    ← Finset.card_union_of_disjoint]
  · congr 1; ext β
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases β 0 <;> simp
  · exact Finset.disjoint_left.mpr fun β h1 h2 ↦
      absurd ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1) (by decide)

/-- Partial sum `∑_{i < j} (σ i).toInt` of the first `j` crease signs of `σ`. -/
def prefixSum {m : ℕ} (j : ℕ) (σ : MVAssignment (Fin m)) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < j), (σ i).toInt

lemma prefixSum_def {m : ℕ} : prefixSum (m := m) = fun (j : ℕ) (σ : MVAssignment (Fin m)) ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < j), (σ i).toInt := by rfl

lemma prefixSum_apply {m : ℕ} (j : ℕ) (σ : MVAssignment (Fin m)) :
    prefixSum j σ = ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < j), (σ i).toInt := by rfl

@[simp]
lemma prefixSum_zero {m : ℕ} (σ : MVAssignment (Fin m)) : prefixSum 0 σ = 0 := by
  simp [prefixSum_apply]

/-- One-step recurrence for `prefixSum`. -/
theorem prefixSum_succ {m j : ℕ} (hj : j < m) (σ : MVAssignment (Fin m)) :
    prefixSum (j + 1) σ = prefixSum j σ + (σ ⟨j, hj⟩).toInt := by
  have hset : Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < j + 1) =
      insert ⟨j, hj⟩ (Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < j)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [prefixSum_apply, hset, Finset.sum_insert (by simp), ← prefixSum_apply, add_comm]

/-- For `j ≤ m`, `prefixSum j σ` coincides with `∑ i : Fin j, (σ ⟨i.1, ...⟩).toInt`. -/
theorem prefixSum_eq_sum_fin {m j : ℕ} (hj : j ≤ m) (σ : MVAssignment (Fin m)) :
    prefixSum j σ = ∑ i : Fin j, (σ ⟨i.1, lt_of_lt_of_le i.2 hj⟩).toInt := by
  rw [prefixSum_apply]; symm
  exact Finset.sum_bij (fun (i : Fin j) _ ↦ (⟨i.1, lt_of_lt_of_le i.2 hj⟩ : Fin m))
    (fun i _ ↦ by simp [i.2])
    (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
    (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- At `j = m`, `prefixSum m σ` equals the full crease-sign sum `∑ i : Fin m, (σ i).toInt`. -/
theorem prefixSum_full {m : ℕ} (σ : MVAssignment (Fin m)) :
    prefixSum m σ = ∑ i : Fin m, (σ i).toInt := by
  rw [prefixSum_apply, show Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < m) = Finset.univ by
    ext i; simp]

lemma prefixSum_congr {m j : ℕ} {σ τ : MVAssignment (Fin m)}
    (h : ∀ i : Fin m, (i : ℕ) < j → σ i = τ i) : prefixSum j σ = prefixSum j τ := by
  rw [prefixSum_apply, prefixSum_apply]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_filter.mp hi).2]

private def mvSplitEquiv {M j : ℕ} (hj : j ≤ M) :
    MVAssignment (Fin M) ≃ MVAssignment (Fin j) × MVAssignment (Fin (M - j)) where
  toFun σ := (fun i ↦ σ ⟨i.1, lt_of_lt_of_le i.2 hj⟩, fun i ↦ σ ⟨j + i.1, by omega⟩)
  invFun p k := if hk : k.1 < j then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - j, by omega⟩
  left_inv σ := by ext k; dsimp only; split_ifs with hk <;> [rfl; (congr 1; ext; dsimp; omega)]
  right_inv := by
    rintro ⟨α, β⟩; ext i
    · dsimp only; split_ifs with h <;> [rfl; exact absurd i.2 h]
    · dsimp only; split_ifs with h <;> [omega; (congr 1; ext; dsimp; omega)]

@[simp]
private lemma mvSplitEquiv_fst_apply {M j : ℕ} (hj : j ≤ M) (σ : MVAssignment (Fin M))
    (i : Fin j) : (mvSplitEquiv hj σ).1 i = σ ⟨i.1, lt_of_lt_of_le i.2 hj⟩ := rfl

@[simp]
private lemma mvSplitEquiv_snd_apply {M j : ℕ} (hj : j ≤ M) (σ : MVAssignment (Fin M))
    (i : Fin (M - j)) : (mvSplitEquiv hj σ).2 i = σ ⟨j + i.1, by omega⟩ := rfl

private lemma sum_toInt_eq_prefixSum_add_suffix {M j : ℕ} (hj : j ≤ M) (σ : MVAssignment (Fin M)) :
    ∑ k : Fin M, (σ k).toInt =
      prefixSum j σ + ∑ i : Fin (M - j), ((mvSplitEquiv hj σ).2 i).toInt := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin M ↦ (k : ℕ) < j),
    ← prefixSum_apply]
  congr 1; symm
  exact Finset.sum_bij (fun (i : Fin (M - j)) _ ↦ (⟨j + i.1, by omega⟩ : Fin M))
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr (Nat.le_add_right j i.1)⟩)
    (fun _ _ _ _ heq ↦ Fin.ext (by have h := congrArg Fin.val heq; dsimp at h; omega))
    (fun k hk ↦ ⟨⟨k.1 - j, by have := not_lt.mp (Finset.mem_filter.mp hk).2; omega⟩,
      Finset.mem_univ _, Fin.ext (by
        have := not_lt.mp (Finset.mem_filter.mp hk).2; dsimp; omega)⟩)
    (fun _ _ ↦ rfl)

private lemma card_c2nValid_split {n j : ℕ} (hj : j ≤ 2 * n)
    (R : MVAssignment (Fin (2 * n)) → Prop) [DecidablePred R]
    (P : MVAssignment (Fin j) → Prop) [DecidablePred P]
    (Q : MVAssignment (Fin (2 * n - j)) → Prop) [DecidablePred Q]
    (hiff : ∀ σ : MVAssignment (Fin (2 * n)),
      (C2nValid n σ ∧ R σ) ↔ P (mvSplitEquiv hj σ).1 ∧ Q (mvSplitEquiv hj σ).2) :
    (Finset.univ.filter fun σ : Subtype (C2nValid n) ↦ R σ.1).card =
      (Finset.univ.filter P).card * (Finset.univ.filter Q).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun σ _ ↦ mvSplitEquiv hj σ.1)
    (fun σ hσ ↦ by
      have hpq := (hiff σ.1).mp ⟨σ.2, (Finset.mem_filter.mp hσ).2⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq.2⟩⟩)
    (fun _ _ _ _ h ↦ Subtype.ext ((mvSplitEquiv hj).injective h))
    (fun pq hpq ↦ by
      let σ₀ := (mvSplitEquiv hj).symm pq
      have hcr : C2nValid n σ₀ ∧ R σ₀ := (hiff σ₀).mpr (by
        rw [(mvSplitEquiv hj).apply_symm_apply]
        exact ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hpq).1).2,
          (Finset.mem_filter.mp (Finset.mem_product.mp hpq).2).2⟩)
      exact ⟨⟨σ₀, hcr.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr.2⟩,
        (mvSplitEquiv hj).apply_symm_apply pq⟩)

/-- Closed-form number of valid suffixes of length `2 * n - j` completing a prefix of sum `r`. -/
def validSuffixCount (n j : ℕ) (r : ℤ) : ℕ :=
  seqSumCount (2 * n - j) (2 - r) + seqSumCount (2 * n - j) (-2 - r)

lemma validSuffixCount_def : validSuffixCount = fun (n j : ℕ) (r : ℤ) ↦
    seqSumCount (2 * n - j) (2 - r) + seqSumCount (2 * n - j) (-2 - r) := by rfl

lemma validSuffixCount_apply (n j : ℕ) (r : ℤ) :
    validSuffixCount n j r =
      seqSumCount (2 * n - j) (2 - r) + seqSumCount (2 * n - j) (-2 - r) := by rfl

private lemma card_filter_suffix_or (m : ℕ) (r : ℤ) :
    (Finset.univ.filter fun β : MVAssignment (Fin m) ↦
      ∑ i : Fin m, (β i).toInt = 2 - r ∨ ∑ i : Fin m, (β i).toInt = -2 - r).card =
      seqSumCount m (2 - r) + seqSumCount m (-2 - r) := by
  rw [← card_mvAssignment_sum_toInt_eq_seqSumCount m (2 - r),
    ← card_mvAssignment_sum_toInt_eq_seqSumCount m (-2 - r), ← Finset.card_union_of_disjoint]
  · congr 1; ext β; simp [Finset.mem_union]
  · exact Finset.disjoint_left.mpr fun β h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega

/-- At `j = 0` and `r = 0`, `validSuffixCount n 0 0 = Fintype.card (Subtype (C2nValid n))`. -/
theorem validSuffixCount_zero_zero (n : ℕ) :
    validSuffixCount n 0 0 = Fintype.card (Subtype (C2nValid n)) := by
  rw [validSuffixCount_apply, Nat.sub_zero, ← card_filter_suffix_or (2 * n) 0,
    sub_zero, sub_zero, Fintype.card_subtype]
  congr 1; ext σ
  simp [c2nValid_iff, MVAssignment.satisfiesMaekawa_iff, MVAssignment.mvDiff_eq_sum_toInt]

/-- At `j = 2 * n`, `validSuffixCount n (2 * n) (prefixSum (2 * n) σ)` is the `0`–`1` indicator of
`C2nValid n σ`. -/
theorem validSuffixCount_full (n : ℕ) (σ : MVAssignment (Fin (2 * n))) :
    validSuffixCount n (2 * n) (prefixSum (2 * n) σ) = if C2nValid n σ then 1 else 0 := by
  have hiff : C2nValid n σ ↔
      ∑ i : Fin (2 * n), (σ i).toInt = 2 ∨ ∑ i : Fin (2 * n), (σ i).toInt = -2 := by
    rw [c2nValid_iff, MVAssignment.satisfiesMaekawa_iff, MVAssignment.mvDiff_eq_sum_toInt]
  rw [validSuffixCount_apply, Nat.sub_self, seqSumCount_zero, seqSumCount_zero, prefixSum_full]
  split_ifs <;> simp_all <;> omega

/-- One-step Pascal recurrence for `validSuffixCount`. -/
theorem validSuffixCount_eq_add {n j : ℕ} (hj : j < 2 * n) (r : ℤ) :
    validSuffixCount n j r =
      validSuffixCount n (j + 1) (r + 1) + validSuffixCount n (j + 1) (r - 1) := by
  rw [validSuffixCount_apply, show 2 * n - j = (2 * n - (j + 1)) + 1 by omega,
    seqSumCount_succ, seqSumCount_succ, validSuffixCount_apply, validSuffixCount_apply]
  have e1 : 2 - r - 1 = 2 - (r + 1) := by omega
  have e2 : 2 - r + 1 = 2 - (r - 1) := by omega
  have e3 : -2 - r - 1 = -2 - (r + 1) := by omega
  have e4 : -2 - r + 1 = -2 - (r - 1) := by omega
  rw [e1, e2, e3, e4]; omega

/-- Number of valid configurations `σ : Subtype (C2nValid n)` agreeing with `τ` on `{i | i < j}`. -/
def validExtCount (n j : ℕ) (τ : MVAssignment (Fin (2 * n))) : ℕ :=
  (Finset.univ.filter fun σ : Subtype (C2nValid n) ↦
    ∀ i : Fin (2 * n), (i : ℕ) < j → σ.1 i = τ i).card

lemma validExtCount_def (n : ℕ) : validExtCount n = fun (j : ℕ) (τ : MVAssignment (Fin (2 * n))) ↦
    (Finset.univ.filter fun σ : Subtype (C2nValid n) ↦
      ∀ i : Fin (2 * n), (i : ℕ) < j → σ.1 i = τ i).card := by rfl

lemma validExtCount_apply (n j : ℕ) (τ : MVAssignment (Fin (2 * n))) :
    validExtCount n j τ = (Finset.univ.filter fun σ : Subtype (C2nValid n) ↦
      ∀ i : Fin (2 * n), (i : ℕ) < j → σ.1 i = τ i).card := by rfl

/-- Number of valid configurations `σ : Subtype (C2nValid n)` with `prefixSum j σ.1 = r`. -/
def validPrefixCount (n j : ℕ) (r : ℤ) : ℕ :=
  (Finset.univ.filter fun σ : Subtype (C2nValid n) ↦ prefixSum j σ.1 = r).card

lemma validPrefixCount_def (n : ℕ) : validPrefixCount n = fun (j : ℕ) (r : ℤ) ↦
    (Finset.univ.filter fun σ : Subtype (C2nValid n) ↦ prefixSum j σ.1 = r).card := by rfl

lemma validPrefixCount_apply (n j : ℕ) (r : ℤ) : validPrefixCount n j r =
    (Finset.univ.filter fun σ : Subtype (C2nValid n) ↦ prefixSum j σ.1 = r).card := by rfl

/-- For `j ≤ 2 * n`, `validExtCount n j τ` equals
`seqSumCount (2 * n - j) (2 - prefixSum j τ) + seqSumCount (2 * n - j) (-2 - prefixSum j τ)`. -/
theorem validExtCount_eq (n : ℕ) {j : ℕ} (hj : j ≤ 2 * n) (τ : MVAssignment (Fin (2 * n))) :
    validExtCount n j τ =
      seqSumCount (2 * n - j) (2 - prefixSum j τ) +
        seqSumCount (2 * n - j) (-2 - prefixSum j τ) := by
  let r := prefixSum j τ
  rw [validExtCount_apply, card_c2nValid_split hj
    (fun σ ↦ ∀ i : Fin (2 * n), (i : ℕ) < j → σ i = τ i)
    (fun α ↦ α = (mvSplitEquiv hj τ).1)
    (fun β ↦ ∑ i : Fin (2 * n - j), (β i).toInt = 2 - r ∨
      ∑ i : Fin (2 * n - j), (β i).toInt = -2 - r) (fun σ ↦ by
      have htot := sum_toInt_eq_prefixSum_add_suffix hj σ
      have hagree : (∀ i : Fin (2 * n), (i : ℕ) < j → σ i = τ i) ↔
          (mvSplitEquiv hj σ).1 = (mvSplitEquiv hj τ).1 :=
        ⟨fun h ↦ funext fun i ↦ h ⟨i.1, lt_of_lt_of_le i.2 hj⟩ i.2,
         fun h i hi ↦ congrFun h ⟨i.1, hi⟩⟩
      simp only [hagree, c2nValid_iff, MVAssignment.satisfiesMaekawa_iff,
        MVAssignment.mvDiff_eq_sum_toInt]
      refine ⟨fun ⟨hM, hp⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hs⟩ ↦ ⟨?_, hp⟩⟩
      · have := prefixSum_congr (hagree.mpr hp); rcases hM with h2 | hm2 <;> [left; right] <;> omega
      · have := prefixSum_congr (hagree.mpr hp)
        rcases hs with h2 | hm2 <;> [left; right] <;> omega),
    card_filter_suffix_or (2 * n - j) r,
    show (Finset.univ.filter fun α : MVAssignment (Fin j) ↦ α = (mvSplitEquiv hj τ).1).card = 1 from
      Finset.card_eq_one.mpr ⟨(mvSplitEquiv hj τ).1, by ext α; simp⟩, one_mul]

/-- For `j ≤ 2 * n`, `validPrefixCount n j r` factors into `seqSumCount j r * validSuffixCount`. -/
theorem validPrefixCount_eq (n : ℕ) {j : ℕ} (hj : j ≤ 2 * n) (r : ℤ) :
    validPrefixCount n j r =
      seqSumCount j r *
        (seqSumCount (2 * n - j) (2 - r) + seqSumCount (2 * n - j) (-2 - r)) := by
  rw [validPrefixCount_apply, card_c2nValid_split hj (fun σ ↦ prefixSum j σ = r)
    (fun α ↦ ∑ i : Fin j, (α i).toInt = r)
    (fun β ↦ ∑ i : Fin (2 * n - j), (β i).toInt = 2 - r ∨
      ∑ i : Fin (2 * n - j), (β i).toInt = -2 - r) (fun σ ↦ by
      have htot := sum_toInt_eq_prefixSum_add_suffix hj σ
      have hpre := prefixSum_eq_sum_fin hj σ
      simp only [c2nValid_iff, MVAssignment.satisfiesMaekawa_iff, MVAssignment.mvDiff_eq_sum_toInt,
        mvSplitEquiv_fst_apply, ← hpre]
      exact ⟨fun ⟨hM, hr_eq⟩ ↦ ⟨hr_eq, by rcases hM with h | h <;> [left; right] <;> omega⟩,
        fun ⟨hr_eq, hs⟩ ↦ ⟨by rcases hs with h | h <;> [left; right] <;> omega, hr_eq⟩⟩),
    card_mvAssignment_sum_toInt_eq_seqSumCount j r, card_filter_suffix_or (2 * n - j) r]

/-- Explicit parity and range characterization of `0 < validPrefixCount n j r` for `j ≤ 2 * n`. -/
theorem validPrefixCount_pos_iff (n : ℕ) {j : ℕ} (hj : j ≤ 2 * n) (r : ℤ) :
    0 < validPrefixCount n j r ↔
      Even ((j : ℤ) + r).toNat ∧ |r| ≤ (j : ℤ) ∧
        (|2 - r| ≤ 2 * (n : ℤ) - (j : ℤ) ∨ |-2 - r| ≤ 2 * (n : ℤ) - (j : ℤ)) := by
  have hcast : ((2 * n - j : ℕ) : ℤ) = 2 * (n : ℤ) - (j : ℤ) := by omega
  rw [validPrefixCount_eq n hj r]; constructor
  · intro hpos
    have h1 : 0 < seqSumCount j r := by
      by_contra h0; rw [show seqSumCount j r = 0 by omega, zero_mul] at hpos; omega
    have h2 : 0 < seqSumCount (2 * n - j) (2 - r) ∨ 0 < seqSumCount (2 * n - j) (-2 - r) := by
      by_contra h0; push Not at h0
      rw [show seqSumCount (2 * n - j) (2 - r) = 0 by omega,
        show seqSumCount (2 * n - j) (-2 - r) = 0 by omega, add_zero, mul_zero] at hpos; omega
    rw [seqSumCount_pos_iff] at h1; refine ⟨h1.1, h1.2, ?_⟩
    exact h2.elim (fun ha ↦ Or.inl (hcast ▸ ((seqSumCount_pos_iff _ _).mp ha).2))
      (fun hb ↦ Or.inr (hcast ▸ ((seqSumCount_pos_iff _ _).mp hb).2))
  · rintro ⟨he, hr, hor⟩
    have hj_pos : 0 < seqSumCount j r := (seqSumCount_pos_iff j r).mpr ⟨he, hr⟩
    rcases he with ⟨u, hu⟩; have hr_b := abs_le.mp hr
    refine Nat.mul_pos hj_pos ?_
    rcases hor with h1 | h2
    · have h1b := abs_le.mp h1
      have ha : 0 < seqSumCount (2 * n - j) (2 - r) := (seqSumCount_pos_iff _ _).mpr
        ⟨⟨((n : ℤ) + 1 - (u : ℤ)).toNat, by omega⟩, by rw [hcast]; exact h1⟩
      omega
    · have h2b := abs_le.mp h2
      have hb : 0 < seqSumCount (2 * n - j) (-2 - r) := (seqSumCount_pos_iff _ _).mpr
        ⟨⟨((n : ℤ) - 1 - (u : ℤ)).toNat, by omega⟩, by rw [hcast]; exact h2⟩
      omega

/-- Concrete witnesses where `validPrefixCount` and `validSuffixCount` vanish in
`\label{fact:single-marginal}`. -/
theorem validPrefixCount_eq_zero_counterexamples :
    validPrefixCount 2 0 1 = 0 ∧ validSuffixCount 2 0 1 = 0 ∧ validPrefixCount 2 0 2 = 0 ∧
      validPrefixCount 3 5 5 = 0 ∧ validSuffixCount 3 5 5 = 0 := by
  rw [validPrefixCount_eq 2 (by omega) 1, validPrefixCount_eq 2 (by omega) 2,
    validPrefixCount_eq 3 (by omega) 5]; decide

lemma seqSumCount_prefixSum_pos {n j : ℕ} (hj : j ≤ 2 * n) (τ : MVAssignment (Fin (2 * n))) :
    0 < seqSumCount j (prefixSum j τ) := by
  rw [← card_mvAssignment_sum_toInt_eq_seqSumCount, Finset.card_pos]
  exact ⟨(mvSplitEquiv hj τ).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (prefixSum_eq_sum_fin hj τ).symm⟩⟩

/-- For a concrete assignment `τ` and `j ≤ 2 * n`, `0 < validExtCount n j τ` iff
`0 < validPrefixCount n j (prefixSum j τ)`. -/
theorem validExtCount_pos_iff_validPrefixCount_pos {n j : ℕ} (hj : j ≤ 2 * n)
    (τ : MVAssignment (Fin (2 * n))) :
    0 < validExtCount n j τ ↔ 0 < validPrefixCount n j (prefixSum j τ) := by
  rw [validExtCount_eq n hj τ, validPrefixCount_eq n hj (prefixSum j τ)]
  refine ⟨Nat.mul_pos (seqSumCount_prefixSum_pos hj τ), fun h ↦ ?_⟩
  by_contra h0
  rw [show seqSumCount (2 * n - j) (2 - prefixSum j τ) +
    seqSumCount (2 * n - j) (-2 - prefixSum j τ) = 0 by omega, mul_zero] at h; omega

/-! ### 4.1.3 Conditional marginal probabilities (`\label{fact:single-marginal}`) -/

/-- Conditional probability `ℙ(A | B)` under `uniformDist Ω` on a finite type `Ω`. -/
noncomputable def uniformCondProb (Ω : Type*) [Fintype Ω] (A B : Ω → Prop) : ℝ :=
  (∑ ω ∈ @Finset.filter Ω (fun ω ↦ A ω ∧ B ω) (Classical.decPred _) Finset.univ,
    uniformDist Ω ω) /
  (∑ ω ∈ @Finset.filter Ω B (Classical.decPred _) Finset.univ, uniformDist Ω ω)

lemma uniformCondProb_def (Ω : Type*) [Fintype Ω] (A B : Ω → Prop) :
    uniformCondProb Ω A B =
      (∑ ω ∈ @Finset.filter Ω (fun ω ↦ A ω ∧ B ω) (Classical.decPred _) Finset.univ,
        uniformDist Ω ω) /
      (∑ ω ∈ @Finset.filter Ω B (Classical.decPred _) Finset.univ, uniformDist Ω ω) := by rfl

/-- On any nonempty finite type `Ω`, `uniformCondProb Ω A B` equals `|A ∩ B| / |B|`. -/
theorem uniformCondProb_eq_div_card (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    uniformCondProb Ω A B =
      ((Finset.univ.filter (fun ω ↦ A ω ∧ B ω)).card : ℝ) /
        ((Finset.univ.filter B).card : ℝ) := by
  rw [uniformCondProb_def,
    show @Finset.filter Ω (fun ω ↦ A ω ∧ B ω) (Classical.decPred _) Finset.univ =
      Finset.univ.filter (fun ω ↦ A ω ∧ B ω) by ext ω; simp,
    show @Finset.filter Ω B (Classical.decPred _) Finset.univ = Finset.univ.filter B by ext ω; simp]
  simp only [uniformDist_apply, Finset.sum_const, nsmul_eq_mul]
  exact mul_div_mul_right _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

private lemma card_validExt_mountain (n : ℕ) {j : ℕ} (hj : j < 2 * n)
    (τ : MVAssignment (Fin (2 * n))) :
    (Finset.univ.filter fun σ : Subtype (C2nValid n) ↦
      σ.1 ⟨j, hj⟩ = .mountain ∧ ∀ i : Fin (2 * n), (i : ℕ) < j → σ.1 i = τ i).card =
      seqSumCount (2 * n - (j + 1)) (1 - prefixSum j τ) +
        seqSumCount (2 * n - (j + 1)) (-3 - prefixSum j τ) := by
  let τ' : MVAssignment (Fin (2 * n)) := Function.update τ ⟨j, hj⟩ .mountain
  have hfilter : (Finset.univ.filter fun σ : Subtype (C2nValid n) ↦
      σ.1 ⟨j, hj⟩ = .mountain ∧ ∀ i : Fin (2 * n), (i : ℕ) < j → σ.1 i = τ i) =
      Finset.univ.filter fun σ : Subtype (C2nValid n) ↦
        ∀ i : Fin (2 * n), (i : ℕ) < j + 1 → σ.1 i = τ' i := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hj_eq, hlt⟩ i hi ↦ ?_, fun hall ↦
      ⟨by simpa [τ'] using hall ⟨j, hj⟩ (Nat.lt_succ_self j), fun i hi ↦ ?_⟩⟩
    · by_cases hij : i = ⟨j, hj⟩
      · subst hij; simpa [τ'] using hj_eq
      · have hne : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
        simpa [τ', hij] using hlt i (by omega)
    · have hij : i ≠ ⟨j, hj⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      simpa [τ', hij] using hall i (Nat.lt_succ_of_lt hi)
  have hsum : prefixSum (j + 1) τ' = prefixSum j τ + 1 := by
    rw [prefixSum_succ hj τ', prefixSum_congr (σ := τ') (τ := τ)]
    · simp [τ']
    · intro i hi
      have hij : i ≠ ⟨j, hj⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      simp [τ', hij]
  rw [hfilter, ← validExtCount_apply, validExtCount_eq n (Nat.succ_le_of_lt hj) τ', hsum,
    show 2 - (prefixSum j τ + 1) = 1 - prefixSum j τ by omega,
    show -2 - (prefixSum j τ + 1) = -3 - prefixSum j τ by omega]

private lemma card_validPrefix_mountain (n : ℕ) {j : ℕ} (hj : j < 2 * n) (r : ℤ) :
    (Finset.univ.filter fun σ : Subtype (C2nValid n) ↦
      σ.1 ⟨j, hj⟩ = .mountain ∧ prefixSum j σ.1 = r).card =
      seqSumCount j r *
        (seqSumCount (2 * n - (j + 1)) (1 - r) + seqSumCount (2 * n - (j + 1)) (-3 - r)) := by
  have hj1 : j + 1 ≤ 2 * n := Nat.succ_le_of_lt hj
  rw [card_c2nValid_split hj1 (fun σ ↦ σ ⟨j, hj⟩ = .mountain ∧ prefixSum j σ = r)
    (fun α ↦ α (Fin.last j) = .mountain ∧ ∑ i : Fin j, (α i.castSucc).toInt = r)
    (fun β ↦ ∑ i : Fin (2 * n - (j + 1)), (β i).toInt = 2 - (r + 1) ∨
      ∑ i : Fin (2 * n - (j + 1)), (β i).toInt = -2 - (r + 1)) (fun σ ↦ by
      have htot := sum_toInt_eq_prefixSum_add_suffix hj1 σ
      have hsucc := prefixSum_succ hj σ
      have hpre : prefixSum j σ = ∑ i : Fin j, ((mvSplitEquiv hj1 σ).1 i.castSucc).toInt :=
        prefixSum_eq_sum_fin (le_of_lt hj) σ
      have hlast : (mvSplitEquiv hj1 σ).1 (Fin.last j) = σ ⟨j, hj⟩ := rfl
      rw [c2nValid_iff, MVAssignment.satisfiesMaekawa_iff, MVAssignment.mvDiff_eq_sum_toInt,
        ← hpre, hlast]
      constructor
      · rintro ⟨hM, hjm, hr_eq⟩; rw [hjm, CreaseSign.toInt_mountain] at hsucc
        exact ⟨⟨hjm, hr_eq⟩, by rcases hM with h | h <;> [left; right] <;> omega⟩
      · rintro ⟨⟨hjm, hr_eq⟩, hs⟩; rw [hjm, CreaseSign.toInt_mountain] at hsucc
        exact ⟨by rcases hs with h | h <;> [left; right] <;> omega, hjm, hr_eq⟩),
    card_filter_suffix_or (2 * n - (j + 1)) (r + 1),
    show 2 - (r + 1) = 1 - r by omega, show -2 - (r + 1) = -3 - r by omega]
  congr 1
  rw [← card_mvAssignment_sum_toInt_eq_seqSumCount j r]
  exact Finset.card_bij (fun α _ ↦ fun i : Fin j ↦ α i.castSucc)
    (fun α hα ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hα).2.2⟩)
    (fun α₁ h₁ α₂ h₂ heq ↦ by
      ext k; refine Fin.lastCases ?_ (fun i ↦ congrFun heq i) k
      exact (Finset.mem_filter.mp h₁).2.1.trans (Finset.mem_filter.mp h₂).2.1.symm)
    (fun γ hγ ↦ ⟨Fin.snoc γ .mountain, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Fin.snoc_last _ _, by simpa using (Finset.mem_filter.mp hγ).2⟩,
      funext fun i ↦ Fin.snoc_castSucc _ _ i⟩)

/-- **Conditional marginal given prefix sum** (`\label{fact:single-marginal}`, sum-conditioned
part). -/
theorem fact_single_marginal_sum {n : ℕ} (hn : 1 ≤ n) {j : ℕ} (hj : j < 2 * n) {r : ℤ}
    (hpos : 0 < validPrefixCount n j r) :
    uniformCondProb (Subtype (C2nValid n))
        (fun σ ↦ σ.1 ⟨j, hj⟩ = .mountain) (fun σ ↦ prefixSum j σ.1 = r) =
      ((seqSumCount (2 * n - (j + 1)) (1 - r) +
          seqSumCount (2 * n - (j + 1)) (-3 - r) : ℕ) : ℝ) /
        ((seqSumCount (2 * n - j) (2 - r) + seqSumCount (2 * n - j) (-2 - r) : ℕ) : ℝ) := by
  have : Nonempty (Subtype (C2nValid n)) := nonempty_c2nValid hn
  rw [uniformCondProb_eq_div_card, card_validPrefix_mountain n hj r,
    ← validPrefixCount_apply, validPrefixCount_eq n (le_of_lt hj) r]
  have hpre_ne : (seqSumCount j r : ℝ) ≠ 0 := by
    have hmul := hpos; rw [validPrefixCount_eq n (le_of_lt hj) r] at hmul
    have hp : 0 < seqSumCount j r := by
      by_contra h0; rw [show seqSumCount j r = 0 by omega, zero_mul] at hmul; omega
    exact_mod_cast Nat.pos_iff_ne_zero.mp hp
  push_cast
  exact mul_div_mul_left _ _ hpre_ne

/-- **Single-vertex conditional marginal lemma** (`\label{fact:single-marginal}`): for `1 ≤ n`,
`j < 2 * n`, and any prefix `τ` with `r = prefixSum j τ` and `0 < validPrefixCount n j r`, both
`ℙ(σ(j) = +1 | σ(0), ..., σ(j - 1))` and `ℙ(σ(j) = +1 | ∑_{i < j} σ(i) = r)` under
`uniformDist (Subtype (C2nValid n))` equal the exact binomial ratio. -/
theorem fact_single_marginal {n : ℕ} (hn : 1 ≤ n) {j : ℕ} (hj : j < 2 * n)
    (τ : MVAssignment (Fin (2 * n))) {r : ℤ} (hr : prefixSum j τ = r)
    (hpos : 0 < validPrefixCount n j r) :
    uniformCondProb (Subtype (C2nValid n))
        (fun σ ↦ σ.1 ⟨j, hj⟩ = .mountain)
        (fun σ ↦ ∀ i : Fin (2 * n), (i : ℕ) < j → σ.1 i = τ i) =
      uniformCondProb (Subtype (C2nValid n))
        (fun σ ↦ σ.1 ⟨j, hj⟩ = .mountain) (fun σ ↦ prefixSum j σ.1 = r) ∧
    uniformCondProb (Subtype (C2nValid n))
        (fun σ ↦ σ.1 ⟨j, hj⟩ = .mountain) (fun σ ↦ prefixSum j σ.1 = r) =
      ((seqSumCount (2 * n - (j + 1)) (1 - r) +
          seqSumCount (2 * n - (j + 1)) (-3 - r) : ℕ) : ℝ) /
        ((seqSumCount (2 * n - j) (2 - r) + seqSumCount (2 * n - j) (-2 - r) : ℕ) : ℝ) := by
  have : Nonempty (Subtype (C2nValid n)) := nonempty_c2nValid hn
  have hsum := fact_single_marginal_sum hn hj hpos
  refine ⟨?_, hsum⟩
  rw [hsum, uniformCondProb_eq_div_card, card_validExt_mountain n hj τ,
    ← validExtCount_apply, validExtCount_eq n (le_of_lt hj) τ, hr]

/-- Counterexample showing `r = prefixSum j τ` and `0 < validPrefixCount n j r` are required in
`\label{fact:single-marginal}` (`main.tex:548-550`) even when the binomial denominator is strictly
positive: for `n = 2`, `j = 0` (`1`-indexed `j = 1`), and `r = 2 ∈ [-4, 4]`, the binomial
denominator is `7 > 0` and the binomial ratio equals `3 / 7`, whereas for every `τ`,
`ℙ(σ(0) = +1 | ∀ i < 0, σ(i) = τ(i)) = 1 / 2 ≠ 3 / 7`. -/
theorem fact_single_marginal_unconstrained_r_counterexample
    (τ : MVAssignment (Fin (2 * 2))) :
    seqSumCount (2 * 2 - 0) (2 - 2) + seqSumCount (2 * 2 - 0) (-2 - 2) = 7 ∧
      ((seqSumCount (2 * 2 - 1) (1 - 2) +
          seqSumCount (2 * 2 - 1) (-3 - 2) : ℕ) : ℝ) /
        ((seqSumCount (2 * 2 - 0) (2 - 2) +
            seqSumCount (2 * 2 - 0) (-2 - 2) : ℕ) : ℝ) = 3 / 7 ∧
      uniformCondProb (Subtype (C2nValid 2))
        (fun σ ↦ σ.1 ⟨0, by omega⟩ = .mountain)
        (fun σ ↦ ∀ i : Fin (2 * 2), (i : ℕ) < 0 → σ.1 i = τ i) = 1 / 2 ∧
      ((1 / 2 : ℝ) ≠ 3 / 7) := by
  have hden : seqSumCount 4 0 + seqSumCount 4 (-4) = 7 := by decide
  have hnum : seqSumCount 3 (-1) + seqSumCount 3 (-5) = 3 := by decide
  have hprob : uniformCondProb (Subtype (C2nValid 2))
      (fun σ ↦ σ.1 ⟨0, by omega⟩ = .mountain)
      (fun σ ↦ ∀ i : Fin (2 * 2), (i : ℕ) < 0 → σ.1 i = τ i) = 1 / 2 := by
    have h0 := (fact_single_marginal (n := 2) (by omega) (j := 0) (by omega) τ
      (r := 0) (by simp [prefixSum_zero]) (by decide)).1
    have h1 := fact_single_marginal_sum (n := 2) (by omega) (j := 0) (by omega)
      (r := 0) (by decide)
    have hn0 : seqSumCount 3 1 + seqSumCount 3 (-3) = 4 := by decide
    have hd0 : seqSumCount 4 2 + seqSumCount 4 (-2) = 8 := by decide
    rw [h0, h1]
    simp only [Nat.sub_zero, sub_zero, hn0, hd0]
    norm_num
  refine ⟨hden, ?_, hprob, by norm_num⟩
  simp only [Nat.sub_zero, show (1 : ℤ) - 2 = -1 by omega, show (-3 : ℤ) - 2 = -5 by omega,
    sub_self, show (-2 : ℤ) - 2 = -4 by omega, hnum, hden]
  norm_num

/-! ### 4.1.4 Linear-time sequential perfect sampler (`\label{pr:single-vertex-uniform}`) -/

/-- Exact mountain marginal probability at step `j` given running prefix sum `r`, with fallback
`1 / 2` on unreachable zero-extension prefixes or `j ≥ 2 * n`. -/
noncomputable def mountainMarginalProb (n j : ℕ) (r : ℤ) : ℝ :=
  if j < 2 * n ∧ validSuffixCount n j r ≠ 0 then
    ((seqSumCount (2 * n - (j + 1)) (1 - r) +
        seqSumCount (2 * n - (j + 1)) (-3 - r) : ℕ) : ℝ) / (validSuffixCount n j r : ℝ)
  else 1 / 2

lemma mountainMarginalProb_def : mountainMarginalProb = fun (n j : ℕ) (r : ℤ) ↦
    if j < 2 * n ∧ validSuffixCount n j r ≠ 0 then
      ((seqSumCount (2 * n - (j + 1)) (1 - r) +
          seqSumCount (2 * n - (j + 1)) (-3 - r) : ℕ) : ℝ) / (validSuffixCount n j r : ℝ)
    else 1 / 2 := by rfl

lemma mountainMarginalProb_apply (n j : ℕ) (r : ℤ) : mountainMarginalProb n j r =
    if j < 2 * n ∧ validSuffixCount n j r ≠ 0 then
      ((seqSumCount (2 * n - (j + 1)) (1 - r) +
          seqSumCount (2 * n - (j + 1)) (-3 - r) : ℕ) : ℝ) / (validSuffixCount n j r : ℝ)
    else 1 / 2 := by rfl

private lemma mountainMarginalProb_num_eq (n j : ℕ) (r : ℤ) :
    seqSumCount (2 * n - (j + 1)) (1 - r) + seqSumCount (2 * n - (j + 1)) (-3 - r) =
      validSuffixCount n (j + 1) (r + 1) := by
  rw [validSuffixCount_apply, show 2 - (r + 1) = 1 - r by omega,
    show -2 - (r + 1) = -3 - r by omega]

/-- Every `mountainMarginalProb n j r` lies in `[0, 1]`. -/
theorem mountainMarginalProb_mem_Icc (n j : ℕ) (r : ℤ) :
    0 ≤ mountainMarginalProb n j r ∧ mountainMarginalProb n j r ≤ 1 := by
  rw [mountainMarginalProb_apply]; split_ifs with h
  · rcases h with ⟨hj, hne⟩; rw [mountainMarginalProb_num_eq]
    have hpos : (0 : ℝ) < (validSuffixCount n j r : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hne
    have hle : validSuffixCount n (j + 1) (r + 1) ≤ validSuffixCount n j r := by
      rw [validSuffixCount_eq_add hj r]; omega
    exact ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hpos),
      (div_le_one hpos).mpr (by exact_mod_cast hle)⟩
  · constructor <;> norm_num

/-- Step transition probability of choosing sign `s` at step `j` given running prefix sum `r`. -/
noncomputable def stepProb (n j : ℕ) (r : ℤ) (s : CreaseSign) : ℝ :=
  match s with
  | .mountain => mountainMarginalProb n j r
  | .valley => 1 - mountainMarginalProb n j r

lemma stepProb_def : stepProb = fun (n j : ℕ) (r : ℤ) (s : CreaseSign) ↦
    match s with
    | .mountain => mountainMarginalProb n j r
    | .valley => 1 - mountainMarginalProb n j r := by rfl

@[simp, grind =]
lemma stepProb_mountain (n j : ℕ) (r : ℤ) :
    stepProb n j r .mountain = mountainMarginalProb n j r := by rfl

@[simp, grind =]
lemma stepProb_valley (n j : ℕ) (r : ℤ) :
    stepProb n j r .valley = 1 - mountainMarginalProb n j r := by rfl

/-- `stepProb n j r` is a valid probability distribution on `CreaseSign` for all `n, j, r`. -/
theorem isProbDist_stepProb (n j : ℕ) (r : ℤ) : IsProbDist (stepProb n j r) := by
  have hb := mountainMarginalProb_mem_Icc n j r
  refine ⟨fun s ↦ by cases s <;> [exact hb.1; (rw [stepProb_valley]; linarith)], ?_⟩
  rw [show (Finset.univ : Finset CreaseSign) = {.mountain, .valley} from rfl,
    Finset.sum_pair (by decide)]; simp

/-- Exact one-step suffix-count telescoping identity across reachable and unreachable states. -/
theorem validSuffixCount_mul_stepProb {n j : ℕ} (hj : j < 2 * n) (r : ℤ) (s : CreaseSign) :
    (validSuffixCount n j r : ℝ) * stepProb n j r s =
      (validSuffixCount n (j + 1) (r + s.toInt) : ℝ) := by
  have hrec := validSuffixCount_eq_add hj r
  by_cases hne : validSuffixCount n j r = 0
  · have hz1 : validSuffixCount n (j + 1) (r + 1) = 0 := by omega
    have hz2 : validSuffixCount n (j + 1) (r - 1) = 0 := by omega
    cases s <;> simp [hne, hz1, hz2, show r + (-1 : ℤ) = r - 1 by omega]
  · have hneR : (validSuffixCount n j r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne
    have hm : mountainMarginalProb n j r =
        (validSuffixCount n (j + 1) (r + 1) : ℝ) / (validSuffixCount n j r : ℝ) := by
      rw [mountainMarginalProb_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hj, hne⟩ h,
        mountainMarginalProb_num_eq]
    cases s
    · rw [stepProb_mountain, hm, CreaseSign.toInt_mountain]; exact mul_div_cancel₀ _ hneR
    · rw [stepProb_valley, hm, CreaseSign.toInt_valley, show r + -1 = r - 1 by omega]
      have hcast : (validSuffixCount n j r : ℝ) =
          (validSuffixCount n (j + 1) (r + 1) : ℝ) +
            (validSuffixCount n (j + 1) (r - 1) : ℝ) := by exact_mod_cast hrec
      field_simp [hneR]; linarith

/-- Sequential perfect sampler distribution on `MVAssignment (Fin (2 * n))`. -/
noncomputable def seqSamplerDist (n : ℕ) (σ : MVAssignment (Fin (2 * n))) : ℝ :=
  ∏ j : Fin (2 * n), stepProb n j.1 (∑ i : Fin j.1, (σ ⟨i.1, lt_trans i.2 j.2⟩).toInt) (σ j)

lemma seqSamplerDist_def (n : ℕ) : seqSamplerDist n = fun σ : MVAssignment (Fin (2 * n)) ↦
    ∏ j : Fin (2 * n),
      stepProb n j.1 (∑ i : Fin j.1, (σ ⟨i.1, lt_trans i.2 j.2⟩).toInt) (σ j) := by rfl

lemma seqSamplerDist_apply (n : ℕ) (σ : MVAssignment (Fin (2 * n))) : seqSamplerDist n σ =
    ∏ j : Fin (2 * n),
      stepProb n j.1 (∑ i : Fin j.1, (σ ⟨i.1, lt_trans i.2 j.2⟩).toInt) (σ j) := by rfl

/-- Operational step count `2 * n` of the sequential perfect sampler on $C_{2n}$. -/
def seqSamplerSteps (n : ℕ) : ℕ := 2 * n

lemma seqSamplerSteps_def : seqSamplerSteps = fun n : ℕ ↦ 2 * n := by rfl

@[simp, grind =]
lemma seqSamplerSteps_apply (n : ℕ) : seqSamplerSteps n = 2 * n := by rfl

/-- `seqSamplerSteps n` equals the number of product factors `Fintype.card (Fin (2 * n))` in
`seqSamplerDist n` and satisfies `(seqSamplerSteps n : ℝ) ≤ 2 * n` (`O(n)`). -/
theorem seqSamplerSteps_eq_card_and_linear (n : ℕ) :
    seqSamplerSteps n = Fintype.card (Fin (2 * n)) ∧ (seqSamplerSteps n : ℝ) ≤ 2 * (n : ℝ) := by
  simp [seqSamplerSteps_apply]

private lemma validSuffixCount_mul_partial_prod (n : ℕ) (σ : MVAssignment (Fin (2 * n))) :
    ∀ {k : ℕ} (hk : k ≤ 2 * n),
      (validSuffixCount n 0 0 : ℝ) *
          (∏ j : Fin k, stepProb n j.1 (prefixSum j.1 σ) (σ ⟨j.1, lt_of_lt_of_le j.2 hk⟩)) =
        (validSuffixCount n k (prefixSum k σ) : ℝ)
  | 0, _ => by simp
  | k + 1, hk => by
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [← mul_assoc, validSuffixCount_mul_partial_prod n σ (Nat.le_of_succ_le hk),
      validSuffixCount_mul_stepProb (Nat.lt_of_succ_le hk), ← prefixSum_succ]

/-- **Telescoping product formula** (`\label{pr:single-vertex-uniform}`): for `1 ≤ n`,
`seqSamplerDist n σ` equals `1 / |Ω|` on `C2nValid n` and `0` outside. -/
theorem seqSamplerDist_eq_ite {n : ℕ} (hn : 1 ≤ n) (σ : MVAssignment (Fin (2 * n))) :
    seqSamplerDist n σ =
      if C2nValid n σ then 1 / (Fintype.card (Subtype (C2nValid n)) : ℝ) else 0 := by
  have hprod : seqSamplerDist n σ = ∏ j : Fin (2 * n), stepProb n j.1 (prefixSum j.1 σ) (σ j) := by
    rw [seqSamplerDist_apply]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [prefixSum_eq_sum_fin (le_of_lt j.2) σ]
  have htel := validSuffixCount_mul_partial_prod n σ (le_rfl : 2 * n ≤ 2 * n)
  rw [← hprod, validSuffixCount_zero_zero n, validSuffixCount_full n σ] at htel
  have hcard_ne : (Fintype.card (Subtype (C2nValid n)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (card_c2nValid_pos hn))
  split_ifs at htel ⊢ with hvalid
  · simp only [Nat.cast_one] at htel; exact eq_one_div_of_mul_eq_one_right htel
  · simp only [Nat.cast_zero] at htel; exact (mul_eq_zero.mp htel).resolve_left hcard_ne

/-- `seqSamplerDist n` vanishes outside `C2nValid n` for `1 ≤ n`. -/
theorem seqSamplerDist_eq_zero_of_not_c2nValid {n : ℕ} (hn : 1 ≤ n)
    {σ : MVAssignment (Fin (2 * n))} (h : ¬ C2nValid n σ) : seqSamplerDist n σ = 0 := by
  rw [seqSamplerDist_eq_ite hn σ, ite_eq_right_iff.mpr fun hc ↦ absurd hc h]

/-- For `1 ≤ n`, `seqSamplerDist n` is a probability distribution on
`MVAssignment (Fin (2 * n))`. -/
theorem isProbDist_seqSamplerDist {n : ℕ} (hn : 1 ≤ n) : IsProbDist (seqSamplerDist n) := by
  refine ⟨fun σ ↦ by rw [seqSamplerDist_eq_ite hn σ]; split_ifs <;> [positivity; exact le_rfl], ?_⟩
  simp_rw [seqSamplerDist_eq_ite hn]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (card_c2nValid_pos hn)))

/-- Restricted to `Subtype (C2nValid n)`, `seqSamplerDist n` coincides with
`uniformDist (Subtype (C2nValid n))`. -/
theorem seqSamplerDist_subtype_eq_uniformDist {n : ℕ} (hn : 1 ≤ n) :
    (fun σ : Subtype (C2nValid n) ↦ seqSamplerDist n σ.1) =
      uniformDist (Subtype (C2nValid n)) := by
  ext σ
  rw [seqSamplerDist_eq_ite hn σ.1, ite_eq_left_iff.mpr fun h ↦ absurd σ.2 h,
    uniformDist_apply, one_div]

/-- **Perfect linear-time sampler on $C_{2n}$** (`\label{pr:single-vertex-uniform}`): for `1 ≤ n`,
`seqSamplerDist n` is a probability distribution supported on `C2nValid n` whose restriction to
`Subtype (C2nValid n)` equals `uniformDist (Subtype (C2nValid n))` (zero TV distance) and runs in
`seqSamplerSteps n = 2 * n` steps. -/
theorem pr_single_vertex_uniform {n : ℕ} (hn : 1 ≤ n) :
    IsProbDist (seqSamplerDist n) ∧
      (∀ σ : MVAssignment (Fin (2 * n)),
        seqSamplerDist n σ =
          if C2nValid n σ then 1 / (Fintype.card (Subtype (C2nValid n)) : ℝ) else 0) ∧
      (fun σ : Subtype (C2nValid n) ↦ seqSamplerDist n σ.1) =
        uniformDist (Subtype (C2nValid n)) ∧
      tvDistVec (fun σ : Subtype (C2nValid n) ↦ seqSamplerDist n σ.1)
        (uniformDist (Subtype (C2nValid n))) = 0 ∧
      seqSamplerSteps n = 2 * n := by
  refine ⟨isProbDist_seqSamplerDist hn, seqSamplerDist_eq_ite hn,
    seqSamplerDist_subtype_eq_uniformDist hn, ?_, rfl⟩
  rw [seqSamplerDist_subtype_eq_uniformDist hn, tvDistVec_self]

/-! ### 4.1.4 Explicit `Fin.foldl` sequential algorithm and i.i.d. `[0, 1)` pushforward law -/

/-- Single-step $O(1)$ update of the linear-time perfect sampler on $C_{2n}$: given the
running prefix sum `st.1` and partial assignment `st.2`, compare uniform draw `u j` against
`mountainMarginalProb n j.1 st.1`, update `st.2` at `j`, and increment `st.1` by `s.toInt`. -/
@[expose] noncomputable def singleVertexSamplerStep (n : ℕ) (u : Fin (2 * n) → ℝ)
    (st : ℤ × MVAssignment (Fin (2 * n))) (j : Fin (2 * n)) :
    ℤ × MVAssignment (Fin (2 * n)) :=
  (st.1 + (if u j < mountainMarginalProb n j.1 st.1 then CreaseSign.mountain else .valley).toInt,
    Function.update st.2 j
      (if u j < mountainMarginalProb n j.1 st.1 then .mountain else .valley))

lemma singleVertexSamplerStep_def (n : ℕ) (u : Fin (2 * n) → ℝ)
    (st : ℤ × MVAssignment (Fin (2 * n))) (j : Fin (2 * n)) :
    singleVertexSamplerStep n u st j =
      (st.1 + (if u j < mountainMarginalProb n j.1 st.1 then
          CreaseSign.mountain else .valley).toInt,
        Function.update st.2 j
          (if u j < mountainMarginalProb n j.1 st.1 then .mountain else .valley)) := rfl

/-- Explicit `2 * n`-step `Fin.foldl` sequential perfect sampler
(`\label{pr:single-vertex-uniform}`, `main.tex:540-565`) mapping i.i.d. uniform `[0, 1)` draws
`u : Fin (2 * n) → ℝ` to an MV assignment on $C_{2n}$ in `seqSamplerSteps n = 2 * n` $O(1)$-time
iterations. -/
@[expose] noncomputable def singleVertexPerfectSampler (n : ℕ) (u : Fin (2 * n) → ℝ) :
    MVAssignment (Fin (2 * n)) :=
  (Fin.foldl (2 * n) (singleVertexSamplerStep n u) (0, fun _ ↦ .mountain)).2

lemma singleVertexPerfectSampler_def (n : ℕ) (u : Fin (2 * n) → ℝ) :
    singleVertexPerfectSampler n u =
      (Fin.foldl (2 * n) (singleVertexSamplerStep n u) (0, fun _ ↦ .mountain)).2 := rfl

private noncomputable def samplerPartial (n : ℕ) (u : Fin (2 * n) → ℝ) (k : ℕ) (hk : k ≤ 2 * n) :
    ℤ × MVAssignment (Fin (2 * n)) :=
  Fin.foldl k (fun st (i : Fin k) ↦ singleVertexSamplerStep n u st ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
    (0, fun _ ↦ .mountain)

private lemma samplerPartial_succ (n : ℕ) (u : Fin (2 * n) → ℝ) {k : ℕ} (hk : k + 1 ≤ 2 * n) :
    samplerPartial n u (k + 1) hk =
      singleVertexSamplerStep n u (samplerPartial n u k (Nat.le_of_succ_le hk)) ⟨k, hk⟩ := by
  simp only [samplerPartial, Fin.foldl_succ_last, Fin.val_castSucc, Fin.val_last]

private lemma samplerPartial_invariant (n : ℕ) (u : Fin (2 * n) → ℝ) :
    ∀ {k : ℕ} (hk : k ≤ 2 * n),
      (samplerPartial n u k hk).1 = prefixSum k (samplerPartial n u k hk).2 ∧
      (∀ (j : ℕ) (hj : j < k),
        (samplerPartial n u k hk).2 ⟨j, lt_of_lt_of_le hj hk⟩ =
          if u ⟨j, lt_of_lt_of_le hj hk⟩ <
              mountainMarginalProb n j
                (samplerPartial n u j (le_of_lt (lt_of_lt_of_le hj hk))).1 then
            .mountain else .valley)
  | 0, _ => ⟨by simp [samplerPartial], fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    obtain ⟨ih_sum, ih_val⟩ := samplerPartial_invariant n u (Nat.le_of_succ_le hk)
    rw [samplerPartial_succ n u hk]
    let st := samplerPartial n u k (Nat.le_of_succ_le hk)
    let s : CreaseSign :=
      if u ⟨k, hk⟩ < mountainMarginalProb n k st.1 then .mountain else .valley
    have hpre : prefixSum k (Function.update st.2 ⟨k, hk⟩ s) = prefixSum k st.2 :=
      prefixSum_congr fun i hi ↦ Function.update_of_ne (Fin.ne_of_val_ne hi.ne) s st.2
    refine ⟨?_, fun j hj ↦ ?_⟩
    · dsimp only [singleVertexSamplerStep]
      rw [prefixSum_succ hk, Function.update_self, hpre, ih_sum]
    · by_cases hjk : j = k
      · subst hjk
        dsimp only [singleVertexSamplerStep]
        rw [Function.update_self]
      · have hlt : j < k := by omega
        dsimp only [singleVertexSamplerStep]
        rw [Function.update_of_ne (Fin.ne_of_val_ne hjk)]
        exact ih_val j hlt

private noncomputable def samplerCoordSet (n : ℕ) (σ : MVAssignment (Fin (2 * n)))
    (j : Fin (2 * n)) : Set ℝ :=
  match σ j with
  | .mountain => Set.Iio (mountainMarginalProb n j.1 (prefixSum j.1 σ))
  | .valley => Set.Ici (mountainMarginalProb n j.1 (prefixSum j.1 σ))

private lemma singleVertexPerfectSampler_eq_iff (n : ℕ) (u : Fin (2 * n) → ℝ)
    (σ : MVAssignment (Fin (2 * n))) :
    singleVertexPerfectSampler n u = σ ↔ u ∈ Set.univ.pi (samplerCoordSet n σ) := by
  have hfull : singleVertexPerfectSampler n u = (samplerPartial n u (2 * n) le_rfl).2 := rfl
  obtain ⟨hsum, hval⟩ := samplerPartial_invariant n u (le_rfl : 2 * n ≤ 2 * n)
  constructor
  · intro heq j _
    have hj := hval j.1 j.2
    rw [← hfull, heq] at hj
    have hpre : (samplerPartial n u j.1 (le_of_lt j.2)).1 = prefixSum j.1 σ := by
      obtain ⟨hsj, hvj⟩ := samplerPartial_invariant n u (le_of_lt j.2)
      rw [hsj]
      refine prefixSum_congr fun i hi ↦ ?_
      have hi1 := hvj i.1 hi
      have hi2 := hval i.1 (lt_trans hi j.2)
      rw [← hfull, heq] at hi2
      exact hi1.trans hi2.symm
    rw [hpre] at hj
    dsimp only [samplerCoordSet]
    cases hσj : σ j
    · rw [hσj] at hj
      simp only [Set.mem_Iio]
      by_contra hnot
      rw [ite_eq_right hnot] at hj
      exact absurd hj.symm (by decide)
    · rw [hσj] at hj
      simp only [Set.mem_Ici, not_lt.mp fun hlt ↦ by
        rw [ite_eq_left hlt] at hj; exact absurd hj (by decide)]
  · intro hmem
    have hagree : ∀ (k : ℕ) (hk : k ≤ 2 * n) (i : ℕ) (hi : i < k),
        (samplerPartial n u k hk).2 ⟨i, lt_of_lt_of_le hi hk⟩ =
          σ ⟨i, lt_of_lt_of_le hi hk⟩ := by
      intro k
      induction k with
      | zero => intro _ _ hi; exact absurd hi (Nat.not_lt_zero _)
      | succ k ih =>
        intro hk i hi
        obtain ⟨_, hvk⟩ := samplerPartial_invariant n u hk
        by_cases hik : i = k
        · subst hik
          rw [hvk i (Nat.lt_succ_self i)]
          obtain ⟨hsi, _⟩ := samplerPartial_invariant n u (Nat.le_of_succ_le hk)
          have hpre : prefixSum i (samplerPartial n u i (Nat.le_of_succ_le hk)).2 =
              prefixSum i σ :=
            prefixSum_congr fun idx hidx ↦ ih (Nat.le_of_succ_le hk) idx.1 hidx
          rw [hsi, hpre]
          have hm := hmem ⟨i, hk⟩ (Set.mem_univ _)
          dsimp only [samplerCoordSet] at hm
          cases hσi : σ ⟨i, hk⟩
          · rw [hσi] at hm; exact ite_eq_left hm
          · rw [hσi] at hm; exact ite_eq_right (not_lt.mpr hm)
        · have hlt : i < k := by omega
          rw [samplerPartial_succ n u hk]
          dsimp only [singleVertexSamplerStep]
          rw [Function.update_of_ne (Fin.ne_of_val_ne hik)]
          exact ih (Nat.le_of_succ_le hk) i hlt
    rw [hfull]
    ext j
    exact hagree (2 * n) le_rfl j.1 j.2

/-- **Pushforward law of the explicit `Fin.foldl` sequential sampler**
(`\label{pr:single-vertex-uniform}`, `main.tex:540-565`): under the i.i.d. uniform `[0, 1)` product
measure `Measure.pi (fun _ : Fin (2 * n) ↦ volume.restrict (Set.Ico 0 1))`, the output distribution
of the `2 * n`-step `singleVertexPerfectSampler n` equals `seqSamplerDist n` (hence is uniform on
`C2nValid n` and `0` outside for all `1 ≤ n`). -/
theorem measure_pi_singleVertexPerfectSampler_eq (n : ℕ) (σ : MVAssignment (Fin (2 * n))) :
    (MeasureTheory.Measure.pi fun _ : Fin (2 * n) ↦
        MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1))
      {u : Fin (2 * n) → ℝ | singleVertexPerfectSampler n u = σ} =
      ENNReal.ofReal (seqSamplerDist n σ) := by
  have hset : {u : Fin (2 * n) → ℝ | singleVertexPerfectSampler n u = σ} =
      Set.univ.pi (samplerCoordSet n σ) := by
    ext u; exact singleVertexPerfectSampler_eq_iff n u σ
  rw [hset, MeasureTheory.Measure.pi_pi]
  have hcoord : ∀ j : Fin (2 * n),
      (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)) (samplerCoordSet n σ j) =
        ENNReal.ofReal (stepProb n j.1 (prefixSum j.1 σ) (σ j)) := fun j ↦ by
    let p := mountainMarginalProb n j.1 (prefixSum j.1 σ)
    obtain ⟨hp0, hp1⟩ := mountainMarginalProb_mem_Icc n j.1 (prefixSum j.1 σ)
    dsimp only [samplerCoordSet]
    cases hσj : σ j
    · rw [MeasureTheory.Measure.restrict_apply measurableSet_Iio]
      have hinter : Set.Iio p ∩ Set.Ico (0 : ℝ) 1 = Set.Ico 0 p := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, lt_of_lt_of_le h2 hp1⟩⟩
      rw [hinter, Real.volume_Ico, sub_zero, stepProb_mountain]
    · rw [MeasureTheory.Measure.restrict_apply measurableSet_Ici]
      have hinter : Set.Ici p ∩ Set.Ico (0 : ℝ) 1 = Set.Ico p 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, le_trans hp0 h1, h2⟩⟩
      rw [hinter, Real.volume_Ico, stepProb_valley]
  simp_rw [hcoord]
  have hprod : seqSamplerDist n σ = ∏ j : Fin (2 * n), stepProb n j.1 (prefixSum j.1 σ) (σ j) := by
    rw [seqSamplerDist_apply]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [prefixSum_eq_sum_fin (le_of_lt j.2) σ]
  rw [hprod, ENNReal.ofReal_prod_of_nonneg
    (fun j _ ↦ (isProbDist_stepProb n j.1 (prefixSum j.1 σ)).nonneg (σ j))]

end Papers.arxiv_2502_04279
