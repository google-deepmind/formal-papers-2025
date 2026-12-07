module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Narayan Ravi, Ilan Shomorony,
   "Fundamental Limits of Non-Adaptive Group Testing with Markovian Correlation",
   arXiv:2501.12588 (v3), https://arxiv.org/abs/2501.12588. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12588.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Second-Moment Variance Bounds and Concentration for Stationary Two-State Markov Chains

Second-moment bounds and Chebyshev concentration inequalities for counting functionals of the
stationary two-state Markov infection model from Aditya Narayan Ravi and Ilan Shomorony,
*"Fundamental Limits of Non-Adaptive Group Testing with Markovian Correlation"*
(`arXiv:2501.12588v3`, Section II, Section IV-B, and Appendix C).

## Main declarations

- **Counting functions on `Fin n → Bool`**: `burstStartCount`, `burstStartCount_zero`,
  `burstStartCount_one`, `burstStartCount_le`, `inBlockBurstStartCount`, `infectedBlockCount`,
  `infectedBlockCount_le`, `infectedBlockCount_le_defectiveCount`.
- **Finite-PMF Chebyshev inequality**: `pmf_real_abs_sub_ge_le`,
  `sum_toReal_card_filter_sub_sq_le`.
- **Stationary second-moment and variance bounds**: `sum_toReal_defectiveCount`,
  `sum_toReal_defectiveCount_sub_sq_le`, `sum_toReal_burstStartCount`,
  `sum_toReal_burstStartCount_sub_sq_le`, `sum_toReal_inBlockBurstStartCount_sub_sq_le`,
  `sum_toReal_infectedBlockCount`, `sum_toReal_infectedBlockCount_sub_sq_le`.
- **Asymptotic concentration under `markovInfectionPMF`**: `tendsto_prob_burstStartCount_lt`,
  `tendsto_prob_defectiveCount_gt`, `tendsto_prob_infectedBlockCount_gt`,
  `tendsto_prob_exists_inBlockBurstStart`.

## Source correspondence

- **Section II & Appendix C (`Problem_Statement/problemstatement.tex`, `Appendix/Converse.tex`)**:
  Concentration of infection burst starts (`burstStartCount`) and total defective items
  (`InformationTheory.defectiveCount`) around `k' log₂ n` and `(k' / β) log₂ n`:
  `burstStartCount`, `sum_toReal_burstStartCount`, `sum_toReal_burstStartCount_sub_sq_le`,
  `tendsto_prob_burstStartCount_lt`, `sum_toReal_defectiveCount`,
  `sum_toReal_defectiveCount_sub_sq_le`, `tendsto_prob_defectiveCount_gt`.
- **Section IV-B (`Proof_of_thm_1/proof.tex`)**:
  Concentration of the infected-block count (`infectedBlockCount`) around `m q̃`:
  `infectedBlockCount`, `infectedBlockCount_le`, `infectedBlockCount_le_defectiveCount`,
  `sum_toReal_infectedBlockCount`, `sum_toReal_infectedBlockCount_sub_sq_le`,
  `tendsto_prob_infectedBlockCount_gt`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_12588

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal Topology

/-! ### Counting functions on `Fin n → Bool` -/

section CountingFunctions

/-- Number of infection burst starts (`u i = false` and `u (i + 1) = true`) in `u : Fin n → Bool`
(`0` when `n ≤ 1`). -/
def burstStartCount (n : ℕ) (u : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin (n - 1) ↦
    u ⟨i.1, by omega⟩ = false ∧ u ⟨i.1 + 1, by omega⟩ = true).card

/-- Definitional unfolding of `burstStartCount`. -/
lemma burstStartCount_def (n : ℕ) (u : Fin n → Bool) :
    burstStartCount n u = (Finset.univ.filter fun i : Fin (n - 1) ↦
      u ⟨i.1, by omega⟩ = false ∧ u ⟨i.1 + 1, by omega⟩ = true).card := by rfl

/-- Evaluation formula for `burstStartCount`. -/
@[simp, grind =]
lemma burstStartCount_apply (n : ℕ) (u : Fin n → Bool) :
    burstStartCount n u = (Finset.univ.filter fun i : Fin (n - 1) ↦
      u ⟨i.1, by omega⟩ = false ∧ u ⟨i.1 + 1, by omega⟩ = true).card := by rfl

/-- When `n ≤ 1`, `burstStartCount n u = 0`. -/
lemma burstStartCount_of_le_one {n : ℕ} (hn : n ≤ 1) (u : Fin n → Bool) :
    burstStartCount n u = 0 := by
  have : n - 1 = 0 := by omega
  simp [this]

/-- At `n = 0`, `burstStartCount 0 u = 0`. -/
lemma burstStartCount_zero (u : Fin 0 → Bool) : burstStartCount 0 u = 0 :=
  burstStartCount_of_le_one (Nat.zero_le 1) u

/-- At `n = 1`, `burstStartCount 1 u = 0`. -/
lemma burstStartCount_one (u : Fin 1 → Bool) : burstStartCount 1 u = 0 :=
  burstStartCount_of_le_one le_rfl u

/-- Every vector `u : Fin n → Bool` has at most `n - 1` burst starts. -/
lemma burstStartCount_le (n : ℕ) (u : Fin n → Bool) : burstStartCount n u ≤ n - 1 :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin (n - 1))

/-- Number of blocks `ℓ : Fin m` whose first two coordinates `(ℓ * C, ℓ * C + 1)` form an
infection burst start `(false, true)` (defined as `0` when `C < 2`). -/
def inBlockBurstStartCount (m C : ℕ) (u : Fin (m * C) → Bool) : ℕ :=
  if hC : 2 ≤ C then
    (Finset.univ.filter fun ℓ : Fin m ↦
      u ⟨ℓ.1 * C, by nlinarith [ℓ.2, hC]⟩ = false ∧
      u ⟨ℓ.1 * C + 1, by nlinarith [ℓ.2, hC]⟩ = true).card
  else 0

/-- Definitional unfolding of `inBlockBurstStartCount` for `2 ≤ C`. -/
lemma inBlockBurstStartCount_def {m C : ℕ} (hC : 2 ≤ C) (u : Fin (m * C) → Bool) :
    inBlockBurstStartCount m C u =
      (Finset.univ.filter fun ℓ : Fin m ↦
        u ⟨ℓ.1 * C, by nlinarith [ℓ.2, hC]⟩ = false ∧
        u ⟨ℓ.1 * C + 1, by nlinarith [ℓ.2, hC]⟩ = true).card := by
  simp only [inBlockBurstStartCount, dite_eq_left hC]

/-- Number of infected blocks of size `C` in `u : Fin (m * C) → Bool`. -/
def infectedBlockCount (m C : ℕ) (u : Fin (m * C) → Bool) : ℕ :=
  (Finset.univ.filter fun ℓ : Fin m ↦ isBlockInfected m C u ℓ = true).card

/-- Definitional unfolding of `infectedBlockCount`. -/
lemma infectedBlockCount_def (m C : ℕ) (u : Fin (m * C) → Bool) :
    infectedBlockCount m C u =
      (Finset.univ.filter fun ℓ : Fin m ↦ isBlockInfected m C u ℓ = true).card := by rfl

/-- Evaluation formula for `infectedBlockCount`. -/
@[simp, grind =]
lemma infectedBlockCount_apply (m C : ℕ) (u : Fin (m * C) → Bool) :
    infectedBlockCount m C u =
      (Finset.univ.filter fun ℓ : Fin m ↦ isBlockInfected m C u ℓ = true).card := by rfl

/-- With `m = 0` blocks, `infectedBlockCount 0 C u = 0`. -/
lemma infectedBlockCount_zero_left (C : ℕ) (u : Fin (0 * C) → Bool) :
    infectedBlockCount 0 C u = 0 := by simp

/-- At most `m` blocks out of `m` can be infected. -/
lemma infectedBlockCount_le (m C : ℕ) (u : Fin (m * C) → Bool) : infectedBlockCount m C u ≤ m :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)

/-- When `0 < C`, each infected block contains at least one defective item, so
`infectedBlockCount m C u ≤ InformationTheory.defectiveCount u`. -/
lemma infectedBlockCount_le_defectiveCount {m C : ℕ} (hC : 0 < C) (u : Fin (m * C) → Bool) :
    infectedBlockCount m C u ≤ InformationTheory.defectiveCount u := by
  classical
  rw [infectedBlockCount_def, InformationTheory.defectiveCount_def]
  have hex : ∀ ℓ : Fin m, isBlockInfected m C u ℓ = true →
      ∃ r : Fin C, u ⟨ℓ.1 * C + r.1, by nlinarith [ℓ.2, r.2]⟩ = true :=
    fun ℓ hℓ ↦ (isBlockInfected_eq_true_iff m C u ℓ).mp hℓ
  let φ : Fin m → Fin (m * C) := fun ℓ ↦ if hℓ : isBlockInfected m C u ℓ = true then
      ⟨ℓ.1 * C + (Classical.choose (hex ℓ hℓ)).1,
        by nlinarith [ℓ.2, (Classical.choose (hex ℓ hℓ)).2]⟩
    else ⟨ℓ.1 * C, by nlinarith [ℓ.2, hC]⟩
  refine Finset.card_le_card_of_injOn φ (fun ℓ hℓ ↦ ?_) (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hφ ↦ ?_)
  · have hℓ' := (Finset.mem_filter.mp hℓ).2
    have hφ_eq : φ ℓ = ⟨ℓ.1 * C + (Classical.choose (hex ℓ hℓ')).1,
        by nlinarith [ℓ.2, (Classical.choose (hex ℓ hℓ')).2]⟩ := by simp only [φ, hℓ', ↓reduceDIte]
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hφ_eq ▸ Classical.choose_spec (hex ℓ hℓ')⟩)
  · have h₁ := (Finset.mem_filter.mp hℓ₁).2; have h₂ := (Finset.mem_filter.mp hℓ₂).2
    have hval : ℓ₁.1 * C + (Classical.choose (hex ℓ₁ h₁)).1 =
        ℓ₂.1 * C + (Classical.choose (hex ℓ₂ h₂)).1 := by
      simpa only [φ, h₁, h₂, ↓reduceDIte] using congrArg Fin.val hφ
    have hdiv (ℓ : Fin m) (r : Fin C) : (ℓ.1 * C + r.1) / C = ℓ.1 := by
      rw [Nat.mul_comm ℓ.1 C, Nat.mul_add_div hC, Nat.div_eq_of_lt r.2, add_zero]
    exact Fin.ext ((hdiv ℓ₁ _).symm.trans ((congrArg (· / C) hval).trans (hdiv ℓ₂ _)))

end CountingFunctions

/-! ### Finite-PMF Chebyshev inequality and indicator-sum second moments -/

section FinitePMFSecondMoment

private def cardPred {α : Type*} {k : ℕ} (P : Fin k → α → Prop) [∀ i a, Decidable (P i a)]
    (a : α) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ P i a).card

private lemma sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ ↦ μ.apply_ne_top a),
    ← tsum_fintype (L := SummationFilter.unconditional α), μ.tsum_coe, ENNReal.toReal_one]

private lemma measureReal_pmf_eq_sum_ite {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) (s : Set α) [DecidablePred (· ∈ s)] :
    (μ.toMeasure).real s = ∑ a : α, if a ∈ s then (μ a).toReal else 0 := by
  let sf : Finset α := Finset.univ.filter fun a ↦ a ∈ s
  calc (μ.toMeasure).real s = (μ.toMeasure).real (sf : Set α) := by
        rw [show (sf : Set α) = s by ext a; simp [sf]]
    _ = ∑ a ∈ sf, (μ.toMeasure).real {a} :=
        (sum_measureReal_singleton (μ := μ.toMeasure) (s := sf)).symm
    _ = ∑ a : α, if a ∈ s then (μ a).toReal else 0 := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a ∈ s <;>
        simp [ha, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]

/-- Finite-PMF Chebyshev tail bound: for any `μ : PMF α` on a finite type, `f : α → ℝ`, `m : ℝ`,
and `ε > 0`, `P(|f(a) - m| ≥ ε) ≤ E[(f(a) - m)^2] / ε^2`. -/
theorem pmf_real_abs_sub_ge_le {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) (f : α → ℝ) (m ε : ℝ) (hε : 0 < ε) :
    (μ.toMeasure).real {a : α | ε ≤ |f a - m|} ≤
      (∑ a : α, (μ a).toReal * (f a - m) ^ 2) / ε ^ 2 := by
  classical
  rw [le_div_iff₀ (sq_pos_of_pos hε), measureReal_pmf_eq_sum_ite, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases ha : ε ≤ |f a - m| <;> simp only [Set.mem_ofPred_eq, ha, ↓reduceIte, zero_mul]
  · exact mul_le_mul_of_nonneg_left
      (by nlinarith [sq_abs (f a - m), abs_nonneg (f a - m)]) ENNReal.toReal_nonneg
  · exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

private lemma sum_toReal_card_filter_eq {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) {k : ℕ} (P : Fin k → α → Prop)
    [∀ i a, Decidable (P i a)] {p : ℝ} (hp : ∀ i : Fin k, (μ.toMeasure).real {a | P i a} = p) :
    ∑ a : α, (μ a).toReal * (cardPred P a : ℝ) = (k : ℝ) * p := by
  have h1 : ∀ a : α, (μ a).toReal * (cardPred P a : ℝ) =
      ∑ i : Fin k, (μ a).toReal * if P i a then (1 : ℝ) else 0 := fun a ↦ by
    rw [cardPred, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : P i a <;> simp [h]
  simp_rw [h1]; rw [Finset.sum_comm]
  calc (∑ i : Fin k, ∑ a : α, (μ a).toReal * if P i a then (1 : ℝ) else 0)
      = ∑ _i : Fin k, p := Finset.sum_congr rfl fun i _ ↦ by
        rw [← hp i, measureReal_pmf_eq_sum_ite]
        exact Finset.sum_congr rfl fun a _ ↦ by by_cases h : P i a <;> simp [h]
    _ = (k : ℝ) * p := by simp

/-- Finite-PMF covariance-expanded second-moment bound for any indicator-sum functional
`cnt(a) = #{i : Fin k | P i a}` with constant marginal probability `p`. -/
theorem sum_toReal_card_filter_sub_sq_le {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) {k : ℕ} (P : Fin k → α → Prop)
    [∀ i a, Decidable (P i a)] {p : ℝ} (hp : ∀ i : Fin k, (μ.toMeasure).real {a | P i a} = p) :
    ∑ a : α, (μ a).toReal *
        (((Finset.univ.filter fun i : Fin k ↦ P i a).card : ℝ) - (k : ℝ) * p) ^ 2 ≤
      (k : ℝ) * p + 2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j),
        ((μ.toMeasure).real {a : α | P i a ∧ P j a} - p ^ 2) := by
  let S : α → ℝ := fun a ↦ (cardPred P a : ℝ); let m : ℝ := (k : ℝ) * p
  let c : Fin k → Fin k → ℝ := fun i j ↦ (μ.toMeasure).real {a : α | P i a ∧ P j a} - p ^ 2
  have hvar :
      ∑ a : α, (μ a).toReal * (S a - m) ^ 2 = (∑ a : α, (μ a).toReal * S a ^ 2) - m ^ 2 := by
    have hexp : ∀ a : α, (μ a).toReal * (S a - m) ^ 2 =
        (μ a).toReal * S a ^ 2 - 2 * m * ((μ a).toReal * S a) + m ^ 2 * (μ a).toReal :=
      fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [sum_toReal_card_filter_eq μ P hp, sum_pmf_toReal_eq_one]; ring
  have hsq : ∑ a : α, (μ a).toReal * S a ^ 2 =
      ∑ i : Fin k, ∑ j : Fin k, (μ.toMeasure).real {a : α | P i a ∧ P j a} := by
    have hprod : ∀ a : α, (μ a).toReal * S a ^ 2 =
        ∑ i : Fin k, ∑ j : Fin k, if P i a ∧ P j a then (μ a).toReal else 0 := fun a ↦ by
      rw [show S a = ∑ i : Fin k, if P i a then (1 : ℝ) else 0 by
          simp [S, cardPred, Finset.sum_boole], sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
          by_cases hi : P i a <;> by_cases hj : P j a <;> simp [hi, hj]
    simp_rw [hprod]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [measureReal_pmf_eq_sum_ite]
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases hij : P i a ∧ P j a <;> simp [hij]
  have hcov : ∑ a : α, (μ a).toReal * (S a - m) ^ 2 = ∑ i : Fin k, ∑ j : Fin k, c i j := by
    have hm2 : m ^ 2 = ∑ _i : Fin k, ∑ _j : Fin k, p ^ 2 := by simp [m, sq]; ring
    rw [hvar, hsq, hm2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_sub_distrib _ _).symm
  have hsplit : ∀ i : Fin k, (∑ j : Fin k, c i j) =
      c i i + (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), c i j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j < i), c i j) := fun i ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      show Finset.univ.erase i = (Finset.univ.filter fun j : Fin k ↦ i < j) ∪
          (Finset.univ.filter fun j : Fin k ↦ j < i) by
        ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        exact ⟨fun hji ↦ lt_or_gt_of_ne hji.symm, fun h ↦ h.elim ne_of_gt ne_of_lt⟩,
      Finset.sum_union (by rw [Finset.disjoint_filter]; intro j _ h1 h2; omega), add_assoc]
  have hsymm : (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j < i), c i j) =
      ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), c i j := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [c, show {a : α | P j a ∧ P i a} = {a : α | P i a ∧ P j a} from by
        ext a; exact and_comm]
  have hdiag : (∑ i : Fin k, c i i) ≤ (k : ℝ) * p := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hset : {a : α | P i a ∧ P i a} = {a : α | P i a} := by ext a; exact and_self_iff
    simp only [c, hset, hp i]; nlinarith [sq_nonneg p]
  change ∑ a : α, (μ a).toReal * (S a - m) ^ 2 ≤
    (k : ℝ) * p + 2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), c i j
  rw [hcov]; simp_rw [hsplit]; simp only [Finset.sum_add_distrib]; rw [hsymm]; linarith

end FinitePMFSecondMoment

/-! ### Stationary two-state Markov chain covariance and variance bounds -/

section StationaryMarkovBounds

private abbrev statPrefixPMF (α β : unitInterval) (h : 0 < (α : ℝ) + (β : ℝ)) (n : ℕ) :=
  twoStatePrefixPMF α β (twoStateStatPMF α β h) n

private abbrev statLaw (α β : unitInterval) (h : 0 < (α : ℝ) + (β : ℝ)) :=
  markovChainLaw (twoStateStatPMF α β h).toMeasure (twoStateKernel α β)

private lemma stat_count_sub_sq_le (α β : unitInterval) (h : 0 < (α : ℝ) + (β : ℝ))
    {n k : ℕ} (cnt : (Fin n → Bool) → ℕ) (P : Fin k → (Fin n → Bool) → Prop)
    [∀ i u, Decidable (P i u)] {p B : ℝ} (hcnt : ∀ u, cnt u = cardPred P u)
    (hp : ∀ i : Fin k, ((statPrefixPMF α β h n).toMeasure).real {u | P i u} = p)
    (hoff : (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j),
      (((statPrefixPMF α β h n).toMeasure).real {u | P i u ∧ P j u} - p ^ 2)) ≤ B) :
    ∑ u : Fin n → Bool, (statPrefixPMF α β h n u).toReal * ((cnt u : ℝ) - (k : ℝ) * p) ^ 2 ≤
      (k : ℝ) * p + 2 * B := by
  have hbase := sum_toReal_card_filter_sub_sq_le (statPrefixPMF α β h n) P hp
  have hcnt' : ∀ u, (Finset.univ.filter fun i : Fin k ↦ P i u).card = cnt u :=
    fun u ↦ (hcnt u).symm
  simp_rw [hcnt'] at hbase; linarith

private lemma geom_sum_one_sub_le_inv {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (N : ℕ) :
    (∑ d ∈ Finset.range N, (1 - β) ^ (d + 1)) ≤ 1 / β := by
  have hid : β * (∑ d ∈ Finset.range N, (1 - β) ^ d) + (1 - β) ^ N = 1 := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, pow_succ]; linear_combination ih
  refine (Finset.sum_le_sum fun d _ ↦ ?_).trans
    (by rw [le_div_iff₀' hβ0]; nlinarith [pow_nonneg (sub_nonneg.2 hβ1) N])
  rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (sub_nonneg.2 hβ1) d) (by linarith)

private lemma sum_filter_ge_add_le_geom {k : ℕ} (f : Fin k → Fin k → ℝ) (i : Fin k) (off : ℕ)
    {c β : ℝ} (hc : 0 ≤ c) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hle : ∀ d : Fin (k - (i.1 + off)),
      f i ⟨i.1 + d.1 + off, by omega⟩ ≤ c * (1 - β) ^ (d.1 + 1)) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i.1 + off ≤ j.1), f i j) ≤ c / β := by
  let e : Fin (k - (i.1 + off)) ↪ Fin k :=
    ⟨fun d ↦ ⟨i.1 + d.1 + off, by omega⟩, fun _ _ hd ↦ Fin.ext (by simpa using congrArg Fin.val hd)⟩
  have hmap : (Finset.univ.filter fun j : Fin k ↦ i.1 + off ≤ j.1) = Finset.univ.map e := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hij ↦ ⟨⟨j.1 - (i.1 + off), by omega⟩,
        Fin.ext (show i.1 + (j.1 - (i.1 + off)) + off = j.1 by omega)⟩,
      fun ⟨d, hd⟩ ↦ hd ▸ show i.1 + off ≤ i.1 + d.1 + off by omega⟩
  rw [hmap, Finset.sum_map]
  calc (∑ d : Fin (k - (i.1 + off)), f i (e d))
      ≤ c * ∑ d ∈ Finset.range (k - (i.1 + off)), (1 - β) ^ (d + 1) :=
        (Finset.sum_le_sum fun d _ ↦ hle d).trans_eq
          (by rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun d ↦ (1 - β) ^ (d + 1))])
    _ ≤ c * (1 / β) := mul_le_mul_of_nonneg_left (geom_sum_one_sub_le_inv hβ0 hβ1 _) hc
    _ = c / β := by ring

private lemma markovChainLaw_prefix_inter_shift_real {ν : Measure Bool} [IsFiniteMeasure ν]
    {κ : Kernel Bool Bool} [IsMarkovKernel κ] (m : ℕ) (A : Set (Fin (m + 1) → Bool)) (b : Bool)
    (hA : ∀ w ∈ A, w (Fin.last m) = b) (F : Set (ℕ → Bool)) (hF : MeasurableSet F) :
    (markovChainLaw ν κ).real
        (((fun x (i : Fin (m + 1)) ↦ x i.1) ⁻¹' A) ∩ ((shift Bool)^[m] ⁻¹' F)) =
      (markovChainLaw ν κ).real ((fun x (i : Fin (m + 1)) ↦ x i.1) ⁻¹' A) *
        (markovChainLaw (Measure.dirac b) κ).real F := by
  let proj : (ℕ → Bool) → (Fin (m + 1) → Bool) := fun x (i : Fin (m + 1)) ↦ x i.1
  let μ_end : Measure Bool :=
    Measure.map (fun x : ℕ → Bool ↦ x m) ((markovChainLaw ν κ).restrict (proj ⁻¹' A))
  have hμ_end : μ_end = (markovChainLaw ν κ (proj ⁻¹' A)) • Measure.dirac b := by
    refine Measure.ext_of_singleton fun y ↦ ?_
    rw [Measure.map_apply (measurable_pi_apply m) (measurableSet_singleton y),
      Measure.restrict_apply ((measurable_pi_apply m) (measurableSet_singleton y)),
      smul_apply, smul_eq_mul]
    by_cases hyb : y = b
    · subst hyb; rw [Set.inter_eq_right.2 (fun x hx ↦ hA (proj x) hx),
        Measure.dirac_apply_of_mem (Set.mem_singleton y), mul_one]
    · have hdisj : ((fun x : ℕ → Bool ↦ x m) ⁻¹' {y}) ∩ (proj ⁻¹' A) = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hxy hxA ↦ hyb (hxy.symm.trans (hA (proj x) hxA))
      rw [hdisj, measure_empty, Measure.dirac_apply' _ (measurableSet_singleton y),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 (Ne.symm hyb)), mul_zero]
  have hfin : IsFiniteMeasure ((markovChainLaw ν κ (proj ⁻¹' A)) • Measure.dirac b) := by
    rw [← hμ_end]; infer_instance
  have hraw : markovChainLaw ν κ ((proj ⁻¹' A) ∩ ((shift Bool)^[m] ⁻¹' F)) =
      markovChainLaw ν κ (proj ⁻¹' A) * markovChainLaw (Measure.dirac b) κ F := by
    rw [Set.inter_comm, ← Measure.restrict_apply ((measurable_shift.iterate m) hF),
      ← Measure.map_apply (measurable_shift.iterate m) hF,
      Measure.markovChainLaw_restrict_map_shift_iterate ν κ m MeasurableSet.of_discrete]
    have hstep : markovChainLaw μ_end κ F =
        markovChainLaw ((markovChainLaw ν κ (proj ⁻¹' A)) • Measure.dirac b) κ F := by rw [hμ_end]
    refine hstep.trans ?_
    simp only [Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hF (Kernel.measurable _).aemeasurable, lintegral_smul_measure, smul_eq_mul]
  change ((markovChainLaw ν κ) (proj ⁻¹' A ∩ (shift Bool)^[m] ⁻¹' F)).toReal =
    ((markovChainLaw ν κ) (proj ⁻¹' A)).toReal * ((markovChainLaw (Measure.dirac b) κ) F).toReal
  rw [hraw, ENNReal.toReal_mul]

private lemma markovChainLaw_dirac_eval_real (κ : Kernel Bool Bool) [IsMarkovKernel κ]
    (x : Bool) (d : ℕ) (y : Bool) :
    (markovChainLaw (Measure.dirac x) κ).real ((fun ω : ℕ → Bool ↦ ω d) ⁻¹' {y}) =
      ((κ ^ d) x).real {y} := by
  have hset : ((fun ω : ℕ → Bool ↦ ω d) ⁻¹' {y}) = {ω : ℕ → Bool | ω d = y} := rfl
  simp only [Measure.real, hset, Measure.markovChainLaw_setOf_apply_eq_comp,
    Measure.bind_apply (measurableSet_singleton y) (Kernel.measurable _).aemeasurable,
    lintegral_dirac' _ (Kernel.measurable_coe (κ ^ d) (measurableSet_singleton y))]

private lemma markovChainLaw_eval_zero_real (μ₀ : PMF Bool) (κ : Kernel Bool Bool)
    [IsMarkovKernel κ] (b : Bool) :
    (markovChainLaw μ₀.toMeasure κ).real ((fun x (j : Fin 1) ↦ x j.1) ⁻¹' {w | w 0 = b}) =
      (μ₀ b).toReal := by
  rw [show ((fun x (j : Fin 1) ↦ x j.1) ⁻¹' {w : Fin 1 → Bool | w 0 = b}) =
      (fun ω : ℕ → Bool ↦ ω 0) ⁻¹' {b} by ext ω; simp, Measure.real,
    ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton b),
    markovChainLaw_map_eval_zero, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]

private lemma twoStateStat_prefix_event_real (α β : unitInterval) (h : 0 < (α : ℝ) + (β : ℝ))
    (n : ℕ) (S : Set (Fin n → Bool)) (s : ℕ) (E : Set (ℕ → Bool)) (hE : MeasurableSet E)
    (hpre : ((fun (ω : ℕ → Bool) (j : Fin n) ↦ ω j.1) ⁻¹' S) = (shift Bool)^[s] ⁻¹' E) :
    ((statPrefixPMF α β h n).toMeasure).real S = (statLaw α β h).real E := by
  rw [toMeasure_twoStatePrefixPMF, Measure.real,
    Measure.map_apply (measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.1)
      MeasurableSet.of_discrete, hpre,
    ((measurePreserving_shift_twoStateMarkov α β h).iterate s).measure_preimage
      hE.nullMeasurableSet, Measure.real]

private lemma twoStateStat_pair_event_real (α β : unitInterval) (h : 0 < (α : ℝ) + (β : ℝ))
    (n s r : ℕ) (S : Set (Fin n → Bool)) (A : Set (Fin (r + 1) → Bool)) (b : Bool)
    (hA : ∀ w ∈ A, w (Fin.last r) = b) (F : Set (ℕ → Bool)) (hF : MeasurableSet F)
    (hpre : ((fun (ω : ℕ → Bool) (j : Fin n) ↦ ω j.1) ⁻¹' S) =
      (shift Bool)^[s] ⁻¹' (((fun ω (j : Fin (r + 1)) ↦ ω j.1) ⁻¹' A) ∩ ((shift Bool)^[r] ⁻¹' F))) :
    ((statPrefixPMF α β h n).toMeasure).real S =
      (statLaw α β h).real ((fun ω (j : Fin (r + 1)) ↦ ω j.1) ⁻¹' A) *
        (markovChainLaw (Measure.dirac b) (twoStateKernel α β)).real F := by
  rw [twoStateStat_prefix_event_real α β h n S s _
      (((measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.1) MeasurableSet.of_discrete).inter
        ((measurable_shift.iterate r) hF)) hpre,
    markovChainLaw_prefix_inter_shift_real r A b hA F hF]

private lemma twoStateStat_coord_real (α β : unitInterval) (h : 0 < (α : ℝ) + (β : ℝ))
    (n : ℕ) (i : Fin n) (b : Bool) :
    ((statPrefixPMF α β h n).toMeasure).real {u : Fin n → Bool | u i = b} =
      (twoStateStatPMF α β h b).toReal := by
  rw [twoStateStat_prefix_event_real α β h n _ 0 ((fun ω : ℕ → Bool ↦ ω i.1) ⁻¹' {b})
      ((measurable_pi_apply i.1) (measurableSet_singleton b)) rfl, Measure.real,
    ← Measure.map_apply (measurable_pi_apply i.1) (measurableSet_singleton b),
    markovChainLaw_stat_map_eval α β h i.1,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]

private lemma twoStateStat_pair_eval_real (α β : unitInterval) (h : 0 < (α : ℝ) + (β : ℝ))
    (n : ℕ) (i : Fin n) (d : ℕ) (hd : i.1 + (d + 1) < n) (b₁ b₂ : Bool) :
    ((statPrefixPMF α β h n).toMeasure).real
      {u : Fin n → Bool | u i = b₁ ∧ u ⟨i.1 + (d + 1), hd⟩ = b₂} =
      (twoStateStatPMF α β h b₁).toReal * ((twoStateKernel α β ^ (d + 1)) b₁).real {b₂} := by
  rw [twoStateStat_pair_event_real α β h n i.1 0 _ {w : Fin 1 → Bool | w 0 = b₁} b₁
      (fun _ hw ↦ hw) ((fun ω : ℕ → Bool ↦ ω (d + 1)) ⁻¹' {b₂})
      ((measurable_pi_apply (d + 1)) (measurableSet_singleton b₂))
      (by ext ω; simp [shift_iterate_apply, Nat.add_comm]),
    markovChainLaw_eval_zero_real, markovChainLaw_dirac_eval_real]

/-- Stationary expected number of defective items in `Fin n → Bool`. -/
theorem sum_toReal_defectiveCount (α β : unitInterval) (h : 0 < (α : ℝ) + (β : ℝ)) (n : ℕ) :
    ∑ u : Fin n → Bool,
      (twoStatePrefixPMF α β (twoStateStatPMF α β h) n u).toReal *
        (InformationTheory.defectiveCount u : ℝ) = (n : ℝ) * twoStateStatProb α β := by
  classical
  simp_rw [InformationTheory.defectiveCount_def]
  exact sum_toReal_card_filter_eq _ (fun (i : Fin n) (u : Fin n → Bool) ↦ u i = true) fun i ↦ by
    rw [twoStateStat_coord_real α β h n i true, toReal_twoStateStatPMF_true]

/-- Stationary second-moment variance bound for `InformationTheory.defectiveCount`:
`E[(defectiveCount(U) - n q)^2] ≤ (3 / β) n q`. -/
theorem sum_toReal_defectiveCount_sub_sq_le (α β : unitInterval)
    (h : 0 < (α : ℝ) + (β : ℝ)) (hαβ : (α : ℝ) + (β : ℝ) ≤ 1) (hβ : 0 < (β : ℝ)) (n : ℕ) :
    ∑ u : Fin n → Bool,
      (twoStatePrefixPMF α β (twoStateStatPMF α β h) n u).toReal *
        ((InformationTheory.defectiveCount u : ℝ) - (n : ℝ) * twoStateStatProb α β) ^ 2 ≤
      (3 / (β : ℝ)) * (n : ℝ) * twoStateStatProb α β := by
  classical
  let q := twoStateStatProb α β; have hq0 := twoStateStatProb_nonneg α.2.1 β.2.1
  have hq1 := twoStateStatProb_le_one α.2.1 β.2.1
  let f : Fin n → Fin n → ℝ := fun i j ↦
    ((statPrefixPMF α β h n).toMeasure).real {u : Fin n → Bool | u i = true ∧ u j = true} - q ^ 2
  have hrow : ∀ i : Fin n, (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), f i j) ≤
      q / (β : ℝ) := fun i ↦ by
    rw [show (Finset.univ.filter fun j : Fin n ↦ i < j) =
        Finset.univ.filter (fun j : Fin n ↦ i.1 + 1 ≤ j.1) by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega]
    refine sum_filter_ge_add_le_geom f i 1 hq0 hβ β.2.2 fun d ↦ ?_
    have hpair' : (((statPrefixPMF α β h n).toMeasure).real
        {u : Fin n → Bool | u i = true ∧ u ⟨i.1 + d.1 + 1, by omega⟩ = true}) =
        q * ((twoStateKernel α β ^ (d.1 + 1)) true).real {true} := by
      simpa [q, Nat.add_assoc, Nat.add_comm 1 d.1, toReal_twoStateStatPMF_true,
        ENNReal.toReal_ofReal hq0] using
        twoStateStat_pair_eval_real α β h n i d.1 (by omega) true true
    have hcov_eq : f i ⟨i.1 + d.1 + 1, by omega⟩ =
        q * (1 - q) * (1 - (α : ℝ) - (β : ℝ)) ^ (d.1 + 1) := by
      dsimp only [f]; rw [hpair']
      linear_combination q * twoStateKernel_pow_true_true_sub_stat α β h (d.1 + 1)
    have hpow_le : (1 - (α : ℝ) - (β : ℝ)) ^ (d.1 + 1) ≤ (1 - (β : ℝ)) ^ (d.1 + 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith [α.2.1]) _
    rw [hcov_eq]; exact (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hq0) hpow_le
      (pow_nonneg (by linarith) _) (mul_nonneg hq0 zero_le_one)).trans_eq (by ring)
  have h1le : (1 : ℝ) ≤ 1 / (β : ℝ) := one_le_one_div hβ β.2.2
  have hfinal : (n : ℝ) * q + 2 * ((n : ℝ) * (q / (β : ℝ))) ≤ (3 / (β : ℝ)) * (n : ℝ) * q :=
    calc (n : ℝ) * q + 2 * ((n : ℝ) * (q / (β : ℝ))) = (1 + 2 / (β : ℝ)) * ((n : ℝ) * q) := by ring
      _ ≤ (1 / (β : ℝ) + 2 / (β : ℝ)) * ((n : ℝ) * q) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (Nat.cast_nonneg n) hq0)
      _ = (3 / (β : ℝ)) * (n : ℝ) * q := by ring
  exact (stat_count_sub_sq_le α β h _ _ (fun _ ↦ InformationTheory.defectiveCount_def _)
    (fun i ↦ by rw [twoStateStat_coord_real α β h n i true, toReal_twoStateStatPMF_true])
    ((Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (by simp))).trans hfinal

private lemma twoStateStat_burst_real (α β : unitInterval) (h : 0 < (α : ℝ) + (β : ℝ))
    (n : ℕ) (i : Fin (n - 1)) :
    ((statPrefixPMF α β h n).toMeasure).real
      {u : Fin n → Bool | u ⟨i.1, by omega⟩ = false ∧ u ⟨i.1 + 1, by omega⟩ = true} =
      (1 - twoStateStatProb α β) * (α : ℝ) := by
  have hi : i.1 + 1 < n := by have := i.2; omega
  have hq1 : 0 ≤ 1 - twoStateStatProb α β := sub_nonneg.2 (twoStateStatProb_le_one α.2.1 β.2.1)
  simpa [toReal_twoStateStatPMF_false, ENNReal.toReal_ofReal hq1, pow_one,
    twoStateKernel_real_false_true] using
    twoStateStat_pair_eval_real α β h n ⟨i.1, by omega⟩ 0 hi false true

private lemma twoStateStat_burst_pair_real (α β : unitInterval) (h : 0 < (α : ℝ) + (β : ℝ))
    (n : ℕ) (i : Fin (n - 1)) (d : ℕ) (hd : i.1 + d + 2 < n - 1) :
    ((statPrefixPMF α β h n).toMeasure).real
      {u : Fin n → Bool |
        (u ⟨i.1, by omega⟩ = false ∧ u ⟨i.1 + 1, by omega⟩ = true) ∧
        (u ⟨i.1 + d + 2, by omega⟩ = false ∧ u ⟨i.1 + d + 3, by omega⟩ = true)} =
      ((1 - twoStateStatProb α β) * (α : ℝ)) *
        ((twoStateKernel α β ^ (d + 1)) true).real {false} * (α : ℝ) := by
  let A₁ : Set (Fin 2 → Bool) := {w | w 0 = false ∧ w 1 = true}
  let A₂ : Set (Fin (d + 3) → Bool) :=
    {w | w 0 = false ∧ w 1 = true ∧ w (Fin.last (d + 2)) = false}
  have hset₂ : ((fun ω (j : Fin (d + 3)) ↦ ω j.1) ⁻¹' A₂) =
      ((fun ω (j : Fin 2) ↦ ω j.1) ⁻¹' A₁) ∩
        ((shift Bool)^[1] ⁻¹' ((fun ω : ℕ → Bool ↦ ω (d + 1)) ⁻¹' {false})) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, A₂, A₁,
      shift_iterate_apply, Fin.val_zero, Fin.val_one', Fin.val_last]
    rw [show (d + 1) + 1 = d + 2 by omega]; tauto
  have hset₀ : ((fun ω (j : Fin 2) ↦ ω j.1) ⁻¹' A₁) =
      ((fun ω (j : Fin 1) ↦ ω j.1) ⁻¹' {w : Fin 1 → Bool | w 0 = false}) ∩
        ((shift Bool)^[0] ⁻¹' ((fun ω : ℕ → Bool ↦ ω 1) ⁻¹' {true})) := by ext ω; simp [A₁]
  rw [twoStateStat_pair_event_real α β h n i.1 (d + 2) _ A₂ false (fun _ hw ↦ hw.2.2)
      ((fun ω : ℕ → Bool ↦ ω 1) ⁻¹' {true}) ((measurable_pi_apply 1) (measurableSet_singleton true))
      (by ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff,
            Set.mem_singleton_iff, A₂, Fin.val_zero, Fin.val_one', Fin.val_last,
            shift_iterate_apply]; rw [Nat.zero_add, show i.1 + 1 = 1 + i.1 by omega,
            show i.1 + d + 2 = (d + 2) + i.1 by omega,
            show i.1 + d + 3 = 1 + (d + 2) + i.1 by omega]; tauto),
    hset₂, markovChainLaw_prefix_inter_shift_real 1 A₁ true (fun _ hw ↦ hw.2) _
      ((measurable_pi_apply (d + 1)) (measurableSet_singleton false)),
    hset₀, markovChainLaw_prefix_inter_shift_real 0 _ false (fun _ hw ↦ hw) _
      ((measurable_pi_apply 1) (measurableSet_singleton true)),
    markovChainLaw_eval_zero_real, toReal_twoStateStatPMF_false,
    markovChainLaw_dirac_eval_real, markovChainLaw_dirac_eval_real,
    pow_one, twoStateKernel_real_false_true]

/-- Stationary expected number of infection burst starts (`u i = false ∧ u (i + 1) = true`) for
`1 ≤ n`. -/
theorem sum_toReal_burstStartCount (α β : unitInterval) (h : 0 < (α : ℝ) + (β : ℝ))
    {n : ℕ} (_hn : 1 ≤ n) :
    ∑ u : Fin n → Bool,
      (twoStatePrefixPMF α β (twoStateStatPMF α β h) n u).toReal * (burstStartCount n u : ℝ) =
      ((n - 1 : ℕ) : ℝ) * ((1 - twoStateStatProb α β) * (α : ℝ)) := by
  classical
  simp_rw [burstStartCount_def]
  exact sum_toReal_card_filter_eq _ (fun (i : Fin (n - 1)) (u : Fin n → Bool) ↦
      u ⟨i.1, by omega⟩ = false ∧ u ⟨i.1 + 1, by omega⟩ = true)
    (twoStateStat_burst_real α β h n)

/-- Stationary second-moment variance bound for `burstStartCount` (`1 ≤ n`): since burst starts
have nonpositive pairwise covariances,
`E[(burstStartCount(U) - (n - 1)(1 - q)α)^2] ≤ (n - 1)(1 - q)α`. -/
theorem sum_toReal_burstStartCount_sub_sq_le (α β : unitInterval)
    (h : 0 < (α : ℝ) + (β : ℝ)) (hαβ : (α : ℝ) + (β : ℝ) ≤ 1) {n : ℕ} (_hn : 1 ≤ n) :
    ∑ u : Fin n → Bool,
      (twoStatePrefixPMF α β (twoStateStatPMF α β h) n u).toReal *
        ((burstStartCount n u : ℝ) -
          ((n - 1 : ℕ) : ℝ) * ((1 - twoStateStatProb α β) * (α : ℝ))) ^ 2 ≤
      ((n - 1 : ℕ) : ℝ) * ((1 - twoStateStatProb α β) * (α : ℝ)) := by
  classical
  let pB := (1 - twoStateStatProb α β) * (α : ℝ)
  have hcov_nonpos : ∀ (i j : Fin (n - 1)), i < j →
      (((statPrefixPMF α β h n).toMeasure).real {u : Fin n → Bool |
          (u ⟨i.1, by omega⟩ = false ∧ u ⟨i.1 + 1, by omega⟩ = true) ∧
          (u ⟨j.1, by omega⟩ = false ∧ u ⟨j.1 + 1, by omega⟩ = true)} - pB ^ 2) ≤ 0 := by
    intro i j hij
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hij) with hsucc | hfar
    · have hemp : {u : Fin n → Bool |
          (u ⟨i.1, by omega⟩ = false ∧ u ⟨i.1 + 1, by omega⟩ = true) ∧
          (u ⟨j.1, by omega⟩ = false ∧ u ⟨j.1 + 1, by omega⟩ = true)} = ∅ := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 htrue _; rw [show (⟨j.1, by omega⟩ : Fin n) = ⟨i.1 + 1, by omega⟩ from
          Fin.ext hsucc.symm, h1.2] at htrue; exact Bool.false_ne_true htrue.symm
      rw [hemp, measureReal_empty]; nlinarith [sq_nonneg pB]
    · set d : ℕ := j.1 - i.1 - 2
      rw [show {u : Fin n → Bool |
          (u ⟨i.1, by omega⟩ = false ∧ u ⟨i.1 + 1, by omega⟩ = true) ∧
          (u ⟨j.1, by omega⟩ = false ∧ u ⟨j.1 + 1, by omega⟩ = true)} = {u : Fin n → Bool |
            (u ⟨i.1, by omega⟩ = false ∧ u ⟨i.1 + 1, by omega⟩ = true) ∧
            (u ⟨i.1 + d + 2, by omega⟩ = false ∧ u ⟨i.1 + d + 3, by omega⟩ = true)} by
          ext u; simp only [Set.mem_ofPred_eq, show j.1 = i.1 + d + 2 by dsimp [d]; omega],
        twoStateStat_burst_pair_real α β h n i d (by omega)]
      have hpB0 : 0 ≤ pB := mul_nonneg (sub_nonneg.2 (twoStateStatProb_le_one α.2.1 β.2.1)) α.2.1
      have hprod : pB * ((twoStateKernel α β ^ (d + 1)) true).real {false} * (α : ℝ) ≤ pB ^ 2 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (twoStateKernel_pow_true_false_real_le_one_sub α β h hαβ (d + 1)) hpB0)
          α.2.1).trans_eq (by dsimp [pB]; ring)
      linarith
  simpa only [mul_zero, add_zero] using stat_count_sub_sq_le α β h (burstStartCount n) _
    (fun _ ↦ burstStartCount_def _ _) (twoStateStat_burst_real α β h n)
    (Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j hj ↦
      hcov_nonpos i j (Finset.mem_filter.mp hj).2)

/-- Stationary second-moment variance bound for `inBlockBurstStartCount` (`2 ≤ C`): since
in-block burst starts at coordinates `ℓ * C` have nonpositive pairwise covariances,
`E[(inBlockBurstStartCount(U) - m (1 - q) α)^2] ≤ m (1 - q) α`. -/
theorem sum_toReal_inBlockBurstStartCount_sub_sq_le (α β : unitInterval)
    (h : 0 < (α : ℝ) + (β : ℝ)) (hαβ : (α : ℝ) + (β : ℝ) ≤ 1) {m C : ℕ} (hC : 2 ≤ C) :
    ∑ u : Fin (m * C) → Bool,
      (twoStatePrefixPMF α β (twoStateStatPMF α β h) (m * C) u).toReal *
        ((inBlockBurstStartCount m C u : ℝ) -
          (m : ℝ) * ((1 - twoStateStatProb α β) * (α : ℝ))) ^ 2 ≤
      (m : ℝ) * ((1 - twoStateStatProb α β) * (α : ℝ)) := by
  classical
  let pB := (1 - twoStateStatProb α β) * (α : ℝ)
  let P : Fin m → (Fin (m * C) → Bool) → Prop := fun ℓ u ↦
    u ⟨ℓ.1 * C, by nlinarith [ℓ.2, hC]⟩ = false ∧
    u ⟨ℓ.1 * C + 1, by nlinarith [ℓ.2, hC]⟩ = true
  have h1 : ∀ ℓ : Fin m, ((statPrefixPMF α β h (m * C)).toMeasure).real {u | P ℓ u} = pB :=
    fun ℓ ↦ by
      have hbd : ℓ.1 * C + 2 ≤ m * C := by nlinarith [ℓ.2, hC]
      simpa only [P, pB] using
        twoStateStat_burst_real α β h (m * C) ⟨ℓ.1 * C, by omega⟩
  have hcov_nonpos : ∀ (ℓ₁ ℓ₂ : Fin m), ℓ₁ < ℓ₂ →
      (((statPrefixPMF α β h (m * C)).toMeasure).real {u | P ℓ₁ u ∧ P ℓ₂ u} - pB ^ 2) ≤ 0 := by
    intro ℓ₁ ℓ₂ hℓ
    set d : ℕ := ℓ₂.1 * C - ℓ₁.1 * C - 2
    have hgap : ℓ₁.1 * C + 2 ≤ ℓ₂.1 * C := by nlinarith [show ℓ₁.1 + 1 ≤ ℓ₂.1 from hℓ]
    have hbd2 : ℓ₂.1 * C + 2 ≤ m * C := by nlinarith [ℓ₂.2, hC]
    have hd : ℓ₁.1 * C + d + 2 < m * C - 1 := by omega
    have hbd1 : ℓ₁.1 * C < m * C - 1 := by omega
    have hset_eq : {u : Fin (m * C) → Bool | P ℓ₁ u ∧ P ℓ₂ u} =
        {u : Fin (m * C) → Bool |
          (u ⟨ℓ₁.1 * C, by omega⟩ = false ∧ u ⟨ℓ₁.1 * C + 1, by omega⟩ = true) ∧
          (u ⟨ℓ₁.1 * C + d + 2, by omega⟩ = false ∧ u ⟨ℓ₁.1 * C + d + 3, by omega⟩ = true)} := by
      ext u
      simp only [Set.mem_ofPred_eq, P, show ℓ₂.1 * C = ℓ₁.1 * C + d + 2 by omega]
    rw [hset_eq, twoStateStat_burst_pair_real α β h (m * C) ⟨ℓ₁.1 * C, hbd1⟩ d hd]
    have hpB0 : 0 ≤ pB := mul_nonneg (sub_nonneg.2 (twoStateStatProb_le_one α.2.1 β.2.1)) α.2.1
    have hprod : pB * ((twoStateKernel α β ^ (d + 1)) true).real {false} * (α : ℝ) ≤ pB ^ 2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (twoStateKernel_pow_true_false_real_le_one_sub α β h hαβ (d + 1)) hpB0)
        α.2.1).trans_eq (by dsimp [pB]; ring)
    linarith
  have hcnt : ∀ u, inBlockBurstStartCount m C u = cardPred P u := fun u ↦ by
    simp only [inBlockBurstStartCount, dite_eq_left hC, cardPred, P]
  simpa only [mul_zero, add_zero] using stat_count_sub_sq_le α β h (inBlockBurstStartCount m C) P
    hcnt h1 (Finset.sum_nonpos fun ℓ₁ _ ↦ Finset.sum_nonpos fun ℓ₂ hℓ₂ ↦
      hcov_nonpos ℓ₁ ℓ₂ (Finset.mem_filter.mp hℓ₂).2)

private lemma markovChainLaw_dirac_block_real (α β : unitInterval) (_h : 0 < (α : ℝ) + (β : ℝ))
    (x : Bool) (s c : ℕ) :
    (markovChainLaw (Measure.dirac x) (twoStateKernel α β)).real
      {ω : ℕ → Bool | ∃ r : Fin (c + 1), ω (s + r.1) = true} -
      blockInfectionProb (twoStateStatProb α β) (α : ℝ) (c + 1) =
      (((twoStateKernel α β ^ s) x).real {true} - twoStateStatProb α β) * (1 - (α : ℝ)) ^ c := by
  let κ := twoStateKernel α β; let Qx := markovChainLaw (Measure.dirac x) κ
  let E : Set (ℕ → Bool) := ⋂ r : Fin (c + 1), (fun ω : ℕ → Bool ↦ ω (s + r.1)) ⁻¹' {false}
  have hE : MeasurableSet E := MeasurableSet.iInter fun r : Fin (c + 1) ↦
    (measurable_pi_apply (s + r.1)) (measurableSet_singleton false)
  have hpre : E = (shift Bool)^[s] ⁻¹'
      ((fun ω (r : Fin (c + 1)) ↦ ω r.1) ⁻¹' {fun _ ↦ false}) := by
    ext ω; simp only [E, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
      shift_iterate_apply]; exact forall_congr' fun r ↦ by rw [Nat.add_comm]
  have hproj : Measurable (fun (ω : ℕ → Bool) (r : Fin (c + 1)) ↦ ω r.1) :=
    measurable_pi_iff.2 fun r ↦ measurable_pi_apply r.1
  have hfalse : Qx.real E = ((κ ^ s) x).real {false} * (1 - (α : ℝ)) ^ c := by
    rw [Measure.real, hpre, ← Measure.map_apply (measurable_shift.iterate s)
      (hproj (measurableSet_singleton _)), Measure.markovChainLaw_map_shift_iterate,
      ← Measure.map_apply hproj (measurableSet_singleton _),
      markovChainLaw_map_prefix_apply_singleton, Measure.bind_apply (measurableSet_singleton false)
        (Kernel.measurable _).aemeasurable,
      lintegral_dirac' _ (Kernel.measurable_coe (κ ^ s) (measurableSet_singleton false)),
      ENNReal.toReal_mul]
    simp only [κ, Measure.real, Finset.prod_const, Finset.card_fin, ENNReal.toReal_pow]
    have hff : ((twoStateKernel α β false) {false}).toReal = 1 - (α : ℝ) := by
      simpa [Measure.real] using twoStateKernel_real_false_false α β
    rw [hff]
  have hadd := measureReal_add_measureReal_compl (μ := Qx) hE; rw [probReal_univ] at hadd
  have hbool : ((κ ^ s) x).real {false} = 1 - ((κ ^ s) x).real {true} := by
    have hu := measureReal_union (μ := (κ ^ s) x)
      (Set.disjoint_singleton.2 (by decide : true ≠ false)) (measurableSet_singleton false)
    rw [Set.singleton_union, show ({true, false} : Set Bool) = Set.univ by
      ext b; cases b <;> simp, probReal_univ] at hu; linarith
  dsimp only [Qx, κ] at hadd hfalse hbool
  rw [show {ω : ℕ → Bool | ∃ r : Fin (c + 1), ω (s + r.1) = true} = Eᶜ by ext ω; simp [E],
    blockInfectionProb_succ]
  linear_combination hadd - hfalse - (1 - (α : ℝ)) ^ c * hbool

private lemma twoStateStat_block_pair_cov_le (α β : unitInterval) (h : 0 < (α : ℝ) + (β : ℝ))
    (hαβ : (α : ℝ) + (β : ℝ) ≤ 1) (m : ℕ) {C : ℕ} (hC : 0 < C)
    (ℓ₁ : Fin m) (d : ℕ) (hd : ℓ₁.1 + d + 2 < m) :
    ((statPrefixPMF α β h (m * C)).toMeasure).real
      {u : Fin (m * C) → Bool |
        isBlockInfected m C u ℓ₁ = true ∧ isBlockInfected m C u ⟨ℓ₁.1 + d + 2, hd⟩ = true} -
      (blockInfectionProb (twoStateStatProb α β) (α : ℝ) C) ^ 2 ≤
      blockInfectionProb (twoStateStatProb α β) (α : ℝ) C * (1 - (β : ℝ)) ^ (d + 1) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hC.ne'
  let κ := twoStateKernel α β; let P := statLaw α β h
  let q := twoStateStatProb α β; let qc := blockInfectionProb q (α : ℝ) (c + 1)
  let F : Set (ℕ → Bool) :=
    ⋃ r : Fin (c + 1), (fun ω : ℕ → Bool ↦ ω (((d + 1) * (c + 1) + 1) + r.1)) ⁻¹' {true}
  have hF : MeasurableSet F := MeasurableSet.iUnion fun r : Fin (c + 1) ↦
    (measurable_pi_apply (((d + 1) * (c + 1) + 1) + r.1)) (measurableSet_singleton true)
  let At : Set (Fin (c + 1) → Bool) :=
    {w | (∃ r : Fin (c + 1), w r = true) ∧ w (Fin.last c) = true}
  let Af : Set (Fin (c + 1) → Bool) :=
    {w | (∃ r : Fin (c + 1), w r = true) ∧ w (Fin.last c) = false}
  let pC : (ℕ → Bool) → (Fin (c + 1) → Bool) := fun ω r ↦ ω r.1
  have hpC : Measurable pC := measurable_pi_iff.2 fun r ↦ measurable_pi_apply r.1
  have hP0_sum : P.real (pC ⁻¹' At) + P.real (pC ⁻¹' Af) = qc := by
    have hdisj0 : Disjoint (pC ⁻¹' At) (pC ⁻¹' Af) := by
      rw [Set.disjoint_left]; rintro ω ⟨_, ht⟩ ⟨_, hf⟩
      rw [ht] at hf; exact Bool.false_ne_true hf.symm
    have h0 := prob_isBlockInfected_twoStatePrefixPMF α β h (Nat.succ_pos c) (⟨0, by omega⟩ : Fin m)
    rw [twoStateStat_prefix_event_real α β h (m * (c + 1))
      {u | isBlockInfected m (c + 1) u (⟨0, by omega⟩ : Fin m) = true} 0
      (⋃ r : Fin (c + 1), (fun ω : ℕ → Bool ↦ ω r.1) ⁻¹' {true})
      (MeasurableSet.iUnion fun r : Fin (c + 1) ↦
        (measurable_pi_apply r.1) (measurableSet_singleton true))
      (by ext ω; simp [isBlockInfected_eq_true_iff])] at h0
    rw [← measureReal_union (μ := P) hdisj0 (hpC MeasurableSet.of_discrete),
      show (pC ⁻¹' At) ∪ (pC ⁻¹' Af) =
          ⋃ r : Fin (c + 1), (fun ω : ℕ → Bool ↦ ω r.1) ⁻¹' {true} by
        ext ω; simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion,
          Set.mem_singleton_iff, pC, At, Af, Fin.val_last]; cases ω c <;> simp]
    exact h0
  have hcov_eq : ((statPrefixPMF α β h (m * (c + 1))).toMeasure).real
        {u : Fin (m * (c + 1)) → Bool | isBlockInfected m (c + 1) u ℓ₁ = true ∧
          isBlockInfected m (c + 1) u ⟨ℓ₁.1 + d + 2, hd⟩ = true} - qc ^ 2 =
        P.real (pC ⁻¹' At) * ((markovChainLaw (Measure.dirac true) κ).real F - qc) +
          P.real (pC ⁻¹' Af) * ((markovChainLaw (Measure.dirac false) κ).real F - qc) := by
    have hdisj : Disjoint ((pC ⁻¹' At) ∩ ((shift Bool)^[c] ⁻¹' F))
        ((pC ⁻¹' Af) ∩ ((shift Bool)^[c] ⁻¹' F)) := by
      rw [Set.disjoint_left]; rintro ω ⟨⟨_, ht⟩, _⟩ ⟨⟨_, hf⟩, _⟩
      rw [ht] at hf; exact Bool.false_ne_true hf.symm
    have hpair_eq : ((statPrefixPMF α β h (m * (c + 1))).toMeasure).real
          {u : Fin (m * (c + 1)) → Bool | isBlockInfected m (c + 1) u ℓ₁ = true ∧
            isBlockInfected m (c + 1) u ⟨ℓ₁.1 + d + 2, hd⟩ = true} =
          P.real (pC ⁻¹' At) * (markovChainLaw (Measure.dirac true) κ).real F +
            P.real (pC ⁻¹' Af) * (markovChainLaw (Measure.dirac false) κ).real F := by
      rw [twoStateStat_prefix_event_real α β h (m * (c + 1)) _ (ℓ₁.1 * (c + 1))
          (((pC ⁻¹' At) ∩ ((shift Bool)^[c] ⁻¹' F)) ∪ ((pC ⁻¹' Af) ∩ ((shift Bool)^[c] ⁻¹' F)))
          (((hpC MeasurableSet.of_discrete).inter ((measurable_shift.iterate c) hF)).union
            ((hpC MeasurableSet.of_discrete).inter ((measurable_shift.iterate c) hF)))
          (by ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union,
                Set.mem_inter_iff, Set.mem_iUnion, Set.mem_singleton_iff,
                isBlockInfected_eq_true_iff, pC, At, Af, F, shift_iterate_apply, Fin.val_last]
              have hidx₂ (r : Fin (c + 1)) : (ℓ₁.1 + d + 2) * (c + 1) + r.1 =
                  (((d + 1) * (c + 1) + 1) + r.1 + c) + ℓ₁.1 * (c + 1) := by ring
              simp_rw [Nat.add_comm (ℓ₁.1 * (c + 1)), hidx₂]
              exact ⟨fun ⟨h1, h2⟩ ↦ (Bool.eq_false_or_eq_true (ω (c + ℓ₁.1 * (c + 1)))).elim
                  (fun hc ↦ Or.inl ⟨⟨h1, hc⟩, h2⟩) (fun hc ↦ Or.inr ⟨⟨h1, hc⟩, h2⟩),
                fun h ↦ h.elim (fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩) (fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩)⟩),
        measureReal_union hdisj
          ((hpC MeasurableSet.of_discrete).inter ((measurable_shift.iterate c) hF)),
        markovChainLaw_prefix_inter_shift_real c At true (fun _ hw ↦ hw.2) F hF,
        markovChainLaw_prefix_inter_shift_real c Af false (fun _ hw ↦ hw.2) F hF]
    rw [hpair_eq]; linear_combination qc * hP0_sum
  have hF_set : F =
      {ω : ℕ → Bool | ∃ r : Fin (c + 1), ω (((d + 1) * (c + 1) + 1) + r.1) = true} := by
    ext ω; simp [F]
  have hq0 := twoStateStatProb_nonneg α.2.1 β.2.1
  have hdiff_t : (markovChainLaw (Measure.dirac true) κ).real F - qc ≤ (1 - (β : ℝ)) ^ (d + 1) := by
    rw [hF_set, markovChainLaw_dirac_block_real α β h true ((d + 1) * (c + 1) + 1) c,
      twoStateKernel_pow_true_true_sub_stat α β h]
    have hpow_α : (1 - (α : ℝ)) ^ c ≤ 1 := pow_le_one₀ (sub_nonneg.2 α.2.2) (by linarith [α.2.1])
    have hpow_ab : (1 - (α : ℝ) - (β : ℝ)) ^ ((d + 1) * (c + 1) + 1) ≤ (1 - (β : ℝ)) ^ (d + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith [α.2.1]) _).trans
        (pow_le_pow_of_le_one (sub_nonneg.2 β.2.2) (by linarith [β.2.1]) (by nlinarith))
    exact (mul_le_mul (mul_le_mul (by linarith) hpow_ab (pow_nonneg (by linarith) _) zero_le_one)
      hpow_α (pow_nonneg (sub_nonneg.2 α.2.2) c)
      (mul_nonneg zero_le_one (pow_nonneg (sub_nonneg.2 β.2.2) _))).trans_eq (by ring)
  have hdiff_f : (markovChainLaw (Measure.dirac false) κ).real F - qc ≤ 0 := by
    rw [hF_set, markovChainLaw_dirac_block_real α β h false ((d + 1) * (c + 1) + 1) c]
    have hfx : ((κ ^ ((d + 1) * (c + 1) + 1)) false).real {true} - q =
        -q * (1 - (α : ℝ) - (β : ℝ)) ^ ((d + 1) * (c + 1) + 1) := by
      linear_combination twoStateKernel_pow_true_true_sub_stat α β h ((d + 1) * (c + 1) + 1) -
        twoStateKernel_pow_sub_real α β ((d + 1) * (c + 1) + 1)
    have hpow0 : 0 ≤ (1 - (α : ℝ) - (β : ℝ)) ^ ((d + 1) * (c + 1) + 1) := pow_nonneg (by linarith) _
    rw [hfx]; nlinarith [mul_nonneg (mul_nonneg hq0 hpow0) (pow_nonneg (sub_nonneg.2 α.2.2) c)]
  have hAt_le : P.real (pC ⁻¹' At) ≤ qc := by
    have h0 : 0 ≤ P.real (pC ⁻¹' Af) := measureReal_nonneg; linarith
  have hqc0 := blockInfectionProb_nonneg hq0 α.2.1 α.2.2 (c + 1)
  have ht_le : P.real (pC ⁻¹' At) * ((markovChainLaw (Measure.dirac true) κ).real F - qc) ≤
      qc * (1 - (β : ℝ)) ^ (d + 1) := by
    by_cases hdt : 0 ≤ (markovChainLaw (Measure.dirac true) κ).real F - qc
    · exact mul_le_mul hAt_le hdiff_t hdt hqc0
    · push Not at hdt; exact (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg hdt.le).trans
        (mul_nonneg hqc0 (pow_nonneg (sub_nonneg.2 β.2.2) _))
  have hf_le : P.real (pC ⁻¹' Af) * ((markovChainLaw (Measure.dirac false) κ).real F - qc) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg hdiff_f
  rw [hcov_eq]; change _ ≤ qc * (1 - (β : ℝ)) ^ (d + 1); linarith

/-- Stationary expected number of infected blocks of size `C` (`0 < C`). -/
theorem sum_toReal_infectedBlockCount (α β : unitInterval) (h : 0 < (α : ℝ) + (β : ℝ))
    (m : ℕ) {C : ℕ} (hC : 0 < C) :
    ∑ u : Fin (m * C) → Bool,
      (twoStatePrefixPMF α β (twoStateStatPMF α β h) (m * C) u).toReal *
        (infectedBlockCount m C u : ℝ) =
      (m : ℝ) * blockInfectionProb (twoStateStatProb α β) (α : ℝ) C := by
  classical
  simp_rw [infectedBlockCount_def]
  exact sum_toReal_card_filter_eq _
    (fun (ℓ : Fin m) (u : Fin (m * C) → Bool) ↦ isBlockInfected m C u ℓ = true)
    (prob_isBlockInfected_twoStatePrefixPMF α β h hC)

/-- Stationary second-moment variance bound for `infectedBlockCount` (`0 < C`, `0 < β`):
`E[(infectedBlockCount(U) - m q̃)^2] ≤ (3 + 2 / β) m q̃`. -/
theorem sum_toReal_infectedBlockCount_sub_sq_le (α β : unitInterval)
    (h : 0 < (α : ℝ) + (β : ℝ)) (hαβ : (α : ℝ) + (β : ℝ) ≤ 1) (hβ : 0 < (β : ℝ))
    (m : ℕ) {C : ℕ} (hC : 0 < C) :
    ∑ u : Fin (m * C) → Bool,
      (twoStatePrefixPMF α β (twoStateStatPMF α β h) (m * C) u).toReal *
        ((infectedBlockCount m C u : ℝ) -
          (m : ℝ) * blockInfectionProb (twoStateStatProb α β) (α : ℝ) C) ^ 2 ≤
      (3 + 2 / (β : ℝ)) * (m : ℝ) * blockInfectionProb (twoStateStatProb α β) (α : ℝ) C := by
  classical
  let qc := blockInfectionProb (twoStateStatProb α β) (α : ℝ) C
  have hqc0 := blockInfectionProb_nonneg (twoStateStatProb_nonneg α.2.1 β.2.1) α.2.1 α.2.2 C
  let f : Fin m → Fin m → ℝ := fun ℓ₁ ℓ₂ ↦
    ((statPrefixPMF α β h (m * C)).toMeasure).real {u : Fin (m * C) → Bool |
      isBlockInfected m C u ℓ₁ = true ∧ isBlockInfected m C u ℓ₂ = true} - qc ^ 2
  have hrow : ∀ ℓ₁ : Fin m, (∑ ℓ₂ ∈ Finset.univ.filter (fun ℓ₂ : Fin m ↦ ℓ₁ < ℓ₂), f ℓ₁ ℓ₂) ≤
      qc + qc / (β : ℝ) := fun ℓ₁ ↦ by
    let S₁ := Finset.univ.filter (fun ℓ₂ : Fin m ↦ ℓ₂.1 = ℓ₁.1 + 1)
    let S₂ := Finset.univ.filter (fun ℓ₂ : Fin m ↦ ℓ₁.1 + 2 ≤ ℓ₂.1)
    rw [show (Finset.univ.filter fun ℓ₂ : Fin m ↦ ℓ₁ < ℓ₂) = S₁ ∪ S₂ by
          ext ℓ₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            S₁, S₂, Fin.lt_def]; omega,
        Finset.sum_union (by rw [Finset.disjoint_filter]; intro ℓ₂ _ h1 h2; omega)]
    have hS₁ : (∑ ℓ₂ ∈ S₁, f ℓ₁ ℓ₂) ≤ qc := by
      have hsub : S₁.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb ↦
        Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      have hterm : ∀ ℓ₂ ∈ S₁, f ℓ₁ ℓ₂ ≤ qc := fun ℓ₂ _ ↦ by
        have hmono : ((statPrefixPMF α β h (m * C)).toMeasure).real {u : Fin (m * C) → Bool |
              isBlockInfected m C u ℓ₁ = true ∧ isBlockInfected m C u ℓ₂ = true} ≤
            ((statPrefixPMF α β h (m * C)).toMeasure).real
              {u : Fin (m * C) → Bool | isBlockInfected m C u ℓ₁ = true} :=
          measureReal_mono fun _ hu ↦ hu.1
        rw [prob_isBlockInfected_twoStatePrefixPMF α β h hC ℓ₁] at hmono
        dsimp only [f]; nlinarith [sq_nonneg qc]
      calc (∑ ℓ₂ ∈ S₁, f ℓ₁ ℓ₂) ≤ (S₁.card : ℝ) * qc := (Finset.sum_le_sum hterm).trans_eq (by simp)
        _ ≤ 1 * qc := mul_le_mul_of_nonneg_right (by exact_mod_cast hsub) hqc0
        _ = qc := one_mul qc
    have hS₂ : (∑ ℓ₂ ∈ S₂, f ℓ₁ ℓ₂) ≤ qc / (β : ℝ) :=
      sum_filter_ge_add_le_geom f ℓ₁ 2 hqc0 hβ β.2.2 fun d ↦
        twoStateStat_block_pair_cov_le α β h hαβ m hC ℓ₁ d.1 (by omega)
    linarith
  have hfinal : (m : ℝ) * qc + 2 * ((m : ℝ) * (qc + qc / (β : ℝ))) =
      (3 + 2 / (β : ℝ)) * (m : ℝ) * qc := by ring
  exact (stat_count_sub_sq_le α β h (infectedBlockCount m C) _
    (fun _ ↦ infectedBlockCount_def _ _ _) (prob_isBlockInfected_twoStatePrefixPMF α β h hC)
    ((Finset.sum_le_sum fun ℓ₁ _ ↦ hrow ℓ₁).trans_eq (by simp [mul_add]))).trans_eq hfinal

end StationaryMarkovBounds

/-! ### Asymptotic concentration under `markovInfectionPMF` -/

section AsymptoticConcentration

private lemma tendsto_logb_two_natCast : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

private lemma eventually_markovAlphaUnit_params {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ1 : (β : ℝ) < 1) : ∀ᶠ n : ℕ in atTop,
      1 < n ∧ (markovAlphaUnit k' n : ℝ) = markovAlpha k' n ∧
      (markovAlphaUnit k' n : ℝ) + (β : ℝ) ≤ 1 := by
  filter_upwards [eventually_gt_atTop 1, coe_markovAlphaUnit_eq_eventually hk',
    (tendsto_markovAlpha_atTop k').eventually_lt_const (sub_pos.2 hβ1)] with n hn hunit hαβ
  exact ⟨hn, hunit, by rw [hunit]; linarith⟩

private lemma tendsto_mul_markovStationaryQ_atTop {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) {g : ℕ → ℕ} (hg : Tendsto g atTop atTop) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ c * (g n : ℝ) * markovStationaryQ (markovAlpha k' (g n)) β)
      atTop atTop := by
  refine ((tendsto_const_nhds (x := c).mul
      ((tendsto_markovStationaryQ_div_markovAsymptoticQ hk'.ne' hβ).comp hg)).pos_mul_atTop
    (by positivity)
    ((Tendsto.const_mul_atTop (div_pos hk' hβ) tendsto_logb_two_natCast).comp hg)).congr' ?_
  filter_upwards [hg.eventually (eventually_gt_atTop 1)] with n hn
  have hn0 : (g n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog0 : Real.logb 2 (g n : ℝ) ≠ 0 :=
    (Real.logb_pos (by norm_num) (by exact_mod_cast hn)).ne'
  dsimp only [Function.comp_def]; rw [markovAsymptoticQ_def]
  field_simp [hn0, hlog0, hk'.ne', hβ.ne']

private lemma chebyshev_gt_bound {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) (f : α → ℝ) {mean thr c η : ℝ}
    (hm : 0 < mean) (hη : 0 < η) (hm_le : mean ≤ thr)
    (hvar : ∑ a : α, (μ a).toReal * (f a - mean) ^ 2 ≤ c * mean) :
    (μ.toMeasure).real {a : α | (1 + η) * thr < f a} ≤ (c / η ^ 2) / mean := by
  have hsub : {a : α | (1 + η) * thr < f a} ⊆ {a : α | η * mean ≤ |f a - mean|} := fun a ha ↦ by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have h1 : (1 + η) * mean ≤ (1 + η) * thr := mul_le_mul_of_nonneg_left hm_le (by linarith)
    exact (show η * mean ≤ f a - mean by linarith).trans (le_abs_self _)
  calc (μ.toMeasure).real {a : α | (1 + η) * thr < f a}
      ≤ (μ.toMeasure).real {a : α | η * mean ≤ |f a - mean|} := measureReal_mono hsub
    _ ≤ (∑ a : α, (μ a).toReal * (f a - mean) ^ 2) / (η * mean) ^ 2 :=
        pmf_real_abs_sub_ge_le _ _ _ _ (mul_pos hη hm)
    _ ≤ (c * mean) / (η * mean) ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
    _ = (c / η ^ 2) / mean := by field_simp [hm.ne', hη.ne']

private lemma chebyshev_lt_bound {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) (f : α → ℝ) {mean thr c δ : ℝ}
    (hm : 0 < mean) (hδ : 0 < δ) (hthr : (1 - δ) * thr ≤ (1 - δ / 2) * mean)
    (hvar : ∑ a : α, (μ a).toReal * (f a - mean) ^ 2 ≤ c * mean) :
    (μ.toMeasure).real {a : α | f a < (1 - δ) * thr} ≤ (c / (δ / 2) ^ 2) / mean := by
  have hsub : {a : α | f a < (1 - δ) * thr} ⊆
      {a : α | (δ / 2) * mean ≤ |f a - mean|} := fun a ha ↦ by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    exact (show (δ / 2) * mean ≤ -(f a - mean) by linarith).trans (neg_le_abs _)
  calc (μ.toMeasure).real {a : α | f a < (1 - δ) * thr}
      ≤ (μ.toMeasure).real {a : α | (δ / 2) * mean ≤ |f a - mean|} := measureReal_mono hsub
    _ ≤ (∑ a : α, (μ a).toReal * (f a - mean) ^ 2) / ((δ / 2) * mean) ^ 2 :=
        pmf_real_abs_sub_ge_le _ _ _ _ (mul_pos (half_pos hδ) hm)
    _ ≤ (c * mean) / ((δ / 2) * mean) ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
    _ = (c / (δ / 2) ^ 2) / mean := by field_simp [hm.ne', hδ.ne']

/-- Lower-tail concentration of infection burst starts (`burstStartCount n u < (1 - δ) k' log₂ n`)
under `markovInfectionPMF k' β hβ n`. -/
theorem tendsto_prob_burstStartCount_lt {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) (hβ1 : (β : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ((markovInfectionPMF k' β hβ n).toMeasure).real
        {u : Fin n → Bool | (burstStartCount n u : ℝ) < (1 - δ) * (k' * Real.logb 2 n)})
      atTop (nhds 0) := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hnonpos : (1 - δ) * (k' * Real.logb 2 n) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 hδ1)
      (mul_nonneg hk'.le (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn.le)))
    rw [show {u : Fin n → Bool |
          (burstStartCount n u : ℝ) < (1 - δ) * (k' * Real.logb 2 n)} = ∅ by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact hnonpos.trans (Nat.cast_nonneg _), measureReal_empty]
  · let meanB : ℕ → ℝ := fun n ↦
      ((n - 1 : ℕ) : ℝ) * ((1 - markovStationaryQ (markovAlpha k' n) β) * markovAlpha k' n)
    have hratio : Tendsto (fun n : ℕ ↦ meanB n / (k' * Real.logb 2 n)) atTop (nhds 1) := by
      have hsub1 : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ))⁻¹) atTop (nhds (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        rw [sub_zero] at h1; refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [Nat.cast_ne_zero.mpr hn.ne']
      have hq0 :
          Tendsto (fun n : ℕ ↦ 1 - markovStationaryQ (markovAlpha k' n) β) atTop (nhds 1) := by
        simpa [markovStationaryQ_def] using tendsto_const_nhds.sub
          ((tendsto_markovAlpha_atTop k').div
            ((tendsto_markovAlpha_atTop k').add tendsto_const_nhds) (by simpa using hβ.ne'))
      refine (hsub1.mul hq0).congr' ?_ |>.trans (by rw [mul_one])
      filter_upwards [eventually_gt_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hlog0 : Real.logb 2 (n : ℝ) ≠ 0 :=
        (Real.logb_pos (by norm_num) (by exact_mod_cast hn)).ne'
      dsimp only [meanB]; rw [markovAlpha_def]; field_simp [hn0, hlog0, hk'.ne']
    have hev_ratio :
        ∀ᶠ n : ℕ in atTop, 1 - δ < (1 - δ / 2) * (meanB n / (k' * Real.logb 2 n)) :=
      (tendsto_const_nhds (x := 1 - δ / 2).mul hratio).eventually (eventually_gt_nhds (by linarith))
    have hmean_top : Tendsto meanB atTop atTop := by
      refine (hratio.pos_mul_atTop zero_lt_one
        (Tendsto.const_mul_atTop hk' tendsto_logb_two_natCast)).congr' ?_
      filter_upwards [eventually_gt_atTop 1] with n hn
      exact div_mul_cancel₀ _
        (mul_ne_zero hk'.ne' (Real.logb_pos (by norm_num) (by exact_mod_cast hn)).ne')
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa using tendsto_const_nhds.div_atTop hmean_top :
        Tendsto (fun n : ℕ ↦ (1 / (δ / 2) ^ 2) / meanB n) atTop (nhds 0))
    filter_upwards [eventually_markovAlphaUnit_params hk' hβ1, hev_ratio] with n ⟨hn, hunit, hαβ⟩ hr
    have hkl_pos : 0 < k' * Real.logb 2 n :=
      mul_pos hk' (Real.logb_pos (by norm_num) (by exact_mod_cast hn))
    have hα_pos : 0 < markovAlpha k' n := markovAlpha_pos_of_lt hk' hn
    have hm_pos : 0 < meanB n := mul_pos (Nat.cast_pos.mpr (by omega))
      (mul_pos (sub_pos.2 (markovStationaryQ_lt_one hα_pos.le hβ)) hα_pos)
    have hthr : (1 - δ) * (k' * Real.logb 2 n) ≤ (1 - δ / 2) * meanB n := by
      have hmul := mul_le_mul_of_nonneg_right hr.le hkl_pos.le
      rwa [mul_assoc, div_mul_cancel₀ _ hkl_pos.ne'] at hmul
    have hvar := sum_toReal_burstStartCount_sub_sq_le (markovAlphaUnit k' n) β
      (add_pos_of_nonneg_of_pos (markovAlphaUnit k' n).2.1 hβ) hαβ (by omega : 1 ≤ n)
    have hmean_eq : ((n - 1 : ℕ) : ℝ) *
        ((1 - twoStateStatProb (markovAlphaUnit k' n) β) *
          (markovAlphaUnit k' n : ℝ)) = meanB n := by
      dsimp only [meanB]; rw [hunit, markovStationaryQ_eq_twoStateStatProb]
    rw [hmean_eq, ← markovInfectionPMF_def k' β hβ n] at hvar
    exact chebyshev_lt_bound _ _ hm_pos hδ hthr (by simpa only [one_mul] using hvar)

/-- Upper-tail concentration of total defective items
(`(1 + η) * (k' / β * log₂ n) < defectiveCount u`) under `markovInfectionPMF k' β hβ n`. -/
theorem tendsto_prob_defectiveCount_gt {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) (hβ1 : (β : ℝ) < 1) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ ((markovInfectionPMF k' β hβ n).toMeasure).real
        {u : Fin n → Bool |
          (1 + η) * (k' / (β : ℝ) * Real.logb 2 n) < (InformationTheory.defectiveCount u : ℝ)})
      atTop (nhds 0) := by
  let meanD : ℕ → ℝ := fun n ↦ (n : ℝ) * markovStationaryQ (markovAlpha k' n) β
  have hmean_top : Tendsto meanD atTop atTop := by
    simpa [meanD] using tendsto_mul_markovStationaryQ_atTop hk' hβ tendsto_id zero_lt_one
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using tendsto_const_nhds.div_atTop hmean_top :
      Tendsto (fun n : ℕ ↦ ((3 / (β : ℝ)) / η ^ 2) / meanD n) atTop (nhds 0))
  filter_upwards [eventually_markovAlphaUnit_params hk' hβ1] with n ⟨hn, hunit, hαβ⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast hn)
  have hα_pos : 0 < markovAlpha k' n := markovAlpha_pos_of_lt hk' hn
  have hm_pos : 0 < meanD n := mul_pos hn_pos (markovStationaryQ_pos hα_pos hβ.le)
  have hm_le : meanD n ≤ k' / (β : ℝ) * Real.logb 2 n := by
    have hα_nn : 0 ≤ k' * Real.logb 2 n / (n : ℝ) := by simpa [markovAlpha_def] using hα_pos.le
    dsimp only [meanD]; rw [markovStationaryQ_def, markovAlpha_def]
    calc (n : ℝ) * (k' * Real.logb 2 n / (n : ℝ) / (k' * Real.logb 2 n / (n : ℝ) + (β : ℝ)))
        = (k' * Real.logb 2 n) / (k' * Real.logb 2 n / (n : ℝ) + (β : ℝ)) := by
          field_simp [hn_pos.ne']
      _ ≤ (k' * Real.logb 2 n) / (β : ℝ) :=
          div_le_div_of_nonneg_left (mul_nonneg hk'.le hlog_pos.le) hβ (le_add_of_nonneg_left hα_nn)
      _ = k' / (β : ℝ) * Real.logb 2 n := by ring
  have hvar := sum_toReal_defectiveCount_sub_sq_le (markovAlphaUnit k' n) β
    (add_pos_of_nonneg_of_pos (markovAlphaUnit k' n).2.1 hβ) hαβ hβ n
  have hmean_eq : (n : ℝ) * twoStateStatProb (markovAlphaUnit k' n) β = meanD n := by
    dsimp only [meanD]; rw [hunit, markovStationaryQ_eq_twoStateStatProb]
  rw [← markovInfectionPMF_def k' β hβ n, mul_assoc, hmean_eq] at hvar
  exact chebyshev_gt_bound _ _ hm_pos hη hm_le hvar

/-- Upper-tail concentration of the infected-block count
(`(1 + η) * (m * blockInfectionProb q_{mC} α_{mC} C) < infectedBlockCount m C u`) for fixed
block size `C > 0` as `m → ∞`. -/
theorem tendsto_prob_infectedBlockCount_gt {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) (hβ1 : (β : ℝ) < 1) {C : ℕ} (hC : 0 < C) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun m : ℕ ↦ ((markovInfectionPMF k' β hβ (m * C)).toMeasure).real
        {u : Fin (m * C) → Bool | (1 + η) * ((m : ℝ) *
            blockInfectionProb (markovStationaryQ (markovAlpha k' (m * C)) β)
              (markovAlpha k' (m * C)) C) < (infectedBlockCount m C u : ℝ)})
      atTop (nhds 0) := by
  let meanB : ℕ → ℝ := fun m ↦ (m : ℝ) *
    blockInfectionProb (markovStationaryQ (markovAlpha k' (m * C)) β) (markovAlpha k' (m * C)) C
  have hmulC : Tendsto (fun m : ℕ ↦ m * C) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun m hm ↦ hm.trans (Nat.le_mul_of_pos_right m hC)⟩
  have hev_params := hmulC.eventually (eventually_markovAlphaUnit_params hk' hβ1)
  have hmean_top : Tendsto meanB atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_mul_markovStationaryQ_atTop hk' hβ hmulC (by positivity : (0 : ℝ) < 1 / (C : ℝ)))
    filter_upwards [hev_params] with m ⟨_, hunit, _⟩
    have hα0 : 0 ≤ markovAlpha k' (m * C) := markovAlpha_nonneg hk'.le (m * C)
    have hα1 : markovAlpha k' (m * C) ≤ 1 := by rw [← hunit]; exact (markovAlphaUnit k' (m * C)).2.2
    have hq1 := (markovStationaryQ_lt_one hα0 hβ).le
    have hq_le_qc : markovStationaryQ (markovAlpha k' (m * C)) β ≤
        blockInfectionProb (markovStationaryQ (markovAlpha k' (m * C)) β)
          (markovAlpha k' (m * C)) C := by
      rw [blockInfectionProb_def]
      have hpow : (1 - markovAlpha k' (m * C)) ^ (C - 1) ≤ 1 :=
        pow_le_one₀ (sub_nonneg.2 hα1) (by linarith)
      nlinarith [sub_nonneg.2 hq1]
    have hC0 : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
    dsimp only [meanB]
    calc (1 / (C : ℝ)) * ((m * C : ℕ) : ℝ) * markovStationaryQ (markovAlpha k' (m * C)) β
        = (m : ℝ) * markovStationaryQ (markovAlpha k' (m * C)) β := by
          rw [Nat.cast_mul]; field_simp [hC0]
      _ ≤ meanB m := mul_le_mul_of_nonneg_left hq_le_qc (Nat.cast_nonneg m)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using tendsto_const_nhds.div_atTop hmean_top :
      Tendsto (fun m : ℕ ↦ ((3 + 2 / (β : ℝ)) / η ^ 2) / meanB m) atTop (nhds 0))
  filter_upwards [hev_params, eventually_gt_atTop 0] with m ⟨hn, hunit, hαβ⟩ hm0
  have hα_pos : 0 < markovAlpha k' (m * C) := markovAlpha_pos_of_lt hk' hn
  have hq_pos : 0 < markovStationaryQ (markovAlpha k' (m * C)) β :=
    markovStationaryQ_pos hα_pos hβ.le
  have hm_pos : 0 < meanB m := mul_pos (Nat.cast_pos.mpr hm0)
    (blockInfectionProb_pos hq_pos.le (markovStationaryQ_lt_one hα_pos.le hβ) hα_pos.le
      (by linarith [hβ]) (Or.inl hq_pos))
  have hvar := sum_toReal_infectedBlockCount_sub_sq_le (markovAlphaUnit k' (m * C)) β
    (add_pos_of_nonneg_of_pos (markovAlphaUnit k' (m * C)).2.1 hβ) hαβ hβ m hC
  have hmean_eq : (m : ℝ) *
      blockInfectionProb (twoStateStatProb (markovAlphaUnit k' (m * C)) β)
        (markovAlphaUnit k' (m * C) : ℝ) C = meanB m := by
    dsimp only [meanB]; rw [hunit, markovStationaryQ_eq_twoStateStatProb]
  rw [← markovInfectionPMF_def k' β hβ (m * C), mul_assoc, hmean_eq] at hvar
  exact chebyshev_gt_bound _ _ hm_pos hη le_rfl hvar

/-- Under `markovInfectionPMF k' β hβ (m * C)` with `2 ≤ C`, `0 < k'`, and `0 < β < 1`, the
probability that at least one block `ℓ : Fin m` has `(u (ℓ * C), u (ℓ * C + 1)) = (false, true)`
converges to `1` as `m → ∞`. -/
theorem tendsto_prob_exists_inBlockBurstStart {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) (hβ1 : (β : ℝ) < 1) {C : ℕ} (hC : 2 ≤ C) :
    Tendsto (fun m : ℕ ↦ ((markovInfectionPMF k' β hβ (m * C)).toMeasure).real
        {u : Fin (m * C) → Bool | ∃ ℓ : Fin m,
          u ⟨ℓ.1 * C, by nlinarith [ℓ.2, hC]⟩ = false ∧
          u ⟨ℓ.1 * C + 1, by nlinarith [ℓ.2, hC]⟩ = true})
      atTop (nhds 1) := by
  let meanI : ℕ → ℝ := fun m ↦
    (m : ℝ) * ((1 - markovStationaryQ (markovAlpha k' (m * C)) β) * markovAlpha k' (m * C))
  have hC_pos : 0 < C := by omega
  have hmulC : Tendsto (fun m : ℕ ↦ m * C) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun m hm ↦ hm.trans (Nat.le_mul_of_pos_right m hC_pos)⟩
  have hmean_top : Tendsto meanI atTop atTop := by
    have hq0 :
        Tendsto (fun m : ℕ ↦ 1 - markovStationaryQ (markovAlpha k' (m * C)) β) atTop (nhds 1) := by
      simpa [markovStationaryQ_def] using tendsto_const_nhds.sub
        (((tendsto_markovAlpha_atTop k').div
          ((tendsto_markovAlpha_atTop k').add tendsto_const_nhds)
          (by simpa using hβ.ne')).comp hmulC)
    have hpref :
        Tendsto (fun m : ℕ ↦ (k' / (C : ℝ)) * (1 - markovStationaryQ (markovAlpha k' (m * C)) β))
          atTop (nhds (k' / (C : ℝ))) := by
      simpa using (tendsto_const_nhds (x := k' / (C : ℝ))).mul hq0
    have hlog_top : Tendsto (fun m : ℕ ↦ Real.logb 2 ((m * C : ℕ) : ℝ)) atTop atTop :=
      tendsto_logb_two_natCast.comp hmulC
    refine (hpref.pos_mul_atTop (by positivity) hlog_top).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm0
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
    have hC_ne : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC_pos.ne'
    dsimp only [meanI]
    rw [markovAlpha_def, Nat.cast_mul]
    field_simp [hm_ne, hC_ne]
  have hcompl_zero :
      Tendsto (fun m : ℕ ↦ ((markovInfectionPMF k' β hβ (m * C)).toMeasure).real
          {u : Fin (m * C) → Bool | ¬ ∃ ℓ : Fin m,
            u ⟨ℓ.1 * C, by nlinarith [ℓ.2, hC]⟩ = false ∧
            u ⟨ℓ.1 * C + 1, by nlinarith [ℓ.2, hC]⟩ = true})
        atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa using tendsto_const_nhds.div_atTop hmean_top :
        Tendsto (fun m : ℕ ↦ (1 / (1 / 2 / 2 : ℝ) ^ 2) / meanI m) atTop (nhds 0))
    filter_upwards [hmulC.eventually (eventually_markovAlphaUnit_params hk' hβ1),
      eventually_gt_atTop 0] with m ⟨hn, hunit, hαβ⟩ hm0
    have hα_pos : 0 < markovAlpha k' (m * C) := markovAlpha_pos_of_lt hk' hn
    have hm_pos : 0 < meanI m := mul_pos (Nat.cast_pos.mpr hm0)
      (mul_pos (sub_pos.2 (markovStationaryQ_lt_one hα_pos.le hβ)) hα_pos)
    have hvar := sum_toReal_inBlockBurstStartCount_sub_sq_le (markovAlphaUnit k' (m * C)) β
      (add_pos_of_nonneg_of_pos (markovAlphaUnit k' (m * C)).2.1 hβ) hαβ hC (m := m)
    have hmean_eq : (m : ℝ) *
        ((1 - twoStateStatProb (markovAlphaUnit k' (m * C)) β) *
          (markovAlphaUnit k' (m * C) : ℝ)) = meanI m := by
      dsimp only [meanI]; rw [hunit, markovStationaryQ_eq_twoStateStatProb]
    rw [hmean_eq, ← markovInfectionPMF_def k' β hβ (m * C)] at hvar
    have hsub :
        {u : Fin (m * C) → Bool | ¬ ∃ ℓ : Fin m,
          u ⟨ℓ.1 * C, by nlinarith [ℓ.2, hC]⟩ = false ∧
          u ⟨ℓ.1 * C + 1, by nlinarith [ℓ.2, hC]⟩ = true} ⊆
        {u : Fin (m * C) → Bool | (inBlockBurstStartCount m C u : ℝ) < (1 - 1 / 2) * meanI m} := by
      intro u hu
      simp only [Set.mem_ofPred_eq, not_exists] at hu ⊢
      have hcnt0 : inBlockBurstStartCount m C u = 0 := by
        simp only [inBlockBurstStartCount, dite_eq_left hC, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left, not_and]
        exact fun ℓ h0 h1 ↦ hu ℓ ⟨h0, h1⟩
      rw [hcnt0, Nat.cast_zero]
      linarith
    exact (measureReal_mono hsub).trans
      (chebyshev_lt_bound _ _ hm_pos (by norm_num)
        (by linarith : (1 - 1 / 2) * meanI m ≤ (1 - 1 / 2 / 2) * meanI m)
        (by simpa only [one_mul] using hvar))
  have hcompl_eq :
      (fun m : ℕ ↦ ((markovInfectionPMF k' β hβ (m * C)).toMeasure).real
        {u : Fin (m * C) → Bool | ∃ ℓ : Fin m,
          u ⟨ℓ.1 * C, by nlinarith [ℓ.2, hC]⟩ = false ∧
          u ⟨ℓ.1 * C + 1, by nlinarith [ℓ.2, hC]⟩ = true}) =
      fun m : ℕ ↦ 1 - ((markovInfectionPMF k' β hβ (m * C)).toMeasure).real
        {u : Fin (m * C) → Bool | ¬ ∃ ℓ : Fin m,
          u ⟨ℓ.1 * C, by nlinarith [ℓ.2, hC]⟩ = false ∧
          u ⟨ℓ.1 * C + 1, by nlinarith [ℓ.2, hC]⟩ = true} := by
    ext m
    have hadd := MeasureTheory.probReal_add_probReal_compl
      (μ := (markovInfectionPMF k' β hβ (m * C)).toMeasure)
      (s := {u : Fin (m * C) → Bool | ∃ ℓ : Fin m,
        u ⟨ℓ.1 * C, by nlinarith [ℓ.2, hC]⟩ = false ∧
        u ⟨ℓ.1 * C + 1, by nlinarith [ℓ.2, hC]⟩ = true})
      MeasurableSet.of_discrete
    change _ = 1 - ((markovInfectionPMF k' β hβ (m * C)).toMeasure).real
      ({u : Fin (m * C) → Bool | ∃ ℓ : Fin m,
        u ⟨ℓ.1 * C, by nlinarith [ℓ.2, hC]⟩ = false ∧
        u ⟨ℓ.1 * C + 1, by nlinarith [ℓ.2, hC]⟩ = true}ᶜ)
    linarith
  rw [hcompl_eq]
  simpa using tendsto_const_nhds.sub hcompl_zero

end AsymptoticConcentration

end Papers.arxiv_2501_12588

end
