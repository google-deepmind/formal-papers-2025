module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Liu, Rahul Mazumder, "MOSS:
   Multi-Objective Optimization for Stable Rule Sets", arXiv:2506.08030 (v2),
   https://arxiv.org/abs/2506.08030. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08030.Defs
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability Measures, Empirical Stability, and Binary Knapsack Reinterpretation

Formalization of the pairwise rule-set stability measures, empirical stability, binary knapsack
reinterpretation of stability selection, feasibility threshold `epsMax`, and rolling-window
suboptimal solutions from Brian Liu and Rahul Mazumder,
*MOSS: Multi-Objective Optimization for Stable Rule Sets* (`arXiv:2506.08030v2`), proved under
standard Lean axioms.

## Main results

- **Pairwise stability metrics**: symmetry, `[0, 1]` bounds, self-similarity on nonempty sets,
  and exact algebraic/order relations between Dice–Sørensen, Jaccard, Ochiai, and POG
  similarities.
- **Empirical stability & Erratum 1**: `[0, 1]` bounds, constant-family normalization,
  equivalence with the unordered-pair average, and `empiricalStabilityLiteral_counterexample`
  exhibiting the factor mismatch in the literal printed expression.
- **Binary knapsack optimality & rolling windows**: `descSortPerm`, `topKSupport`, `topKVec`,
  `epsMax`, `topKVec_isMaxOn_inSampleStability`, `mossFeasibleSet_nonempty_iff_le_epsMax`,
  and weak/strict monotonicity of `rollingWindowEps`.
-/

public section

namespace Papers.arxiv_2506_08030

noncomputable section

/-! ### Pairwise Stability Measures and Comparisons -/

section PairwiseStability

variable {α : Type*} [DecidableEq α]

/-- The Dice–Sørensen coefficient is symmetric in its two rule-set arguments. -/
theorem diceSorensen_symm (R₁ R₂ : Finset α) :
    diceSorensen R₁ R₂ = diceSorensen R₂ R₁ := by
  rw [diceSorensen_def, diceSorensen_def, Finset.inter_comm, add_comm]

/-- The Dice–Sørensen coefficient is always nonnegative. -/
theorem diceSorensen_nonneg (R₁ R₂ : Finset α) : 0 ≤ diceSorensen R₁ R₂ := by
  rw [diceSorensen_def]
  positivity

/-- The Dice–Sørensen coefficient is bounded above by `1`. -/
theorem diceSorensen_le_one (R₁ R₂ : Finset α) : diceSorensen R₁ R₂ ≤ 1 := by
  rw [diceSorensen_def]
  refine div_le_one_of_le₀ ?_ (by positivity)
  have h1 : ((R₁ ∩ R₂).card : ℝ) ≤ (R₁.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have h2 : ((R₁ ∩ R₂).card : ℝ) ≤ (R₂.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  linarith

/-- Any nonempty rule set has Dice–Sørensen coefficient `1` with itself. -/
theorem diceSorensen_self {R : Finset α} (hR : R.Nonempty) : diceSorensen R R = 1 := by
  rw [diceSorensen_def, Finset.inter_self, ← two_mul]
  have hpos : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast hR.card_pos
  exact div_self (by positivity)

/-- The Jaccard similarity is symmetric in its two rule-set arguments. -/
theorem jaccardSimilarity_symm (R₁ R₂ : Finset α) :
    jaccardSimilarity R₁ R₂ = jaccardSimilarity R₂ R₁ := by
  rw [jaccardSimilarity_def, jaccardSimilarity_def, Finset.inter_comm, Finset.union_comm]

/-- The Jaccard similarity is always nonnegative. -/
theorem jaccardSimilarity_nonneg (R₁ R₂ : Finset α) : 0 ≤ jaccardSimilarity R₁ R₂ := by
  rw [jaccardSimilarity_def]
  positivity

/-- The Jaccard similarity is bounded above by `1`. -/
theorem jaccardSimilarity_le_one (R₁ R₂ : Finset α) : jaccardSimilarity R₁ R₂ ≤ 1 := by
  rw [jaccardSimilarity_def]
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact_mod_cast Finset.card_le_card (Finset.inter_subset_left.trans Finset.subset_union_left)

/-- Any nonempty rule set has Jaccard similarity `1` with itself. -/
theorem jaccardSimilarity_self {R : Finset α} (hR : R.Nonempty) :
    jaccardSimilarity R R = 1 := by
  rw [jaccardSimilarity_def, Finset.inter_self, Finset.union_idempotent]
  have hne : (R.card : ℝ) ≠ 0 := by exact_mod_cast hR.card_pos.ne'
  exact div_self hne

/-- The Ochiai similarity is symmetric in its two rule-set arguments. -/
theorem ochiaiSimilarity_symm (R₁ R₂ : Finset α) :
    ochiaiSimilarity R₁ R₂ = ochiaiSimilarity R₂ R₁ := by
  rw [ochiaiSimilarity_def, ochiaiSimilarity_def, Finset.inter_comm, mul_comm]

/-- The Ochiai similarity is always nonnegative. -/
theorem ochiaiSimilarity_nonneg (R₁ R₂ : Finset α) : 0 ≤ ochiaiSimilarity R₁ R₂ := by
  rw [ochiaiSimilarity_def]
  positivity

/-- The Ochiai similarity is bounded above by `1`. -/
theorem ochiaiSimilarity_le_one (R₁ R₂ : Finset α) : ochiaiSimilarity R₁ R₂ ≤ 1 := by
  rw [ochiaiSimilarity_def]
  refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
  have h1 : ((R₁ ∩ R₂).card : ℝ) ≤ (R₁.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have h2 : ((R₁ ∩ R₂).card : ℝ) ≤ (R₂.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hmul : ((R₁ ∩ R₂).card : ℝ) * ((R₁ ∩ R₂).card : ℝ) ≤ (R₁.card : ℝ) * (R₂.card : ℝ) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  calc
    ((R₁ ∩ R₂).card : ℝ) = Real.sqrt (((R₁ ∩ R₂).card : ℝ) * ((R₁ ∩ R₂).card : ℝ)) :=
      (Real.sqrt_mul_self (by positivity)).symm
    _ ≤ Real.sqrt ((R₁.card : ℝ) * (R₂.card : ℝ)) := Real.sqrt_le_sqrt hmul

/-- Any nonempty rule set has Ochiai similarity `1` with itself. -/
theorem ochiaiSimilarity_self {R : Finset α} (hR : R.Nonempty) :
    ochiaiSimilarity R R = 1 := by
  rw [ochiaiSimilarity_def, Finset.inter_self, Real.sqrt_mul_self (by positivity)]
  have hne : (R.card : ℝ) ≠ 0 := by exact_mod_cast hR.card_pos.ne'
  exact div_self hne

/-- The POG similarity is always nonnegative. -/
theorem pogSimilarity_nonneg (R₁ R₂ : Finset α) : 0 ≤ pogSimilarity R₁ R₂ := by
  rw [pogSimilarity_def]
  positivity

/-- The POG similarity is bounded above by `1`. -/
theorem pogSimilarity_le_one (R₁ R₂ : Finset α) : pogSimilarity R₁ R₂ ≤ 1 := by
  rw [pogSimilarity_def]
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact_mod_cast Finset.card_le_card Finset.inter_subset_left

/-- Any nonempty rule set has POG similarity `1` with itself. -/
theorem pogSimilarity_self {R : Finset α} (hR : R.Nonempty) : pogSimilarity R R = 1 := by
  rw [pogSimilarity_def, Finset.inter_self]
  have hne : (R.card : ℝ) ≠ 0 := by exact_mod_cast hR.card_pos.ne'
  exact div_self hne

/-- Exact transformation relating the Dice–Sørensen coefficient and Jaccard similarity:
`DSC = 2 * J / (1 + J)`. -/
theorem diceSorensen_eq_two_mul_jaccard_div (R₁ R₂ : Finset α) :
    diceSorensen R₁ R₂ =
      2 * jaccardSimilarity R₁ R₂ / (1 + jaccardSimilarity R₁ R₂) := by
  rw [diceSorensen_def, jaccardSimilarity_def]
  by_cases hu : (R₁ ∪ R₂).card = 0
  · have h12 : R₁ = ∅ ∧ R₂ = ∅ := by
      have h := Finset.card_eq_zero.mp hu
      exact Finset.union_eq_empty.mp h
    rcases h12 with ⟨rfl, rfl⟩
    simp
  · have hu_pos : (0 : ℝ) < ((R₁ ∪ R₂).card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hu
    have hcard : ((R₁ ∪ R₂).card : ℝ) + ((R₁ ∩ R₂).card : ℝ) =
        (R₁.card : ℝ) + (R₂.card : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter R₁ R₂
    have hsum_pos : (0 : ℝ) < (R₁.card : ℝ) + (R₂.card : ℝ) := by
      have hi_nonneg : (0 : ℝ) ≤ ((R₁ ∩ R₂).card : ℝ) := by positivity
      linarith
    have hden_pos : (0 : ℝ) < 1 + ((R₁ ∩ R₂).card : ℝ) / ((R₁ ∪ R₂).card : ℝ) := by
      positivity
    field_simp [hu_pos.ne', hsum_pos.ne', hden_pos.ne']
    nlinarith [hcard]

/-- Jaccard similarity never exceeds the Dice–Sørensen coefficient. -/
theorem jaccardSimilarity_le_diceSorensen (R₁ R₂ : Finset α) :
    jaccardSimilarity R₁ R₂ ≤ diceSorensen R₁ R₂ := by
  rw [diceSorensen_eq_two_mul_jaccard_div]
  have h0 : 0 ≤ jaccardSimilarity R₁ R₂ := jaccardSimilarity_nonneg R₁ R₂
  have h1 : jaccardSimilarity R₁ R₂ ≤ 1 := jaccardSimilarity_le_one R₁ R₂
  have hden : 0 < 1 + jaccardSimilarity R₁ R₂ := by linarith
  rw [le_div_iff₀ hden]
  nlinarith

/-- The Dice–Sørensen coefficient never exceeds the Ochiai similarity, by AM–GM on the
cardinalities `|R₁|` and `|R₂|`. -/
theorem diceSorensen_le_ochiaiSimilarity (R₁ R₂ : Finset α) :
    diceSorensen R₁ R₂ ≤ ochiaiSimilarity R₁ R₂ := by
  rw [diceSorensen_def, ochiaiSimilarity_def]
  by_cases h1 : R₁.card = 0
  · have hR₁ : R₁ = ∅ := Finset.card_eq_zero.mp h1
    subst hR₁
    simp
  · by_cases h2 : R₂.card = 0
    · have hR₂ : R₂ = ∅ := Finset.card_eq_zero.mp h2
      subst hR₂
      simp
    · have hc1 : (0 : ℝ) < (R₁.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h1
      have hc2 : (0 : ℝ) < (R₂.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h2
      have hsqrt_pos : 0 < Real.sqrt ((R₁.card : ℝ) * (R₂.card : ℝ)) := by positivity
      have hsum_pos : (0 : ℝ) < (R₁.card : ℝ) + (R₂.card : ℝ) := by linarith
      have hamgm : 2 * Real.sqrt ((R₁.card : ℝ) * (R₂.card : ℝ)) ≤
          (R₁.card : ℝ) + (R₂.card : ℝ) := by
        rw [Real.sqrt_mul (le_of_lt hc1)]
        have hsq : 0 ≤ (Real.sqrt (R₁.card : ℝ) - Real.sqrt (R₂.card : ℝ)) ^ 2 := sq_nonneg _
        have hs1 : Real.sqrt (R₁.card : ℝ) ^ 2 = (R₁.card : ℝ) := Real.sq_sqrt (le_of_lt hc1)
        have hs2 : Real.sqrt (R₂.card : ℝ) ^ 2 = (R₂.card : ℝ) := Real.sq_sqrt (le_of_lt hc2)
        nlinarith
      rw [div_le_div_iff₀ hsum_pos hsqrt_pos]
      have ha : (0 : ℝ) ≤ ((R₁ ∩ R₂).card : ℝ) := by positivity
      nlinarith

/-- When two rule sets have equal cardinality, Dice–Sørensen and Ochiai coincide. -/
theorem diceSorensen_eq_ochiai_of_card_eq {R₁ R₂ : Finset α} (hcard : R₁.card = R₂.card) :
    diceSorensen R₁ R₂ = ochiaiSimilarity R₁ R₂ := by
  rw [diceSorensen_def, ochiaiSimilarity_def, hcard, Real.sqrt_mul_self (by positivity),
    ← two_mul, mul_div_mul_left _ _ two_ne_zero]

/-- When two rule sets have equal cardinality, Dice–Sørensen and POG coincide. -/
theorem diceSorensen_eq_pog_of_card_eq {R₁ R₂ : Finset α} (hcard : R₁.card = R₂.card) :
    diceSorensen R₁ R₂ = pogSimilarity R₁ R₂ := by
  rw [diceSorensen_def, pogSimilarity_def, ← hcard, ← two_mul,
    mul_div_mul_left _ _ two_ne_zero]

end PairwiseStability

/-! ### Empirical Stability and Normalization Discrepancy -/

section EmpiricalStability

variable {α : Type*} [DecidableEq α]

private lemma ordered_sum_diceSorensen_eq_two_mul_unordered {T : ℕ} (R : Fin T → Finset α) :
    ∑ i : Fin T, ∑ j ∈ Finset.univ.erase i, diceSorensen (R i) (R j) =
      2 * ∑ i : Fin T, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        diceSorensen (R i) (R j) := by
  have hsplit : ∀ i : Fin T,
      Finset.univ.erase i =
        Finset.univ.filter (fun j : Fin T ↦ i < j) ∪
          Finset.univ.filter (fun j : Fin T ↦ j < i) := by
    intro i
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    constructor
    · intro hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr hlt
      · exact Or.inl hgt
    · rintro (hgt | hlt)
      · exact ne_of_gt hgt
      · exact ne_of_lt hlt
  have hdisj : ∀ i : Fin T,
      Disjoint (Finset.univ.filter (fun j : Fin T ↦ i < j))
        (Finset.univ.filter (fun j : Fin T ↦ j < i)) := by
    intro i
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    exact lt_asymm h1 h2
  have h1 : ∑ i : Fin T, ∑ j ∈ Finset.univ.erase i, diceSorensen (R i) (R j) =
      (∑ i : Fin T, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), diceSorensen (R i) (R j)) +
        (∑ i : Fin T, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), diceSorensen (R i) (R j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsplit i, Finset.sum_union (hdisj i)]
  have h2 : (∑ i : Fin T, ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), diceSorensen (R i) (R j)) =
      ∑ i : Fin T, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), diceSorensen (R i) (R j) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [diceSorensen_symm]
  rw [h1, h2, two_mul]

/-- The repaired empirical stability is nonnegative for any family of rule sets. -/
theorem empiricalStability_nonneg {T : ℕ} (R : Fin T → Finset α) :
    0 ≤ empiricalStability R := by
  rw [empiricalStability_def]
  rcases lt_or_ge T 2 with hT | hT
  · have hsum : ∑ i : Fin T, ∑ j ∈ Finset.univ.erase i, diceSorensen (R i) (R j) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      omega
    rw [hsum, mul_zero]
  · have hT1 : (1 : ℝ) ≤ (T : ℝ) - 1 := by
      have hTr : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      linarith
    have hcoeff : 0 ≤ 1 / ((T : ℝ) * ((T : ℝ) - 1)) := by positivity
    have hsum : 0 ≤ ∑ i : Fin T, ∑ j ∈ Finset.univ.erase i, diceSorensen (R i) (R j) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ diceSorensen_nonneg (R i) (R j)
    exact mul_nonneg hcoeff hsum

/-- For `2 ≤ T`, the repaired empirical stability is at most `1`. -/
theorem empiricalStability_le_one {T : ℕ} (hT : 2 ≤ T) (R : Fin T → Finset α) :
    empiricalStability R ≤ 1 := by
  rw [empiricalStability_def]
  have hT1 : (1 : ℝ) ≤ (T : ℝ) - 1 := by
    have hTr : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hden : 0 < (T : ℝ) * ((T : ℝ) - 1) := by positivity
  have hsum : ∑ i : Fin T, ∑ j ∈ Finset.univ.erase i, diceSorensen (R i) (R j) ≤
      (T : ℝ) * ((T : ℝ) - 1) := by
    calc
      ∑ i : Fin T, ∑ j ∈ Finset.univ.erase i, diceSorensen (R i) (R j)
          ≤ ∑ i : Fin T, ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ diceSorensen_le_one (R i) (R j)
      _ = ∑ i : Fin T, ((Finset.univ.erase i).card : ℝ) := by simp
      _ = ∑ _i : Fin T, ((T - 1 : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      _ = (T : ℝ) * ((T : ℝ) - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
  calc
    (1 / ((T : ℝ) * ((T : ℝ) - 1))) *
        ∑ i : Fin T, ∑ j ∈ Finset.univ.erase i, diceSorensen (R i) (R j)
        ≤ (1 / ((T : ℝ) * ((T : ℝ) - 1))) * ((T : ℝ) * ((T : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := one_div_mul_cancel hden.ne'

/-- A constant family of `T ≥ 2` identical nonempty rule sets has empirical stability `1`. -/
theorem empiricalStability_const {T : ℕ} (hT : 2 ≤ T) {S : Finset α} (hS : S.Nonempty) :
    empiricalStability (fun _ : Fin T ↦ S) = 1 := by
  rw [empiricalStability_def]
  have hT1 : (1 : ℝ) ≤ (T : ℝ) - 1 := by
    have hTr : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hden : (T : ℝ) * ((T : ℝ) - 1) ≠ 0 := by positivity
  have hsum : ∑ i : Fin T, ∑ _j ∈ Finset.univ.erase i, diceSorensen S S =
      (T : ℝ) * ((T : ℝ) - 1) := by
    simp_rw [diceSorensen_self hS]
    calc
      ∑ i : Fin T, ∑ _j ∈ Finset.univ.erase i, (1 : ℝ)
          = ∑ i : Fin T, ((Finset.univ.erase i).card : ℝ) := by simp
      _ = ∑ _i : Fin T, ((T - 1 : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      _ = (T : ℝ) * ((T : ℝ) - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
  rw [hsum, one_div_mul_cancel hden]

/-- By symmetry of the Dice–Sørensen coefficient, the repaired empirical stability equals the
average over unordered pairs `i < j`. -/
theorem empiricalStability_eq_unordered_avg {T : ℕ} (R : Fin T → Finset α) :
    empiricalStability R =
      (2 / ((T : ℝ) * ((T : ℝ) - 1))) *
        ∑ i : Fin T, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          diceSorensen (R i) (R j) := by
  rw [empiricalStability_def, ordered_sum_diceSorensen_eq_two_mul_unordered]
  ring

/-- Concrete witness showing that on two identical singleton rule sets the repaired empirical
stability equals `1` whereas the literal printed expression evaluates to `2 > 1`. -/
theorem empiricalStabilityLiteral_counterexample :
    let R : Fin 2 → Finset (Fin 1) := fun _ ↦ {0}
    empiricalStability R = 1 ∧ empiricalStabilityLiteral R = 2 ∧
      1 < empiricalStabilityLiteral R := by
  intro R
  have hrep : empiricalStability R = 1 :=
    empiricalStability_const (T := 2) (by omega) (Finset.singleton_nonempty (0 : Fin 1))
  have hlit : empiricalStabilityLiteral R = 2 := by
    rw [empiricalStabilityLiteral_def]
    have hsum : ∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i, diceSorensen (R i) (R j) = 2 := by
      have hd : diceSorensen ({0} : Finset (Fin 1)) {0} = 1 :=
        diceSorensen_self (Finset.singleton_nonempty (0 : Fin 1))
      rw [Fin.sum_univ_two]
      have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
      rw [he0, he1, Finset.sum_singleton, Finset.sum_singleton]
      change diceSorensen ({0} : Finset (Fin 1)) {0} +
        diceSorensen ({0} : Finset (Fin 1)) {0} = 2
      rw [hd]
      norm_num
    rw [hsum]
    norm_num
  exact ⟨hrep, hlit, by linarith⟩

end EmpiricalStability

/-! ### Binary Knapsack Optimality and Rolling Windows -/

section KnapsackAndRollingWindows

/-- Permutation of `Fin m` sorting the selection proportions `π` in non-increasing order. -/
def descSortPerm {m : ℕ} (π : Fin m → ℝ) : Equiv.Perm (Fin m) :=
  Tuple.sortDesc π

lemma descSortPerm_def {m : ℕ} (π : Fin m → ℝ) :
    descSortPerm π = Tuple.sortDesc π := by
  rfl

/-- Composing `π` with `descSortPerm π` yields a non-increasing (`Antitone`) sequence. -/
theorem descSortPerm_antitone {m : ℕ} (π : Fin m → ℝ) :
    Antitone (π ∘ descSortPerm π) :=
  Tuple.antitone_sortDesc π

/-- Index set of the `min k m` largest entries of `π`, obtained by mapping `{j | j < k}` under
`descSortPerm π`. -/
def topKSupport {m : ℕ} (π : Fin m → ℝ) (k : ℕ) : Finset (Fin m) :=
  (Finset.univ.filter fun j : Fin m ↦ j.1 < k).image (descSortPerm π)

lemma topKSupport_def {m : ℕ} (π : Fin m → ℝ) (k : ℕ) :
    topKSupport π k = (Finset.univ.filter fun j : Fin m ↦ j.1 < k).image (descSortPerm π) := by
  rfl

@[simp]
lemma mem_topKSupport_iff {m : ℕ} {π : Fin m → ℝ} {k : ℕ} {i : Fin m} :
    i ∈ topKSupport π k ↔ ((descSortPerm π).symm i).1 < k := by
  rw [topKSupport_def, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa using (Finset.mem_filter.mp hj).2
  · intro hlt
    exact ⟨(descSortPerm π).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
      (descSortPerm π).apply_symm_apply i⟩

/-- Binary indicator vector of the top-`k` rule support under `π`. -/
def topKVec {m : ℕ} (π : Fin m → ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  binaryIndicator (topKSupport π k)

lemma topKVec_def {m : ℕ} (π : Fin m → ℝ) (k : ℕ) :
    topKVec π k = binaryIndicator (topKSupport π k) := by
  rfl

/-- Maximum in-sample stability achievable at sparsity budget `k`, equal to `H₁(topKVec π k)`. -/
def epsMax {m : ℕ} (π : Fin m → ℝ) (k : ℕ) : ℝ :=
  inSampleStability π (topKVec π k)

lemma epsMax_def {m : ℕ} (π : Fin m → ℝ) (k : ℕ) :
    epsMax π k = inSampleStability π (topKVec π k) := by
  rfl

private lemma card_filter_fin_lt (m k : ℕ) :
    (Finset.univ.filter fun j : Fin m ↦ j.1 < k).card = min k m := by
  have himg : (Finset.univ.filter fun j : Fin m ↦ j.1 < k).image Fin.val =
      Finset.range (min k m) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      lt_min_iff]
    constructor
    · rintro ⟨j, hjk, rfl⟩
      exact ⟨hjk, j.2⟩
    · rintro ⟨hxk, hxm⟩
      exact ⟨⟨x, hxm⟩, hxk, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

/-- The top-`k` support has cardinality `min k m`. -/
theorem topKSupport_card {m : ℕ} (π : Fin m → ℝ) (k : ℕ) :
    (topKSupport π k).card = min k m := by
  rw [topKSupport_def, Finset.card_image_of_injective _ (descSortPerm π).injective,
    card_filter_fin_lt]

/-- The top-`k` indicator vector belongs to `sparsityFeasibleSet m k`. -/
theorem topKVec_mem_sparsityFeasibleSet {m : ℕ} (π : Fin m → ℝ) (k : ℕ) :
    topKVec π k ∈ sparsityFeasibleSet m k := by
  rw [topKVec_def, binaryIndicator_mem_sparsityFeasibleSet_iff, topKSupport_card]
  exact Nat.min_le_left k m

/-- Formula expressing `epsMax π k` as the sum of the first `k` sorted entries of `π`. -/
theorem epsMax_eq_sum_topK {m : ℕ} (π : Fin m → ℝ) (k : ℕ) :
    epsMax π k = ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), π (descSortPerm π j) := by
  rw [epsMax_def, topKVec_def, inSampleStability_binaryIndicator, topKSupport_def,
    Finset.sum_image (fun _ _ _ _ h ↦ (descSortPerm π).injective h)]

private lemma sum_le_sum_topK_of_antitone {m k : ℕ} {a : Fin m → ℝ}
    (hanti : Antitone a) (hnonneg : ∀ j : Fin m, 0 ≤ a j)
    {T : Finset (Fin m)} (hT : T.card ≤ k) :
    ∑ j ∈ T, a j ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), a j := by
  set K : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 < k
  by_cases hdiff : T \ K = ∅
  · have hsub : T ⊆ K := Finset.sdiff_eq_empty_iff_subset.mp hdiff
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hnonneg j
  · obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hdiff
    have hj₀_notK : j₀ ∉ K := (Finset.mem_sdiff.mp hj₀).2
    have hkm : k < m := by
      have hk_le : k ≤ j₀.1 := by
        simpa [K] using hj₀_notK
      exact lt_of_le_of_lt hk_le j₀.2
    let p : Fin m := ⟨k, hkm⟩
    have hKcard : K.card = k := by
      rw [card_filter_fin_lt, Nat.min_eq_left hkm.le]
    have hcard_le : (T \ K).card ≤ (K \ T).card := by
      have h1 : (T ∩ K).card + (T \ K).card = T.card := Finset.card_inter_add_card_sdiff T K
      have h2 : (K ∩ T).card + (K \ T).card = K.card := Finset.card_inter_add_card_sdiff K T
      rw [Finset.inter_comm] at h2
      omega
    have hTK_eq : (T ∩ K) ∪ (T \ K) = T := by
      ext j
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hKT_eq : (T ∩ K) ∪ (K \ T) = K := by
      ext j
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hsumT : ∑ j ∈ T, a j = ∑ j ∈ T ∩ K, a j + ∑ j ∈ T \ K, a j := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T K).symm, hTK_eq]
    have hsumK : ∑ j ∈ K, a j = ∑ j ∈ T ∩ K, a j + ∑ j ∈ K \ T, a j := by
      have hdisjK : Disjoint (T ∩ K) (K \ T) := by
        rw [Finset.inter_comm]
        exact (Finset.disjoint_sdiff_inter K T).symm
      rw [← Finset.sum_union hdisjK, hKT_eq]
    have hle_p : ∑ j ∈ T \ K, a j ≤ ((T \ K).card : ℝ) * a p := by
      calc
        ∑ j ∈ T \ K, a j ≤ ∑ _j ∈ T \ K, a p := by
          refine Finset.sum_le_sum fun j hj ↦ hanti ?_
          have hnotK : j ∉ K := (Finset.mem_sdiff.mp hj).2
          change p.1 ≤ j.1
          simpa [K, p] using hnotK
        _ = ((T \ K).card : ℝ) * a p := by rw [Finset.sum_const, nsmul_eq_mul]
    have hp_le : ((K \ T).card : ℝ) * a p ≤ ∑ j ∈ K \ T, a j := by
      calc
        ((K \ T).card : ℝ) * a p = ∑ _j ∈ K \ T, a p := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ K \ T, a j := by
          refine Finset.sum_le_sum fun j hj ↦ hanti ?_
          have hinK : j ∈ K := (Finset.mem_sdiff.mp hj).1
          have hjlt : j.1 < k := (Finset.mem_filter.mp hinK).2
          exact le_of_lt hjlt
    have hmul_le : ((T \ K).card : ℝ) * a p ≤ ((K \ T).card : ℝ) * a p :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (hnonneg p)
    linarith

/-- Optimality of selecting the top-`k` rules for the binary knapsack problem maximizing
in-sample stability over `sparsityFeasibleSet m k` when selection proportions `π` are
nonnegative. -/
theorem topKVec_isMaxOn_inSampleStability {m : ℕ} {π : Fin m → ℝ}
    (hπ : ∀ i : Fin m, 0 ≤ π i) (k : ℕ) :
    IsMaxOn (inSampleStability π) (sparsityFeasibleSet m k) (topKVec π k) := by
  rw [isMaxOn_iff]
  intro z hz
  have hz_bin : isBinaryVec z := (mem_sparsityFeasibleSet_iff.mp hz).1
  have hz_sum : ∑ i : Fin m, z i ≤ (k : ℝ) := (mem_sparsityFeasibleSet_iff.mp hz).2
  have hS_card : (activeSupport z).card ≤ k := by
    rw [sum_eq_card_activeSupport hz_bin] at hz_sum
    exact_mod_cast hz_sum
  let σ := descSortPerm π
  let T : Finset (Fin m) := (activeSupport z).image σ.symm
  have hT_card : T.card ≤ k := by
    rw [Finset.card_image_of_injective _ σ.symm.injective]
    exact hS_card
  have hS_eq : activeSupport z = T.image σ := by
    ext i
    simp only [T, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨σ.symm i, ⟨i, hi, rfl⟩, σ.apply_symm_apply i⟩
    · rintro ⟨j, ⟨i', hi', rfl⟩, rfl⟩
      simpa using hi'
  have hLHS : inSampleStability π z = ∑ j ∈ T, (π ∘ σ) j := by
    rw [inSampleStability_eq_sum_activeSupport π hz_bin, hS_eq,
      Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h)]
    rfl
  have hRHS : inSampleStability π (topKVec π k) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), (π ∘ σ) j := by
    rw [← epsMax_def, epsMax_eq_sum_topK]
    rfl
  rw [hLHS, hRHS]
  exact sum_le_sum_topK_of_antitone (descSortPerm_antitone π) (fun j ↦ hπ (σ j)) hT_card

/-- Feasibility threshold for the MOSS `ε`-constraint problem: for nonnegative selection
proportions `π`, `mossFeasibleSet π ε k` is nonempty if and only if `ε ≤ epsMax π k`. -/
theorem mossFeasibleSet_nonempty_iff_le_epsMax {m : ℕ} {π : Fin m → ℝ}
    (hπ : ∀ i : Fin m, 0 ≤ π i) (ε : ℝ) (k : ℕ) :
    (mossFeasibleSet π ε k).Nonempty ↔ ε ≤ epsMax π k := by
  constructor
  · rintro ⟨z, hz⟩
    rw [mem_mossFeasibleSet_iff] at hz
    have hmax := topKVec_isMaxOn_inSampleStability hπ k hz.1
    rw [← epsMax_def] at hmax
    exact hz.2.trans hmax
  · intro hε
    refine ⟨topKVec π k, mem_mossFeasibleSet_iff.mpr ⟨topKVec_mem_sparsityFeasibleSet π k, ?_⟩⟩
    rwa [← epsMax_def]

/-- Support of the length-`k` rolling window starting at rank `r` in the descending sort of `π`. -/
def rollingWindowSupport {m : ℕ} (π : Fin m → ℝ) (k r : ℕ) : Finset (Fin m) :=
  (Finset.univ.filter fun j : Fin m ↦ r ≤ j.1 ∧ j.1 < r + k).image (descSortPerm π)

lemma rollingWindowSupport_def {m : ℕ} (π : Fin m → ℝ) (k r : ℕ) :
    rollingWindowSupport π k r =
      (Finset.univ.filter fun j : Fin m ↦ r ≤ j.1 ∧ j.1 < r + k).image (descSortPerm π) := by
  rfl

@[simp]
lemma mem_rollingWindowSupport_iff {m : ℕ} {π : Fin m → ℝ} {k r : ℕ} {i : Fin m} :
    i ∈ rollingWindowSupport π k r ↔
      r ≤ ((descSortPerm π).symm i).1 ∧ ((descSortPerm π).symm i).1 < r + k := by
  rw [rollingWindowSupport_def, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa using (Finset.mem_filter.mp hj).2
  · intro hrange
    exact ⟨(descSortPerm π).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrange⟩,
      (descSortPerm π).apply_symm_apply i⟩

/-- Binary indicator vector of the length-`k` rolling window starting at rank `r`. -/
def rollingWindowVec {m : ℕ} (π : Fin m → ℝ) (k r : ℕ) : EuclideanSpace ℝ (Fin m) :=
  binaryIndicator (rollingWindowSupport π k r)

lemma rollingWindowVec_def {m : ℕ} (π : Fin m → ℝ) (k r : ℕ) :
    rollingWindowVec π k r = binaryIndicator (rollingWindowSupport π k r) := by
  rfl

/-- In-sample stability achieved by the length-`k` rolling window starting at rank `r`. -/
def rollingWindowEps {m : ℕ} (π : Fin m → ℝ) (k r : ℕ) : ℝ :=
  inSampleStability π (rollingWindowVec π k r)

lemma rollingWindowEps_def {m : ℕ} (π : Fin m → ℝ) (k r : ℕ) :
    rollingWindowEps π k r = inSampleStability π (rollingWindowVec π k r) := by
  rfl

/-- At offset `r = 0`, the rolling-window support coincides with the top-`k` support. -/
theorem rollingWindowSupport_zero {m : ℕ} (π : Fin m → ℝ) (k : ℕ) :
    rollingWindowSupport π k 0 = topKSupport π k := by
  ext i
  simp

/-- At offset `r = 0`, the rolling-window indicator coincides with `topKVec`. -/
theorem rollingWindowVec_zero {m : ℕ} (π : Fin m → ℝ) (k : ℕ) :
    rollingWindowVec π k 0 = topKVec π k := by
  rw [rollingWindowVec_def, topKVec_def, rollingWindowSupport_zero]

/-- At offset `r = 0`, the rolling-window stability coincides with `epsMax`. -/
theorem rollingWindowEps_zero {m : ℕ} (π : Fin m → ℝ) (k : ℕ) :
    rollingWindowEps π k 0 = epsMax π k := by
  rw [rollingWindowEps_def, epsMax_def, rollingWindowVec_zero]

private lemma card_filter_fin_ico (m k r : ℕ) :
    (Finset.univ.filter fun j : Fin m ↦ r ≤ j.1 ∧ j.1 < r + k).card = min (r + k) m - r := by
  have himg : (Finset.univ.filter fun j : Fin m ↦ r ≤ j.1 ∧ j.1 < r + k).image Fin.val =
      Finset.Ico r (min (r + k) m) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
      lt_min_iff]
    constructor
    · rintro ⟨j, ⟨hr, hrk⟩, rfl⟩
      exact ⟨hr, hrk, j.2⟩
    · rintro ⟨hr, hrk, hxm⟩
      exact ⟨⟨x, hxm⟩, ⟨hr, hrk⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]

/-- The rolling-window support always has cardinality at most `k`. -/
theorem rollingWindowSupport_card_le {m : ℕ} (π : Fin m → ℝ) (k r : ℕ) :
    (rollingWindowSupport π k r).card ≤ k := by
  rw [rollingWindowSupport_def, Finset.card_image_of_injective _ (descSortPerm π).injective,
    card_filter_fin_ico]
  omega

/-- Whenever `r + k ≤ m`, the rolling-window support has exact cardinality `k`. -/
theorem rollingWindowSupport_card {m : ℕ} (π : Fin m → ℝ) {k r : ℕ} (hrk : r + k ≤ m) :
    (rollingWindowSupport π k r).card = k := by
  rw [rollingWindowSupport_def, Finset.card_image_of_injective _ (descSortPerm π).injective,
    card_filter_fin_ico, Nat.min_eq_left hrk, Nat.add_sub_cancel_left]

/-- Every rolling-window indicator vector is feasible for `sparsityFeasibleSet m k`. -/
theorem rollingWindowVec_mem_sparsityFeasibleSet {m : ℕ} (π : Fin m → ℝ) (k r : ℕ) :
    rollingWindowVec π k r ∈ sparsityFeasibleSet m k := by
  rw [rollingWindowVec_def, binaryIndicator_mem_sparsityFeasibleSet_iff]
  exact rollingWindowSupport_card_le π k r

/-- Re-indexing `rollingWindowEps π k r` as a sum over `t : Fin k` when `r + k ≤ m`. -/
theorem rollingWindowEps_eq_sum_fin {m : ℕ} (π : Fin m → ℝ) {k r : ℕ} (hrk : r + k ≤ m) :
    rollingWindowEps π k r =
      ∑ t : Fin k, π (descSortPerm π ⟨r + t.1, by omega⟩) := by
  rw [rollingWindowEps_def, rollingWindowVec_def, inSampleStability_binaryIndicator,
    rollingWindowSupport_def, Finset.sum_image (fun _ _ _ _ h ↦ (descSortPerm π).injective h)]
  let f : Fin k → Fin m := fun t ↦ ⟨r + t.1, by omega⟩
  have hfinj : Function.Injective f := by
    intro t₁ t₂ h
    ext
    have hv := congrArg Fin.val h
    dsimp [f] at hv
    omega
  have himg : (Finset.univ : Finset (Fin k)).image f =
      Finset.univ.filter fun j : Fin m ↦ r ≤ j.1 ∧ j.1 < r + k := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨Nat.le_add_right r t.1, by dsimp [f]; omega⟩
    · rintro ⟨hrj, hjrk⟩
      refine ⟨⟨j.1 - r, by omega⟩, ?_⟩
      ext
      dsimp [f]
      omega
  rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ hfinj h)]

/-- Sliding the length-`k` rolling window down the descending sort produces a non-increasing
sequence of in-sample stability values. -/
theorem rollingWindowEps_antitone {m : ℕ} (π : Fin m → ℝ) {k r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) (hr₂ : r₂ + k ≤ m) :
    rollingWindowEps π k r₂ ≤ rollingWindowEps π k r₁ := by
  have hr₁ : r₁ + k ≤ m := by omega
  rw [rollingWindowEps_eq_sum_fin π hr₂, rollingWindowEps_eq_sum_fin π hr₁]
  refine Finset.sum_le_sum fun t _ ↦ descSortPerm_antitone π ?_
  change r₁ + t.1 ≤ r₂ + t.1
  omega

/-- When `π ∘ descSortPerm π` is strictly decreasing and `0 < k`, sliding the length-`k` rolling
window yields strictly decreasing in-sample stability values. -/
theorem rollingWindowEps_strictAnti {m : ℕ} {π : Fin m → ℝ}
    (hstrict : StrictAnti (π ∘ descSortPerm π)) {k r₁ r₂ : ℕ}
    (hk : 0 < k) (hr : r₁ < r₂) (hr₂ : r₂ + k ≤ m) :
    rollingWindowEps π k r₂ < rollingWindowEps π k r₁ := by
  have hr₁ : r₁ + k ≤ m := by omega
  rw [rollingWindowEps_eq_sum_fin π hr₂, rollingWindowEps_eq_sum_fin π hr₁]
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  refine Finset.sum_lt_sum_of_nonempty hne fun t _ ↦ hstrict ?_
  change r₁ + t.1 < r₂ + t.1
  omega

/-- For nonnegative selection proportions `π`, every rolling-window stability value is at most
`epsMax π k`. -/
theorem rollingWindowEps_le_epsMax {m : ℕ} {π : Fin m → ℝ}
    (hπ : ∀ i : Fin m, 0 ≤ π i) (k r : ℕ) :
    rollingWindowEps π k r ≤ epsMax π k := by
  rw [rollingWindowEps_def, epsMax_def]
  exact topKVec_isMaxOn_inSampleStability hπ k (rollingWindowVec_mem_sparsityFeasibleSet π k r)

/-- Each rolling-window indicator vector is feasible for the MOSS `ε`-constraint problem at its
own stability threshold `rollingWindowEps π k r`. -/
theorem rollingWindowVec_mem_mossFeasibleSet {m : ℕ} (π : Fin m → ℝ) (k r : ℕ) :
    rollingWindowVec π k r ∈ mossFeasibleSet π (rollingWindowEps π k r) k :=
  mem_mossFeasibleSet_iff.mpr
    ⟨rollingWindowVec_mem_sparsityFeasibleSet π k r, le_of_eq (rollingWindowEps_def π k r)⟩

/-- The MOSS `ε`-constraint feasible set at any rolling-window stability threshold is nonempty. -/
theorem mossFeasibleSet_rollingWindowEps_nonempty {m : ℕ} (π : Fin m → ℝ) (k r : ℕ) :
    (mossFeasibleSet π (rollingWindowEps π k r) k).Nonempty :=
  ⟨rollingWindowVec π k r, rollingWindowVec_mem_mossFeasibleSet π k r⟩

end KnapsackAndRollingWindows

end

end Papers.arxiv_2506_08030
