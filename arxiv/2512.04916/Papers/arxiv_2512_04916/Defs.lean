module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Lidón, Darío Martínez, Patrick
   Morris, Miquel Ortega, "Monochromatic products in random integer sets",
   arXiv:2512.04916 (v2), https://arxiv.org/abs/2512.04916v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.SchurNumbers
public import PaperLib.NumberTheory.ArithmeticFunction.DivisorOrder
public import PaperLib.Probability.Combinatorics.SetBernoulli.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order

/-!
# Basic Definitions and Foundational Helpers for Monochromatic Products

This module sets up the core predicates, combinatorial Ramsey numbers, divisor bounds,
set-Bernoulli independence and union-bound helpers, and the threshold conjecture used across the
formalization of *Monochromatic products in random integer sets* (`arXiv:2512.04916v2`), proved
under standard Lean axioms.

## Main declarations

- **Product-Schur predicates and measurability**: `IsProductSchur`, `ProductSchur`,
  `IsNondegenProductSchur`, `NondegenProductSchur`, monotonicity (`IsProductSchur.mono`,
  `IsNondegenProductSchur.mono`, `IsNondegenProductSchur.isProductSchur`), compactness
  characterizations (`isProductSchur_iff_exists_finset`,
  `isNondegenProductSchur_iff_exists_finset`), measurability (`measurableSet_isProductSchur`,
  `measurableSet_isNondegenProductSchur`), complement probability
  (`setBernoulli_real_isProductSchur_compl`), and exponential pullback from additive Schur sets
  (`isProductSchur_pow_Icc_of_isSchurRamsey`).
- **Double-sum Schur numbers and exact small values**: `IsDoubleSumSchurRamsey`,
  `doubleSumSchurNumber`, monotonicity and threshold API, Abbott–Hanson recurrence lower bound
  `three_mul_schurNumber_sub_one_le_doubleSumSchurNumber`, and exact values
  `doubleSumSchurNumber_zero`, `doubleSumSchurNumber_one`, `doubleSumSchurNumber_two`,
  `isSchurRamsey_fourteen_three`, `not_isSchurRamsey_thirteen_three`, `schurNumber_three`,
  `doubleSumSchurNumber_three`.
- **Divisor bounds**: `maxDivisors` ($D(n)$), `omegaBound` ($\omega(n) = D(n)^{100}$), positivity,
  monotonicity, subpolynomial growth (`eventually_maxDivisors_le_rpow`,
  `eventually_omegaBound_le_rpow`), divergence (`tendsto_maxDivisors_atTop`,
  `tendsto_omegaBound_atTop`, `tendsto_inv_omegaBound_zero`), negative-power absorption
  (`tendsto_rpow_mul_maxDivisors_pow_zero`), and the $n^{-1/9 - o(1)}$ exponent helper
  (`exists_o_omegaBound_inv`).
- **Set-Bernoulli helpers**: `setBernoulli_real_biInter_indep_of_pairwiseDisjoint`,
  `setBernoulli_real_biInter_not_subset_of_pairwiseDisjoint`, and
  `setBernoulli_real_exists_finset_subset_le_sum`.
- **Threshold conjecture**: `ProductSchurThresholdConjecture`,
  `productSchurThresholdConjecture_def`, `productSchurThresholdConjecture_iff`.

## Source correspondence

Formalizes foundational definitions and auxiliary results from
`main.tex` (`arXiv:2512.04916v2`) under standard Lean axioms:
- Section 1: product-Schur and non-degenerate product-Schur properties
  (`Remark \ref{rem:degenerate}`), Schur and double-sum Schur numbers `S(r)` and `S'(r)`, exact
  values at `r = 2, 3`, and Abbott–Hanson bounds `3 S(r - 1) - 1 \le S'(r) \le S(r)`.
- Section 2: notation `D(n)` (`maxDivisors`), `\omega(n) = D(n)^{100}`
  (`omegaBound`), union bound `\eqref{eq:union_bound}`
  (`setBernoulli_real_exists_finset_subset_le_sum`).
- Sections 3–4: disjoint-region independence
  on `[n]_p` and powers-of-`x` product-Schur inheritance from `S(r)`.
- Section 5: `\label{conj:2col}` (`ProductSchurThresholdConjecture`).

## Formalization Notes

- Section 1 (`main.tex:289`) of `arXiv:2512.04916v2` writes `S'(3) = S(3) = 15` (while
  `main.tex:293` uses `14` and `196 = 14^2`), and Remark 4.2 (`\label{rmrk}`, `main.tex:1191`)
  writes `(while S'(3) = 13)`. `not_isSchurRamsey_thirteen_three`, `isSchurRamsey_fourteen_three`,
  `schurNumber_three`, and `doubleSumSchurNumber_three` prove `S(3) = S'(3) = 14`.
-/

public section

namespace Papers.arxiv_2512_04916

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped Finset Topology

/-! ### 1. Product-Schur predicates & measurability -/

section ProductSchur

/-- A set `A : Set ℕ` is `r`-product-Schur if every `r`-coloring of `ℕ` admits monochromatic
`a, b, d ∈ A` with `a * b = d`. -/
def IsProductSchur (A : Set ℕ) (r : ℕ) : Prop :=
  ∀ c : ℕ → Fin r, ∃ a ∈ A, ∃ b ∈ A, ∃ d ∈ A, a * b = d ∧ c a = c b ∧ c b = c d

/-- Definitional equality for `IsProductSchur`. -/
theorem isProductSchur_def (A : Set ℕ) (r : ℕ) :
    IsProductSchur A r =
      (∀ c : ℕ → Fin r, ∃ a ∈ A, ∃ b ∈ A, ∃ d ∈ A, a * b = d ∧ c a = c b ∧ c b = c d) := by
  rfl

/-- Characterization of `IsProductSchur`. -/
@[simp, grind =]
theorem isProductSchur_iff {A : Set ℕ} {r : ℕ} :
    IsProductSchur A r ↔
      ∀ c : ℕ → Fin r, ∃ a ∈ A, ∃ b ∈ A, ∃ d ∈ A, a * b = d ∧ c a = c b ∧ c b = c d := Iff.rfl

/-- Two-color product-Schur property (`IsProductSchur A 2`). -/
abbrev ProductSchur (A : Set ℕ) : Prop := IsProductSchur A 2

/-- A set `A : Set ℕ` is non-degenerate `r`-product-Schur if every `r`-coloring of `ℕ` admits
monochromatic `a, b, d ∈ A` with `a ≠ b` and `a * b = d`. -/
def IsNondegenProductSchur (A : Set ℕ) (r : ℕ) : Prop :=
  ∀ c : ℕ → Fin r, ∃ a ∈ A, ∃ b ∈ A, ∃ d ∈ A, a ≠ b ∧ a * b = d ∧ c a = c b ∧ c b = c d

/-- Definitional equality for `IsNondegenProductSchur`. -/
theorem isNondegenProductSchur_def (A : Set ℕ) (r : ℕ) :
    IsNondegenProductSchur A r =
      (∀ c : ℕ → Fin r, ∃ a ∈ A, ∃ b ∈ A, ∃ d ∈ A,
        a ≠ b ∧ a * b = d ∧ c a = c b ∧ c b = c d) := by rfl

/-- Characterization of `IsNondegenProductSchur`. -/
@[simp, grind =]
theorem isNondegenProductSchur_iff {A : Set ℕ} {r : ℕ} :
    IsNondegenProductSchur A r ↔
      ∀ c : ℕ → Fin r, ∃ a ∈ A, ∃ b ∈ A, ∃ d ∈ A,
        a ≠ b ∧ a * b = d ∧ c a = c b ∧ c b = c d := Iff.rfl

/-- Two-color non-degenerate product-Schur property (`IsNondegenProductSchur A 2`). -/
abbrev NondegenProductSchur (A : Set ℕ) : Prop := IsNondegenProductSchur A 2

/-- Monotonicity of `IsProductSchur` under set inclusion. -/
theorem IsProductSchur.mono {A B : Set ℕ} {r : ℕ} (hA : IsProductSchur A r) (hAB : A ⊆ B) :
    IsProductSchur B r := by
  rw [isProductSchur_iff] at hA ⊢
  intro c
  obtain ⟨a, ha, b, hb, d, hd, hmul, h1, h2⟩ := hA c
  exact ⟨a, hAB ha, b, hAB hb, d, hAB hd, hmul, h1, h2⟩

/-- Monotonicity of `IsNondegenProductSchur` under set inclusion. -/
theorem IsNondegenProductSchur.mono {A B : Set ℕ} {r : ℕ} (hA : IsNondegenProductSchur A r)
    (hAB : A ⊆ B) : IsNondegenProductSchur B r := by
  rw [isNondegenProductSchur_iff] at hA ⊢
  intro c
  obtain ⟨a, ha, b, hb, d, hd, hne, hmul, h1, h2⟩ := hA c
  exact ⟨a, hAB ha, b, hAB hb, d, hAB hd, hne, hmul, h1, h2⟩

/-- Non-degenerate `r`-product-Schur implies `r`-product-Schur. -/
theorem IsNondegenProductSchur.isProductSchur {A : Set ℕ} {r : ℕ}
    (h : IsNondegenProductSchur A r) : IsProductSchur A r := by
  intro c
  obtain ⟨a, ha, b, hb, d, hd, -, hmul, h1, h2⟩ := (isNondegenProductSchur_iff.mp h) c
  exact ⟨a, ha, b, hb, d, hd, hmul, h1, h2⟩

private lemma isOpen_monochromaticTriple (r : ℕ) (a b d : ℕ) :
    IsOpen {c : ℕ → Fin r | c a = c b ∧ c b = c d} := by
  have heq : {c : ℕ → Fin r | c a = c b ∧ c b = c d} =
      ⋃ i : Fin r,
        ((fun c : ℕ → Fin r ↦ c a) ⁻¹' ({i} : Set (Fin r))) ∩
          (((fun c : ℕ → Fin r ↦ c b) ⁻¹' ({i} : Set (Fin r))) ∩
            ((fun c : ℕ → Fin r ↦ c d) ⁻¹' ({i} : Set (Fin r)))) := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨c a, rfl, h1.symm, (h1.trans h2).symm⟩,
      fun ⟨i, ha, hb, hd⟩ ↦ ⟨ha.trans hb.symm, hb.trans hd.symm⟩⟩
  rw [heq]
  refine isOpen_iUnion fun i ↦ ?_
  exact ((isOpen_discrete {i}).preimage (continuous_apply a)).inter
    (((isOpen_discrete {i}).preimage (continuous_apply b)).inter
      ((isOpen_discrete {i}).preimage (continuous_apply d)))

/-- Compactness characterization of `IsProductSchur`: a set `S : Set ℕ` is `r`-product-Schur if
and only if some finite subset `F ⊆ S` is `r`-product-Schur. -/
theorem isProductSchur_iff_exists_finset {S : Set ℕ} {r : ℕ} :
    IsProductSchur S r ↔ ∃ F : Finset ℕ, (F : Set ℕ) ⊆ S ∧ IsProductSchur (F : Set ℕ) r := by
  classical
  refine ⟨fun hS ↦ ?_, fun ⟨F, hFS, hF⟩ ↦ hF.mono hFS⟩
  let U : ℕ × ℕ × ℕ → Set (ℕ → Fin r) := fun t ↦
    if t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧ t.1 * t.2.1 = t.2.2 then
      {c : ℕ → Fin r | c t.1 = c t.2.1 ∧ c t.2.1 = c t.2.2}
    else ∅
  have hU_open : ∀ t, IsOpen (U t) := fun t ↦ by
    dsimp [U]
    split_ifs
    · exact isOpen_monochromaticTriple r t.1 t.2.1 t.2.2
    · exact isOpen_empty
  have hU_cov : (Set.univ : Set (ℕ → Fin r)) ⊆ ⋃ t, U t := fun c _ ↦ by
    obtain ⟨a, ha, b, hb, d, hd, hmul, h1, h2⟩ := (isProductSchur_iff.mp hS) c
    refine Set.mem_iUnion.mpr ⟨(a, b, d), ?_⟩
    simp only [U, ha, hb, hd, hmul, and_self, ↓reduceIte, Set.mem_ofPred_eq]
    exact ⟨h1, h2⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
  let T' : Finset (ℕ × ℕ × ℕ) :=
    T.filter fun t ↦ t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧ t.1 * t.2.1 = t.2.2
  let F : Finset ℕ := T'.biUnion fun t ↦ {t.1, t.2.1, t.2.2}
  refine ⟨F, ?_, fun c ↦ ?_⟩
  · intro x hx
    dsimp [F, T'] at hx
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton] at hx
    obtain ⟨t, ⟨_, htS⟩, hxt⟩ := hx
    rcases hxt with rfl | rfl | rfl
    · exact htS.1
    · exact htS.2.1
    · exact htS.2.2.1
  · have hc : c ∈ ⋃ t ∈ T, U t := hT (Set.mem_univ c)
    simp only [Set.mem_iUnion, exists_prop] at hc
    obtain ⟨t, htT, hct⟩ := hc
    by_cases hcond : t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧ t.1 * t.2.1 = t.2.2
    · have htT' : t ∈ T' := Finset.mem_filter.mpr ⟨htT, hcond⟩
      have hct' : c t.1 = c t.2.1 ∧ c t.2.1 = c t.2.2 := by
        simpa [U, hcond] using hct
      refine ⟨t.1, ?_, t.2.1, ?_, t.2.2, ?_, hcond.2.2.2, hct'.1, hct'.2⟩ <;>
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨t, htT', by simp⟩)
    · simp [U, hcond] at hct

/-- Compactness characterization of `IsNondegenProductSchur`: a set `S : Set ℕ` is non-degenerate
`r`-product-Schur if and only if some finite subset `F ⊆ S` is non-degenerate
`r`-product-Schur. -/
theorem isNondegenProductSchur_iff_exists_finset {S : Set ℕ} {r : ℕ} :
    IsNondegenProductSchur S r ↔
      ∃ F : Finset ℕ, (F : Set ℕ) ⊆ S ∧ IsNondegenProductSchur (F : Set ℕ) r := by
  classical
  refine ⟨fun hS ↦ ?_, fun ⟨F, hFS, hF⟩ ↦ hF.mono hFS⟩
  let U : ℕ × ℕ × ℕ → Set (ℕ → Fin r) := fun t ↦
    if t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧ t.1 ≠ t.2.1 ∧ t.1 * t.2.1 = t.2.2 then
      {c : ℕ → Fin r | c t.1 = c t.2.1 ∧ c t.2.1 = c t.2.2}
    else ∅
  have hU_open : ∀ t, IsOpen (U t) := fun t ↦ by
    dsimp [U]
    split_ifs
    · exact isOpen_monochromaticTriple r t.1 t.2.1 t.2.2
    · exact isOpen_empty
  have hU_cov : (Set.univ : Set (ℕ → Fin r)) ⊆ ⋃ t, U t := fun c _ ↦ by
    obtain ⟨a, ha, b, hb, d, hd, hne, hmul, h1, h2⟩ := (isNondegenProductSchur_iff.mp hS) c
    refine Set.mem_iUnion.mpr ⟨(a, b, d), ?_⟩
    simp only [U, ha, hb, hd, hne, hmul, and_self, ↓reduceIte, Set.mem_ofPred_eq, ne_eq,
      not_false_eq_true]
    exact ⟨h1, h2⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
  let T' : Finset (ℕ × ℕ × ℕ) :=
    T.filter fun t ↦ t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧ t.1 ≠ t.2.1 ∧ t.1 * t.2.1 = t.2.2
  let F : Finset ℕ := T'.biUnion fun t ↦ {t.1, t.2.1, t.2.2}
  refine ⟨F, ?_, fun c ↦ ?_⟩
  · intro x hx
    dsimp [F, T'] at hx
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton] at hx
    obtain ⟨t, ⟨_, htS⟩, hxt⟩ := hx
    rcases hxt with rfl | rfl | rfl
    · exact htS.1
    · exact htS.2.1
    · exact htS.2.2.1
  · have hc : c ∈ ⋃ t ∈ T, U t := hT (Set.mem_univ c)
    simp only [Set.mem_iUnion, exists_prop] at hc
    obtain ⟨t, htT, hct⟩ := hc
    by_cases hcond : t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧ t.1 ≠ t.2.1 ∧ t.1 * t.2.1 = t.2.2
    · have htT' : t ∈ T' := Finset.mem_filter.mpr ⟨htT, hcond⟩
      have hct' : c t.1 = c t.2.1 ∧ c t.2.1 = c t.2.2 := by
        simpa [U, hcond] using hct
      refine ⟨t.1, ?_, t.2.1, ?_, t.2.2, ?_, hcond.2.2.2.1, hcond.2.2.2.2, hct'.1, hct'.2⟩ <;>
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨t, htT', by simp⟩)
    · simp [U, hcond] at hct

/-- The event `{S : Set ℕ | IsProductSchur S r}` is measurable on `Set ℕ`. -/
theorem measurableSet_isProductSchur (r : ℕ) :
    MeasurableSet {S : Set ℕ | IsProductSchur S r} := by
  rcases eq_or_ne r 0 with rfl | _
  · have huniv : {S : Set ℕ | IsProductSchur S 0} = Set.univ := by
      ext S
      simp only [Set.mem_ofPred_eq, isProductSchur_iff, Set.mem_univ, iff_true]
      exact fun c ↦ Fin.elim0 (c 0)
    rw [huniv]
    exact MeasurableSet.univ
  · have heq : {S : Set ℕ | IsProductSchur S r} =
        ⋃ F ∈ {F : Finset ℕ | IsProductSchur (F : Set ℕ) r}, {S : Set ℕ | (F : Set ℕ) ⊆ S} := by
      ext S
      rw [Set.mem_ofPred_eq, isProductSchur_iff_exists_finset]
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      exact exists_congr fun _ ↦ and_comm
    rw [heq]
    exact MeasurableSet.biUnion (Set.to_countable _) fun F _ ↦ measurableSet_subset_finset F

/-- The event `{S : Set ℕ | IsNondegenProductSchur S r}` is measurable on `Set ℕ`. -/
theorem measurableSet_isNondegenProductSchur (r : ℕ) :
    MeasurableSet {S : Set ℕ | IsNondegenProductSchur S r} := by
  rcases eq_or_ne r 0 with rfl | _
  · have huniv : {S : Set ℕ | IsNondegenProductSchur S 0} = Set.univ := by
      ext S
      simp only [Set.mem_ofPred_eq, isNondegenProductSchur_iff, Set.mem_univ, iff_true]
      exact fun c ↦ Fin.elim0 (c 0)
    rw [huniv]
    exact MeasurableSet.univ
  · have heq : {S : Set ℕ | IsNondegenProductSchur S r} =
        ⋃ F ∈ {F : Finset ℕ | IsNondegenProductSchur (F : Set ℕ) r},
          {S : Set ℕ | (F : Set ℕ) ⊆ S} := by
      ext S
      rw [Set.mem_ofPred_eq, isNondegenProductSchur_iff_exists_finset]
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      exact exists_congr fun _ ↦ and_comm
    rw [heq]
    exact MeasurableSet.biUnion (Set.to_countable _) fun F _ ↦ measurableSet_subset_finset F

/-- Complement probability of `IsProductSchur` under `setBer(u, p)`. -/
theorem setBernoulli_real_isProductSchur_compl (u : Set ℕ) (p : unitInterval) (r : ℕ) :
    (setBer(u, p)).real {S : Set ℕ | ¬ IsProductSchur S r} =
      1 - (setBer(u, p)).real {S : Set ℕ | IsProductSchur S r} := by
  have hcompl : {S : Set ℕ | ¬ IsProductSchur S r} = ({S : Set ℕ | IsProductSchur S r})ᶜ := rfl
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_isProductSchur r)]

/-- Powers `{x, x ^ 2, ..., x ^ m}` inherit the `r`-product-Schur property from an additive Schur
Ramsey interval `[1, m]`. -/
theorem isProductSchur_pow_Icc_of_isSchurRamsey {x m r : ℕ} (hmr : Nat.IsSchurRamsey m r) :
    IsProductSchur ((fun i : ℕ ↦ x ^ i) '' (Finset.Icc 1 m : Set ℕ)) r := by
  intro c
  obtain ⟨i, j, k, hi, hj, hk, hsum, hc1, hc2⟩ :=
    (Nat.isSchurRamsey_iff.mp hmr).2 fun i ↦ c (x ^ i)
  refine ⟨x ^ i, ⟨i, hi, rfl⟩, x ^ j, ⟨j, hj, rfl⟩, x ^ k, ⟨k, hk, rfl⟩, ?_, hc1, hc2⟩
  rw [← pow_add, hsum]

end ProductSchur

/-! ### 2. Double-sum Schur numbers & exact values -/

section DoubleSumSchur

/-- `IsDoubleSumSchurRamsey n r` states that `n > 0` and every `r`-coloring of `{1, ..., n}` admits
a monochromatic solution to `x + y = z` or `x + y + 1 = z`. -/
def IsDoubleSumSchurRamsey (n r : ℕ) : Prop :=
  0 < n ∧ ∀ c : ℕ → Fin r, ∃ x y z : ℕ,
    x ∈ Finset.Icc 1 n ∧ y ∈ Finset.Icc 1 n ∧ z ∈ Finset.Icc 1 n ∧
    (x + y = z ∨ x + y + 1 = z) ∧ c x = c y ∧ c y = c z

/-- Definitional equality for `IsDoubleSumSchurRamsey`. -/
theorem isDoubleSumSchurRamsey_def (n r : ℕ) :
    IsDoubleSumSchurRamsey n r =
      (0 < n ∧ ∀ c : ℕ → Fin r, ∃ x y z : ℕ,
        x ∈ Finset.Icc 1 n ∧ y ∈ Finset.Icc 1 n ∧ z ∈ Finset.Icc 1 n ∧
        (x + y = z ∨ x + y + 1 = z) ∧ c x = c y ∧ c y = c z) := by rfl

/-- Characterization of `IsDoubleSumSchurRamsey`. -/
@[simp, grind =]
theorem isDoubleSumSchurRamsey_iff {n r : ℕ} :
    IsDoubleSumSchurRamsey n r ↔
      0 < n ∧ ∀ c : ℕ → Fin r, ∃ x y z : ℕ,
        x ∈ Finset.Icc 1 n ∧ y ∈ Finset.Icc 1 n ∧ z ∈ Finset.Icc 1 n ∧
        (x + y = z ∨ x + y + 1 = z) ∧ c x = c y ∧ c y = c z := Iff.rfl

/-- Monotonicity of `IsDoubleSumSchurRamsey` in the interval length `n`. -/
theorem IsDoubleSumSchurRamsey.mono {n m r : ℕ} (h : IsDoubleSumSchurRamsey n r) (hnm : n ≤ m) :
    IsDoubleSumSchurRamsey m r := by
  have h' := isDoubleSumSchurRamsey_iff.mp h
  refine isDoubleSumSchurRamsey_iff.mpr ⟨lt_of_lt_of_le h'.1 hnm, fun c ↦ ?_⟩
  obtain ⟨x, y, z, hx, hy, hz, hsum, hc1, hc2⟩ := h'.2 c
  exact ⟨x, y, z, Finset.Icc_subset_Icc_right hnm hx, Finset.Icc_subset_Icc_right hnm hy,
    Finset.Icc_subset_Icc_right hnm hz, hsum, hc1, hc2⟩

/-- Any interval satisfying `Nat.IsSchurRamsey n r` also satisfies `IsDoubleSumSchurRamsey n r`. -/
theorem isDoubleSumSchurRamsey_of_isSchurRamsey {n r : ℕ} (h : Nat.IsSchurRamsey n r) :
    IsDoubleSumSchurRamsey n r := by
  have h' := Nat.isSchurRamsey_iff.mp h
  refine isDoubleSumSchurRamsey_iff.mpr ⟨h'.1, fun c ↦ ?_⟩
  obtain ⟨x, y, z, hx, hy, hz, hsum, hc1, hc2⟩ := h'.2 c
  exact ⟨x, y, z, hx, hy, hz, Or.inl hsum, hc1, hc2⟩

/-- The `r`-color double-sum Schur number: the least positive integer `n` such that every
`r`-coloring of `{1, ..., n}` admits a monochromatic solution to `x + y = z` or `x + y + 1 = z`. -/
noncomputable def doubleSumSchurNumber (r : ℕ) : ℕ :=
  sInf {n : ℕ | IsDoubleSumSchurRamsey n r}

/-- Definitional equality for `doubleSumSchurNumber`. -/
theorem doubleSumSchurNumber_def (r : ℕ) :
    doubleSumSchurNumber r = sInf {n : ℕ | IsDoubleSumSchurRamsey n r} := by rfl

/-- Every `r : ℕ` admits a finite `n` satisfying `IsDoubleSumSchurRamsey n r`. -/
theorem exists_isDoubleSumSchurRamsey (r : ℕ) : ∃ n : ℕ, IsDoubleSumSchurRamsey n r :=
  let ⟨n, hn⟩ := Nat.exists_isSchurRamsey r
  ⟨n, isDoubleSumSchurRamsey_of_isSchurRamsey hn⟩

/-- Attainment: `doubleSumSchurNumber r` satisfies
`IsDoubleSumSchurRamsey (doubleSumSchurNumber r) r`. -/
theorem isDoubleSumSchurRamsey_doubleSumSchurNumber (r : ℕ) :
    IsDoubleSumSchurRamsey (doubleSumSchurNumber r) r := by
  rw [doubleSumSchurNumber_def]
  exact Nat.sInf_mem
    (show {n : ℕ | IsDoubleSumSchurRamsey n r}.Nonempty from exists_isDoubleSumSchurRamsey r)

/-- `doubleSumSchurNumber r` is the least element of `{n : ℕ | IsDoubleSumSchurRamsey n r}`. -/
theorem isLeast_doubleSumSchurNumber (r : ℕ) :
    IsLeast {n : ℕ | IsDoubleSumSchurRamsey n r} (doubleSumSchurNumber r) :=
  ⟨isDoubleSumSchurRamsey_doubleSumSchurNumber r, fun _ hn ↦ by
    rw [doubleSumSchurNumber_def]
    exact Nat.sInf_le hn⟩

/-- Threshold characterization of `doubleSumSchurNumber`. -/
@[simp, grind =]
theorem doubleSumSchurNumber_le_iff {r n : ℕ} :
    doubleSumSchurNumber r ≤ n ↔ IsDoubleSumSchurRamsey n r :=
  ⟨fun h ↦ (isDoubleSumSchurRamsey_doubleSumSchurNumber r).mono h, fun h ↦ by
    rw [doubleSumSchurNumber_def]
    exact Nat.sInf_le h⟩

/-- Strict lower-bound characterization of `doubleSumSchurNumber`. -/
theorem lt_doubleSumSchurNumber_iff {r n : ℕ} :
    n < doubleSumSchurNumber r ↔ ¬ IsDoubleSumSchurRamsey n r := by
  rw [← not_le, doubleSumSchurNumber_le_iff]

/-- Every double-sum Schur number is bounded above by the corresponding Schur number. -/
theorem doubleSumSchurNumber_le_schurNumber (r : ℕ) :
    doubleSumSchurNumber r ≤ Nat.schurNumber r :=
  doubleSumSchurNumber_le_iff.mpr
    (isDoubleSumSchurRamsey_of_isSchurRamsey (Nat.isSchurRamsey_schurNumber r))

/-- Zero-color double-sum Schur number: `doubleSumSchurNumber 0 = 1`. -/
@[simp, grind =]
theorem doubleSumSchurNumber_zero : doubleSumSchurNumber 0 = 1 := by
  apply le_antisymm
  · rw [doubleSumSchurNumber_le_iff, isDoubleSumSchurRamsey_iff]
    exact ⟨by decide, fun c ↦ Fin.elim0 (c 0)⟩
  · exact (isDoubleSumSchurRamsey_iff.mp (isDoubleSumSchurRamsey_doubleSumSchurNumber 0)).1

/-- For `1 ≤ r`, at least `2` integers are needed: `2 ≤ doubleSumSchurNumber r`. -/
theorem two_le_doubleSumSchurNumber {r : ℕ} (hr : 1 ≤ r) : 2 ≤ doubleSumSchurNumber r := by
  by_contra! hlt
  have h1 : IsDoubleSumSchurRamsey 1 r := doubleSumSchurNumber_le_iff.mp (by omega)
  obtain ⟨x, y, z, hx, hy, hz, hsum, -, -⟩ :=
    (isDoubleSumSchurRamsey_iff.mp h1).2 (fun _ ↦ ⟨0, hr⟩)
  rw [Finset.mem_Icc] at hx hy hz
  omega

/-- One-color double-sum Schur number: `doubleSumSchurNumber 1 = 2`. -/
@[simp, grind =]
theorem doubleSumSchurNumber_one : doubleSumSchurNumber 1 = 2 := by
  apply le_antisymm
  · exact (doubleSumSchurNumber_le_schurNumber 1).trans_eq Nat.schurNumber_one
  · exact two_le_doubleSumSchurNumber le_rfl

/-- Abbott–Hanson lower bound: `3 * Nat.schurNumber (r - 1) - 1 ≤ doubleSumSchurNumber r` for
every `1 ≤ r`, obtained by lifting a sum-free `(r - 1)`-coloring of `[1, S(r - 1) - 1]` modulo
`3`. -/
theorem three_mul_schurNumber_sub_one_le_doubleSumSchurNumber {r : ℕ} (hr : 1 ≤ r) :
    3 * Nat.schurNumber (r - 1) - 1 ≤ doubleSumSchurNumber r := by
  have hpos_prev : 0 < Nat.schurNumber (r - 1) :=
    (Nat.isSchurRamsey_iff.mp (Nat.isSchurRamsey_schurNumber (r - 1))).1
  set n : ℕ := Nat.schurNumber (r - 1) - 1
  by_cases hn0 : n = 0
  · have hS1 : Nat.schurNumber (r - 1) = 1 := by omega
    have h2 := two_le_doubleSumSchurNumber hr
    omega
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have hnot : ¬ Nat.IsSchurRamsey n (r - 1) := Nat.lt_schurNumber_iff.mp (by omega)
    rw [Nat.isSchurRamsey_iff] at hnot
    push Not at hnot
    obtain ⟨χ, hχ⟩ := hnot hn_pos
    let ψVal : ℕ → ℕ := fun x ↦ if x % 3 = 1 then r - 1 else (χ ((x + 1) / 3)).val
    have hψ_lt : ∀ x : ℕ, ψVal x < r := fun x ↦ by
      dsimp [ψVal]
      have hχlt := (χ ((x + 1) / 3)).isLt
      split_ifs <;> omega
    let ψ : ℕ → Fin r := fun x ↦ ⟨ψVal x, hψ_lt x⟩
    suffices hnot_ds : ¬ IsDoubleSumSchurRamsey (3 * n + 1) r by
      have hlt : 3 * n + 1 < doubleSumSchurNumber r := lt_doubleSumSchurNumber_iff.mpr hnot_ds
      omega
    intro hds
    obtain ⟨x, y, z, hx, hy, hz, hsum, hxy, hyz⟩ := (isDoubleSumSchurRamsey_iff.mp hds).2 ψ
    rw [Finset.mem_Icc] at hx hy hz
    have hxy_val : ψVal x = ψVal y := congrArg Fin.val hxy
    have hyz_val : ψVal y = ψVal z := congrArg Fin.val hyz
    have hmod_r : ∀ t : ℕ, ψVal t = r - 1 ↔ t % 3 = 1 := fun t ↦ by
      dsimp [ψVal]
      have hχlt := (χ ((t + 1) / 3)).isLt
      split_ifs with ht <;> [exact iff_of_true rfl ht; exact iff_of_false (by omega) ht]
    have hx_not1 : x % 3 ≠ 1 := by
      intro hx1
      have hy1 : y % 3 = 1 := (hmod_r y).mp (by rw [← hxy_val, (hmod_r x).mpr hx1])
      have hz1 : z % 3 = 1 := (hmod_r z).mp (by rw [← hyz_val, (hmod_r y).mpr hy1])
      omega
    have hy_not1 : y % 3 ≠ 1 := fun hy1 ↦
      hx_not1 ((hmod_r x).mp (by rw [hxy_val, (hmod_r y).mpr hy1]))
    have hz_not1 : z % 3 ≠ 1 := fun hz1 ↦
      hy_not1 ((hmod_r y).mp (by rw [hyz_val, (hmod_r z).mpr hz1]))
    have hψ_eq : ∀ t : ℕ, t % 3 ≠ 1 → ψVal t = (χ ((t + 1) / 3)).val := fun t ht ↦ by
      dsimp [ψVal]
      rw [ite_eq_right_iff]
      exact fun hbad ↦ absurd hbad ht
    rw [hψ_eq x hx_not1, hψ_eq y hy_not1] at hxy_val
    rw [hψ_eq y hy_not1, hψ_eq z hz_not1] at hyz_val
    exact hχ ((x + 1) / 3) ((y + 1) / 3) ((z + 1) / 3)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (by omega) (Fin.ext hxy_val) (Fin.ext hyz_val)

/-- Two-color double-sum Schur number: `doubleSumSchurNumber 2 = 5`. -/
@[simp, grind =]
theorem doubleSumSchurNumber_two : doubleSumSchurNumber 2 = 5 := by
  have h1 := three_mul_schurNumber_sub_one_le_doubleSumSchurNumber (r := 2) (by decide)
  have h2 := doubleSumSchurNumber_le_schurNumber 2
  rw [Nat.schurNumber_one] at h1
  rw [Nat.schurNumber_two] at h2
  omega

private lemma not_sumFree_fourteen_of_colors {c : ℕ → Fin 3} (hc1 : c 1 = 0) (hc2 : c 2 = 1)
    (hfree : ∀ x y z : ℕ, x ∈ Finset.Icc 1 14 → y ∈ Finset.Icc 1 14 → z ∈ Finset.Icc 1 14 →
      x + y = z → ¬ (c x = c y ∧ c y = c z)) : False := by
  let v : ℕ → ℕ := fun k ↦ (c k).val
  have hv_lt : ∀ k : ℕ, v k < 3 := fun k ↦ (c k).isLt
  have hv1 : v 1 = 0 := congrArg Fin.val hc1
  have hv2 : v 2 = 1 := congrArg Fin.val hc2
  have bad (x y z : ℕ) (hx : 1 ≤ x := by decide) (hy : 1 ≤ y := by decide)
      (hz : z ≤ 14 := by decide) (hsum : x + y = z := by decide) :
      ¬ (v x = v y ∧ v y = v z) := fun ⟨h1, h2⟩ ↦
    hfree x y z (Finset.mem_Icc.mpr ⟨hx, by omega⟩)
      (Finset.mem_Icc.mpr ⟨hy, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, hz⟩) hsum
      ⟨Fin.ext h1, Fin.ext h2⟩
  have h4 : v 4 = 0 ∨ v 4 = 2 := by have := bad 2 2 4; have := hv_lt 4; omega
  rcases h4 with hv4 | hv4
  · -- Case A: v 4 = 0
    have h3 : v 3 = 1 ∨ v 3 = 2 := by have := bad 1 3 4; have := hv_lt 3; omega
    rcases h3 with hv3 | hv3
    · -- Subcase A1: v 3 = 1
      have hv5 : v 5 = 2 := by
        have := bad 1 4 5; have := bad 2 3 5; have := hv_lt 5; omega
      have h6 : v 6 = 0 ∨ v 6 = 2 := by have := bad 3 3 6; have := hv_lt 6; omega
      rcases h6 with hv6 | hv6
      · have hv10 : v 10 = 1 := by
          have := bad 4 6 10; have := bad 5 5 10; have := hv_lt 10; omega
        have hv7 : v 7 = 2 := by
          have := bad 1 6 7; have := bad 3 7 10; have := hv_lt 7; omega
        have hv12 : v 12 = 2 := by
          have := bad 6 6 12; have := bad 2 10 12; have := hv_lt 12; omega
        have := bad 5 7 12; omega
      · have h8 : v 8 = 1 ∨ v 8 = 2 := by have := bad 4 4 8; have := hv_lt 8; omega
        rcases h8 with hv8 | hv8
        · have hv10 : v 10 = 0 := by
            have := bad 5 5 10; have := bad 2 8 10; have := hv_lt 10; omega
          have hv11 : v 11 = 0 := by
            have := bad 5 6 11; have := bad 3 8 11; have := hv_lt 11; omega
          have := bad 1 10 11; omega
        · have h10 : v 10 = 0 ∨ v 10 = 1 := by have := bad 5 5 10; have := hv_lt 10; omega
          rcases h10 with hv10 | hv10
          · have hv11 : v 11 = 1 := by
              have := bad 1 10 11; have := bad 5 6 11; have := hv_lt 11; omega
            have hv14 : v 14 = 1 := by
              have := bad 4 10 14; have := bad 6 8 14; have := hv_lt 14; omega
            have := bad 3 11 14; omega
          · have hv12 : v 12 = 0 := by
              have := bad 2 10 12; have := bad 6 6 12; have := hv_lt 12; omega
            have hv11 : v 11 = 1 := by
              have := bad 1 11 12; have := bad 5 6 11; have := hv_lt 11; omega
            have hv13 : v 13 = 1 := by
              have := bad 1 12 13; have := bad 5 8 13; have := hv_lt 13; omega
            have := bad 2 11 13; omega
    · -- Subcase A2: v 3 = 2
      have h5 : v 5 = 1 ∨ v 5 = 2 := by have := bad 1 4 5; have := hv_lt 5; omega
      rcases h5 with hv5 | hv5
      · have h6 : v 6 = 0 ∨ v 6 = 1 := by have := bad 3 3 6; have := hv_lt 6; omega
        rcases h6 with hv6 | hv6
        · have hv7 : v 7 = 2 := by
            have := bad 1 6 7; have := bad 2 5 7; have := hv_lt 7; omega
          have := bad 4 6 10; have := bad 5 5 10; have := bad 3 7 10
          have := hv_lt 10; omega
        · have hv8 : v 8 = 2 := by
            have := bad 4 4 8; have := bad 2 6 8; have := hv_lt 8; omega
          have hv11 : v 11 = 0 := by
            have := bad 5 6 11; have := bad 3 8 11; have := hv_lt 11; omega
          have hv10 : v 10 = 2 := by
            have := bad 5 5 10; have := bad 1 10 11; have := hv_lt 10; omega
          have hv7 : v 7 = 0 := by
            have := bad 2 5 7; have := bad 3 7 10; have := hv_lt 7; omega
          have := bad 4 7 11; omega
      · have hv8 : v 8 = 1 := by
          have := bad 4 4 8; have := bad 3 5 8; have := hv_lt 8; omega
        have hv10 : v 10 = 0 := by
          have := bad 2 8 10; have := bad 5 5 10; have := hv_lt 10; omega
        have h6 : v 6 = 0 ∨ v 6 = 1 := by have := bad 3 3 6; have := hv_lt 6; omega
        rcases h6 with hv6 | hv6
        · have := bad 4 6 10; omega
        · have := bad 2 6 8; omega
  · -- Case B: v 4 = 2
    have h3 : v 3 = 0 ∨ v 3 = 1 ∨ v 3 = 2 := by have := hv_lt 3; omega
    rcases h3 with hv3 | hv3 | hv3
    · -- Subcase B1: v 3 = 0
      have h5 : v 5 = 0 ∨ v 5 = 1 ∨ v 5 = 2 := by have := hv_lt 5; omega
      rcases h5 with hv5 | hv5 | hv5
      · have hv8 : v 8 = 1 := by
          have := bad 3 5 8; have := bad 4 4 8; have := hv_lt 8; omega
        have hv10 : v 10 = 2 := by
          have := bad 5 5 10; have := bad 2 8 10; have := hv_lt 10; omega
        have h6 : v 6 = 1 ∨ v 6 = 2 := by have := bad 3 3 6; have := hv_lt 6; omega
        rcases h6 with hv6 | hv6
        · have := bad 2 6 8; omega
        · have := bad 4 6 10; omega
      · have h6 : v 6 = 1 ∨ v 6 = 2 := by have := bad 3 3 6; have := hv_lt 6; omega
        rcases h6 with hv6 | hv6
        · have hv8 : v 8 = 0 := by
            have := bad 2 6 8; have := bad 4 4 8; have := hv_lt 8; omega
          have hv11 : v 11 = 2 := by
            have := bad 3 8 11; have := bad 5 6 11; have := hv_lt 11; omega
          have hv7 : v 7 = 0 := by
            have := bad 2 5 7; have := bad 4 7 11; have := hv_lt 7; omega
          have := bad 1 7 8; omega
        · have hv10 : v 10 = 0 := by
            have := bad 5 5 10; have := bad 4 6 10; have := hv_lt 10; omega
          have hv7 : v 7 = 2 := by
            have := bad 2 5 7; have := bad 3 7 10; have := hv_lt 7; omega
          have hv11 : v 11 = 1 := by
            have := bad 1 10 11; have := bad 4 7 11; have := hv_lt 11; omega
          have hv13 : v 13 = 1 := by
            have := bad 3 10 13; have := bad 6 7 13; have := hv_lt 13; omega
          have := bad 2 11 13; omega
      · have h6 : v 6 = 1 ∨ v 6 = 2 := by have := bad 3 3 6; have := hv_lt 6; omega
        rcases h6 with hv6 | hv6
        · have hv8 : v 8 = 0 := by
            have := bad 2 6 8; have := bad 4 4 8; have := hv_lt 8; omega
          have hv9 : v 9 = 1 := by
            have := bad 1 8 9; have := bad 4 5 9; have := hv_lt 9; omega
          have hv11 : v 11 = 2 := by
            have := bad 3 8 11; have := bad 2 9 11; have := hv_lt 11; omega
          have := bad 1 7 8; have := bad 2 7 9; have := bad 4 7 11
          have := hv_lt 7; omega
        · have h8 : v 8 = 0 ∨ v 8 = 1 := by have := bad 4 4 8; have := hv_lt 8; omega
          rcases h8 with hv8 | hv8
          · have hv9 : v 9 = 1 := by
              have := bad 1 8 9; have := bad 4 5 9; have := hv_lt 9; omega
            have hv11 : v 11 = 1 := by
              have := bad 3 8 11; have := bad 5 6 11; have := hv_lt 11; omega
            have := bad 2 9 11; omega
          · have hv10 : v 10 = 0 := by
              have := bad 2 8 10; have := bad 5 5 10; have := hv_lt 10; omega
            have hv11 : v 11 = 1 := by
              have := bad 1 10 11; have := bad 5 6 11; have := hv_lt 11; omega
            have hv13 : v 13 = 2 := by
              have := bad 3 10 13; have := bad 2 11 13; have := hv_lt 13; omega
            have hv7 : v 7 = 1 := by
              have := bad 3 7 10; have := bad 6 7 13; have := hv_lt 7; omega
            have hv9 : v 9 = 0 := by
              have := bad 2 7 9; have := bad 4 5 9; have := hv_lt 9; omega
            have := bad 1 9 10; omega
    · -- Subcase B2: v 3 = 1
      have h5 : v 5 = 0 ∨ v 5 = 2 := by have := bad 2 3 5; have := hv_lt 5; omega
      rcases h5 with hv5 | hv5
      · have hv6 : v 6 = 2 := by
          have := bad 1 5 6; have := bad 3 3 6; have := hv_lt 6; omega
        have hv10 : v 10 = 1 := by
          have := bad 5 5 10; have := bad 4 6 10; have := hv_lt 10; omega
        have hv8 : v 8 = 0 := by
          have := bad 4 4 8; have := bad 2 8 10; have := hv_lt 8; omega
        have hv7 : v 7 = 2 := by
          have := bad 1 7 8; have := bad 3 7 10; have := hv_lt 7; omega
        have hv12 : v 12 = 0 := by
          have := bad 2 10 12; have := bad 6 6 12; have := hv_lt 12; omega
        have hv13 : v 13 = 1 := by
          have := bad 1 12 13; have := bad 6 7 13; have := hv_lt 13; omega
        have := bad 3 10 13; omega
      · have h6 : v 6 = 0 ∨ v 6 = 2 := by have := bad 3 3 6; have := hv_lt 6; omega
        rcases h6 with hv6 | hv6
        · have h8 : v 8 = 0 ∨ v 8 = 1 := by have := bad 4 4 8; have := hv_lt 8; omega
          rcases h8 with hv8 | hv8
          · have hv9 : v 9 = 1 := by
              have := bad 1 8 9; have := bad 4 5 9; have := hv_lt 9; omega
            have hv7 : v 7 = 2 := by
              have := bad 1 6 7; have := bad 2 7 9; have := hv_lt 7; omega
            have hv12 : v 12 = 2 := by
              have := bad 6 6 12; have := bad 3 9 12; have := hv_lt 12; omega
            have := bad 5 7 12; omega
          · have hv10 : v 10 = 0 := by
              have := bad 2 8 10; have := bad 5 5 10; have := hv_lt 10; omega
            have hv11 : v 11 = 2 := by
              have := bad 1 10 11; have := bad 3 8 11; have := hv_lt 11; omega
            have hv7 : v 7 = 1 := by
              have := bad 1 6 7; have := bad 4 7 11; have := hv_lt 7; omega
            have hv9 : v 9 = 0 := by
              have := bad 2 7 9; have := bad 4 5 9; have := hv_lt 9; omega
            have := bad 1 9 10; omega
        · have h8 : v 8 = 0 ∨ v 8 = 1 := by have := bad 4 4 8; have := hv_lt 8; omega
          rcases h8 with hv8 | hv8
          · have hv9 : v 9 = 1 := by
              have := bad 1 8 9; have := bad 4 5 9; have := hv_lt 9; omega
            have hv7 : v 7 = 2 := by
              have := bad 1 7 8; have := bad 2 7 9; have := hv_lt 7; omega
            have hv12 : v 12 = 0 := by
              have := bad 6 6 12; have := bad 3 9 12; have := hv_lt 12; omega
            have hv13 : v 13 = 1 := by
              have := bad 1 12 13; have := bad 6 7 13; have := hv_lt 13; omega
            have := bad 1 11 12; have := bad 2 11 13; have := bad 5 6 11
            have := hv_lt 11; omega
          · have hv10 : v 10 = 0 := by
              have := bad 2 8 10; have := bad 5 5 10; have := hv_lt 10; omega
            have hv11 : v 11 = 0 := by
              have := bad 3 8 11; have := bad 5 6 11; have := hv_lt 11; omega
            have := bad 1 10 11; omega
    · -- Subcase B3: v 3 = 2
      have h5 : v 5 = 0 ∨ v 5 = 1 ∨ v 5 = 2 := by have := hv_lt 5; omega
      rcases h5 with hv5 | hv5 | hv5
      · have hv6 : v 6 = 1 := by
          have := bad 1 5 6; have := bad 3 3 6; have := hv_lt 6; omega
        have hv8 : v 8 = 0 := by
          have := bad 2 6 8; have := bad 4 4 8; have := hv_lt 8; omega
        have hv7 : v 7 = 1 := by
          have := bad 1 7 8; have := bad 3 4 7; have := hv_lt 7; omega
        have hv9 : v 9 = 2 := by
          have := bad 1 8 9; have := bad 2 7 9; have := hv_lt 9; omega
        have hv12 : v 12 = 0 := by
          have := bad 6 6 12; have := bad 3 9 12; have := hv_lt 12; omega
        have hv13 : v 13 = 1 := by
          have := bad 1 12 13; have := bad 4 9 13; have := hv_lt 13; omega
        have := bad 6 7 13; omega
      · have hv7 : v 7 = 0 := by
          have := bad 2 5 7; have := bad 3 4 7; have := hv_lt 7; omega
        have hv8 : v 8 = 1 := by
          have := bad 1 7 8; have := bad 4 4 8; have := hv_lt 8; omega
        have h6 : v 6 = 0 ∨ v 6 = 1 := by have := bad 3 3 6; have := hv_lt 6; omega
        rcases h6 with hv6 | hv6
        · have := bad 1 6 7; omega
        · have := bad 2 6 8; omega
      · have h6 : v 6 = 0 ∨ v 6 = 1 := by have := bad 3 3 6; have := hv_lt 6; omega
        rcases h6 with hv6 | hv6
        · have hv7 : v 7 = 1 := by
            have := bad 1 6 7; have := bad 3 4 7; have := hv_lt 7; omega
          have h8 : v 8 = 0 ∨ v 8 = 1 := by have := bad 4 4 8; have := hv_lt 8; omega
          rcases h8 with hv8 | hv8
          · have hv9 : v 9 = 1 := by
              have := bad 1 8 9; have := bad 4 5 9; have := hv_lt 9; omega
            have := bad 2 7 9; omega
          · have hv10 : v 10 = 0 := by
              have := bad 2 8 10; have := bad 5 5 10; have := hv_lt 10; omega
            have hv9 : v 9 = 0 := by
              have := bad 2 7 9; have := bad 4 5 9; have := hv_lt 9; omega
            have := bad 1 9 10; omega
        · have hv8 : v 8 = 0 := by
            have := bad 2 6 8; have := bad 4 4 8; have := hv_lt 8; omega
          have hv9 : v 9 = 1 := by
            have := bad 1 8 9; have := bad 4 5 9; have := hv_lt 9; omega
          have := bad 1 7 8; have := bad 2 7 9; have := bad 3 4 7
          have := hv_lt 7; omega

/-- Every `3`-coloring of `{1, ..., 14}` admits a monochromatic solution to `x + y = z`. -/
theorem isSchurRamsey_fourteen_three : Nat.IsSchurRamsey 14 3 := by
  rw [Nat.isSchurRamsey_iff]
  refine ⟨by decide, fun c ↦ ?_⟩
  by_contra! hfree
  have hc12 : c 1 ≠ c 2 := fun h12 ↦
    hfree 1 1 2 (by decide) (by decide) (by decide) rfl rfl h12
  let σ : Fin 3 → Fin 3 := fun t ↦ if t = c 1 then 0 else if t = c 2 then 1 else 2
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    dsimp [σ] at hab
    by_cases ha1 : a = c 1 <;> by_cases hb1 : b = c 1
    · exact ha1.trans hb1.symm
    · by_cases hb2 : b = c 2 <;> simp [ha1, hb1, hb2, hc12.symm] at hab
    · by_cases ha2 : a = c 2 <;> simp [ha1, hb1, ha2, hc12.symm] at hab
    · by_cases ha2 : a = c 2 <;> by_cases hb2 : b = c 2
      · exact ha2.trans hb2.symm
      · simp [hb1, ha2, hb2, hc12.symm] at hab
      · simp [ha1, ha2, hb2, hc12.symm] at hab
      · exact Fin.ext (by
          have := a.isLt; have := b.isLt; have := (c 1).isLt; have := (c 2).isLt
          have ha1' : a.val ≠ (c 1).val := fun h ↦ ha1 (Fin.ext h)
          have hb1' : b.val ≠ (c 1).val := fun h ↦ hb1 (Fin.ext h)
          have ha2' : a.val ≠ (c 2).val := fun h ↦ ha2 (Fin.ext h)
          have hb2' : b.val ≠ (c 2).val := fun h ↦ hb2 (Fin.ext h)
          have hne12 : (c 1).val ≠ (c 2).val := fun h ↦ hc12 (Fin.ext h)
          omega)
  refine not_sumFree_fourteen_of_colors (c := σ ∘ c) ?_ ?_ ?_
  · simp [σ]
  · simp [σ, hc12.symm]
  · intro x y z hx hy hz hsum ⟨hxy, hyz⟩
    exact hfree x y z hx hy hz hsum (hσ_inj hxy) (hσ_inj hyz)

/-- There exists a sum-free `3`-coloring of `{1, ..., 13}`: `¬ Nat.IsSchurRamsey 13 3`. -/
theorem not_isSchurRamsey_thirteen_three : ¬ Nat.IsSchurRamsey 13 3 := by
  intro h
  let c : ℕ → Fin 3 := fun x ↦
    if x ∈ ({1, 4, 7, 10, 13} : Finset ℕ) then 0
    else if x ∈ ({2, 3, 11, 12} : Finset ℕ) then 1
    else 2
  obtain ⟨x, y, z, hx, hy, hz, hsum, hxy, hyz⟩ := (Nat.isSchurRamsey_iff.mp h).2 c
  have hcheck : ∀ a ∈ Finset.Icc 1 13, ∀ b ∈ Finset.Icc 1 13,
      a + b ≤ 13 → c a = c b → c b ≠ c (a + b) := by decide
  have hz13 : x + y ≤ 13 := by rw [hsum]; exact (Finset.mem_Icc.mp hz).2
  exact hcheck x hx y hy hz13 hxy (by simpa [hsum] using hyz)

/-- Three-color Schur number: `Nat.schurNumber 3 = 14`. -/
@[simp, grind =]
theorem schurNumber_three : Nat.schurNumber 3 = 14 := by
  apply le_antisymm
  · exact Nat.schurNumber_le_iff.mpr isSchurRamsey_fourteen_three
  · by_contra! hlt
    have h13 : Nat.IsSchurRamsey 13 3 := Nat.schurNumber_le_iff.mp (by omega)
    exact not_isSchurRamsey_thirteen_three h13

/-- Three-color double-sum Schur number: `doubleSumSchurNumber 3 = 14`. -/
@[simp, grind =]
theorem doubleSumSchurNumber_three : doubleSumSchurNumber 3 = 14 := by
  have h1 := three_mul_schurNumber_sub_one_le_doubleSumSchurNumber (r := 3) (by decide)
  have h2 := doubleSumSchurNumber_le_schurNumber 3
  rw [Nat.schurNumber_two] at h1
  rw [schurNumber_three] at h2
  omega

end DoubleSumSchur

/-! ### 3. Divisor bound `maxDivisors` and `omegaBound` -/

section DivisorBounds

/-- Maximum number of divisors among `1, ..., n` (`D(n)`). -/
def maxDivisors (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).sup fun i ↦ i.divisors.card

/-- Definitional equality for `maxDivisors`. -/
theorem maxDivisors_def (n : ℕ) :
    maxDivisors n = (Finset.Icc 1 n).sup fun i ↦ i.divisors.card := by rfl

/-- Divisor-power slack function `ω(n) = D(n) ^ 100`. -/
def omegaBound (n : ℕ) : ℕ :=
  (maxDivisors n) ^ 100

/-- Definitional equality for `omegaBound`. -/
theorem omegaBound_def (n : ℕ) : omegaBound n = (maxDivisors n) ^ 100 := by rfl

/-- For `0 < n`, `0 < maxDivisors n`. -/
theorem maxDivisors_pos {n : ℕ} (hn : 0 < n) : 0 < maxDivisors n := by
  rw [maxDivisors_def]
  have h1 : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have hcard : 0 < (1 : ℕ).divisors.card := by decide
  exact lt_of_lt_of_le hcard (Finset.le_sup (f := fun i : ℕ ↦ i.divisors.card) h1)

/-- Monotonicity of `maxDivisors`. -/
theorem maxDivisors_mono : Monotone maxDivisors := fun _ _ hmn ↦ by
  rw [maxDivisors_def, maxDivisors_def]
  exact Finset.sup_mono (Finset.Icc_subset_Icc_right hmn)

/-- Any `i ∈ {1, ..., n}` satisfies `i.divisors.card ≤ maxDivisors n`. -/
theorem card_divisors_le_maxDivisors {i n : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    i.divisors.card ≤ maxDivisors n := by
  rw [maxDivisors_def]
  exact Finset.le_sup (f := fun j : ℕ ↦ j.divisors.card) (Finset.mem_Icc.mpr ⟨hi1, hin⟩)

/-- For `0 < n`, `0 < omegaBound n`. -/
theorem omegaBound_pos {n : ℕ} (hn : 0 < n) : 0 < omegaBound n := by
  rw [omegaBound_def]
  exact pow_pos (maxDivisors_pos hn) 100

/-- Monotonicity of `omegaBound`. -/
theorem omegaBound_mono : Monotone omegaBound := fun _ _ hmn ↦ by
  rw [omegaBound_def, omegaBound_def]
  exact Nat.pow_le_pow_left (maxDivisors_mono hmn) 100

/-- Subpolynomial upper bound `D(n) ≤ n ^ ε` eventually as `n → ∞`. -/
theorem eventually_maxDivisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (maxDivisors n : ℝ) ≤ (n : ℝ) ^ ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Nat.eventually_card_divisors_le_rpow hε)
  have hrpow_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  have hev_N : ∀ᶠ n : ℕ in atTop, (maxDivisors N : ℝ) ≤ (n : ℝ) ^ ε :=
    hrpow_tend.eventually (eventually_ge_atTop (maxDivisors N : ℝ))
  filter_upwards [eventually_ge_atTop (max N 1), hev_N] with n hn hN_le
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  obtain ⟨i, hi, hisup⟩ := (Finset.Icc 1 n).exists_mem_eq_sup
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩⟩ (fun k ↦ k.divisors.card)
  rw [maxDivisors_def, hisup]
  rw [Finset.mem_Icc] at hi
  by_cases hiN : i ≤ N
  · exact le_trans (by exact_mod_cast card_divisors_le_maxDivisors hi.1 hiN) hN_le
  · have hi_ge : N ≤ i := by omega
    have h1 : (i.divisors.card : ℝ) ≤ (i : ℝ) ^ ε := hN i hi_ge
    have h2 : (i : ℝ) ^ ε ≤ (n : ℝ) ^ ε :=
      Real.rpow_le_rpow (Nat.cast_nonneg i) (Nat.cast_le.mpr hi.2) hε.le
    exact h1.trans h2

/-- Subpolynomial upper bound `ω(n) ≤ n ^ ε` eventually as `n → ∞`. -/
theorem eventually_omegaBound_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (omegaBound n : ℝ) ≤ (n : ℝ) ^ ε := by
  have hε' : 0 < ε / 100 := by positivity
  filter_upwards [eventually_maxDivisors_le_rpow hε', eventually_ge_atTop 1] with n hn _
  rw [omegaBound_def, Nat.cast_pow]
  calc
    (maxDivisors n : ℝ) ^ (100 : ℕ) ≤ ((n : ℝ) ^ (ε / 100)) ^ (100 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hn 100
    _ = (n : ℝ) ^ ((ε / 100) * (100 : ℕ)) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (ε / 100)) 100,
        ← Real.rpow_mul (Nat.cast_nonneg n)]
    _ = (n : ℝ) ^ ε := by norm_num

/-- `maxDivisors n` diverges to `+∞` as `n → ∞`. -/
theorem tendsto_maxDivisors_atTop : Tendsto maxDivisors atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨2 ^ B, fun n hn ↦ ?_⟩
  have hcard : (2 ^ B).divisors.card = B + 1 := by
    rw [Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range]
  have hle := card_divisors_le_maxDivisors Nat.one_le_two_pow hn
  omega

/-- `omegaBound n` diverges to `+∞` as `n → ∞`. -/
theorem tendsto_omegaBound_atTop : Tendsto omegaBound atTop atTop :=
  tendsto_atTop_mono (fun n ↦ by
    rw [omegaBound_def]
    exact Nat.le_self_pow (by decide) _) tendsto_maxDivisors_atTop

/-- `(omegaBound n : ℝ)⁻¹` tends to `0` as `n → ∞`. -/
theorem tendsto_inv_omegaBound_zero :
    Tendsto (fun n : ℕ ↦ ((omegaBound n : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_omegaBound_atTop)

/-- Any negative power `n ^ (-c)` (`c > 0`) absorbs any polynomial power `D(n) ^ k`:
`(n : ℝ) ^ (-c) * (maxDivisors n : ℝ) ^ k → 0`. -/
theorem tendsto_rpow_mul_maxDivisors_pow_zero {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-c) * (maxDivisors n : ℝ) ^ k) atTop (𝓝 0) := by
  have hε : 0 < c / (2 * (k + 1 : ℝ)) := by positivity
  have hneg : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(c / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (half_pos hc)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hneg
  filter_upwards [eventually_maxDivisors_le_rpow hε, eventually_ge_atTop 1] with n hn h1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast h1
  have h1_le : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have hpow : (maxDivisors n : ℝ) ^ k ≤ (n : ℝ) ^ (c / 2) := by
    calc
      (maxDivisors n : ℝ) ^ k ≤ ((n : ℝ) ^ (c / (2 * (k + 1 : ℝ)))) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hn k
      _ = (n : ℝ) ^ ((c / (2 * (k + 1 : ℝ))) * (k : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      _ ≤ (n : ℝ) ^ (c / 2) := by
        refine Real.rpow_le_rpow_of_exponent_le h1_le ?_
        have hk_le : (k : ℝ) ≤ k + 1 := by linarith
        have hpos_c : 0 ≤ c / (2 * (k + 1 : ℝ)) := hε.le
        calc
          c / (2 * (k + 1 : ℝ)) * (k : ℝ)
              ≤ c / (2 * (k + 1 : ℝ)) * (k + 1 : ℝ) := mul_le_mul_of_nonneg_left hk_le hpos_c
          _ = c / 2 := by
            have hk1_ne : (k + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hk1_ne]
  calc
    (n : ℝ) ^ (-c) * (maxDivisors n : ℝ) ^ k
        ≤ (n : ℝ) ^ (-c) * (n : ℝ) ^ (c / 2) :=
      mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (-c + c / 2) := (Real.rpow_add hn_pos _ _).symm
    _ = (n : ℝ) ^ (-(c / 2)) := by ring_nf

/-- Little-`o` exponent realization for `n ^ (-1/9) * (omegaBound n)⁻¹`. -/
theorem exists_o_omegaBound_inv :
    ∃ o : ℕ → ℝ, (∀ n, 0 ≤ o n) ∧ Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ (-(1 / 9 : ℝ) - o n) = (n : ℝ) ^ (-(1 / 9 : ℝ)) * ((omegaBound n : ℝ))⁻¹ := by
  let o : ℕ → ℝ := fun n ↦
    if 2 ≤ n then Real.log (omegaBound n : ℝ) / Real.log (n : ℝ) else 0
  refine ⟨o, fun n ↦ ?_, ?_, ?_⟩
  · dsimp [o]
    split_ifs with hn
    · have hω1 : (1 : ℝ) ≤ omegaBound n := by
        exact_mod_cast omegaBound_pos (by omega : 0 < n)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      exact div_nonneg (Real.log_nonneg hω1) (Real.log_nonneg hn1)
    · exact le_rfl
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hev := (eventually_omegaBound_le_rpow (half_pos hε)).and (eventually_ge_atTop 2)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hω_le, h2⟩ := hN n hn
    have hω_pos : (0 : ℝ) < omegaBound n := by
      exact_mod_cast omegaBound_pos (by omega : 0 < n)
    have hω1 : (1 : ℝ) ≤ omegaBound n := by
      exact_mod_cast omegaBound_pos (by omega : 0 < n)
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hlog_le : Real.log (omegaBound n : ℝ) ≤ (ε / 2) * Real.log (n : ℝ) := by
      have h := Real.log_le_log hω_pos hω_le
      rwa [Real.log_rpow (by linarith : (0 : ℝ) < n)] at h
    have ho_eq : o n = Real.log (omegaBound n : ℝ) / Real.log (n : ℝ) := by
      simp only [o, h2, ↓reduceIte]
    have ho_nonneg : 0 ≤ o n := by
      rw [ho_eq]
      exact div_nonneg (Real.log_nonneg hω1) hlogn_pos.le
    have ho_le : o n ≤ ε / 2 := by
      rw [ho_eq, div_le_iff₀ hlogn_pos]
      exact hlog_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ho_nonneg]
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n h2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlogn_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hω_pos : (0 : ℝ) < omegaBound n := by
      exact_mod_cast omegaBound_pos (by omega : 0 < n)
    have ho_eq : o n = Real.log (omegaBound n : ℝ) / Real.log (n : ℝ) := by
      simp only [o, h2, ↓reduceIte]
    have hpow_o : (n : ℝ) ^ (o n) = (omegaBound n : ℝ) := by
      rw [Real.rpow_def_of_pos hn_pos, ho_eq, mul_div_cancel₀ _ hlogn_pos.ne',
        Real.exp_log hω_pos]
    rw [Real.rpow_sub hn_pos, div_eq_mul_inv, hpow_o]

end DivisorBounds

/-! ### 4. Set-Bernoulli disjoint-region independence & union bound helpers -/

section SetBernoulliHelpers

/-- Independence of events on `setBer(u, p)` depending on pairwise disjoint regions `v i`:
`(setBer(u, p)).real (⋂ i ∈ I, E i) = ∏ i ∈ I, (setBer(u, p)).real (E i)`. -/
theorem setBernoulli_real_biInter_indep_of_pairwiseDisjoint {ι κ : Type*}
    (u : Set ι) (p : unitInterval) (I : Finset κ) (v : κ → Set ι)
    (hv : (I : Set κ).PairwiseDisjoint v) (E : κ → Set (Set ι))
    (hE_meas : ∀ i ∈ I, MeasurableSet (E i))
    (hE_dep : ∀ i ∈ I, ∀ S : Set ι, S ∈ E i ↔ S ∩ v i ∈ E i) :
    (setBer(u, p)).real (⋂ i ∈ I, E i) = ∏ i ∈ I, (setBer(u, p)).real (E i) := by
  induction I using Finset.cons_induction with
  | empty =>
    simp [probReal_univ]
  | cons a s ha ih =>
    have hv_s : (s : Set κ).PairwiseDisjoint v :=
      hv.subset (by intro i hi; simp [hi])
    have hE_meas_s : ∀ i ∈ s, MeasurableSet (E i) :=
      fun i hi ↦ hE_meas i (by simp [hi])
    have hE_dep_s : ∀ i ∈ s, ∀ S : Set ι, S ∈ E i ↔ S ∩ v i ∈ E i :=
      fun i hi ↦ hE_dep i (by simp [hi])
    have ihs := ih hv_s hE_meas_s hE_dep_s
    let vs : Set ι := ⋃ i ∈ s, v i
    have hdisj : Disjoint (v a) vs := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hv (by simp) (by simp [hi]) (fun heq ↦ ha (heq ▸ hi))
    have hind := indepFun_inter_setBernoulli u p hdisj
    let F : Set (Set ι) := ⋂ i ∈ s, E i
    have hEa_meas : MeasurableSet (E a) := hE_meas a (by simp)
    have hF_meas : MeasurableSet F := s.measurableSet_biInter fun i hi ↦ hE_meas_s i hi
    have hEa_eq : (fun S : Set ι ↦ S ∩ v a) ⁻¹' (E a) = E a := by
      ext S
      exact (hE_dep a (by simp) S).symm
    have hF_eq : (fun S : Set ι ↦ S ∩ vs) ⁻¹' F = F := by
      ext S
      simp only [F, Set.mem_preimage, Set.mem_iInter]
      refine forall₂_congr fun i hi ↦ ?_
      have hvis : v i ⊆ vs := Set.subset_biUnion_of_mem hi
      rw [hE_dep_s i hi (S ∩ vs), hE_dep_s i hi S]
      have hinter_eq : (S ∩ vs) ∩ v i = S ∩ v i := by
        rw [Set.inter_assoc, Set.inter_eq_right.mpr hvis]
      rw [hinter_eq]
    have hEa_comap : MeasurableSet[MeasurableSpace.comap (fun S : Set ι ↦ S ∩ v a) inferInstance]
        (E a) := ⟨E a, hEa_meas, hEa_eq⟩
    have hF_comap : MeasurableSet[MeasurableSpace.comap (fun S : Set ι ↦ S ∩ vs) inferInstance]
        F := ⟨F, hF_meas, hF_eq⟩
    have hmeas_mul := hind.meas_inter hEa_comap hF_comap
    have hreal_mul : (setBer(u, p)).real (E a ∩ F) =
        (setBer(u, p)).real (E a) * (setBer(u, p)).real F := by
      rw [measureReal_def, measureReal_def, measureReal_def, hmeas_mul, ENNReal.toReal_mul]
    have hbiInter_eq : (⋂ i ∈ s.cons a ha, E i) = E a ∩ F := by
      ext S
      simp [F]
    rw [hbiInter_eq, Finset.prod_cons]
    exact hreal_mul.trans (congrArg _ ihs)

/-- Probability that none of a pairwise-disjoint collection of finite subsets of `u` is contained
in a `setBer(u, p)` random set. -/
theorem setBernoulli_real_biInter_not_subset_of_pairwiseDisjoint {ι κ : Type*}
    (u : Set ι) (p : unitInterval) (I : Finset κ) (A : κ → Finset ι)
    (hA_disj : (I : Set κ).PairwiseDisjoint A) (hAu : ∀ i ∈ I, (A i : Set ι) ⊆ u) :
    (setBer(u, p)).real (⋂ i ∈ I, {S : Set ι | ¬ ((A i : Set ι) ⊆ S)}) =
      ∏ i ∈ I, (1 - (p : ℝ) ^ #(A i)) := by
  have hv : (I : Set κ).PairwiseDisjoint (fun i ↦ (A i : Set ι)) :=
    fun i hi j hj hij ↦ Finset.disjoint_coe.mpr (hA_disj hi hj hij)
  have hind := setBernoulli_real_biInter_indep_of_pairwiseDisjoint u p I
    (fun i ↦ (A i : Set ι)) hv (fun i ↦ {S : Set ι | ¬ ((A i : Set ι) ⊆ S)})
    (fun i _ ↦ (measurableSet_subset_finset (A i)).compl)
    (fun i _ S ↦ by
      simp only [Set.mem_ofPred_eq, Set.subset_inter_iff, Set.Subset.rfl, and_true])
  rw [hind]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hcompl : {S : Set ι | ¬ ((A i : Set ι) ⊆ S)} = ({S : Set ι | (A i : Set ι) ⊆ S})ᶜ := rfl
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_subset_finset (A i)),
    setBernoulli_real_subset_finset p (hAu i hi)]

/-- Union bound for a uniform-cardinality family `ℱ` of finite subsets of `u`:
`(setBer(u, p)).real {S | ∃ A ∈ ℱ, (A : Set ι) ⊆ S} ≤ (#ℱ : ℝ) * (p : ℝ) ^ k`. -/
theorem setBernoulli_real_exists_finset_subset_le_sum {ι : Type*}
    (u : Set ι) (p : unitInterval) (ℱ : Finset (Finset ι)) (k : ℕ)
    (hℱ : ∀ A ∈ ℱ, (A : Set ι) ⊆ u ∧ #A = k) :
    (setBer(u, p)).real {S : Set ι | ∃ A ∈ ℱ, (A : Set ι) ⊆ S} ≤ (#ℱ : ℝ) * (p : ℝ) ^ k := by
  have heq : {S : Set ι | ∃ A ∈ ℱ, (A : Set ι) ⊆ S} =
      ⋃ A ∈ ℱ, {S : Set ι | (A : Set ι) ⊆ S} := by
    ext S; simp
  rw [heq]
  calc
    (setBer(u, p)).real (⋃ A ∈ ℱ, {S : Set ι | (A : Set ι) ⊆ S})
        ≤ ∑ A ∈ ℱ, (setBer(u, p)).real {S : Set ι | (A : Set ι) ⊆ S} :=
      measureReal_biUnion_finset_le _ _
    _ = ∑ A ∈ ℱ, (p : ℝ) ^ k := by
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      rw [setBernoulli_real_subset_finset p (hℱ A hA).1, (hℱ A hA).2]
    _ = (#ℱ : ℝ) * (p : ℝ) ^ k := by
      rw [Finset.sum_const, nsmul_eq_mul]

end SetBernoulliHelpers

/-! ### 5. Product-Schur threshold conjecture -/

section Conjecture

/-- The product-Schur threshold conjecture asserting that `n ^ (-1 / 11)` is the threshold for
the binomial random subset `[n]_p` to be `ProductSchur`. -/
def ProductSchurThresholdConjecture : Prop :=
  ∀ p : ℕ → unitInterval,
    (((fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 11 : ℝ))) =o[atTop] fun n : ℕ ↦ (p n : ℝ)) →
      Tendsto (fun n : ℕ ↦
        (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | ProductSchur S})
        atTop (𝓝 1)) ∧
    (((fun n : ℕ ↦ (p n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 11 : ℝ))) →
      Tendsto (fun n : ℕ ↦
        (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | ProductSchur S})
        atTop (𝓝 0))

/-- Definitional equality for `ProductSchurThresholdConjecture`. -/
theorem productSchurThresholdConjecture_def :
    ProductSchurThresholdConjecture =
      (∀ p : ℕ → unitInterval,
        (((fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 11 : ℝ))) =o[atTop] fun n : ℕ ↦ (p n : ℝ)) →
          Tendsto (fun n : ℕ ↦
            (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | ProductSchur S})
            atTop (𝓝 1)) ∧
        (((fun n : ℕ ↦ (p n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 11 : ℝ))) →
          Tendsto (fun n : ℕ ↦
            (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | ProductSchur S})
            atTop (𝓝 0))) := by rfl

/-- Characterization of `ProductSchurThresholdConjecture`. -/
@[simp, grind =]
theorem productSchurThresholdConjecture_iff :
    ProductSchurThresholdConjecture ↔
      ∀ p : ℕ → unitInterval,
        (((fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 11 : ℝ))) =o[atTop] fun n : ℕ ↦ (p n : ℝ)) →
          Tendsto (fun n : ℕ ↦
            (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | ProductSchur S})
            atTop (𝓝 1)) ∧
        (((fun n : ℕ ↦ (p n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 11 : ℝ))) →
          Tendsto (fun n : ℕ ↦
            (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | ProductSchur S})
            atTop (𝓝 0)) := Iff.rfl

end Conjecture

end Papers.arxiv_2512_04916
