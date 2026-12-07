module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woojin Kim, James R. Luedtke, "On Integer
   Programming for the Binarized Neural Network Verification Problem", arXiv:2510.01525 (v1),
   https://arxiv.org/abs/2510.01525v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.DisjunctiveHull
public import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2510_01525.Network

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex Hull Characterization for a Single Hidden-Layer Binarized Neuron

Formalization of the single-neuron convex hull theorem (`theo:singleConvHullExt`) from
`section2.tex` (Section 2.3) and its proof in
`appendix.tex` (Appendix A.3).

## Main declarations

- **Single-neuron graph & inequality relaxation**: `singleNeuronSet`, `singleNeuronHullSet`,
  `singleNeuronBigMRelaxation`, `singleNeuronHullSet_subset_bigMRelaxation`.
- **Total unimodularity & branch polyhedra**: `replicateRow_sign_isTotallyUnimodular`,
  `posBranch`, `negBranch`, `posBox`, `negBox`, `convexHull_posBranch_eq`,
  `convexHull_negBranch_eq`, `singleNeuronSet_eq_binaryDisjunction`.
- **Main convex hull theorems**: `singleNeuron_convexHull_eq`,
  `singleNeuronHullSet_isTightFormulation`, `BinarizedNetwork.singleNeuron_convexHull_eq`,
  `BinarizedNetwork.evalLayer_pair_mem_singleNeuronHullSet`,
  `BinarizedNetwork.reachableLayer_pair_mem_singleNeuronHullSet`.
- **Concrete non-degenerate witnesses**: `witnessWeights`, `witnessBias`,
  `witnessNeuron_half_mem_convexHull`, `witnessNeuron_zero_one_half_notMem_convexHull`,
  `witnessNeuron_bigM_separation`, `witnessNeuron_isTighterFormulation`.

## Source correspondence

Corresponds to `section2.tex` (Section 2.3, Eqs. (13) and (14), Theorem 3)
and `appendix.tex` (Appendix A.3) for `arXiv:2510.01525v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_01525

open Matrix

/-! ### Single-neuron feasible graph and inequality hull characterization -/

section Definitions

/-- Binary single-neuron activation graph
`{(x, u) ∈ {0, 1}^n × {0, 1} | u = binaryStep (∑ j, w_j (2 x_j - 1) + b)}`. -/
@[expose]
def singleNeuronSet {n : ℕ} (w : Fin n → SignType) (b : ℤ) : Set ((Fin n → ℝ) × ℝ) :=
  {p | (∀ j, Optimization.IsBinary (p.1 j)) ∧ Optimization.IsBinary p.2 ∧
    p.2 = binaryStep (∑ j, ((w j : ℤ) : ℝ) * (2 * p.1 j - 1) + (b : ℝ))}

lemma singleNeuronSet_def {n : ℕ} (w : Fin n → SignType) (b : ℤ) :
    singleNeuronSet w b =
      {p | (∀ j, Optimization.IsBinary (p.1 j)) ∧ Optimization.IsBinary p.2 ∧
        p.2 = binaryStep (∑ j, ((w j : ℤ) : ℝ) * (2 * p.1 j - 1) + (b : ℝ))} :=
  rfl

@[simp, grind =]
lemma mem_singleNeuronSet_iff {n : ℕ} (w : Fin n → SignType) (b : ℤ)
    (p : (Fin n → ℝ) × ℝ) :
    p ∈ singleNeuronSet w b ↔
      (∀ j, Optimization.IsBinary (p.1 j)) ∧ Optimization.IsBinary p.2 ∧
        p.2 = binaryStep (∑ j, ((w j : ℤ) : ℝ) * (2 * p.1 j - 1) + (b : ℝ)) :=
  Iff.rfl

/-- Subset-indexed convex-hull linear inequality relaxation for a single hidden-layer neuron with
ternary weights `w` and integer bias `b`. -/
@[expose]
def singleNeuronHullSet {n : ℕ} (w : Fin n → SignType) (b : ℤ) : Set ((Fin n → ℝ) × ℝ) :=
  {p | (∀ j, 0 ≤ p.1 j ∧ p.1 j ≤ 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
    ∀ J : Finset (Fin n), (∀ j ∈ J, w j ≠ 0) →
      ((refThresholdHidden w b - weightUB w + 1 : ℤ) : ℝ) * p.2 ≤
          ∑ j ∈ J, (((w j : ℤ) : ℝ) * (2 * p.1 j - 1) - (2 * p.2 - 1)) ∧
        ∑ j ∈ J, (((w j : ℤ) : ℝ) * (2 * p.1 j - 1) - (2 * p.2 - 1)) ≤
          ((refThresholdHidden w b - weightLB w - 1 : ℤ) : ℝ) * (-p.2 + 1)}

lemma singleNeuronHullSet_def {n : ℕ} (w : Fin n → SignType) (b : ℤ) :
    singleNeuronHullSet w b =
      {p | (∀ j, 0 ≤ p.1 j ∧ p.1 j ≤ 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
        ∀ J : Finset (Fin n), (∀ j ∈ J, w j ≠ 0) →
          ((refThresholdHidden w b - weightUB w + 1 : ℤ) : ℝ) * p.2 ≤
              ∑ j ∈ J, (((w j : ℤ) : ℝ) * (2 * p.1 j - 1) - (2 * p.2 - 1)) ∧
            ∑ j ∈ J, (((w j : ℤ) : ℝ) * (2 * p.1 j - 1) - (2 * p.2 - 1)) ≤
              ((refThresholdHidden w b - weightLB w - 1 : ℤ) : ℝ) * (-p.2 + 1)} :=
  rfl

@[simp, grind =]
lemma mem_singleNeuronHullSet_iff {n : ℕ} (w : Fin n → SignType) (b : ℤ)
    (p : (Fin n → ℝ) × ℝ) :
    p ∈ singleNeuronHullSet w b ↔
      (∀ j, 0 ≤ p.1 j ∧ p.1 j ≤ 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
        ∀ J : Finset (Fin n), (∀ j ∈ J, w j ≠ 0) →
          ((refThresholdHidden w b - weightUB w + 1 : ℤ) : ℝ) * p.2 ≤
              ∑ j ∈ J, (((w j : ℤ) : ℝ) * (2 * p.1 j - 1) - (2 * p.2 - 1)) ∧
            ∑ j ∈ J, (((w j : ℤ) : ℝ) * (2 * p.1 j - 1) - (2 * p.2 - 1)) ≤
              ((refThresholdHidden w b - weightLB w - 1 : ℤ) : ℝ) * (-p.2 + 1) :=
  Iff.rfl

/-- Standard two-inequality big-M LP relaxation for a single hidden-layer neuron over
`[0, 1]^n × [0, 1]`. -/
@[expose]
def singleNeuronBigMRelaxation {n : ℕ} (w : Fin n → SignType) (b : ℤ) :
    Set ((Fin n → ℝ) × ℝ) :=
  {p | (∀ j, 0 ≤ p.1 j ∧ p.1 j ≤ 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
    ((refThresholdHidden w b - weightLB w + 1 : ℤ) : ℝ) * p.2 + (weightLB w : ℝ) ≤
        2 * ∑ j, ((w j : ℤ) : ℝ) * p.1 j ∧
      2 * ∑ j, ((w j : ℤ) : ℝ) * p.1 j ≤
        ((weightUB w - refThresholdHidden w b + 1 : ℤ) : ℝ) * p.2 +
          ((refThresholdHidden w b - 1 : ℤ) : ℝ)}

lemma singleNeuronBigMRelaxation_def {n : ℕ} (w : Fin n → SignType) (b : ℤ) :
    singleNeuronBigMRelaxation w b =
      {p | (∀ j, 0 ≤ p.1 j ∧ p.1 j ≤ 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
        ((refThresholdHidden w b - weightLB w + 1 : ℤ) : ℝ) * p.2 + (weightLB w : ℝ) ≤
            2 * ∑ j, ((w j : ℤ) : ℝ) * p.1 j ∧
          2 * ∑ j, ((w j : ℤ) : ℝ) * p.1 j ≤
            ((weightUB w - refThresholdHidden w b + 1 : ℤ) : ℝ) * p.2 +
              ((refThresholdHidden w b - 1 : ℤ) : ℝ)} :=
  rfl

@[simp, grind =]
lemma mem_singleNeuronBigMRelaxation_iff {n : ℕ} (w : Fin n → SignType) (b : ℤ)
    (p : (Fin n → ℝ) × ℝ) :
    p ∈ singleNeuronBigMRelaxation w b ↔
      (∀ j, 0 ≤ p.1 j ∧ p.1 j ≤ 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
        ((refThresholdHidden w b - weightLB w + 1 : ℤ) : ℝ) * p.2 + (weightLB w : ℝ) ≤
            2 * ∑ j, ((w j : ℤ) : ℝ) * p.1 j ∧
          2 * ∑ j, ((w j : ℤ) : ℝ) * p.1 j ≤
            ((weightUB w - refThresholdHidden w b + 1 : ℤ) : ℝ) * p.2 +
              ((refThresholdHidden w b - 1 : ℤ) : ℝ) :=
  Iff.rfl

/-- Active-input binary branch where the neuron outputs `1`. -/
@[expose]
def posBranch {n : ℕ} (w : Fin n → SignType) (b : ℤ) : Set (Fin n → ℝ) :=
  {x | (∀ j, Optimization.IsBinary (x j)) ∧
    0 ≤ ∑ j, ((w j : ℤ) : ℝ) * (2 * x j - 1) + (b : ℝ)}

lemma posBranch_def {n : ℕ} (w : Fin n → SignType) (b : ℤ) :
    posBranch w b =
      {x | (∀ j, Optimization.IsBinary (x j)) ∧
        0 ≤ ∑ j, ((w j : ℤ) : ℝ) * (2 * x j - 1) + (b : ℝ)} :=
  rfl

@[simp, grind =]
lemma mem_posBranch_iff {n : ℕ} (w : Fin n → SignType) (b : ℤ) (x : Fin n → ℝ) :
    x ∈ posBranch w b ↔
      (∀ j, Optimization.IsBinary (x j)) ∧
        0 ≤ ∑ j, ((w j : ℤ) : ℝ) * (2 * x j - 1) + (b : ℝ) :=
  Iff.rfl

/-- Inactive-input binary branch where the neuron outputs `0`. -/
@[expose]
def negBranch {n : ℕ} (w : Fin n → SignType) (b : ℤ) : Set (Fin n → ℝ) :=
  {x | (∀ j, Optimization.IsBinary (x j)) ∧
    ∑ j, ((w j : ℤ) : ℝ) * (2 * x j - 1) + (b : ℝ) < 0}

lemma negBranch_def {n : ℕ} (w : Fin n → SignType) (b : ℤ) :
    negBranch w b =
      {x | (∀ j, Optimization.IsBinary (x j)) ∧
        ∑ j, ((w j : ℤ) : ℝ) * (2 * x j - 1) + (b : ℝ) < 0} :=
  rfl

@[simp, grind =]
lemma mem_negBranch_iff {n : ℕ} (w : Fin n → SignType) (b : ℤ) (x : Fin n → ℝ) :
    x ∈ negBranch w b ↔
      (∀ j, Optimization.IsBinary (x j)) ∧
        ∑ j, ((w j : ℤ) : ℝ) * (2 * x j - 1) + (b : ℝ) < 0 :=
  Iff.rfl

/-- Linear box relaxation of the positive branch `posBranch w b`. -/
@[expose]
def posBox {n : ℕ} (w : Fin n → SignType) (b : ℤ) : Set (Fin n → ℝ) :=
  {x | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
    ((refThresholdHidden w b + 1 : ℤ) : ℝ) / 2 ≤ ∑ j, ((w j : ℤ) : ℝ) * x j}

lemma posBox_def {n : ℕ} (w : Fin n → SignType) (b : ℤ) :
    posBox w b =
      {x | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
        ((refThresholdHidden w b + 1 : ℤ) : ℝ) / 2 ≤ ∑ j, ((w j : ℤ) : ℝ) * x j} :=
  rfl

@[simp, grind =]
lemma mem_posBox_iff {n : ℕ} (w : Fin n → SignType) (b : ℤ) (x : Fin n → ℝ) :
    x ∈ posBox w b ↔
      (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
        ((refThresholdHidden w b + 1 : ℤ) : ℝ) / 2 ≤ ∑ j, ((w j : ℤ) : ℝ) * x j :=
  Iff.rfl

/-- Linear box relaxation of the negative branch `negBranch w b`. -/
@[expose]
def negBox {n : ℕ} (w : Fin n → SignType) (b : ℤ) : Set (Fin n → ℝ) :=
  {x | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
    ∑ j, ((w j : ℤ) : ℝ) * x j ≤ ((refThresholdHidden w b - 1 : ℤ) : ℝ) / 2}

lemma negBox_def {n : ℕ} (w : Fin n → SignType) (b : ℤ) :
    negBox w b =
      {x | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
        ∑ j, ((w j : ℤ) : ℝ) * x j ≤ ((refThresholdHidden w b - 1 : ℤ) : ℝ) / 2} :=
  rfl

@[simp, grind =]
lemma mem_negBox_iff {n : ℕ} (w : Fin n → SignType) (b : ℤ) (x : Fin n → ℝ) :
    x ∈ negBox w b ↔
      (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
        ∑ j, ((w j : ℤ) : ℝ) * x j ≤ ((refThresholdHidden w b - 1 : ℤ) : ℝ) / 2 :=
  Iff.rfl

end Definitions

/-! ### Support identities and convexity of `singleNeuronHullSet` -/

section Helpers

private def nzSupport {n : ℕ} (w : Fin n → SignType) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ w j ≠ 0

private lemma mem_nzSupport_iff {n : ℕ} (w : Fin n → SignType) (j : Fin n) :
    j ∈ nzSupport w ↔ w j ≠ 0 := by
  simp [nzSupport]

private lemma sum_nzSupport_sub_eq {n : ℕ} (w : Fin n → SignType) (x : Fin n → ℝ) (u : ℝ) :
    ∑ j ∈ nzSupport w, (((w j : ℤ) : ℝ) * (2 * x j - 1) - (2 * u - 1)) =
      2 * ∑ j, ((w j : ℤ) : ℝ) * x j - (weightUB w : ℝ) * u -
        (weightLB w : ℝ) * (1 - u) := by
  have hlhs :
      ∑ j ∈ nzSupport w, (((w j : ℤ) : ℝ) * (2 * x j - 1) - (2 * u - 1)) =
        ∑ j, if j ∈ nzSupport w then (((w j : ℤ) : ℝ) * (2 * x j - 1) - (2 * u - 1)) else 0 := by
    have h := (Finset.sum_ite_mem Finset.univ (nzSupport w)
      fun j ↦ ((w j : ℤ) : ℝ) * (2 * x j - 1) - (2 * u - 1)).symm
    rwa [Finset.univ_inter] at h
  rw [hlhs, weightUB_def, weightLB_def, Finset.mul_sum]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases hj : w j with
  | zero =>
    simp [mem_nzSupport_iff, hj]
  | neg =>
    have hmem : j ∈ nzSupport w := (mem_nzSupport_iff w j).mpr (by simp [hj])
    simp only [hmem, ↓reduceIte, SignType.neg_eq_neg_one, SignType.coe_neg_one, abs_neg, abs_one]
    ring
  | pos =>
    have hmem : j ∈ nzSupport w := (mem_nzSupport_iff w j).mpr (by simp [hj])
    simp only [hmem, ↓reduceIte, SignType.pos_eq_one, SignType.coe_one, abs_one]
    ring

private lemma pos_witness_coord_eq {n : ℕ} (w : Fin n → SignType) (x : Fin n → ℝ) (u : ℝ) :
    let J : Finset (Fin n) :=
      (nzSupport w).filter fun j ↦ ((w j : ℤ) : ℝ) * (2 * x j - 1) ≤ 2 * u - 1
    let y₁ : Fin n → ℝ := fun j ↦ if w j = -1 then max 0 (x j + u - 1) else min u (x j)
    2 * ∑ j, ((w j : ℤ) : ℝ) * y₁ j =
      (∑ j ∈ J, (((w j : ℤ) : ℝ) * (2 * x j - 1) - (2 * u - 1))) + (weightUB w : ℝ) * u := by
  intro J y₁
  have hsumJ :
      ∑ j ∈ J, (((w j : ℤ) : ℝ) * (2 * x j - 1) - (2 * u - 1)) =
        ∑ j, if j ∈ J then (((w j : ℤ) : ℝ) * (2 * x j - 1) - (2 * u - 1)) else 0 := by
    have h := (Finset.sum_ite_mem Finset.univ J
      fun j ↦ ((w j : ℤ) : ℝ) * (2 * x j - 1) - (2 * u - 1)).symm
    rwa [Finset.univ_inter] at h
  rw [hsumJ, weightUB_def, Finset.mul_sum]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases hj : w j with
  | zero =>
    have hnot : j ∉ J := by
      simp [J, mem_nzSupport_iff, hj]
    simp [y₁, hj, hnot]
  | neg =>
    simp only [y₁, hj, ↓reduceIte, SignType.neg_eq_neg_one, SignType.coe_neg_one, abs_neg, abs_one,
      neg_add_cancel, zero_mul, add_zero]
    split_ifs with hjmem
    · have hle : ((w j : ℤ) : ℝ) * (2 * x j - 1) ≤ 2 * u - 1 := (Finset.mem_filter.mp hjmem).2
      simp only [hj, SignType.neg_eq_neg_one, SignType.coe_neg_one, Int.cast_neg, Int.cast_one]
        at hle
      rw [max_eq_right (by linarith)]
      ring
    · have hgt : ¬ ((w j : ℤ) : ℝ) * (2 * x j - 1) ≤ 2 * u - 1 := fun h ↦
        hjmem (Finset.mem_filter.mpr ⟨(mem_nzSupport_iff w j).mpr (by simp [hj]), h⟩)
      simp only [hj, SignType.neg_eq_neg_one, SignType.coe_neg_one, Int.cast_neg, Int.cast_one]
        at hgt
      rw [max_eq_left (by linarith)]
      ring
  | pos =>
    have hpos : (1 : SignType) ≠ -1 := by decide
    simp only [y₁, hj, SignType.pos_eq_one, hpos, ↓reduceIte, SignType.coe_one, abs_one]
    split_ifs with hjmem
    · have hle : ((w j : ℤ) : ℝ) * (2 * x j - 1) ≤ 2 * u - 1 := (Finset.mem_filter.mp hjmem).2
      simp only [hj, SignType.pos_eq_one, SignType.coe_one, Int.cast_one] at hle
      rw [min_eq_right (by linarith)]
      ring
    · have hgt : ¬ ((w j : ℤ) : ℝ) * (2 * x j - 1) ≤ 2 * u - 1 := fun h ↦
        hjmem (Finset.mem_filter.mpr ⟨(mem_nzSupport_iff w j).mpr (by simp [hj]), h⟩)
      simp only [hj, SignType.pos_eq_one, SignType.coe_one, Int.cast_one] at hgt
      rw [min_eq_left (by linarith)]
      ring

private lemma neg_witness_coord_eq {n : ℕ} (w : Fin n → SignType) (x : Fin n → ℝ) (u : ℝ) :
    let Jplus : Finset (Fin n) :=
      (nzSupport w).filter fun j ↦ 2 * u - 1 < ((w j : ℤ) : ℝ) * (2 * x j - 1)
    let y₁ : Fin n → ℝ := fun j ↦ if w j = -1 then max 0 (x j + u - 1) else min u (x j)
    2 * ∑ j, ((w j : ℤ) : ℝ) * (x j - y₁ j) =
      (∑ j ∈ Jplus, (((w j : ℤ) : ℝ) * (2 * x j - 1) - (2 * u - 1))) +
        (weightLB w : ℝ) * (1 - u) := by
  intro Jplus y₁
  let J : Finset (Fin n) :=
    (nzSupport w).filter fun j ↦ ((w j : ℤ) : ℝ) * (2 * x j - 1) ≤ 2 * u - 1
  have hsplit :
      ∑ j ∈ J, (((w j : ℤ) : ℝ) * (2 * x j - 1) - (2 * u - 1)) +
          ∑ j ∈ Jplus, (((w j : ℤ) : ℝ) * (2 * x j - 1) - (2 * u - 1)) =
        ∑ j ∈ nzSupport w, (((w j : ℤ) : ℝ) * (2 * x j - 1) - (2 * u - 1)) := by
    have hJ : J = (nzSupport w).filter fun j ↦ ((w j : ℤ) : ℝ) * (2 * x j - 1) ≤ 2 * u - 1 := rfl
    have hJp : Jplus = (nzSupport w).filter
        fun j ↦ ¬ ((w j : ℤ) : ℝ) * (2 * x j - 1) ≤ 2 * u - 1 := by
      ext j
      simp [Jplus, not_le]
    rw [hJ, hJp]
    exact Finset.sum_filter_add_sum_filter_not (nzSupport w)
      (fun j ↦ ((w j : ℤ) : ℝ) * (2 * x j - 1) ≤ 2 * u - 1)
      (fun j ↦ ((w j : ℤ) : ℝ) * (2 * x j - 1) - (2 * u - 1))
  have hpos := pos_witness_coord_eq w x u
  dsimp only at hpos
  have hsub :
      2 * ∑ j, ((w j : ℤ) : ℝ) * (x j - y₁ j) =
        2 * ∑ j, ((w j : ℤ) : ℝ) * x j - 2 * ∑ j, ((w j : ℤ) : ℝ) * y₁ j := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsub, hpos]
  have hnz := sum_nzSupport_sub_eq w x u
  linarith

private lemma convex_singleNeuronHullSet {n : ℕ} (w : Fin n → SignType) (b : ℤ) :
    Convex ℝ (singleNeuronHullSet w b) := by
  rintro p hp q hq a c ha hc hac
  rw [mem_singleNeuronHullSet_iff] at hp hq ⊢
  obtain ⟨hpx, hp0, hp1, hpJ⟩ := hp
  obtain ⟨hqx, hq0, hq1, hqJ⟩ := hq
  refine ⟨fun j ↦ ⟨?_, ?_⟩, ?_, ?_, fun J hJ ↦ ⟨?_, ?_⟩⟩
  · exact add_nonneg (mul_nonneg ha (hpx j).1) (mul_nonneg hc (hqx j).1)
  · calc
      (a • p + c • q).1 j = a * p.1 j + c * q.1 j := rfl
      _ ≤ a * 1 + c * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hpx j).2 ha) (mul_le_mul_of_nonneg_left (hqx j).2 hc)
      _ = 1 := by linarith
  · exact add_nonneg (mul_nonneg ha hp0) (mul_nonneg hc hq0)
  · calc
      (a • p + c • q).2 = a * p.2 + c * q.2 := rfl
      _ ≤ a * 1 + c * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hp1 ha) (mul_le_mul_of_nonneg_left hq1 hc)
      _ = 1 := by linarith
  · obtain ⟨hpL, -⟩ := hpJ J hJ
    obtain ⟨hqL, -⟩ := hqJ J hJ
    have hcomb :
        ((refThresholdHidden w b - weightUB w + 1 : ℤ) : ℝ) * (a • p + c • q).2 =
          a * (((refThresholdHidden w b - weightUB w + 1 : ℤ) : ℝ) * p.2) +
            c * (((refThresholdHidden w b - weightUB w + 1 : ℤ) : ℝ) * q.2) := by
      change ((refThresholdHidden w b - weightUB w + 1 : ℤ) : ℝ) * (a * p.2 + c * q.2) = _
      ring
    have hsum :
        ∑ j ∈ J, (((w j : ℤ) : ℝ) * (2 * (a • p + c • q).1 j - 1) - (2 * (a • p + c • q).2 - 1)) =
          a * ∑ j ∈ J, (((w j : ℤ) : ℝ) * (2 * p.1 j - 1) - (2 * p.2 - 1)) +
            c * ∑ j ∈ J, (((w j : ℤ) : ℝ) * (2 * q.1 j - 1) - (2 * q.2 - 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((w j : ℤ) : ℝ) * (2 * (a * p.1 j + c * q.1 j) - 1) - (2 * (a * p.2 + c * q.2) - 1) =
        a * (((w j : ℤ) : ℝ) * (2 * p.1 j - 1) - (2 * p.2 - 1)) +
          c * (((w j : ℤ) : ℝ) * (2 * q.1 j - 1) - (2 * q.2 - 1))
      calc
        ((w j : ℤ) : ℝ) * (2 * (a * p.1 j + c * q.1 j) - 1) - (2 * (a * p.2 + c * q.2) - 1) =
          ((w j : ℤ) : ℝ) * (2 * (a * p.1 j + c * q.1 j) - (a + c)) -
            (2 * (a * p.2 + c * q.2) - (a + c)) := by rw [hac]
        _ = a * (((w j : ℤ) : ℝ) * (2 * p.1 j - 1) - (2 * p.2 - 1)) +
              c * (((w j : ℤ) : ℝ) * (2 * q.1 j - 1) - (2 * q.2 - 1)) := by ring
    rw [hcomb, hsum]
    exact add_le_add (mul_le_mul_of_nonneg_left hpL ha) (mul_le_mul_of_nonneg_left hqL hc)
  · obtain ⟨-, hpU⟩ := hpJ J hJ
    obtain ⟨-, hqU⟩ := hqJ J hJ
    have hcomb :
        ((refThresholdHidden w b - weightLB w - 1 : ℤ) : ℝ) * (-(a • p + c • q).2 + 1) =
          a * (((refThresholdHidden w b - weightLB w - 1 : ℤ) : ℝ) * (-p.2 + 1)) +
            c * (((refThresholdHidden w b - weightLB w - 1 : ℤ) : ℝ) * (-q.2 + 1)) := by
      change ((refThresholdHidden w b - weightLB w - 1 : ℤ) : ℝ) * (-(a * p.2 + c * q.2) + 1) = _
      calc
        ((refThresholdHidden w b - weightLB w - 1 : ℤ) : ℝ) * (-(a * p.2 + c * q.2) + 1) =
          ((refThresholdHidden w b - weightLB w - 1 : ℤ) : ℝ) *
            (-(a * p.2 + c * q.2) + (a + c)) := by rw [hac]
        _ = a * (((refThresholdHidden w b - weightLB w - 1 : ℤ) : ℝ) * (-p.2 + 1)) +
              c * (((refThresholdHidden w b - weightLB w - 1 : ℤ) : ℝ) * (-q.2 + 1)) := by ring
    have hsum :
        ∑ j ∈ J, (((w j : ℤ) : ℝ) * (2 * (a • p + c • q).1 j - 1) - (2 * (a • p + c • q).2 - 1)) =
          a * ∑ j ∈ J, (((w j : ℤ) : ℝ) * (2 * p.1 j - 1) - (2 * p.2 - 1)) +
            c * ∑ j ∈ J, (((w j : ℤ) : ℝ) * (2 * q.1 j - 1) - (2 * q.2 - 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((w j : ℤ) : ℝ) * (2 * (a * p.1 j + c * q.1 j) - 1) - (2 * (a * p.2 + c * q.2) - 1) =
        a * (((w j : ℤ) : ℝ) * (2 * p.1 j - 1) - (2 * p.2 - 1)) +
          c * (((w j : ℤ) : ℝ) * (2 * q.1 j - 1) - (2 * q.2 - 1))
      calc
        ((w j : ℤ) : ℝ) * (2 * (a * p.1 j + c * q.1 j) - 1) - (2 * (a * p.2 + c * q.2) - 1) =
          ((w j : ℤ) : ℝ) * (2 * (a * p.1 j + c * q.1 j) - (a + c)) -
            (2 * (a * p.2 + c * q.2) - (a + c)) := by rw [hac]
        _ = a * (((w j : ℤ) : ℝ) * (2 * p.1 j - 1) - (2 * p.2 - 1)) +
              c * (((w j : ℤ) : ℝ) * (2 * q.1 j - 1) - (2 * q.2 - 1)) := by ring
    rw [hcomb, hsum]
    exact add_le_add (mul_le_mul_of_nonneg_left hpU ha) (mul_le_mul_of_nonneg_left hqU hc)

/-- Every point of `singleNeuronHullSet w b` satisfies the standard big-M inequalities. -/
theorem singleNeuronHullSet_subset_bigMRelaxation {n : ℕ} (w : Fin n → SignType) (b : ℤ) :
    singleNeuronHullSet w b ⊆ singleNeuronBigMRelaxation w b := by
  intro p hp
  rw [mem_singleNeuronHullSet_iff] at hp
  rw [mem_singleNeuronBigMRelaxation_iff]
  obtain ⟨hx, hp0, hp1, hJ⟩ := hp
  have hnz : ∀ j ∈ nzSupport w, w j ≠ 0 := fun j hj ↦ (mem_nzSupport_iff w j).mp hj
  obtain ⟨hlow, hupp⟩ := hJ (nzSupport w) hnz
  rw [sum_nzSupport_sub_eq] at hlow hupp
  refine ⟨hx, hp0, hp1, ?_, ?_⟩
  · push_cast at hlow ⊢
    linarith
  · push_cast at hupp ⊢
    linarith

private lemma singleNeuronSet_subset_singleNeuronHullSet {n : ℕ} (w : Fin n → SignType) (b : ℤ) :
    singleNeuronSet w b ⊆ singleNeuronHullSet w b := by
  intro p hp
  rw [mem_singleNeuronSet_iff] at hp
  obtain ⟨hx_bin, hu_bin, hu_step⟩ := hp
  have hx_box : ∀ j, 0 ≤ p.1 j ∧ p.1 j ≤ 1 := fun j ↦
    ⟨(hx_bin j).nonneg, (hx_bin j).le_one⟩
  refine (mem_singleNeuronHullSet_iff w b p).mpr
    ⟨hx_box, hu_bin.nonneg, hu_bin.le_one, fun J hJ ↦ ?_⟩
  have hJsub : J ⊆ nzSupport w := fun j hj ↦ (mem_nzSupport_iff w j).mpr (hJ j hj)
  rcases hu_bin with hu0 | hu1
  · have hlt : ∑ j, ((w j : ℤ) : ℝ) * (2 * p.1 j - 1) + (b : ℝ) < 0 :=
      (binaryStep_eq_zero_iff _).mp (hu0 ▸ hu_step.symm)
    have hdot : 2 * ∑ j, ((w j : ℤ) : ℝ) * p.1 j ≤ (refThresholdHidden w b : ℝ) - 1 :=
      (two_mul_dot_le_refThresholdHidden_sub_iff w b hx_bin).mpr hlt
    have hterm_nonneg : ∀ j ∈ nzSupport w,
        0 ≤ ((w j : ℤ) : ℝ) * (2 * p.1 j - 1) - (2 * p.2 - 1) := by
      intro j hj
      have hjne : w j ≠ 0 := (mem_nzSupport_iff w j).mp hj
      have hxb := hx_box j
      rw [hu0]
      cases h : w j with
      | zero => exact False.elim (hjne h)
      | neg =>
        simp only [SignType.neg_eq_neg_one, SignType.coe_neg_one, Int.cast_neg, Int.cast_one]
        linarith
      | pos =>
        simp only [SignType.pos_eq_one, SignType.coe_one, Int.cast_one]
        linarith
    have hS0 : 0 ≤ ∑ j ∈ J, (((w j : ℤ) : ℝ) * (2 * p.1 j - 1) - (2 * p.2 - 1)) :=
      Finset.sum_nonneg fun j hj ↦ hterm_nonneg j (hJsub hj)
    have hSJ :
        ∑ j ∈ J, (((w j : ℤ) : ℝ) * (2 * p.1 j - 1) - (2 * p.2 - 1)) ≤
          ∑ j ∈ nzSupport w, (((w j : ℤ) : ℝ) * (2 * p.1 j - 1) - (2 * p.2 - 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hJsub fun j hj _ ↦ hterm_nonneg j hj
    rw [sum_nzSupport_sub_eq, hu0] at hSJ
    refine ⟨?_, ?_⟩
    · rw [hu0, mul_zero]
      rw [hu0] at hS0
      exact hS0
    · rw [hu0]
      push_cast at hdot hSJ ⊢
      linarith
  · have hge : 0 ≤ ∑ j, ((w j : ℤ) : ℝ) * (2 * p.1 j - 1) + (b : ℝ) :=
      (binaryStep_eq_one_iff _).mp (hu1 ▸ hu_step.symm)
    have hdot : (refThresholdHidden w b : ℝ) ≤ 2 * ∑ j, ((w j : ℤ) : ℝ) * p.1 j :=
      (two_mul_dot_ge_refThresholdHidden_iff w b hx_bin).mpr hge
    let sZ : ℤ := ∑ j, if p.1 j = 1 then (w j : ℤ) else 0
    have hsZ : (sZ : ℝ) = ∑ j, ((w j : ℤ) : ℝ) * p.1 j := by
      simp only [sZ, Int.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases hx_bin j with h0 | h1
      · simp [h0]
      · simp [h1]
    have hZ_le : refThresholdHidden w b ≤ 2 * sZ := by
      exact_mod_cast (hsZ ▸ hdot)
    have hZ_plus : refThresholdHidden w b + 1 ≤ 2 * sZ := by
      obtain ⟨k, hk⟩ := odd_refThresholdHidden w b
      omega
    have hdot_plus : ((refThresholdHidden w b + 1 : ℤ) : ℝ) ≤ 2 * ∑ j, ((w j : ℤ) : ℝ) * p.1 j := by
      rw [← hsZ]
      exact_mod_cast hZ_plus
    have hterm_nonpos : ∀ j ∈ nzSupport w,
        ((w j : ℤ) : ℝ) * (2 * p.1 j - 1) - (2 * p.2 - 1) ≤ 0 := by
      intro j hj
      have hjne : w j ≠ 0 := (mem_nzSupport_iff w j).mp hj
      have hxb := hx_box j
      rw [hu1]
      cases h : w j with
      | zero => exact False.elim (hjne h)
      | neg =>
        simp only [SignType.neg_eq_neg_one, SignType.coe_neg_one, Int.cast_neg, Int.cast_one]
        linarith
      | pos =>
        simp only [SignType.pos_eq_one, SignType.coe_one, Int.cast_one]
        linarith
    have hS0 : ∑ j ∈ J, (((w j : ℤ) : ℝ) * (2 * p.1 j - 1) - (2 * p.2 - 1)) ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ hterm_nonpos j (hJsub hj)
    have hSJ :
        ∑ j ∈ nzSupport w, (((w j : ℤ) : ℝ) * (2 * p.1 j - 1) - (2 * p.2 - 1)) ≤
          ∑ j ∈ J, (((w j : ℤ) : ℝ) * (2 * p.1 j - 1) - (2 * p.2 - 1)) := by
      have hneg := Finset.sum_le_sum_of_subset_of_nonneg hJsub (f := fun j ↦
          -(((w j : ℤ) : ℝ) * (2 * p.1 j - 1) - (2 * p.2 - 1)))
        fun j hj _ ↦ neg_nonneg.mpr (hterm_nonpos j hj)
      simpa only [Finset.sum_neg_distrib, neg_le_neg_iff] using hneg
    rw [sum_nzSupport_sub_eq, hu1] at hSJ
    refine ⟨?_, ?_⟩
    · rw [hu1, mul_one]
      push_cast at hSJ hdot_plus ⊢
      linarith
    · rw [hu1] at hS0 ⊢
      have hrhs :
          ((refThresholdHidden w b - weightLB w - 1 : ℤ) : ℝ) * (-1 + 1) = 0 := by
        ring
      rw [hrhs]
      exact hS0

end Helpers

/-! ### Total unimodularity and branch polyhedral hulls -/

section BranchHulls

/-- A single ternary sign row matrix `Matrix.replicateRow Unit (fun j ↦ (w j : ℤ))` is totally
unimodular over `ℤ`. -/
theorem replicateRow_sign_isTotallyUnimodular {n : ℕ} (w : Fin n → SignType) :
    (Matrix.replicateRow Unit fun j ↦ (w j : ℤ)).IsTotallyUnimodular := by
  rw [Matrix.isTotallyUnimodular_iff]
  intro k f g
  rcases k with _ | _ | k
  · refine ⟨1, ?_⟩
    simp
  · refine ⟨w (g 0), ?_⟩
    simp
  · refine ⟨0, ?_⟩
    rw [SignType.coe_zero, eq_comm, ← Matrix.det_transpose]
    refine Matrix.det_zero_of_column_eq (i := (0 : Fin (k + 2))) (j := (1 : Fin (k + 2)))
      (fun h ↦ by simp at h) fun r ↦ ?_
    simp

private lemma halfRefThreshold_mul_two_sub_one {n : ℕ} (w : Fin n → SignType) (b : ℤ) :
    2 * Int.ceil (((∑ j, ((w j : ℤ) : ℚ)) - (b : ℚ)) / 2) - 1 = refThresholdHidden w b :=
  (refThresholdHidden_def w b).symm

private lemma even_weightLB_div_two {n : ℕ} (w : Fin n → SignType) :
    2 * (weightLB w / 2) = weightLB w := by
  obtain ⟨k, hk⟩ := even_weightLB w
  omega

private lemma even_weightUB_div_two {n : ℕ} (w : Fin n → SignType) :
    2 * (weightUB w / 2) = weightUB w := by
  obtain ⟨k, hk⟩ := even_weightUB w
  omega

private lemma posBox_inter_intPoints_eq {n : ℕ} (w : Fin n → SignType) (b : ℤ) :
    posBox w b ∩ intPoints (Fin n) = posBranch w b := by
  ext x
  rw [Set.mem_inter_iff, mem_posBox_iff, mem_intPoints_iff, mem_posBranch_iff]
  constructor
  · rintro ⟨⟨hbox, hhalf⟩, hxZ⟩
    have hx_bin : ∀ j, Optimization.IsBinary (x j) := fun j ↦ by
      obtain ⟨z, hz⟩ := hxZ j
      have hz0 : 0 ≤ z := by exact_mod_cast (hz.symm ▸ (hbox j).1 : (0 : ℝ) ≤ (z : ℝ))
      have hz1 : z ≤ 1 := by exact_mod_cast (hz.symm ▸ (hbox j).2 : (z : ℝ) ≤ (1 : ℝ))
      have hz_bin : z = 0 ∨ z = 1 := by omega
      rcases hz_bin with rfl | rfl
      · exact (Optimization.isBinary_iff (x j)).mpr (Or.inl (by simpa using hz.symm))
      · exact (Optimization.isBinary_iff (x j)).mpr (Or.inr (by simpa using hz.symm))
    refine ⟨hx_bin, (two_mul_dot_ge_refThresholdHidden_iff w b hx_bin).mp ?_⟩
    push_cast at hhalf ⊢
    linarith
  · rintro ⟨hx_bin, hge⟩
    have hbox : ∀ j, 0 ≤ x j ∧ x j ≤ 1 := fun j ↦ ⟨(hx_bin j).nonneg, (hx_bin j).le_one⟩
    have hdot : (refThresholdHidden w b : ℝ) ≤ 2 * ∑ j, ((w j : ℤ) : ℝ) * x j :=
      (two_mul_dot_ge_refThresholdHidden_iff w b hx_bin).mpr hge
    let sZ : ℤ := ∑ j, if x j = 1 then (w j : ℤ) else 0
    have hsZ : (sZ : ℝ) = ∑ j, ((w j : ℤ) : ℝ) * x j := by
      simp only [sZ, Int.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases hx_bin j with h0 | h1
      · simp [h0]
      · simp [h1]
    have hZ_le : refThresholdHidden w b ≤ 2 * sZ := by
      exact_mod_cast (hsZ ▸ hdot)
    have hZ_plus : refThresholdHidden w b + 1 ≤ 2 * sZ := by
      obtain ⟨k, hk⟩ := odd_refThresholdHidden w b
      omega
    have hhalf : ((refThresholdHidden w b + 1 : ℤ) : ℝ) / 2 ≤ ∑ j, ((w j : ℤ) : ℝ) * x j := by
      rw [← hsZ]
      have hreal : ((refThresholdHidden w b + 1 : ℤ) : ℝ) ≤ 2 * (sZ : ℝ) := by
        exact_mod_cast hZ_plus
      linarith
    refine ⟨⟨hbox, hhalf⟩, fun j ↦ ?_⟩
    rcases hx_bin j with h0 | h1
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨1, by simp [h1]⟩

private lemma negBox_inter_intPoints_eq {n : ℕ} (w : Fin n → SignType) (b : ℤ) :
    negBox w b ∩ intPoints (Fin n) = negBranch w b := by
  ext x
  rw [Set.mem_inter_iff, mem_negBox_iff, mem_intPoints_iff, mem_negBranch_iff]
  constructor
  · rintro ⟨⟨hbox, hhalf⟩, hxZ⟩
    have hx_bin : ∀ j, Optimization.IsBinary (x j) := fun j ↦ by
      obtain ⟨z, hz⟩ := hxZ j
      have hz0 : 0 ≤ z := by exact_mod_cast (hz.symm ▸ (hbox j).1 : (0 : ℝ) ≤ (z : ℝ))
      have hz1 : z ≤ 1 := by exact_mod_cast (hz.symm ▸ (hbox j).2 : (z : ℝ) ≤ (1 : ℝ))
      have hz_bin : z = 0 ∨ z = 1 := by omega
      rcases hz_bin with rfl | rfl
      · exact (Optimization.isBinary_iff (x j)).mpr (Or.inl (by simpa using hz.symm))
      · exact (Optimization.isBinary_iff (x j)).mpr (Or.inr (by simpa using hz.symm))
    refine ⟨hx_bin, (two_mul_dot_le_refThresholdHidden_sub_iff w b hx_bin).mp ?_⟩
    push_cast at hhalf ⊢
    linarith
  · rintro ⟨hx_bin, hlt⟩
    have hbox : ∀ j, 0 ≤ x j ∧ x j ≤ 1 := fun j ↦ ⟨(hx_bin j).nonneg, (hx_bin j).le_one⟩
    have hdot : 2 * ∑ j, ((w j : ℤ) : ℝ) * x j ≤ (refThresholdHidden w b : ℝ) - 1 :=
      (two_mul_dot_le_refThresholdHidden_sub_iff w b hx_bin).mpr hlt
    let sZ : ℤ := ∑ j, if x j = 1 then (w j : ℤ) else 0
    have hsZ : (sZ : ℝ) = ∑ j, ((w j : ℤ) : ℝ) * x j := by
      simp only [sZ, Int.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases hx_bin j with h0 | h1
      · simp [h0]
      · simp [h1]
    have hZ_le : 2 * sZ ≤ refThresholdHidden w b - 1 := by
      exact_mod_cast (hsZ ▸ hdot)
    have hhalf : ∑ j, ((w j : ℤ) : ℝ) * x j ≤ ((refThresholdHidden w b - 1 : ℤ) : ℝ) / 2 := by
      rw [← hsZ]
      have hreal : 2 * (sZ : ℝ) ≤ ((refThresholdHidden w b - 1 : ℤ) : ℝ) := by
        exact_mod_cast hZ_le
      linarith
    refine ⟨⟨hbox, hhalf⟩, fun j ↦ ?_⟩
    rcases hx_bin j with h0 | h1
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨1, by simp [h1]⟩

/-- The convex hull of the positive binary branch `posBranch w b` equals the linear box
`posBox w b` (including when empty), proved via total unimodularity. -/
theorem convexHull_posBranch_eq {n : ℕ} (w : Fin n → SignType) (b : ℤ) :
    convexHull ℝ (posBranch w b) = posBox w b := by
  let A : Matrix Unit (Fin n) ℤ := Matrix.replicateRow Unit fun j ↦ (w j : ℤ)
  let m : ℤ := Int.ceil (((∑ j, ((w j : ℤ) : ℚ)) - (b : ℚ)) / 2)
  have hm : 2 * m = refThresholdHidden w b + 1 := by
    have hR := halfRefThreshold_mul_two_sub_one w b
    dsimp only [m]
    omega
  let ℓ : Fin n → ℤ := fun _ ↦ 0
  let u : Fin n → ℤ := fun _ ↦ 1
  let b₁ : Unit → ℤ := fun _ ↦ m
  let b₂ : Unit → ℤ := fun _ ↦ weightUB w / 2
  have hbox_eq :
      {x : Fin n → ℝ | (fun i ↦ (ℓ i : ℝ)) ≤ x ∧ x ≤ (fun i ↦ (u i : ℝ)) ∧
        (fun i ↦ (b₁ i : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
        A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (b₂ i : ℝ))} = posBox w b := by
    ext x
    simp only [Set.mem_ofPred_eq, Pi.le_def, mem_posBox_iff, ℓ, u, b₁, b₂, Int.cast_zero,
      Int.cast_one]
    have hmul : (A.map (Int.cast : ℤ → ℝ) *ᵥ x) () = ∑ j, ((w j : ℤ) : ℝ) * x j := by
      simp [A, Matrix.mulVec, dotProduct]
    have hm_real : (m : ℝ) = ((refThresholdHidden w b + 1 : ℤ) : ℝ) / 2 := by
      have h2m : (2 * (m : ℝ)) = ((refThresholdHidden w b + 1 : ℤ) : ℝ) := by
        exact_mod_cast hm
      linarith
    constructor
    · rintro ⟨hx0, hx1, hlo, _⟩
      refine ⟨fun j ↦ ⟨hx0 j, hx1 j⟩, ?_⟩
      have h := hlo ()
      rw [hmul, hm_real] at h
      exact h
    · rintro ⟨hbox, hhalf⟩
      refine ⟨fun j ↦ (hbox j).1, fun j ↦ (hbox j).2, fun _ ↦ ?_, fun _ ↦ ?_⟩
      · rw [hmul, hm_real]
        exact hhalf
      · rw [hmul]
        have hub := (two_mul_sum_sign_bounds w hbox).2
        have h2ub : (2 * ((weightUB w / 2 : ℤ) : ℝ)) = (weightUB w : ℝ) := by
          exact_mod_cast even_weightUB_div_two w
        linarith
  rw [← posBox_inter_intPoints_eq w b, ← integerHull_def, ← hbox_eq]
  exact (replicateRow_sign_isTotallyUnimodular w).integerHull_box_inter_eq ℓ u b₁ b₂

/-- The convex hull of the negative binary branch `negBranch w b` equals the linear box
`negBox w b` (including when empty), proved via total unimodularity. -/
theorem convexHull_negBranch_eq {n : ℕ} (w : Fin n → SignType) (b : ℤ) :
    convexHull ℝ (negBranch w b) = negBox w b := by
  let A : Matrix Unit (Fin n) ℤ := Matrix.replicateRow Unit fun j ↦ (w j : ℤ)
  let m : ℤ := Int.ceil (((∑ j, ((w j : ℤ) : ℚ)) - (b : ℚ)) / 2)
  have hm : 2 * (m - 1) = refThresholdHidden w b - 1 := by
    have hR := halfRefThreshold_mul_two_sub_one w b
    dsimp only [m]
    omega
  let ℓ : Fin n → ℤ := fun _ ↦ 0
  let u : Fin n → ℤ := fun _ ↦ 1
  let b₁ : Unit → ℤ := fun _ ↦ weightLB w / 2
  let b₂ : Unit → ℤ := fun _ ↦ m - 1
  have hbox_eq :
      {x : Fin n → ℝ | (fun i ↦ (ℓ i : ℝ)) ≤ x ∧ x ≤ (fun i ↦ (u i : ℝ)) ∧
        (fun i ↦ (b₁ i : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
        A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (b₂ i : ℝ))} = negBox w b := by
    ext x
    simp only [Set.mem_ofPred_eq, Pi.le_def, mem_negBox_iff, ℓ, u, b₁, b₂, Int.cast_zero,
      Int.cast_one]
    have hmul : (A.map (Int.cast : ℤ → ℝ) *ᵥ x) () = ∑ j, ((w j : ℤ) : ℝ) * x j := by
      simp [A, Matrix.mulVec, dotProduct]
    have hm_real : ((m - 1 : ℤ) : ℝ) = ((refThresholdHidden w b - 1 : ℤ) : ℝ) / 2 := by
      have h2m : (2 * ((m - 1 : ℤ) : ℝ)) = ((refThresholdHidden w b - 1 : ℤ) : ℝ) := by
        exact_mod_cast hm
      linarith
    constructor
    · rintro ⟨hx0, hx1, _, hhi⟩
      refine ⟨fun j ↦ ⟨hx0 j, hx1 j⟩, ?_⟩
      have h := hhi ()
      rw [hmul, hm_real] at h
      exact h
    · rintro ⟨hbox, hhalf⟩
      refine ⟨fun j ↦ (hbox j).1, fun j ↦ (hbox j).2, fun _ ↦ ?_, fun _ ↦ ?_⟩
      · rw [hmul]
        have hlb := (two_mul_sum_sign_bounds w hbox).1
        have h2lb : (2 * ((weightLB w / 2 : ℤ) : ℝ)) = (weightLB w : ℝ) := by
          exact_mod_cast even_weightLB_div_two w
        linarith
      · rw [hmul, hm_real]
        exact hhalf
  rw [← negBox_inter_intPoints_eq w b, ← integerHull_def, ← hbox_eq]
  exact (replicateRow_sign_isTotallyUnimodular w).integerHull_box_inter_eq ℓ u b₁ b₂

/-- `singleNeuronSet w b` is the binary disjunction of `negBranch w b` (at `0`) and
`posBranch w b` (at `1`). -/
theorem singleNeuronSet_eq_binaryDisjunction {n : ℕ} (w : Fin n → SignType) (b : ℤ) :
    singleNeuronSet w b = Optimization.binaryDisjunction (negBranch w b) (posBranch w b) := by
  ext p
  rw [mem_singleNeuronSet_iff, Optimization.mem_binaryDisjunction_iff, mem_negBranch_iff,
    mem_posBranch_iff]
  constructor
  · rintro ⟨hx, hu_bin, hu_eq⟩
    rcases hu_bin with hu0 | hu1
    · left
      exact ⟨⟨hx, (binaryStep_eq_zero_iff _).mp (hu0 ▸ hu_eq.symm)⟩, hu0⟩
    · right
      exact ⟨⟨hx, (binaryStep_eq_one_iff _).mp (hu1 ▸ hu_eq.symm)⟩, hu1⟩
  · rintro (⟨⟨hx, hlt⟩, hu0⟩ | ⟨⟨hx, hge⟩, hu1⟩)
    · refine ⟨hx, (Optimization.isBinary_iff p.2).mpr (Or.inl hu0), ?_⟩
      rw [hu0, eq_comm, binaryStep_eq_zero_iff]
      exact hlt
    · refine ⟨hx, (Optimization.isBinary_iff p.2).mpr (Or.inr hu1), ?_⟩
      rw [hu1, eq_comm, binaryStep_eq_one_iff]
      exact hge

private lemma posBox_nonempty_of_le {n : ℕ} {w : Fin n → SignType} {b : ℤ}
    (hle : refThresholdHidden w b + 1 ≤ weightUB w) : (posBox w b).Nonempty := by
  let x : Fin n → ℝ := fun j ↦ if w j = 1 then 1 else 0
  have hbox : ∀ j, 0 ≤ x j ∧ x j ≤ 1 := fun j ↦ by
    by_cases h : w j = 1 <;> simp [x, h]
  have hdot : 2 * ∑ j, ((w j : ℤ) : ℝ) * x j = (weightUB w : ℝ) := by
    rw [weightUB_def, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases hj : w j with
    | zero => simp [x, hj]
    | neg =>
      have hne : (-1 : SignType) ≠ 1 := by decide
      simp [x, hj, hne]
    | pos =>
      simp [x, hj]
      norm_num
  refine ⟨x, (mem_posBox_iff w b x).mpr ⟨hbox, ?_⟩⟩
  have hreal : ((refThresholdHidden w b + 1 : ℤ) : ℝ) ≤ (weightUB w : ℝ) := by
    exact_mod_cast hle
  linarith

private lemma negBox_nonempty_of_le {n : ℕ} {w : Fin n → SignType} {b : ℤ}
    (hle : weightLB w ≤ refThresholdHidden w b - 1) : (negBox w b).Nonempty := by
  let x : Fin n → ℝ := fun j ↦ if w j = -1 then 1 else 0
  have hbox : ∀ j, 0 ≤ x j ∧ x j ≤ 1 := fun j ↦ by
    by_cases h : w j = -1 <;> simp [x, h]
  have hdot : 2 * ∑ j, ((w j : ℤ) : ℝ) * x j = (weightLB w : ℝ) := by
    rw [weightLB_def, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases hj : w j with
    | zero => simp [x, hj]
    | neg =>
      simp [x, hj]
      norm_num
    | pos =>
      have hne : (1 : SignType) ≠ -1 := by decide
      simp [x, hj, hne]
  refine ⟨x, (mem_negBox_iff w b x).mpr ⟨hbox, ?_⟩⟩
  have hreal : (weightLB w : ℝ) ≤ ((refThresholdHidden w b - 1 : ℤ) : ℝ) := by
    exact_mod_cast hle
  linarith

private lemma prod_zero_convexHull_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set E) :
    convexHull ℝ S ×ˢ {(0 : ℝ)} ⊆ convexHull ℝ (S ×ˢ {(0 : ℝ)}) := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  rw [Set.mem_singleton_iff] at ht
  subst ht
  let f : E →ₗ[ℝ] E × ℝ := LinearMap.inl ℝ E ℝ
  have himg : f '' S = S ×ˢ {(0 : ℝ)} := by
    ext ⟨y, s⟩
    simp only [Set.mem_image, f, LinearMap.inl_apply, Set.mem_prod, Set.mem_singleton_iff,
      Prod.mk.injEq]
    constructor
    · rintro ⟨z, hz, rfl, rfl⟩
      exact ⟨hz, rfl⟩
    · rintro ⟨hy, rfl⟩
      exact ⟨y, hy, rfl, rfl⟩
  rw [← himg, ← LinearMap.image_convexHull]
  exact ⟨x, hx, rfl⟩

private lemma prod_one_convexHull_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set E) :
    convexHull ℝ S ×ˢ {(1 : ℝ)} ⊆ convexHull ℝ (S ×ˢ {(1 : ℝ)}) := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  rw [Set.mem_singleton_iff] at ht
  subst ht
  let f : E →ᵃ[ℝ] E × ℝ :=
    { toFun := fun y ↦ (y, 1)
      linear := LinearMap.inl ℝ E ℝ
      map_vadd' := fun v y ↦ by
        ext <;> simp }
  have himg : f '' S = S ×ˢ {(1 : ℝ)} := by
    ext ⟨y, s⟩
    simp only [Set.mem_image, f, AffineMap.coe_mk, Set.mem_prod, Set.mem_singleton_iff,
      Prod.mk.injEq]
    constructor
    · rintro ⟨z, hz, rfl, rfl⟩
      exact ⟨hz, rfl⟩
    · rintro ⟨hy, rfl⟩
      exact ⟨y, hy, rfl, rfl⟩
  rw [← himg, ← AffineMap.image_convexHull]
  exact ⟨x, hx, rfl⟩

private lemma convexHull_binaryDisjunction_eq_balasJoin_of_convexHull
    {E : Type*} [AddCommGroup E] [Module ℝ E] {P₀ P₁ : Set E}
    (hne₀ : (convexHull ℝ P₀).Nonempty) (hne₁ : (convexHull ℝ P₁).Nonempty) :
    convexHull ℝ (Optimization.binaryDisjunction P₀ P₁) =
      Optimization.balasJoin (convexHull ℝ P₀) (convexHull ℝ P₁) := by
  have heq :
      convexHull ℝ (Optimization.binaryDisjunction P₀ P₁) =
        convexHull ℝ (Optimization.binaryDisjunction (convexHull ℝ P₀) (convexHull ℝ P₁)) := by
    refine Set.Subset.antisymm (convexHull_mono ?_) (convexHull_min ?_ (convex_convexHull ℝ _))
    · rw [Optimization.binaryDisjunction_def, Optimization.binaryDisjunction_def]
      exact Set.union_subset_union
        (Set.prod_mono (subset_convexHull ℝ P₀) Set.Subset.rfl)
        (Set.prod_mono (subset_convexHull ℝ P₁) Set.Subset.rfl)
    · rw [Optimization.binaryDisjunction_def]
      refine Set.union_subset ?_ ?_
      · exact (prod_zero_convexHull_subset P₀).trans (convexHull_mono (by
          rw [Optimization.binaryDisjunction_def]
          exact Set.subset_union_left))
      · exact (prod_one_convexHull_subset P₁).trans (convexHull_mono (by
          rw [Optimization.binaryDisjunction_def]
          exact Set.subset_union_right))
  rw [heq]
  exact Optimization.convexHull_binaryDisjunction_eq_balasJoin
    (convex_convexHull ℝ P₀) (convex_convexHull ℝ P₁) hne₀ hne₁

end BranchHulls

/-! ### Main Theorem 1 and network specialization -/

section MainTheorems

/-- **Convex hull characterization for a single hidden-layer neuron**: the convex hull of
`singleNeuronSet w b` equals the linear inequality set `singleNeuronHullSet w b` for every
dimension `n`, weight vector `w : Fin n → SignType`, and bias `b : ℤ`. -/
theorem singleNeuron_convexHull_eq {n : ℕ} (w : Fin n → SignType) (b : ℤ) :
    convexHull ℝ (singleNeuronSet w b) = singleNeuronHullSet w b := by
  refine Set.Subset.antisymm
    (convexHull_min (singleNeuronSet_subset_singleNeuronHullSet w b)
      (convex_singleNeuronHullSet w b)) ?_
  intro p hp
  rcases p with ⟨x, u⟩
  rw [mem_singleNeuronHullSet_iff] at hp
  dsimp only at hp
  obtain ⟨hx, hu0, hu1, hJ⟩ := hp
  by_cases hUB : weightUB w < refThresholdHidden w b + 1
  · have hJ0 := (hJ ∅ fun _ h ↦ False.elim (Finset.notMem_empty _ h)).1
    simp only [Finset.sum_empty] at hJ0
    have hcoeff_pos : (0 : ℝ) < ((refThresholdHidden w b - weightUB w + 1 : ℤ) : ℝ) := by
      exact_mod_cast (by omega : 0 < refThresholdHidden w b - weightUB w + 1)
    have hu_le : u ≤ 0 := by
      nlinarith
    have hu_eq : u = 0 := le_antisymm hu_le hu0
    have hx_neg : x ∈ negBox w b := by
      rw [mem_negBox_iff]
      refine ⟨hx, ?_⟩
      have hdot := (two_mul_sum_sign_bounds w hx).2
      have hUB_le : weightUB w ≤ refThresholdHidden w b - 1 := by
        obtain ⟨k, hk⟩ := even_weightUB w
        obtain ⟨m, hm⟩ := odd_refThresholdHidden w b
        omega
      have hUB_real : (weightUB w : ℝ) ≤ ((refThresholdHidden w b - 1 : ℤ) : ℝ) := by
        exact_mod_cast hUB_le
      linarith
    have hx_conv : x ∈ convexHull ℝ (negBranch w b) := by
      rwa [convexHull_negBranch_eq]
    have hp_prod : (x, u) ∈ convexHull ℝ (negBranch w b) ×ˢ {(0 : ℝ)} :=
      ⟨hx_conv, Set.mem_singleton_iff.mpr hu_eq⟩
    have hsub : convexHull ℝ (negBranch w b ×ˢ {(0 : ℝ)}) ⊆ convexHull ℝ (singleNeuronSet w b) :=
      convexHull_mono (by
        rw [singleNeuronSet_eq_binaryDisjunction, Optimization.binaryDisjunction_def]
        exact Set.subset_union_left)
    exact hsub (prod_zero_convexHull_subset (negBranch w b) hp_prod)
  · by_cases hLB : refThresholdHidden w b - 1 < weightLB w
    · have hJ0 := (hJ ∅ fun _ h ↦ False.elim (Finset.notMem_empty _ h)).2
      simp only [Finset.sum_empty] at hJ0
      have hcoeff_neg : ((refThresholdHidden w b - weightLB w - 1 : ℤ) : ℝ) < 0 := by
        exact_mod_cast (by omega : refThresholdHidden w b - weightLB w - 1 < 0)
      have hu_ge : 1 ≤ u := by
        nlinarith
      have hu_eq : u = 1 := le_antisymm hu1 hu_ge
      have hx_pos : x ∈ posBox w b := by
        rw [mem_posBox_iff]
        refine ⟨hx, ?_⟩
        have hdot := (two_mul_sum_sign_bounds w hx).1
        have hLB_ge : refThresholdHidden w b + 1 ≤ weightLB w := by
          obtain ⟨k, hk⟩ := even_weightLB w
          obtain ⟨m, hm⟩ := odd_refThresholdHidden w b
          omega
        have hLB_real : ((refThresholdHidden w b + 1 : ℤ) : ℝ) ≤ (weightLB w : ℝ) := by
          exact_mod_cast hLB_ge
        linarith
      have hx_conv : x ∈ convexHull ℝ (posBranch w b) := by
        rwa [convexHull_posBranch_eq]
      have hp_prod : (x, u) ∈ convexHull ℝ (posBranch w b) ×ˢ {(1 : ℝ)} :=
        ⟨hx_conv, Set.mem_singleton_iff.mpr hu_eq⟩
      have hsub : convexHull ℝ (posBranch w b ×ˢ {(1 : ℝ)}) ⊆ convexHull ℝ (singleNeuronSet w b) :=
        convexHull_mono (by
          rw [singleNeuronSet_eq_binaryDisjunction, Optimization.binaryDisjunction_def]
          exact Set.subset_union_right)
      exact hsub (prod_one_convexHull_subset (posBranch w b) hp_prod)
    · have hUB_le : refThresholdHidden w b + 1 ≤ weightUB w := not_lt.mp hUB
      have hLB_le : weightLB w ≤ refThresholdHidden w b - 1 := not_lt.mp hLB
      have hne_pos : (convexHull ℝ (posBranch w b)).Nonempty := by
        rw [convexHull_posBranch_eq]
        exact posBox_nonempty_of_le hUB_le
      have hne_neg : (convexHull ℝ (negBranch w b)).Nonempty := by
        rw [convexHull_negBranch_eq]
        exact negBox_nonempty_of_le hLB_le
      rw [singleNeuronSet_eq_binaryDisjunction,
        convexHull_binaryDisjunction_eq_balasJoin_of_convexHull hne_neg hne_pos,
        convexHull_negBranch_eq, convexHull_posBranch_eq, Optimization.mem_balasJoin_iff]
      refine ⟨hu0, hu1, ?_⟩
      rcases hu0.eq_or_lt with hu0_eq | hu_pos
      · subst hu0_eq
        obtain ⟨x₁, hx₁⟩ := posBox_nonempty_of_le hUB_le
        refine ⟨x, ?_, x₁, hx₁, ?_⟩
        · rw [mem_negBox_iff]
          refine ⟨hx, ?_⟩
          have hnz := (hJ (nzSupport w) fun j hj ↦ (mem_nzSupport_iff w j).mp hj).2
          rw [sum_nzSupport_sub_eq] at hnz
          push_cast at hnz ⊢
          linarith
        · simp
      · rcases hu1.eq_or_lt with hu1_eq | hu_lt
        · rw [hu1_eq]
          obtain ⟨x₀, hx₀⟩ := negBox_nonempty_of_le hLB_le
          refine ⟨x₀, hx₀, x, ?_, ?_⟩
          · rw [mem_posBox_iff]
            refine ⟨hx, ?_⟩
            have hnz := (hJ (nzSupport w) fun j hj ↦ (mem_nzSupport_iff w j).mp hj).1
            rw [sum_nzSupport_sub_eq, hu1_eq] at hnz
            push_cast at hnz ⊢
            linarith
          · simp
        · have h1mu_pos : 0 < 1 - u := sub_pos.mpr hu_lt
          let y₁ : Fin n → ℝ := fun j ↦ if w j = -1 then max 0 (x j + u - 1) else min u (x j)
          let x₀ : Fin n → ℝ := (1 - u)⁻¹ • (x - y₁)
          let x₁ : Fin n → ℝ := u⁻¹ • y₁
          have hy₁_bounds : ∀ j, 0 ≤ y₁ j ∧ y₁ j ≤ u ∧ y₁ j ≤ x j ∧ x j + u - 1 ≤ y₁ j := by
            intro j
            obtain ⟨hx0, hx1⟩ := hx j
            by_cases hj : w j = -1
            · simp only [y₁, hj, ↓reduceIte]
              refine ⟨le_max_left 0 _, max_le hu0 (by linarith), max_le hx0 (by linarith),
                le_max_right 0 _⟩
            · simp only [y₁, hj, ↓reduceIte]
              refine ⟨le_min hu0 hx0, min_le_left u _, min_le_right u _,
                le_min (by linarith) (by linarith)⟩
          refine ⟨x₀, ?_, x₁, ?_, ?_⟩
          · rw [mem_negBox_iff]
            refine ⟨fun j ↦ ?_, ?_⟩
            · obtain ⟨_, _, hle_x, hge_x⟩ := hy₁_bounds j
              change 0 ≤ (1 - u)⁻¹ * (x j - y₁ j) ∧ (1 - u)⁻¹ * (x j - y₁ j) ≤ 1
              refine ⟨mul_nonneg (inv_nonneg.mpr h1mu_pos.le) (sub_nonneg.mpr hle_x), ?_⟩
              rw [inv_mul_le_one₀ h1mu_pos]
              linarith
            · let Jplus : Finset (Fin n) :=
                (nzSupport w).filter fun j ↦ 2 * u - 1 < ((w j : ℤ) : ℝ) * (2 * x j - 1)
              have hJplus_mem : ∀ j ∈ Jplus, w j ≠ 0 := fun j hj ↦ by
                rw [Finset.mem_filter, mem_nzSupport_iff] at hj
                exact hj.1
              have hJplus := (hJ Jplus hJplus_mem).2
              have hneg_eq :
                  2 * ∑ j, ((w j : ℤ) : ℝ) * (x j - y₁ j) =
                    (∑ j ∈ Jplus, (((w j : ℤ) : ℝ) * (2 * x j - 1) - (2 * u - 1))) +
                      (weightLB w : ℝ) * (1 - u) :=
                neg_witness_coord_eq w x u
              have hsum_neg :
                  ∑ j, ((w j : ℤ) : ℝ) * x₀ j =
                    (1 - u)⁻¹ * ∑ j, ((w j : ℤ) : ℝ) * (x j - y₁ j) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp only [x₀, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
                ring
              rw [hsum_neg, ← mul_le_mul_iff_right₀ (by linarith : 0 < 2 * (1 - u))]
              have hmul_lhs :
                  2 * (1 - u) * ((1 - u)⁻¹ * ∑ j, ((w j : ℤ) : ℝ) * (x j - y₁ j)) =
                    2 * ∑ j, ((w j : ℤ) : ℝ) * (x j - y₁ j) := by
                have hne : 1 - u ≠ 0 := h1mu_pos.ne'
                field_simp
              have hmul_rhs :
                  2 * (1 - u) * (((refThresholdHidden w b - 1 : ℤ) : ℝ) / 2) =
                    ((refThresholdHidden w b - 1 : ℤ) : ℝ) * (1 - u) := by
                ring
              rw [hmul_lhs, hmul_rhs, hneg_eq]
              simp only [Int.cast_sub, Int.cast_one] at hJplus ⊢
              linarith
          · rw [mem_posBox_iff]
            refine ⟨fun j ↦ ?_, ?_⟩
            · obtain ⟨hy0, hyu, _, _⟩ := hy₁_bounds j
              change 0 ≤ u⁻¹ * y₁ j ∧ u⁻¹ * y₁ j ≤ 1
              refine ⟨mul_nonneg (inv_nonneg.mpr hu_pos.le) hy0, ?_⟩
              rw [inv_mul_le_one₀ hu_pos]
              exact hyu
            · let J : Finset (Fin n) :=
                (nzSupport w).filter fun j ↦ ((w j : ℤ) : ℝ) * (2 * x j - 1) ≤ 2 * u - 1
              have hJ_mem : ∀ j ∈ J, w j ≠ 0 := fun j hj ↦ by
                rw [Finset.mem_filter, mem_nzSupport_iff] at hj
                exact hj.1
              have hJ_lo := (hJ J hJ_mem).1
              have hpos_eq :
                  2 * ∑ j, ((w j : ℤ) : ℝ) * y₁ j =
                    (∑ j ∈ J, (((w j : ℤ) : ℝ) * (2 * x j - 1) - (2 * u - 1))) +
                      (weightUB w : ℝ) * u :=
                pos_witness_coord_eq w x u
              have hsum_pos :
                  ∑ j, ((w j : ℤ) : ℝ) * x₁ j = u⁻¹ * ∑ j, ((w j : ℤ) : ℝ) * y₁ j := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp only [x₁, Pi.smul_apply, smul_eq_mul]
                ring
              rw [hsum_pos, ← mul_le_mul_iff_right₀ (by linarith : 0 < 2 * u)]
              have hmul_lhs :
                  2 * u * (((refThresholdHidden w b + 1 : ℤ) : ℝ) / 2) =
                    ((refThresholdHidden w b + 1 : ℤ) : ℝ) * u := by
                ring
              have hmul_rhs :
                  2 * u * (u⁻¹ * ∑ j, ((w j : ℤ) : ℝ) * y₁ j) =
                    2 * ∑ j, ((w j : ℤ) : ℝ) * y₁ j := by
                have hne : u ≠ 0 := hu_pos.ne'
                field_simp
              rw [hmul_lhs, hmul_rhs, hpos_eq]
              simp only [Int.cast_add, Int.cast_sub, Int.cast_one] at hJ_lo ⊢
              linarith
          · ext j
            simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, x₀, x₁]
            have hne1 : 1 - u ≠ 0 := h1mu_pos.ne'
            have hne2 : u ≠ 0 := hu_pos.ne'
            field_simp
            ring

/-- `singleNeuronHullSet w b` is a tight convex formulation of `singleNeuronSet w b`. -/
theorem singleNeuronHullSet_isTightFormulation {n : ℕ} (w : Fin n → SignType) (b : ℤ) :
    Optimization.IsTightFormulation (singleNeuronSet w b) (singleNeuronHullSet w b) :=
  (Optimization.isTightFormulation_iff).mpr (singleNeuron_convexHull_eq w b)

namespace BinarizedNetwork

/-- Network specialization of the single-neuron convex hull characterization to any hidden neuron
`(ℓ, i)` of a `BinarizedNetwork L`. -/
theorem singleNeuron_convexHull_eq {L : ℕ} (net : BinarizedNetwork L) (ℓ : Fin L)
    (i : Fin (net.width ℓ.castSucc.succ)) :
    convexHull ℝ {p : (Fin (net.width ℓ.castSucc.castSucc) → ℝ) × ℝ |
        (∀ j, Optimization.IsBinary (p.1 j)) ∧ Optimization.IsBinary p.2 ∧
          p.2 = binaryStep (net.layerAffine ℓ.castSucc p.1 i)} =
      singleNeuronHullSet (net.weight ℓ.castSucc i) (net.bias ℓ.castSucc i) := by
  have heq :
      {p : (Fin (net.width ℓ.castSucc.castSucc) → ℝ) × ℝ |
          (∀ j, Optimization.IsBinary (p.1 j)) ∧ Optimization.IsBinary p.2 ∧
            p.2 = binaryStep (net.layerAffine ℓ.castSucc p.1 i)} =
        singleNeuronSet (net.weight ℓ.castSucc i) (net.bias ℓ.castSucc i) := by
    ext p
    simp [mem_singleNeuronSet_iff, BinarizedNetwork.layerAffine_apply]
  rw [heq]
  exact Papers.arxiv_2510_01525.singleNeuron_convexHull_eq
    (net.weight ℓ.castSucc i) (net.bias ℓ.castSucc i)

/-- For any hidden layer `ℓ` with `0 < ℓ.val` (corresponding to layers `2, ..., L`) and any
neuron `i`, the forward-evaluated pair `(x^{ℓ-1}, x_i^ℓ)` belongs to `singleNeuronHullSet`. -/
theorem evalLayer_pair_mem_singleNeuronHullSet {L : ℕ} (net : BinarizedNetwork L)
    (x₀ : Fin (net.width 0) → ℝ) {ℓ : Fin L} (hℓ : 0 < ℓ.val)
    (i : Fin (net.width ℓ.castSucc.succ)) :
    (net.evalLayer x₀ ℓ.castSucc, net.evalLayer x₀ ℓ.succ i) ∈
      singleNeuronHullSet (net.weight ℓ.castSucc i) (net.bias ℓ.castSucc i) := by
  rw [← BinarizedNetwork.singleNeuron_convexHull_eq net ℓ i]
  refine subset_convexHull ℝ _ ?_
  refine ⟨fun j ↦ net.evalLayer_isBinary x₀ (ℓ := ℓ.castSucc) (Nat.succ_le_of_lt hℓ) j,
    net.evalLayer_isBinary_succ x₀ ℓ i, ?_⟩
  rw [BinarizedNetwork.evalLayer_succ]

/-- For any hidden layer `ℓ` with `0 < ℓ.val` (corresponding to layers `2, ..., L`) and any
reachable hidden vector `x ∈ net.reachableLayer q p xbar ε ℓ.castSucc`, the propagated pair
`(x, binaryStep (net.layerAffine ℓ.castSucc x i))` belongs to `singleNeuronHullSet`. -/
theorem reachableLayer_pair_mem_singleNeuronHullSet {L : ℕ} (net : BinarizedNetwork L)
    (q : ℕ) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    {ℓ : Fin L} (hℓ : 0 < ℓ.val) {x : Fin (net.width ℓ.castSucc.castSucc) → ℝ}
    (hx : x ∈ net.reachableLayer q p xbar ε ℓ.castSucc)
    (i : Fin (net.width ℓ.castSucc.succ)) :
    (x, binaryStep (net.layerAffine ℓ.castSucc x i)) ∈
      singleNeuronHullSet (net.weight ℓ.castSucc i) (net.bias ℓ.castSucc i) := by
  rw [← BinarizedNetwork.singleNeuron_convexHull_eq net ℓ i]
  refine subset_convexHull ℝ _ ?_
  have hx_bin : ∀ j, Optimization.IsBinary (x j) := by
    obtain ⟨x₀, _, rfl⟩ := (net.mem_reachableLayer_iff_exists_input q p xbar ε ℓ.castSucc x).mp hx
    exact net.evalLayer_isBinary x₀ (ℓ := ℓ.castSucc) (Nat.succ_le_of_lt hℓ)
  exact ⟨hx_bin, binaryStep_isBinary _, rfl⟩

end BinarizedNetwork

end MainTheorems

/-! ### Concrete non-degenerate witnesses and separation from big-M -/

section Witness

/-- Concrete 2-input ternary weight vector `![1, -1]` (matching layer `2`, neuron `0` of
`witnessNet`). -/
@[expose]
def witnessWeights : Fin 2 → SignType :=
  ![1, -1]

/-- Concrete nonzero integer bias `1` (matching layer `2`, neuron `0` of `witnessNet`). -/
@[expose]
def witnessBias : ℤ :=
  1

lemma witnessWeights_eq_witnessNet :
    witnessWeights = witnessNet.weight (1 : Fin 2).castSucc
      ⟨0, show 0 < witnessNet.width (1 : Fin 2).castSucc.succ by
        rw [witnessNet_width_val]; decide⟩ := by
  funext j
  change witnessWeights j = witnessNet.weight 1 ⟨0, by rw [witnessNet_width_val]; decide⟩
    ⟨j.1, by rw [witnessNet_width_val]; exact j.2⟩
  rw [witnessNet_weight_1]
  fin_cases j <;> rfl

lemma witnessBias_eq_witnessNet :
    witnessBias = witnessNet.bias (1 : Fin 2).castSucc
      ⟨0, show 0 < witnessNet.width (1 : Fin 2).castSucc.succ by
        rw [witnessNet_width_val]; decide⟩ := by
  change witnessBias = witnessNet.bias 1 ⟨0, by rw [witnessNet_width_val]; decide⟩
  rw [witnessNet_bias_1]
  rfl

private lemma witness_weightLB : weightLB witnessWeights = -2 := by
  rw [weightLB_def, Fin.sum_univ_two]
  norm_num [witnessWeights]

private lemma witness_weightUB : weightUB witnessWeights = 2 := by
  rw [weightUB_def, Fin.sum_univ_two]
  norm_num [witnessWeights]

private lemma witness_refThresholdHidden :
    refThresholdHidden witnessWeights witnessBias = -1 := by
  rw [refThresholdHidden_def, Fin.sum_univ_two]
  have hq : ((witnessWeights 0 : ℤ) : ℚ) + ((witnessWeights 1 : ℤ) : ℚ) - (witnessBias : ℚ) =
      -1 := by
    norm_num [witnessWeights, witnessBias]
  rw [hq]
  have hceil : Int.ceil ((-1 : ℚ) / 2) = 0 :=
    Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hceil]
  norm_num

/-- Positive fractional witness: `(![1 / 2, 1 / 2], 1 / 2)` belongs to both
`convexHull ℝ (singleNeuronSet witnessWeights witnessBias)` and
`singleNeuronHullSet witnessWeights witnessBias`. -/
theorem witnessNeuron_half_mem_convexHull :
    ((![(1 / 2 : ℝ), 1 / 2], (1 / 2 : ℝ)) : (Fin 2 → ℝ) × ℝ) ∈
      convexHull ℝ (singleNeuronSet witnessWeights witnessBias) ∧
    ((![(1 / 2 : ℝ), 1 / 2], (1 / 2 : ℝ)) : (Fin 2 → ℝ) × ℝ) ∈
      singleNeuronHullSet witnessWeights witnessBias := by
  have hp1 : ((![(1 : ℝ), 0], (1 : ℝ)) : (Fin 2 → ℝ) × ℝ) ∈
      singleNeuronSet witnessWeights witnessBias := by
    rw [mem_singleNeuronSet_iff]
    refine ⟨fun j ↦ ?_, Optimization.isBinary_one, ?_⟩
    · fin_cases j <;> simp [Optimization.isBinary_iff]
    · rw [Fin.sum_univ_two]
      norm_num [witnessWeights, witnessBias]
  have hp0 : ((![(0 : ℝ), 1], (0 : ℝ)) : (Fin 2 → ℝ) × ℝ) ∈
      singleNeuronSet witnessWeights witnessBias := by
    rw [mem_singleNeuronSet_iff]
    refine ⟨fun j ↦ ?_, Optimization.isBinary_zero, ?_⟩
    · fin_cases j <;> simp [Optimization.isBinary_iff]
    · rw [Fin.sum_univ_two]
      norm_num [witnessWeights, witnessBias]
  have hmid :
      ((![(1 / 2 : ℝ), 1 / 2], (1 / 2 : ℝ)) : (Fin 2 → ℝ) × ℝ) =
        (1 / 2 : ℝ) • (![(1 : ℝ), 0], (1 : ℝ)) + (1 / 2 : ℝ) • (![(0 : ℝ), 1], (0 : ℝ)) := by
    ext j
    · fin_cases j <;> norm_num
    · norm_num
  have hmem : ((![(1 / 2 : ℝ), 1 / 2], (1 / 2 : ℝ)) : (Fin 2 → ℝ) × ℝ) ∈
      convexHull ℝ (singleNeuronSet witnessWeights witnessBias) := by
    rw [hmid]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hp1) (subset_convexHull ℝ _ hp0)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hmem, ?_⟩
  rwa [← singleNeuron_convexHull_eq]

/-- Negative fractional witness: `(![0, 1], 1 / 2)` violates the convex-hull inequality at
`J = {0, 1}` and therefore lies outside both `singleNeuronHullSet witnessWeights witnessBias` and
`convexHull ℝ (singleNeuronSet witnessWeights witnessBias)`. -/
theorem witnessNeuron_zero_one_half_notMem_convexHull :
    ((![(0 : ℝ), 1], (1 / 2 : ℝ)) : (Fin 2 → ℝ) × ℝ) ∉
      singleNeuronHullSet witnessWeights witnessBias ∧
    ((![(0 : ℝ), 1], (1 / 2 : ℝ)) : (Fin 2 → ℝ) × ℝ) ∉
      convexHull ℝ (singleNeuronSet witnessWeights witnessBias) := by
  have hnot : ((![(0 : ℝ), 1], (1 / 2 : ℝ)) : (Fin 2 → ℝ) × ℝ) ∉
      singleNeuronHullSet witnessWeights witnessBias := by
    intro hmem
    rw [mem_singleNeuronHullSet_iff] at hmem
    have hJ := (hmem.2.2.2 Finset.univ fun j _ ↦ by
      fin_cases j <;> decide).1
    rw [witness_refThresholdHidden, witness_weightUB, Fin.sum_univ_two] at hJ
    norm_num [witnessWeights] at hJ
  refine ⟨hnot, ?_⟩
  rwa [singleNeuron_convexHull_eq]

/-- Big-M separation witness: `(![3 / 4, 1], 1 / 2)` belongs to `[0, 1]^2 × [0, 1]` and satisfies
both big-M linearizations (`singleNeuronBigMRelaxation witnessWeights witnessBias`), yet fails the
singleton inequality at `J = {0}` and thus lies outside
`convexHull ℝ (singleNeuronSet witnessWeights witnessBias)`. -/
theorem witnessNeuron_bigM_separation :
    ((![(3 / 4 : ℝ), 1], (1 / 2 : ℝ)) : (Fin 2 → ℝ) × ℝ) ∈
      singleNeuronBigMRelaxation witnessWeights witnessBias ∧
    ((![(3 / 4 : ℝ), 1], (1 / 2 : ℝ)) : (Fin 2 → ℝ) × ℝ) ∉
      singleNeuronHullSet witnessWeights witnessBias ∧
    ((![(3 / 4 : ℝ), 1], (1 / 2 : ℝ)) : (Fin 2 → ℝ) × ℝ) ∉
      convexHull ℝ (singleNeuronSet witnessWeights witnessBias) := by
  have hbigM : ((![(3 / 4 : ℝ), 1], (1 / 2 : ℝ)) : (Fin 2 → ℝ) × ℝ) ∈
      singleNeuronBigMRelaxation witnessWeights witnessBias := by
    rw [mem_singleNeuronBigMRelaxation_iff]
    refine ⟨fun j ↦ ?_, by norm_num, by norm_num, ?_, ?_⟩
    · fin_cases j <;> norm_num
    · rw [witness_refThresholdHidden, witness_weightLB, Fin.sum_univ_two]
      norm_num [witnessWeights]
    · rw [witness_refThresholdHidden, witness_weightUB, Fin.sum_univ_two]
      norm_num [witnessWeights]
  have hnot : ((![(3 / 4 : ℝ), 1], (1 / 2 : ℝ)) : (Fin 2 → ℝ) × ℝ) ∉
      singleNeuronHullSet witnessWeights witnessBias := by
    intro hmem
    rw [mem_singleNeuronHullSet_iff] at hmem
    have hJ := (hmem.2.2.2 ({0} : Finset (Fin 2)) fun j hj ↦ by
      rw [Finset.mem_singleton] at hj
      subst hj
      decide).2
    rw [witness_refThresholdHidden, witness_weightLB, Finset.sum_singleton] at hJ
    norm_num [witnessWeights] at hJ
  refine ⟨hbigM, hnot, ?_⟩
  rwa [singleNeuron_convexHull_eq]

/-- `singleNeuronHullSet witnessWeights witnessBias` is strictly tighter than the standard big-M
LP relaxation `singleNeuronBigMRelaxation witnessWeights witnessBias`. -/
theorem witnessNeuron_isTighterFormulation :
    Optimization.IsTighterFormulation
      (singleNeuronHullSet witnessWeights witnessBias)
      (singleNeuronBigMRelaxation witnessWeights witnessBias) := by
  rw [Optimization.isTighterFormulation_iff]
  refine ⟨singleNeuronHullSet_subset_bigMRelaxation witnessWeights witnessBias, fun hsub ↦ ?_⟩
  exact witnessNeuron_bigM_separation.2.1 (hsub witnessNeuron_bigM_separation.1)

end Witness

end Papers.arxiv_2510_01525
