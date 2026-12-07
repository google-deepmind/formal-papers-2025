module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yajing Chen, Yanrong Li, Xiao-Lin Wang,
   Zhi-Sheng Ye, "Joint Bundle Design and Pricing for Extended Warranty Providers Servicing
   Multi-Tier Products", arXiv:2501.18203v2, https://arxiv.org/abs/2501.18203v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

import PaperLib.Computability.Complexity.BinaryNat
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PartitionReduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $\mathrm{NP}$-Hardness of the Reduced Assortment Problem (`CAP`)

Formalizes Proposition 1 and Appendix C (`IISE-Trans.tex`, `arXiv:2501.18203v2`) under standard
Lean axioms: the two-group `CAP` carrier and binary encoding (`CAPItem`, `CAPInstance`, `capObj`,
`IsCAPFeasible`, `IsCAPOptimal`, `capLanguage`, `capFlatList`, `encodeCAP`), optimality structure
for Cases 1–3 (`capObj_flip_x1_eq`/`x2_eq`/`strict_gt`, `cap_optimal_eq_y`, `capObj_le_diag`),
univariate calculus (`capReducedF`, `hasDerivAt_capReducedF`, `capReducedF_sub_eq`,
`capReducedF_eq_at_C_iff`), the polynomial-time Karp reduction from `posPartitionLanguage`
(`partitionToCAP`, `prop1_capLanguage_isNPHard`, yes/no witnesses), and counterexamples for the
Appendix C discrepancies (inverted `θ_i`, target `(2 C^2 - 2 C)/(C + 1)^2` vs `2 C^2/(C + 1)^2`,
and heterogeneous `θ_i` vs uniform `θ` in `JDPEW`; see `README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2501_18203

open Computability Optimization

/-! ### Section 1: Two-Group `CAP` Carrier, Objective, Feasibility, and Binary Encoding -/

/-- Single contract entry in a two-group assortment problem (`CAP`) instance: preference weights
`(u1, u2)`, fixed unit revenues `(r1, r2)`, and scaled advertising-cost numerator `thetaNum`. -/
@[ext]
structure CAPItem where
  /-- Preference weight for customer group 1. -/
  u1 : ℕ
  /-- Preference weight for customer group 2. -/
  u2 : ℕ
  /-- Fixed unit revenue for customer group 1. -/
  r1 : ℕ
  /-- Fixed unit revenue for customer group 2. -/
  r2 : ℕ
  /-- Numerator of the contract-specific advertising cost `thetaNum / thetaDen`. -/
  thetaNum : ℕ
  deriving DecidableEq

/-- Decision instance of the two-group reduced assortment problem (`CAP`) with equal customer
group shares `1/2`, outside weights `(u01, u02)`, common advertising-cost denominator `thetaDen`,
and rational target profit threshold `targetNum / targetDen`. -/
@[ext]
structure CAPInstance where
  /-- Available contracts. -/
  items : List CAPItem
  /-- Outside-option preference weight for customer group 1. -/
  u01 : ℕ
  /-- Outside-option preference weight for customer group 2. -/
  u02 : ℕ
  /-- Common denominator for contract advertising costs. -/
  thetaDen : ℕ
  /-- Numerator of the target profit threshold. -/
  targetNum : ℕ
  /-- Denominator of the target profit threshold. -/
  targetDen : ℕ
  deriving DecidableEq

/-- Expected total profit objective of a two-group `CAP` instance at `(x1, x2, y)`. -/
noncomputable def capObj (I : CAPInstance) (x1 x2 y : Fin I.items.length → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((∑ i : Fin I.items.length, (I.items[i].u1 : ℝ) * (I.items[i].r1 : ℝ) * x1 i) /
      ((I.u01 : ℝ) + ∑ i : Fin I.items.length, (I.items[i].u1 : ℝ) * x1 i)) +
  (1 / 2 : ℝ) * ((∑ i : Fin I.items.length, (I.items[i].u2 : ℝ) * (I.items[i].r2 : ℝ) * x2 i) /
      ((I.u02 : ℝ) + ∑ i : Fin I.items.length, (I.items[i].u2 : ℝ) * x2 i)) -
  ∑ i : Fin I.items.length, ((I.items[i].thetaNum : ℝ) / (I.thetaDen : ℝ)) * y i

/-- Definitional unfolding of `capObj`. -/
lemma capObj_def (I : CAPInstance) (x1 x2 y : Fin I.items.length → ℝ) :
    capObj I x1 x2 y =
      (1 / 2 : ℝ) * ((∑ i : Fin I.items.length, (I.items[i].u1 : ℝ) * (I.items[i].r1 : ℝ) * x1 i) /
          ((I.u01 : ℝ) + ∑ i : Fin I.items.length, (I.items[i].u1 : ℝ) * x1 i)) +
      (1 / 2 : ℝ) * ((∑ i : Fin I.items.length, (I.items[i].u2 : ℝ) * (I.items[i].r2 : ℝ) * x2 i) /
          ((I.u02 : ℝ) + ∑ i : Fin I.items.length, (I.items[i].u2 : ℝ) * x2 i)) -
      ∑ i : Fin I.items.length, ((I.items[i].thetaNum : ℝ) / (I.thetaDen : ℝ)) * y i := by rfl

/-- Feasibility predicate for binary decisions `(x1, x2, y)` in the two-group `CAP` problem. -/
def IsCAPFeasible (I : CAPInstance) (x1 x2 y : Fin I.items.length → ℝ) : Prop :=
  (∀ i, IsBinary (x1 i)) ∧ (∀ i, IsBinary (x2 i)) ∧ (∀ i, IsBinary (y i)) ∧
  (∀ i, x1 i ≤ y i) ∧ (∀ i, x2 i ≤ y i)

/-- Definitional unfolding of `IsCAPFeasible`. -/
lemma isCAPFeasible_def (I : CAPInstance) (x1 x2 y : Fin I.items.length → ℝ) :
    IsCAPFeasible I x1 x2 y = ((∀ i, IsBinary (x1 i)) ∧ (∀ i, IsBinary (x2 i)) ∧
      (∀ i, IsBinary (y i)) ∧ (∀ i, x1 i ≤ y i) ∧ (∀ i, x2 i ≤ y i)) := by rfl

/-- Equivalence characterization of `IsCAPFeasible`. -/
@[simp]
lemma isCAPFeasible_iff {I : CAPInstance} {x1 x2 y : Fin I.items.length → ℝ} :
    IsCAPFeasible I x1 x2 y ↔ (∀ i, IsBinary (x1 i)) ∧ (∀ i, IsBinary (x2 i)) ∧
      (∀ i, IsBinary (y i)) ∧ (∀ i, x1 i ≤ y i) ∧ (∀ i, x2 i ≤ y i) := Iff.rfl

/-- Global optimality predicate for a feasible two-group `CAP` solution `(x1, x2, y)`. -/
def IsCAPOptimal (I : CAPInstance) (x1 x2 y : Fin I.items.length → ℝ) : Prop :=
  IsCAPFeasible I x1 x2 y ∧
  ∀ x1' x2' y', IsCAPFeasible I x1' x2' y' → capObj I x1' x2' y' ≤ capObj I x1 x2 y

/-- Definitional unfolding of `IsCAPOptimal`. -/
lemma isCAPOptimal_def (I : CAPInstance) (x1 x2 y : Fin I.items.length → ℝ) :
    IsCAPOptimal I x1 x2 y = (IsCAPFeasible I x1 x2 y ∧
      ∀ x1' x2' y', IsCAPFeasible I x1' x2' y' → capObj I x1' x2' y' ≤ capObj I x1 x2 y) := by rfl

/-- Equivalence characterization of `IsCAPOptimal`. -/
@[simp]
lemma isCAPOptimal_iff {I : CAPInstance} {x1 x2 y : Fin I.items.length → ℝ} :
    IsCAPOptimal I x1 x2 y ↔ IsCAPFeasible I x1 x2 y ∧
      ∀ x1' x2' y', IsCAPFeasible I x1' x2' y' → capObj I x1' x2' y' ≤ capObj I x1 x2 y := Iff.rfl

/-- Decision language of the two-group `CAP` problem: well-formed instances admitting a feasible
solution whose expected profit is at least `targetNum / targetDen`. -/
def capLanguage : Set CAPInstance :=
  {I | 0 < I.u01 ∧ 0 < I.u02 ∧ 0 < I.thetaDen ∧ 0 < I.targetDen ∧
    ∃ x1 x2 y, IsCAPFeasible I x1 x2 y ∧
      (I.targetNum : ℝ) / (I.targetDen : ℝ) ≤ capObj I x1 x2 y}

/-- Definitional unfolding of `capLanguage`. -/
lemma capLanguage_def :
    capLanguage = {I : CAPInstance | 0 < I.u01 ∧ 0 < I.u02 ∧ 0 < I.thetaDen ∧ 0 < I.targetDen ∧
      ∃ x1 x2 y, IsCAPFeasible I x1 x2 y ∧
        (I.targetNum : ℝ) / (I.targetDen : ℝ) ≤ capObj I x1 x2 y} := by rfl

/-- Membership characterization for `capLanguage`. -/
@[simp]
lemma mem_capLanguage_iff (I : CAPInstance) :
    I ∈ capLanguage ↔ 0 < I.u01 ∧ 0 < I.u02 ∧ 0 < I.thetaDen ∧ 0 < I.targetDen ∧
      ∃ x1 x2 y, IsCAPFeasible I x1 x2 y ∧
        (I.targetNum : ℝ) / (I.targetDen : ℝ) ≤ capObj I x1 x2 y := by rfl

/-- Canonical flattened natural-number list encoding `[u01, u02, thetaDen, targetNum, targetDen]`
followed by each item's 5-tuple `[u1, u2, r1, r2, thetaNum]`. -/
def capFlatList (I : CAPInstance) : List ℕ :=
  [I.u01, I.u02, I.thetaDen, I.targetNum, I.targetDen] ++
    I.items.flatMap (fun it ↦ [it.u1, it.u2, it.r1, it.r2, it.thetaNum])

/-- Definitional unfolding of `capFlatList`. -/
lemma capFlatList_def (I : CAPInstance) :
    capFlatList I = [I.u01, I.u02, I.thetaDen, I.targetNum, I.targetDen] ++
      I.items.flatMap (fun it ↦ [it.u1, it.u2, it.r1, it.r2, it.thetaNum]) := by rfl

private lemma length_flatMap_capItem (items : List CAPItem) :
    (items.flatMap (fun it ↦ [it.u1, it.u2, it.r1, it.r2, it.thetaNum])).length =
      5 * items.length := by
  induction items with
  | nil => rfl
  | cons _ _ ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega

/-- Length of `capFlatList I` is `5 + 5 * I.items.length`. -/
@[simp]
lemma length_capFlatList (I : CAPInstance) : (capFlatList I).length = 5 + 5 * I.items.length := by
  rw [capFlatList_def, List.length_append, length_flatMap_capItem I.items]; rfl

private lemma flatMap_capItem_injective :
    Function.Injective (List.flatMap fun it : CAPItem ↦
      [it.u1, it.u2, it.r1, it.r2, it.thetaNum]) := by
  intro l₁ l₂ h
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with | nil => rfl | cons _ _ => simp at h
  | cons _ _ ih => cases l₂ with
    | nil => simp at h
    | cons _ _ =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
      rcases h with ⟨h1, h2, h3, h4, h5, ht⟩
      exact congrArg₂ List.cons (CAPItem.ext h1 h2 h3 h4 h5) (ih ht)

/-- `capFlatList` is injective on `CAPInstance`. -/
theorem capFlatList_injective : Function.Injective capFlatList := by
  intro I₁ I₂ h
  simp only [capFlatList_def, List.cons_append, List.nil_append, List.cons.injEq] at h
  rcases h with ⟨h1, h2, h3, h4, h5, hit⟩
  exact CAPInstance.ext (flatMap_capItem_injective hit) h1 h2 h3 h4 h5

/-- Canonical prefix-free binary encoding of a `CAPInstance`. -/
def encodeCAP (I : CAPInstance) : List Bool := encodeBinaryNatList (capFlatList I)

/-- Definitional unfolding of `encodeCAP`. -/
lemma encodeCAP_def (I : CAPInstance) : encodeCAP I = encodeBinaryNatList (capFlatList I) := by rfl

/-- `encodeCAP` is injective on `CAPInstance`. -/
theorem encodeCAP_injective : Function.Injective encodeCAP := fun _ _ h ↦
  capFlatList_injective (encodeBinaryNatList_injective h)

/-! ### Section 2: Optimality Structure of Reduced `CAP` Instances (Cases 1–3) -/

private lemma group_term_flip_sub {n : ℕ} (u r x : Fin n → ℝ) (i' : Fin n) (c u0 : ℝ)
    (hr : ∀ i, r i = c) (hx : x i' = 0)
    (h1 : u0 + ∑ i ∈ Finset.univ.erase i', u i * x i ≠ 0)
    (h2 : u0 + (∑ i ∈ Finset.univ.erase i', u i * x i) + u i' ≠ 0) :
    (∑ i, u i * r i * Function.update x i' 1 i) / (u0 + ∑ i, u i * Function.update x i' 1 i) -
      (∑ i, u i * r i * x i) / (u0 + ∑ i, u i * x i) =
      (c * u i' * u0) / ((u0 + (∑ i ∈ Finset.univ.erase i', u i * x i) + u i') *
        (u0 + ∑ i ∈ Finset.univ.erase i', u i * x i)) := by
  have hnum (f : Fin n → ℝ) : ∑ i, u i * r i * f i = c * ∑ i, u i * f i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hr i]; ring
  have hupd : ∑ i, u i * Function.update x i' 1 i =
      (∑ i ∈ Finset.univ.erase i', u i * x i) + u i' := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i'), Function.update_self, mul_one, add_comm]
    exact congrArg (· + u i') <| Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have herase : ∑ i, u i * x i = ∑ i ∈ Finset.univ.erase i', u i * x i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i'), hx, mul_zero, zero_add]
  have h2' : u0 + ((∑ i ∈ Finset.univ.erase i', u i * x i) + u i') ≠ 0 := by rwa [← add_assoc]
  rw [hnum, hnum, hupd, herase]; field_simp [h1, h2, h2']; ring

private lemma frac_sum_mono {n : ℕ} {u0 : ℕ} (hu0 : 0 < u0) (u r x y : Fin n → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hu : ∀ i, 0 ≤ u i) (hr : ∀ i, r i = c) (hx : ∀ i, 0 ≤ x i)
    (hxy : ∀ i, x i ≤ y i) :
    (∑ i, u i * r i * x i) / ((u0 : ℝ) + ∑ i, u i * x i) ≤
      (∑ i, u i * r i * y i) / ((u0 : ℝ) + ∑ i, u i * y i) := by
  have hnum (f : Fin n → ℝ) : ∑ i, u i * r i * f i = c * ∑ i, u i * f i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hr i]; ring
  have hA : 0 ≤ ∑ i, u i * x i := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu i) (hx i)
  have hAB : ∑ i, u i * x i ≤ ∑ i, u i * y i :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hxy i) (hu i)
  have hu0' : (0 : ℝ) < (u0 : ℝ) := Nat.cast_pos.mpr hu0
  rw [hnum, hnum, mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith))
    hc

/-- Exact gain identity when changing `x1 i' = 0` to `1` while keeping `x2` and `y` fixed. -/
theorem capObj_flip_x1_eq (I : CAPInstance) (x1 x2 y : Fin I.items.length → ℝ)
    (i' : Fin I.items.length) (hr1 : ∀ i : Fin I.items.length, I.items[i].r1 = 1)
    (hx : x1 i' = 0)
    (h1 : (I.u01 : ℝ) + ∑ i ∈ Finset.univ.erase i', (I.items[i].u1 : ℝ) * x1 i ≠ 0)
    (h2 : (I.u01 : ℝ) + (∑ i ∈ Finset.univ.erase i', (I.items[i].u1 : ℝ) * x1 i) +
      (I.items[i'].u1 : ℝ) ≠ 0) :
    capObj I (Function.update x1 i' 1) x2 y - capObj I x1 x2 y =
      (1 / 2 : ℝ) * (((I.items[i'].u1 : ℝ) * (I.u01 : ℝ)) /
        (((I.u01 : ℝ) + (∑ i ∈ Finset.univ.erase i', (I.items[i].u1 : ℝ) * x1 i) +
          (I.items[i'].u1 : ℝ)) *
         ((I.u01 : ℝ) + ∑ i ∈ Finset.univ.erase i', (I.items[i].u1 : ℝ) * x1 i))) := by
  rw [capObj_def, capObj_def]
  have hs := group_term_flip_sub (fun i ↦ (I.items[i].u1 : ℝ)) (fun i ↦ (I.items[i].r1 : ℝ))
    x1 i' 1 (I.u01 : ℝ) (fun i ↦ by rw [hr1 i]; norm_num) hx h1 h2
  simp only [one_mul] at hs; linarith

/-- Flipping `x1 i' = 0` to `1` strictly increases `capObj` when `u01 > 0` and `u1_{i'} > 0`. -/
theorem capObj_flip_x1_strict_gt (I : CAPInstance) (x1 x2 y : Fin I.items.length → ℝ)
    (i' : Fin I.items.length) (hu01 : 0 < I.u01) (hu1 : 0 < I.items[i'].u1)
    (hr1 : ∀ i : Fin I.items.length, I.items[i].r1 = 1)
    (hx_nonneg : ∀ i, 0 ≤ x1 i) (hx : x1 i' = 0) :
    capObj I x1 x2 y < capObj I (Function.update x1 i' 1) x2 y := by
  set S₁ := ∑ i ∈ Finset.univ.erase i', (I.items[i].u1 : ℝ) * x1 i
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hx_nonneg i)
  have : (0 : ℝ) < I.u01 := Nat.cast_pos.mpr hu01
  have : (0 : ℝ) < I.items[i'].u1 := Nat.cast_pos.mpr hu1
  have heq := capObj_flip_x1_eq I x1 x2 y i' hr1 hx (by linarith) (by linarith)
  linarith [show 0 < (1 / 2 : ℝ) * (((I.items[i'].u1 : ℝ) * (I.u01 : ℝ)) /
      (((I.u01 : ℝ) + S₁ + (I.items[i'].u1 : ℝ)) * ((I.u01 : ℝ) + S₁))) by positivity]

/-- Exact gain identity when changing `x2 i' = 0` to `1` while keeping `x1` and `y` fixed. -/
theorem capObj_flip_x2_eq (I : CAPInstance) (x1 x2 y : Fin I.items.length → ℝ)
    (i' : Fin I.items.length) (hr2 : ∀ i : Fin I.items.length, I.items[i].r2 = 3)
    (hx : x2 i' = 0)
    (h1 : (I.u02 : ℝ) + ∑ i ∈ Finset.univ.erase i', (I.items[i].u2 : ℝ) * x2 i ≠ 0)
    (h2 : (I.u02 : ℝ) + (∑ i ∈ Finset.univ.erase i', (I.items[i].u2 : ℝ) * x2 i) +
      (I.items[i'].u2 : ℝ) ≠ 0) :
    capObj I x1 (Function.update x2 i' 1) y - capObj I x1 x2 y =
      (1 / 2 : ℝ) * ((3 * (I.items[i'].u2 : ℝ) * (I.u02 : ℝ)) /
        (((I.u02 : ℝ) + (∑ i ∈ Finset.univ.erase i', (I.items[i].u2 : ℝ) * x2 i) +
          (I.items[i'].u2 : ℝ)) *
         ((I.u02 : ℝ) + ∑ i ∈ Finset.univ.erase i', (I.items[i].u2 : ℝ) * x2 i))) := by
  rw [capObj_def, capObj_def]
  have hs := group_term_flip_sub (fun i ↦ (I.items[i].u2 : ℝ)) (fun i ↦ (I.items[i].r2 : ℝ))
    x2 i' 3 (I.u02 : ℝ) (fun i ↦ by rw [hr2 i]; norm_num) hx h1 h2
  linarith

/-- Flipping `x2 i' = 0` to `1` strictly increases `capObj` when `u02 > 0` and `u2_{i'} > 0`. -/
theorem capObj_flip_x2_strict_gt (I : CAPInstance) (x1 x2 y : Fin I.items.length → ℝ)
    (i' : Fin I.items.length) (hu02 : 0 < I.u02) (hu2 : 0 < I.items[i'].u2)
    (hr2 : ∀ i : Fin I.items.length, I.items[i].r2 = 3)
    (hx_nonneg : ∀ i, 0 ≤ x2 i) (hx : x2 i' = 0) :
    capObj I x1 x2 y < capObj I x1 (Function.update x2 i' 1) y := by
  set S₂ := ∑ i ∈ Finset.univ.erase i', (I.items[i].u2 : ℝ) * x2 i
  have hS₂ : 0 ≤ S₂ := Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hx_nonneg i)
  have : (0 : ℝ) < I.u02 := Nat.cast_pos.mpr hu02
  have : (0 : ℝ) < I.items[i'].u2 := Nat.cast_pos.mpr hu2
  have heq := capObj_flip_x2_eq I x1 x2 y i' hr2 hx (by linarith) (by linarith)
  linarith [show 0 < (1 / 2 : ℝ) * ((3 * (I.items[i'].u2 : ℝ) * (I.u02 : ℝ)) /
      (((I.u02 : ℝ) + S₂ + (I.items[i'].u2 : ℝ)) * ((I.u02 : ℝ) + S₂))) by positivity]

/-- Simultaneously flipping `x1 i' = 0` and `x2 i'' = 0` to `1` strictly increases `capObj`. -/
theorem capObj_flip_both_strict_gt (I : CAPInstance) (x1 x2 y : Fin I.items.length → ℝ)
    (i' i'' : Fin I.items.length) (hu01 : 0 < I.u01) (hu02 : 0 < I.u02)
    (hu1 : 0 < I.items[i'].u1) (hu2 : 0 < I.items[i''].u2)
    (hr1 : ∀ i : Fin I.items.length, I.items[i].r1 = 1)
    (hr2 : ∀ i : Fin I.items.length, I.items[i].r2 = 3)
    (hx1_nonneg : ∀ i, 0 ≤ x1 i) (hx2_nonneg : ∀ i, 0 ≤ x2 i)
    (hx1 : x1 i' = 0) (hx2 : x2 i'' = 0) :
    capObj I x1 x2 y < capObj I (Function.update x1 i' 1) (Function.update x2 i'' 1) y :=
  (capObj_flip_x1_strict_gt I x1 x2 y i' hu01 hu1 hr1 hx1_nonneg hx1).trans
    (capObj_flip_x2_strict_gt I (Function.update x1 i' 1) x2 y i'' hu02 hu2 hr2 hx2_nonneg hx2)

/-- At every optimal solution `(x1, x2, y)` of a positive reduced `CAP` instance with constant
revenues `r1 = 1` and `r2 = 3`, both group assortment vectors coincide with `y`. -/
theorem cap_optimal_eq_y (I : CAPInstance) (x1 x2 y : Fin I.items.length → ℝ)
    (hu01 : 0 < I.u01) (hu02 : 0 < I.u02)
    (hitems : ∀ i : Fin I.items.length,
      0 < I.items[i].u1 ∧ 0 < I.items[i].u2 ∧ I.items[i].r1 = 1 ∧ I.items[i].r2 = 3)
    (hopt : IsCAPOptimal I x1 x2 y) (i : Fin I.items.length) :
    x1 i = y i ∧ x2 i = y i := by
  obtain ⟨⟨hb1, hb2, hby, hle1, hle2⟩, hmax⟩ := hopt
  have hupd (x : Fin I.items.length → ℝ) (hb : ∀ j, IsBinary (x j)) (hle : ∀ j, x j ≤ y j)
      (hy1 : y i = 1) :
      (∀ j, IsBinary (Function.update x i 1 j)) ∧ (∀ j, Function.update x i 1 j ≤ y j) :=
    ⟨fun j ↦ if h : j = i then by subst h; simp [isBinary_iff] else by simpa [h] using hb j,
     fun j ↦ if h : j = i then by subst h; simp [hy1] else by simpa [h] using hle j⟩
  rcases hby i with hy0 | hy1
  · exact ⟨(le_antisymm (hy0 ▸ hle1 i) (hb1 i).nonneg).trans hy0.symm,
      (le_antisymm (hy0 ▸ hle2 i) (hb2 i).nonneg).trans hy0.symm⟩
  · refine ⟨?_, ?_⟩
    · rcases hb1 i with hx0 | hx1
      · obtain ⟨hb', hle'⟩ := hupd x1 hb1 hle1 hy1
        linarith [capObj_flip_x1_strict_gt I x1 x2 y i hu01 (hitems i).1
          (fun j ↦ (hitems j).2.2.1) (fun j ↦ (hb1 j).nonneg) hx0,
          hmax _ _ _ ⟨hb', hb2, hby, hle', hle2⟩]
      · exact hx1.trans hy1.symm
    · rcases hb2 i with hx0 | hx1
      · obtain ⟨hb', hle'⟩ := hupd x2 hb2 hle2 hy1
        linarith [capObj_flip_x2_strict_gt I x1 x2 y i hu02 (hitems i).2.1
          (fun j ↦ (hitems j).2.2.2) (fun j ↦ (hb2 j).nonneg) hx0,
          hmax _ _ _ ⟨hb1, hb', hby, hle1, hle'⟩]
      · exact hx1.trans hy1.symm

/-- For every feasible `(x1, x2, y)` of a `CAP` instance with `u01, u02 > 0`, `r1 = 1`, `r2 = 3`,
setting `x1 = x2 = y` weakly increases `capObj`. -/
theorem capObj_le_diag (I : CAPInstance) (x1 x2 y : Fin I.items.length → ℝ)
    (hu01 : 0 < I.u01) (hu02 : 0 < I.u02)
    (hr1 : ∀ i : Fin I.items.length, I.items[i].r1 = 1)
    (hr2 : ∀ i : Fin I.items.length, I.items[i].r2 = 3)
    (hfeas : IsCAPFeasible I x1 x2 y) :
    capObj I x1 x2 y ≤ capObj I y y y := by
  obtain ⟨hb1, hb2, _, hle1, hle2⟩ := hfeas
  rw [capObj_def, capObj_def]
  have h1 := frac_sum_mono hu01 (fun i ↦ (I.items[i].u1 : ℝ)) (fun i ↦ (I.items[i].r1 : ℝ)) x1 y 1
    (by norm_num) (fun _ ↦ Nat.cast_nonneg _) (fun i ↦ by rw [hr1 i]; norm_num)
    (fun i ↦ (hb1 i).nonneg) hle1
  have h2 := frac_sum_mono hu02 (fun i ↦ (I.items[i].u2 : ℝ)) (fun i ↦ (I.items[i].r2 : ℝ)) x2 y 3
    (by norm_num) (fun _ ↦ Nat.cast_nonneg _) (fun i ↦ by rw [hr2 i]; norm_num)
    (fun i ↦ (hb2 i).nonneg) hle2
  linarith

/-! ### Section 3: Univariate Objective `capReducedF`, Derivative, and Unique Maximizer -/

/-- Reduced univariate objective `F(z) = (1/2) z/(1+z) + (1/2) (6z)/(2+2z) - 2z/(C+1)^2`. -/
noncomputable def capReducedF (C z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z / (1 + z)) + (1 / 2 : ℝ) * ((6 * z) / (2 + 2 * z)) - (2 * z) / (C + 1) ^ 2

/-- Definitional unfolding of `capReducedF`. -/
lemma capReducedF_def (C z : ℝ) :
    capReducedF C z = (1 / 2 : ℝ) * (z / (1 + z)) +
      (1 / 2 : ℝ) * ((6 * z) / (2 + 2 * z)) - (2 * z) / (C + 1) ^ 2 := by rfl

/-- Exact derivative `F'(z) = 2 / (1 + z)^2 - 2 / (C + 1)^2` whenever `1 + z ≠ 0`. -/
theorem hasDerivAt_capReducedF (C z : ℝ) (hz : 1 + z ≠ 0) :
    HasDerivAt (capReducedF C) (2 / (1 + z) ^ 2 - 2 / (C + 1) ^ 2) z := by
  have hz2 : 2 + 2 * z ≠ 0 := fun h ↦ hz (by linarith)
  have hd1 := (hasDerivAt_id z).div ((hasDerivAt_const z (1 : ℝ)).add (hasDerivAt_id z)) hz
  have hd2 := ((hasDerivAt_id z).const_mul 6).div
    ((hasDerivAt_const z (2 : ℝ)).add ((hasDerivAt_id z).const_mul 2)) hz2
  have hd3 := ((hasDerivAt_id z).const_mul 2).div_const ((C + 1) ^ 2)
  refine (((hd1.const_mul (1 / 2 : ℝ)).add (hd2.const_mul (1 / 2 : ℝ))).sub hd3).congr_deriv ?_
  dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]; field_simp [hz, hz2]; ring

/-- `F'(z) > 0` for `0 ≤ z < C`. -/
theorem capReducedF_deriv_pos {C z : ℝ} (hz : 0 ≤ z) (hzC : z < C) :
    0 < 2 / (1 + z) ^ 2 - 2 / (C + 1) ^ 2 :=
  sub_pos.mpr <| div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos (by linarith)) (by nlinarith)

/-- `F'(z) < 0` for `0 ≤ C < z`. -/
theorem capReducedF_deriv_neg {C z : ℝ} (hC : 0 ≤ C) (hCz : C < z) :
    2 / (1 + z) ^ 2 - 2 / (C + 1) ^ 2 < 0 :=
  sub_neg.mpr <| div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos (by linarith)) (by nlinarith)

/-- Exact value `F(C) = 2 C^2 / (C + 1)^2` whenever `C + 1 ≠ 0`. -/
theorem capReducedF_at_C {C : ℝ} (hC : C + 1 ≠ 0) :
    capReducedF C C = (2 * C ^ 2) / (C + 1) ^ 2 := by
  rw [capReducedF_def]
  field_simp [hC, show 1 + C ≠ 0 from fun h ↦ hC (by linarith),
    show 2 + 2 * C ≠ 0 from fun h ↦ hC (by linarith)]; ring

/-- Exact sum-of-squares identity `F(C) - F(z) = 2 (z - C)^2 / ((1 + z) (C + 1)^2)`. -/
theorem capReducedF_sub_eq {C z : ℝ} (hC : C + 1 ≠ 0) (hz : 1 + z ≠ 0) :
    capReducedF C C - capReducedF C z = (2 * (z - C) ^ 2) / ((1 + z) * (C + 1) ^ 2) := by
  rw [capReducedF_def, capReducedF_def]
  field_simp [hC, hz, show 1 + C ≠ 0 from fun h ↦ hC (by linarith),
    show 2 + 2 * C ≠ 0 from fun h ↦ hC (by linarith),
    show 2 + 2 * z ≠ 0 from fun h ↦ hz (by linarith)]; ring

/-- Global upper bound `F(z) ≤ 2 C^2 / (C + 1)^2` for all `C ≥ 0` and `z ≥ 0`. -/
theorem capReducedF_le_at_C {C z : ℝ} (hC : 0 ≤ C) (hz : 0 ≤ z) :
    capReducedF C z ≤ (2 * C ^ 2) / (C + 1) ^ 2 := by
  have hC1 : (0 : ℝ) < C + 1 := by linarith
  have hz1 : (0 : ℝ) < 1 + z := by linarith
  have hsub := capReducedF_sub_eq hC1.ne' hz1.ne'
  rw [capReducedF_at_C hC1.ne'] at hsub
  linarith [show 0 ≤ (2 * (z - C) ^ 2) / ((1 + z) * (C + 1) ^ 2) by positivity]

/-- Unique maximizer characterization on `[0, ∞)`: `F(z) = 2 C^2 / (C + 1)^2` iff `z = C`. -/
theorem capReducedF_eq_at_C_iff {C z : ℝ} (hC : 0 ≤ C) (hz : 0 ≤ z) :
    capReducedF C z = (2 * C ^ 2) / (C + 1) ^ 2 ↔ z = C := by
  have hC1 : (0 : ℝ) < C + 1 := by linarith
  have hz1 : (0 : ℝ) < 1 + z := by linarith
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]; exact capReducedF_at_C hC1.ne'⟩
  have hsub := capReducedF_sub_eq hC1.ne' hz1.ne'
  rw [capReducedF_at_C hC1.ne', heq, sub_self] at hsub
  have : 2 * (z - C) ^ 2 = 0 := (div_eq_zero_iff.mp hsub.symm).resolve_right (by positivity)
  nlinarith

/-! ### Section 4: Reduction from `posPartitionLanguage`, Polytime, and Unconditional NP-Hardness -/

/-- Fixed canonical no-instance of `CAP` returned for malformed `Partition` inputs. -/
def noWitnessCAP : CAPInstance :=
  { items := [], u01 := 1, u02 := 2, thetaDen := 1, targetNum := 1, targetDen := 1 }

/-- Definitional unfolding of `noWitnessCAP`. -/
lemma noWitnessCAP_def : noWitnessCAP =
    { items := [], u01 := 1, u02 := 2, thetaDen := 1, targetNum := 1, targetDen := 1 } := by rfl

/-- `noWitnessCAP` does not belong to `capLanguage`. -/
theorem noWitnessCAP_not_mem : noWitnessCAP ∉ capLanguage := by
  rw [mem_capLanguage_iff, noWitnessCAP_def]
  rintro ⟨_, _, _, _, x1, x2, y, _, hle⟩
  simp only [capObj_def, List.length_nil, Finset.univ_eq_empty, Finset.sum_empty] at hle
  norm_num at hle

private def partitionCAPCore (ds : List ℕ) : CAPInstance :=
  let C := ds.sum / 2; let den := (C + 1) * (C + 1)
  { items := ds.map fun c ↦ { u1 := c, u2 := 2 * c, r1 := 1, r2 := 3, thetaNum := 2 * c }
    u01 := 1, u02 := 2, thetaDen := den, targetNum := 2 * C * C, targetDen := den }

/-- Karp reduction mapping a `Partition` list `ds` to a two-group `CAP` instance with
`r1 = 1`, `r2 = 3`, `u01 = 1`, `u02 = 2`, `u_{i1} = c_i`, `u_{i2} = 2 c_i`,
`θ_i = 2 c_i / (C + 1)^2`, and target profit `K = 2 C^2 / (C + 1)^2` where `C = ds.sum / 2`. -/
def partitionToCAP (ds : List ℕ) : CAPInstance :=
  if 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 then
    let C := ds.sum / 2; let den := (C + 1) * (C + 1)
    { items := ds.map fun c ↦ { u1 := c, u2 := 2 * c, r1 := 1, r2 := 3, thetaNum := 2 * c }
      u01 := 1, u02 := 2, thetaDen := den, targetNum := 2 * C * C, targetDen := den }
  else noWitnessCAP

/-- Definitional unfolding of `partitionToCAP`. -/
lemma partitionToCAP_def (ds : List ℕ) :
    partitionToCAP ds =
      if 2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 then
        let C := ds.sum / 2; let den := (C + 1) * (C + 1)
        { items := ds.map fun c ↦ { u1 := c, u2 := 2 * c, r1 := 1, r2 := 3, thetaNum := 2 * c }
          u01 := 1, u02 := 2, thetaDen := den, targetNum := 2 * C * C, targetDen := den }
      else noWitnessCAP := by rfl

private lemma maskedSum_eq_fin_sum_real (ds : List ℕ) (mask : List Bool)
    (hlen : mask.length = ds.length) :
    (maskedSum ds mask true : ℝ) =
      ∑ i : Fin ds.length, (ds[i] : ℝ) * (if mask.getD i.1 false = true then 1 else 0) := by
  induction ds generalizing mask with
  | nil => simp
  | cons d ds ih =>
    cases mask with
    | nil => simp at hlen
    | cons b bs =>
      have hs : (∑ i : Fin (d :: ds).length,
          ((d :: ds)[i] : ℝ) * (if (b :: bs).getD i.1 false = true then 1 else 0)) =
          ((d : ℝ) * (if b = true then 1 else 0)) +
            ∑ i : Fin ds.length, (ds[i] : ℝ) * (if bs.getD i.1 false = true then 1 else 0) :=
        Fin.sum_univ_succ (n := ds.length) fun i : Fin (ds.length + 1) ↦
          ((d :: ds)[i] : ℝ) * (if (b :: bs).getD i.1 false = true then 1 else 0)
      rw [maskedSum_cons, Nat.cast_add, hs, ih bs (by simpa using hlen)]
      cases b <;> simp

private lemma sum_fin_cast {m n : ℕ} (h : m = n) (f : Fin m → ℝ) (g : Fin n → ℝ)
    (hfg : ∀ i : Fin m, f i = g ⟨i.1, h ▸ i.2⟩) : ∑ i : Fin m, f i = ∑ j : Fin n, g j := by
  subst h; exact Finset.sum_congr rfl fun i _ ↦ hfg i

private lemma partitionCAPCore_item_getElem (ds : List ℕ)
    (i : Fin (partitionCAPCore ds).items.length) :
    (partitionCAPCore ds).items[i] =
      let c := ds[i.1]'(by simpa [partitionCAPCore] using i.2)
      { u1 := c, u2 := 2 * c, r1 := 1, r2 := 3, thetaNum := 2 * c } := by
  rw [Fin.getElem_fin]; simp [partitionCAPCore, List.getElem_map]

private lemma capObj_diag_eq_reducedF (ds : List ℕ)
    (y : Fin (partitionCAPCore ds).items.length → ℝ) :
    capObj (partitionCAPCore ds) y y y =
      capReducedF ((ds.sum / 2 : ℕ) : ℝ)
        (∑ i : Fin (partitionCAPCore ds).items.length,
          ((partitionCAPCore ds).items[i].u1 : ℝ) * y i) := by
  have hden : ((partitionCAPCore ds).thetaDen : ℝ) = (((ds.sum / 2 : ℕ) : ℝ) + 1) ^ 2 := by
    simp only [partitionCAPCore]; push_cast; ring
  rw [capObj_def, capReducedF_def,
    show ((partitionCAPCore ds).u01 : ℝ) = 1 by simp [partitionCAPCore],
    show ((partitionCAPCore ds).u02 : ℝ) = 2 by simp [partitionCAPCore], hden]
  have hr (i : Fin (partitionCAPCore ds).items.length) :
      ((partitionCAPCore ds).items[i].r1 : ℝ) = 1 ∧
      ((partitionCAPCore ds).items[i].u2 : ℝ) = 2 * ((partitionCAPCore ds).items[i].u1 : ℝ) ∧
      ((partitionCAPCore ds).items[i].r2 : ℝ) = 3 ∧
      ((partitionCAPCore ds).items[i].thetaNum : ℝ) =
        2 * ((partitionCAPCore ds).items[i].u1 : ℝ) := by
    rw [partitionCAPCore_item_getElem]; push_cast
    exact ⟨by norm_num, by ring, by norm_num, by ring⟩
  simp only [fun i ↦ (hr i).1, fun i ↦ (hr i).2.1, fun i ↦ (hr i).2.2.1, fun i ↦ (hr i).2.2.2,
    mul_one]
  simp only [show ∀ a b : ℝ, 2 * a * 3 * b = 6 * (a * b) by intros; ring]
  simp only [show ∀ a b : ℝ, 2 * a * b = 2 * (a * b) by intros; ring,
    show ∀ a b c : ℝ, 2 * a / c * b = 2 * (a * b) / c by intros; ring,
    ← Finset.mul_sum, ← Finset.sum_div]

/-- Soundness and completeness of `partitionToCAP`: `partitionToCAP ds ∈ capLanguage` if and only
if `ds ∈ posPartitionLanguage`. -/
theorem partitionToCAP_mem_iff (ds : List ℕ) :
    partitionToCAP ds ∈ capLanguage ↔ ds ∈ posPartitionLanguage := by
  rw [partitionToCAP_def, mem_posPartitionLanguage_iff, mem_partitionLanguage_iff]
  split_ifs with hcond
  · obtain ⟨h2, hpos, heven⟩ := hcond
    change partitionCAPCore ds ∈ capLanguage ↔ _
    set I := partitionCAPCore ds; set C := ds.sum / 2
    rw [mem_capLanguage_iff]
    have hK : (I.targetNum : ℝ) / (I.targetDen : ℝ) = (2 * (C : ℝ) ^ 2) / ((C : ℝ) + 1) ^ 2 := by
      simp only [I, partitionCAPCore, C]; push_cast; ring
    have hlen : I.items.length = ds.length := List.length_map _
    constructor
    · rintro ⟨_, _, _, _, x1, x2, y, hfeas, hle⟩
      have hdiag := capObj_le_diag I x1 x2 y (by simp [I, partitionCAPCore])
        (by simp [I, partitionCAPCore])
        (fun i ↦ by dsimp only [I]; rw [partitionCAPCore_item_getElem])
        (fun i ↦ by dsimp only [I]; rw [partitionCAPCore_item_getElem]) hfeas
      set z : ℝ := ∑ i : Fin I.items.length, (I.items[i].u1 : ℝ) * y i
      have hz_nn : 0 ≤ z :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hfeas.2.2.1 i).nonneg
      have hzC : z = (C : ℝ) := (capReducedF_eq_at_C_iff (Nat.cast_nonneg C) hz_nn).mp <| by
        linarith [capObj_diag_eq_reducedF ds y, capReducedF_le_at_C (Nat.cast_nonneg C) hz_nn]
      let mask : List Bool :=
        (List.finRange ds.length).map fun i ↦ decide (y ⟨i.1, hlen.symm ▸ i.2⟩ = 1)
      have hmlen : mask.length = ds.length := by simp [mask]
      have hms : (maskedSum ds mask true : ℝ) = z := by
        rw [maskedSum_eq_fin_sum_real ds mask hmlen]
        refine sum_fin_cast hlen.symm _ _ fun i ↦ ?_
        let j : Fin I.items.length := ⟨i.1, hlen.symm ▸ i.2⟩
        rw [show (I.items[j].u1 : ℝ) = (ds[i] : ℝ) by
              dsimp only [I]; rw [partitionCAPCore_item_getElem]; rfl,
          show mask.getD i.1 false = decide (y j = 1) by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [mask])];
              simp [mask, j]]
        rcases hfeas.2.2.1 j with h | h <;> simp [h, j]
      have : maskedSum ds mask true = C := by exact_mod_cast hms.trans hzC
      have := maskedSum_true_add_false ds mask hmlen
      exact ⟨h2, hpos, mask, hmlen, by omega⟩
    · rintro ⟨_, _, mask, hmlen, heq⟩
      have := maskedSum_true_add_false ds mask hmlen
      have htrue_nat : maskedSum ds mask true = C := by omega
      let y : Fin I.items.length → ℝ := fun i ↦ if mask.getD i.1 false = true then 1 else 0
      have hby : ∀ i, IsBinary (y i) := fun i ↦ by dsimp only [y]; split_ifs <;> simp [isBinary_iff]
      have hz : ∑ i : Fin I.items.length, (I.items[i].u1 : ℝ) * y i = (C : ℝ) := by
        have hms := maskedSum_eq_fin_sum_real ds mask hmlen
        rw [htrue_nat] at hms; rw [hms]
        refine sum_fin_cast hlen _ _ fun j ↦ ?_
        dsimp only [y]
        rw [show (I.items[j].u1 : ℝ) = (ds[j.1]'(hlen ▸ j.2) : ℝ) by
              dsimp only [I]; rw [partitionCAPCore_item_getElem]]
        split_ifs <;> simp
      refine ⟨by simp [I, partitionCAPCore], by simp [I, partitionCAPCore],
        by simp [I, partitionCAPCore], by simp [I, partitionCAPCore],
        y, y, y, ⟨hby, hby, hby, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩, ?_⟩
      rw [hK, capObj_diag_eq_reducedF ds y, hz, capReducedF_at_C (by positivity)]
  · refine ⟨fun h ↦ (noWitnessCAP_not_mem h).elim, fun ⟨h2, hpos, mask, hmlen, heq⟩ ↦ ?_⟩
    have := maskedSum_true_add_false ds mask hmlen
    exact (hcond ⟨h2, hpos, by omega⟩).elim

private lemma range_map_five (ds : List ℕ) :
    (List.range (5 * ds.length)).map (fun k ↦
      let c := ds.getD (k / 5) 0; let r := k % 5
      if r = 0 then c else if r = 1 then 2 * c else if r = 2 then 1
      else if r = 3 then 3 else 2 * c) =
    ds.flatMap (fun c ↦ [c, 2 * c, 1, 3, 2 * c]) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm, List.range_add, List.map_append,
      List.map_map, List.flatMap_cons]
    congr 1
    simpa [Function.comp_def, show ∀ k, (5 + k) / 5 = k / 5 + 1 by omega,
      show ∀ k, (5 + k) % 5 = k % 5 by omega] using ih

section LocalPolyCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pbmul {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_binary
end LocalPolyCombinators

/-- `partitionToCAP` is computable in polynomial time from `encodeBinaryNatList` to `encodeCAP`. -/
theorem computableInPolyTime_partitionToCAP :
    ComputableInPolyTime encodeBinaryNatList encodeCAP partitionToCAP := by
  have hLen2 : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun ds ↦ decide (2 ≤ ds.length)) :=
    ((pconst 2).prodMk computableInPolyTime_length_binaryNatList).comp computableInPolyTime_le_unary
  have hPos : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun ds ↦ (List.range ds.length).all fun j ↦ decide (1 ≤ ds.getD j 0)) :=
    computableInPolyTime_length_binaryNatList.forall_lt
      (((pconst 1).prodMk computableInPolyTime_getD_binaryNatList).comp
        computableInPolyTime_le_binary)
  have hEven : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun ds ↦ !(decide (ds.sum % 2 = 1))) :=
    (computableInPolyTime_sum_binaryNatList.comp computableInPolyTime_modTwo_binary).not
  have hCondIff : ∀ ds : List ℕ,
      (decide (2 ≤ ds.length) && ((List.range ds.length).all fun j ↦ decide (1 ≤ ds.getD j 0)) &&
        !(decide (ds.sum % 2 = 1))) = true ↔
      2 ≤ ds.length ∧ (∀ d ∈ ds, 1 ≤ d) ∧ ds.sum % 2 = 0 := fun ds ↦ by
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.not_eq_true', decide_eq_false_iff_not]
    have hposIff : (∀ j < ds.length, 1 ≤ ds.getD j 0) ↔ ∀ d ∈ ds, 1 ≤ d :=
      ⟨fun h d hd ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using h j hj,
       fun h j hj ↦ by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using
          h _ (List.getElem_mem hj)⟩
    rw [hposIff, show (¬ds.sum % 2 = 1 ↔ ds.sum % 2 = 0) by omega, and_assoc]
  have hHalf : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat (fun ds ↦ ds.sum / 2) :=
    computableInPolyTime_sum_binaryNatList.comp computableInPolyTime_divTwo_binary
  have hC1 : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat (fun ds ↦ ds.sum / 2 + 1) :=
    (hHalf.prodMk (pconst 1)).comp computableInPolyTime_add_binary
  have hDen := pbmul hC1 hC1
  have hTarget := pbmul (pbmul (pconst 2) hHalf) hHalf
  have hThenLen : ComputableInPolyTime encodeBinaryNatList unaryUnit (fun ds ↦ 5 + 5 * ds.length) :=
    ((pconst 5).prodMk (((pconst 5).prodMk computableInPolyTime_length_binaryNatList).comp
      computableInPolyTime_mul_unary)).comp computableInPolyTime_add_unary
  let body : List ℕ × ℕ → ℕ := fun q ↦
    let c := q.1.getD ((q.2 - 5) / 5) 0; let r := (q.2 - 5) % 5
    if r = 0 then c else if r = 1 then 2 * c else if r = 2 then 1 else if r = 3 then 3 else 2 * c
  let elem : List ℕ × ℕ → ℕ := fun q ↦
    if q.2 = 0 then 1 else if q.2 = 1 then 2
    else if q.2 = 2 then (q.1.sum / 2 + 1) * (q.1.sum / 2 + 1)
    else if q.2 = 3 then 2 * (q.1.sum / 2) * (q.1.sum / 2)
    else if q.2 = 4 then (q.1.sum / 2 + 1) * (q.1.sum / 2 + 1) else body q
  have hSub5 : ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) unaryUnit
      (fun q ↦ q.2 - 5) := (psnd.prodMk (pconst 5)).comp computableInPolyTime_sub_unary
  have hC : ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) encodeBinaryNat
      (fun q ↦ q.1.getD ((q.2 - 5) / 5) 0) :=
    (pfst.prodMk ((hSub5.prodMk (pconst 5)).comp computableInPolyTime_div_unary)).comp
      computableInPolyTime_getD_binaryNatList
  have h2C := pbmul (pconst 2) hC
  have hR : ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) unaryUnit
      (fun q ↦ (q.2 - 5) % 5) := (hSub5.prodMk (pconst 5)).comp computableInPolyTime_mod_unary
  have hBody : ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) encodeBinaryNat
      body :=
    (ComputableInPolyTime.ite (peq hR (pconst 0)) hC
      (ComputableInPolyTime.ite (peq hR (pconst 1)) h2C
        (ComputableInPolyTime.ite (peq hR (pconst 2)) (pconst 1)
          (ComputableInPolyTime.ite (peq hR (pconst 3)) (pconst 3) h2C)))).of_eq fun _ ↦ by
      dsimp only [body]; simp only [decide_eq_true_eq]
  have hElem : ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) encodeBinaryNat
      elem :=
    (ComputableInPolyTime.ite (peq psnd (pconst 0)) (pconst 1)
      (ComputableInPolyTime.ite (peq psnd (pconst 1)) (pconst 2)
        (ComputableInPolyTime.ite (peq psnd (pconst 2)) (pfst.comp hDen)
          (ComputableInPolyTime.ite (peq psnd (pconst 3)) (pfst.comp hTarget)
            (ComputableInPolyTime.ite (peq psnd (pconst 4)) (pfst.comp hDen) hBody))))).of_eq
      fun _ ↦ by dsimp only [elem, Function.comp_apply]; simp only [decide_eq_true_eq]
  have hThenEq : ∀ ds, (List.range (5 + 5 * ds.length)).map (fun i ↦ elem (ds, i)) =
      capFlatList (partitionCAPCore ds) := fun ds ↦ by
    rw [List.range_add, List.map_append, List.map_map, capFlatList_def]
    congr 1
    rw [partitionCAPCore, List.flatMap_map]
    simpa [elem, body, Function.comp_def, show ∀ k, 5 + k ≠ 0 by omega,
      show ∀ k, 5 + k ≠ 1 by omega, show ∀ k, 5 + k ≠ 2 by omega, show ∀ k, 5 + k ≠ 3 by omega,
      show ∀ k, 5 + k ≠ 4 by omega] using range_map_five ds
  have hFlat : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList
      (fun ds ↦ capFlatList (partitionToCAP ds)) := by
    refine (ComputableInPolyTime.ite ((hLen2.and hPos).and hEven)
      ((hThenLen.build_binaryNatList hElem).of_eq hThenEq)
      (pconst (capFlatList noWitnessCAP))).of_eq fun ds ↦ ?_
    rw [partitionToCAP_def]
    split_ifs with hct hc hc <;> first
      | rfl | exact absurd ((hCondIff ds).mp hct) hc | exact absurd ((hCondIff ds).mpr hc) hct
  rcases computableInPolyTime_iff.mp hFlat with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun ds ↦ M.outputsFun ds }⟩

/-- Polynomial-time many-one reduction from `posPartitionLanguage` to `capLanguage`. -/
theorem polyTimeManyOneReducible_posPartition_cap :
    PolyTimeManyOneReducible encodeBinaryNatList encodeCAP posPartitionLanguage capLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨partitionToCAP, computableInPolyTime_partitionToCAP,
     fun ds ↦ (partitionToCAP_mem_iff ds).symm⟩

/-- Unconditional $\mathrm{NP}$-hardness of the reduced two-group assortment problem
`capLanguage` under the canonical prefix-free binary encoding `encodeCAP`. -/
theorem prop1_capLanguage_isNPHard : IsNPHard encodeCAP capLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_posPartition.trans
      polyTimeManyOneReducible_posPartition_cap)

/-- Concrete yes-instance witness: `partitionToCAP [5, 5, 2, 2]` belongs to `capLanguage`. -/
theorem partitionToCAP_witness_5522_mem : partitionToCAP [5, 5, 2, 2] ∈ capLanguage :=
  (partitionToCAP_mem_iff [5, 5, 2, 2]).mpr partition_witness_5522.2.2.1

/-- Concrete no-instance witness: `partitionToCAP [4, 3, 3]` does not belong to `capLanguage`. -/
theorem partitionToCAP_witness_433_not_mem : partitionToCAP [4, 3, 3] ∉ capLanguage := by
  rw [partitionToCAP_mem_iff, mem_posPartitionLanguage_iff]
  exact fun h ↦ partition_witness_433.2.2.1 h.2.2

/-- Non-vacuity: `capLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_capLanguage :
    ∃ I₁ I₂ : CAPInstance, I₁ ∈ capLanguage ∧ I₂ ∉ capLanguage :=
  ⟨partitionToCAP [5, 5, 2, 2], partitionToCAP [4, 3, 3],
    partitionToCAP_witness_5522_mem, partitionToCAP_witness_433_not_mem⟩

/-! ### Section 5: Appendix C Discrepancy Counterexamples -/

/-- Discrepancy witness: for every `C > 0`, the printed target `(2 C^2 - 2 C) / (C + 1)^2` is
strictly smaller than the true maximum `capReducedF C C = 2 C^2 / (C + 1)^2`. -/
theorem erratum_paper_target_ne_capReducedF {C : ℝ} (hC : 0 < C) :
    (2 * C ^ 2 - 2 * C) / (C + 1) ^ 2 < capReducedF C C := by
  have hC1 : (0 : ℝ) < C + 1 := by linarith
  rw [capReducedF_at_C hC1.ne']
  exact div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hC1)

/-- Discrepancy witness on `[4, 3, 3]` (`C = 5`): selecting `z = 4` strictly exceeds the printed
target `(2 * 5^2 - 2 * 5) / (5 + 1)^2 = 10/9`, admitting a `Partition` no-instance. -/
theorem erratum_paper_target_false_positive_433 :
    (2 * (5 : ℝ) ^ 2 - 2 * 5) / (5 + 1) ^ 2 < capReducedF 5 4 := by
  rw [capReducedF_def]; norm_num

/-- Discrepancy witness: with the printed inverted advertising cost `θ_i = ((C + 1)^2 / 2) c_i`,
every nonempty assortment (`z > 0`) has strictly negative objective whenever `C ≥ 1`. -/
theorem erratum_inverted_theta_neg {C z : ℝ} (hC : 1 ≤ C) (hz : 0 < z) :
    (1 / 2 : ℝ) * (z / (1 + z)) + (1 / 2 : ℝ) * ((6 * z) / (2 + 2 * z)) -
      ((C + 1) ^ 2 / 2) * z < 0 := by
  have h1 : 0 < 1 + z := by linarith
  rw [show (1 / 2 : ℝ) * (z / (1 + z)) + (1 / 2 : ℝ) * ((6 * z) / (2 + 2 * z)) =
      (2 * z) / (1 + z) by field_simp [h1.ne', show (2 + 2 * z : ℝ) ≠ 0 by linarith]; ring]
  have : (2 * z) / (1 + z) < 2 * z := (div_lt_iff₀ h1).mpr (by nlinarith)
  nlinarith [sq_nonneg (C - 1)]

end Papers.arxiv_2501_18203
