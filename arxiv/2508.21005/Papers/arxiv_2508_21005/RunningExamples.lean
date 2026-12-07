module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyam Tyagi, Ganesh Murugesan, "Measuring
   Ransomware Lateral Movement Susceptibility via Privilege-Weighted Adjacency Matrix
   Exponentiation", arXiv:2508.21005 (v2), https://arxiv.org/abs/2508.21005v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2508_21005.BooleanReachability
public import Papers.arxiv_2508_21005.BoundsAndLifting
public import Papers.arxiv_2508_21005.ProbabilisticModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Worked Examples, Lifted Example, and Service-Class Contrast (`arXiv:2508.21005v2`)

Formalizes the concrete worked examples, lifted running example, and service-class comparisons
from Tyagi and Murugesan (`arXiv:2508.21005v2`) under standard Lean axioms.

## Main declarations

- **Base 4-node DAG example**: `ExampleService`, `examplePivotRate`, `exampleEdgeServices`,
  `exampleBaseWeight`, exact matrices `exampleBase_probReach_one`, `exampleBase_probPower_two`,
  `exampleBase_probReach_two`, `exampleBase_probPower_three`, `exampleBase_probReach_three`,
  rounding certificates, stabilization at `K = 3`, `exampleBase_lms_two`, `exampleBase_bre_two`,
  and `exampleBase_utility_asymmetry`.
- **Lifted 4-node example**: `exampleNodeServices`, `exampleLiftedEquiv`, exact lifted and
  collapsed matrices (`exampleLifted_weight_entries` through `exampleLifted_nodeReach_two`),
  3-hop growth, stabilization at `K = 3`, `exampleLifted_lms_two`, and `exampleLifted_bre_two`.
- **Service-class contrast**: `lms_liftedNodeReach_lt_of_rate_or_adj`,
  `bre_liftedNodeReach_lt_of_rate_or_adj`, `epicCacheDigraph`, `rdpDigraph`, and
  `fieldExample_serviceClass_contrast`.

## Source correspondence

- `\label{eq:pivot-potential}`, `\label{fig:step2-W}` (Section 3.3);
- `\label{fig:prob-P1}`, `\label{fig:prob-P2}` (Section 4.1);
- `\label{subsec:lms-metric}`, `\label{subsec:bre-metric}` (Sections 5.1–5.2);
- `\label{fig:step1-A-2}`–`\label{fig:P2-node}` (Section 6.7);
- `\label{subsec:utility}` and `\label{subsec:field-example}` (Sections 7.1–7.2).

## Formalization Notes

- The source prints intermediate entries rounded to two decimal places (`0.67`, `0.75`, `0.85`,
  `LMS_2 ≈ 0.35`, `BRE_2 ≈ 51.06%`) and states `P_2` as the running example without computing
  `K = 3`; this module proves both exact rational values and explicit rounding bounds, plus
  strict 3-hop growth from `K = 2` to `K = 3` (`exampleBase_probReach_two_lt_three`,
  `exampleLifted_nodeReach_two_lt_three`).
-/

public section

namespace Papers.arxiv_2508_21005

open scoped BigOperators

private theorem mul_mem_unitInterval_local (a : ℝ) (ha : a ∈ unitInterval) (b : ℝ)
    (hb : b ∈ unitInterval) : a * b ∈ unitInterval :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_mul_of_nonneg_right ha.2 hb.1).trans ((one_mul b).symm ▸ hb.2)⟩

private theorem mul_mono_unitInterval_local (a₁ a₂ b₁ b₂ : ℝ) (ha₁ : a₁ ∈ unitInterval)
    (_ha₂ : a₂ ∈ unitInterval) (hb₁ : b₁ ∈ unitInterval) (_hb₂ : b₂ ∈ unitInterval)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : a₁ * b₁ ≤ a₂ * b₂ :=
  mul_le_mul ha hb hb₁.1 (ha₁.1.trans ha)

private theorem fin4_cases (u : Fin 4) : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by fin_cases u <;> simp

private theorem fin5_cases (r : Fin 5) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
  fin_cases r <;> simp

/-! ### Part 1: Services, Rates, and Base Worked Example -/

section BaseExample

/-- Example network services used in the base and lifted lateral-movement graphs. -/
inductive ExampleService | ssh | mssql deriving DecidableEq

/-- Finite type instance for `ExampleService`. -/
instance instFintypeExampleService : Fintype ExampleService where
  elems := {.ssh, .mssql}
  complete s := by cases s <;> simp

/-- Cardinality of `ExampleService`. -/
@[simp] theorem exampleService_card : Fintype.card ExampleService = 2 :=
  Finset.card_pair (by decide)

/-- Pivot success rates for `ExampleService`. -/
noncomputable def examplePivotRate : ExampleService → ℝ | .ssh => 4 / 5 | .mssql => 3 / 10

/-- Definitional unfolding of `examplePivotRate`. -/
theorem examplePivotRate_def :
    examplePivotRate = fun s ↦ match s with | .ssh => 4 / 5 | .mssql => 3 / 10 := by rfl

/-- Pivot success rate of `ssh`. -/
@[simp] theorem examplePivotRate_ssh : examplePivotRate .ssh = 4 / 5 := by rfl

/-- Pivot success rate of `mssql`. -/
@[simp] theorem examplePivotRate_mssql : examplePivotRate .mssql = 3 / 10 := by rfl

/-- Every service pivot rate lies in `[0, 1]`. -/
theorem examplePivotRate_mem_unitInterval (s : ExampleService) :
    examplePivotRate s ∈ unitInterval := by cases s <;> constructor <;> norm_num

/-- Every service pivot rate is strictly less than `1`. -/
theorem examplePivotRate_lt_one (s : ExampleService) : examplePivotRate s < 1 := by
  cases s <;> norm_num

/-- Edge enabling-service sets on the 4-vertex DAG. -/
def exampleEdgeServices (i j : Fin 4) : Finset ExampleService :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then {.ssh}
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then {.mssql} else ∅

/-- Definitional unfolding of `exampleEdgeServices`. -/
theorem exampleEdgeServices_def :
    exampleEdgeServices = fun i j : Fin 4 ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then {.ssh}
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then {.mssql} else ∅ := by rfl

/-- Nonempty edge service sets in `exampleEdgeServices` correspond to arcs of `exampleDigraph`. -/
theorem exampleEdgeServices_adj (i j : Fin 4) (h : (exampleEdgeServices i j).Nonempty) :
    exampleDigraph.Adj i j := by
  rw [exampleEdgeServices_def] at h; rw [exampleDigraph_adj]
  fin_cases i <;> fin_cases j <;> simp at h ⊢

/-- Base pivot-potential matrix `W` obtained from `exampleEdgeServices` and `examplePivotRate`. -/
noncomputable def exampleBaseWeight : Matrix (Fin 4) (Fin 4) ℝ :=
  pivotPotential exampleEdgeServices examplePivotRate

/-- Definitional unfolding of `exampleBaseWeight`. -/
theorem exampleBaseWeight_def :
    exampleBaseWeight = pivotPotential exampleEdgeServices examplePivotRate := by rfl

/-- Entrywise evaluation of `exampleBaseWeight`. -/
@[simp] theorem exampleBaseWeight_apply (i j : Fin 4) :
    exampleBaseWeight i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then (4 / 5 : ℝ)
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then (3 / 10 : ℝ) else 0 := by
  rw [exampleBaseWeight_def, pivotPotential_apply, exampleEdgeServices_def]
  fin_cases i <;> fin_cases j <;> simp [probUnionFinset_apply]

/-- Every entry of `exampleBaseWeight` lies in `[0, 1]`. -/
theorem exampleBaseWeight_mem_unitInterval (i j : Fin 4) :
    exampleBaseWeight i j ∈ unitInterval :=
  pivotPotential_mem_unitInterval exampleEdgeServices examplePivotRate_mem_unitInterval i j

/-- `exampleBaseWeight` is entrywise bounded above by the adjacency matrix of `exampleDigraph`. -/
theorem exampleBaseWeight_le_adjMatrix (i j : Fin 4) :
    exampleBaseWeight i j ≤ exampleDigraph.adjMatrix ℝ i j :=
  pivotPotential_le_adjMatrix exampleDigraph exampleEdgeServices exampleEdgeServices_adj
    examplePivotRate_mem_unitInterval i j

private theorem probUnion_Fin4 (f : Fin 4 → ℝ) :
    probUnionFinset Finset.univ f = 1 - (1 - f 0) * (1 - f 1) * (1 - f 2) * (1 - f 3) := by
  rw [probUnionFinset_apply, Fin.prod_univ_four]

/-- Exact 1-hop compromise probability matrix `P_1 = I ⊕ W` on the 4-node DAG. -/
theorem exampleBase_probReach_one :
    probReach exampleBaseWeight (· * ·) 1 = Matrix.of fun i j : Fin 4 ↦
      if i = j then (1 : ℝ)
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 4 / 5
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then 3 / 10 else 0 := by
  ext i j; rw [probReach_one, probMatUnion_apply, probUnion_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Exact 2-hop composition power `W_2 = W ⊗ W` on the 4-node DAG. -/
theorem exampleBase_probPower_two :
    probPower exampleBaseWeight (· * ·) 2 = Matrix.of fun i j : Fin 4 ↦
      if i = 0 ∧ j = 2 then (16 / 25 : ℝ) else if i = 0 ∧ j = 3 then 1681 / 2500
      else if i = 1 ∧ j = 3 then 6 / 25 else 0 := by
  ext i j; rw [probPower_succ _ _ (by norm_num), probPower_one, probMatMul_apply, probUnion_Fin4]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Two-decimal rounding certificate for `(W_2)_{0,3}`. -/
theorem exampleBase_probPower_two_approx :
    |probPower exampleBaseWeight (· * ·) 2 0 3 - 67 / 100| = 24 / 10000 ∧
      |probPower exampleBaseWeight (· * ·) 2 0 3 - 67 / 100| < 5 / 1000 := by
  rw [exampleBase_probPower_two]; simp only [Matrix.of_apply]; constructor <;> norm_num

/-- Exact cumulative 2-hop compromise probability matrix `P_2 = P_1 ⊕ W_2` on the 4-node DAG. -/
theorem exampleBase_probReach_two :
    probReach exampleBaseWeight (· * ·) 2 = Matrix.of fun i j : Fin 4 ↦
      if i = j then (1 : ℝ)
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 4 / 5
      else if i = 0 ∧ j = 2 then 187 / 250 else if i = 0 ∧ j = 3 then 1681 / 2500
      else if i = 1 ∧ j = 3 then 106 / 125 else if i = 2 ∧ j = 3 then 3 / 10 else 0 := by
  ext i j
  rw [probReach_succ, probMatUnion_apply, probUnion_apply, exampleBase_probReach_one,
    exampleBase_probPower_two]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Two-decimal rounding certificates for the off-diagonal non-exact entries of `P_2`. -/
theorem exampleBase_probReach_two_approx :
    |probReach exampleBaseWeight (· * ·) 2 0 2 - 75 / 100| < 5 / 1000 ∧
      |probReach exampleBaseWeight (· * ·) 2 0 3 - 67 / 100| < 5 / 1000 ∧
      |probReach exampleBaseWeight (· * ·) 2 1 3 - 85 / 100| < 5 / 1000 := by
  rw [exampleBase_probReach_two]; simp only [Matrix.of_apply]; refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Exact 3-hop composition power `W_3` on the 4-node DAG, isolating the `0 → 1 → 2 → 3` path. -/
theorem exampleBase_probPower_three :
    probPower exampleBaseWeight (· * ·) 3 = Matrix.of fun i j : Fin 4 ↦
      if i = 0 ∧ j = 3 then (24 / 125 : ℝ) else 0 := by
  ext i j; rw [probPower_succ_succ, probMatMul_apply, probUnion_Fin4, exampleBase_probPower_two]
  fin_cases i <;> fin_cases j <;> simp; norm_num

/-- Exact cumulative 3-hop compromise probability matrix `P_3` on the 4-node DAG. -/
theorem exampleBase_probReach_three :
    probReach exampleBaseWeight (· * ·) 3 = Matrix.of fun i j : Fin 4 ↦
      if i = j then (1 : ℝ)
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 4 / 5
      else if i = 0 ∧ j = 2 then 187 / 250 else if i = 0 ∧ j = 3 then 229781 / 312500
      else if i = 1 ∧ j = 3 then 106 / 125 else if i = 2 ∧ j = 3 then 3 / 10 else 0 := by
  ext i j
  rw [probReach_succ, probMatUnion_apply, probUnion_apply, exampleBase_probReach_two,
    exampleBase_probPower_three]
  fin_cases i <;> fin_cases j <;> simp; norm_num

/-- Because noisy-OR is non-idempotent, the 3-hop path `0 → 1 → 2 → 3` strictly increases `(0, 3)`
compromise probability from `K = 2` to `K = 3`. -/
theorem exampleBase_probReach_two_lt_three :
    probReach exampleBaseWeight (· * ·) 2 0 3 < probReach exampleBaseWeight (· * ·) 3 0 3 ∧
      probReach exampleBaseWeight (· * ·) 3 ≠ probReach exampleBaseWeight (· * ·) 2 := by
  rw [exampleBase_probReach_two, exampleBase_probReach_three]
  refine ⟨by simp; norm_num, fun h ↦ ?_⟩
  have h03 := congr_fun (congr_fun h 0) 3; simp at h03; norm_num at h03

/-- On `exampleDigraph`, cumulative probabilistic reachability stabilizes at `K = 3 = |V| - 1`. -/
theorem exampleBase_probReach_stabilizes {k : ℕ} (hk : 3 ≤ k) :
    probReach exampleBaseWeight (· * ·) k = probReach exampleBaseWeight (· * ·) 3 :=
  isAcyclic_probReach_eq_card_sub_one exampleDigraph_isAcyclic exampleBaseWeight_mem_unitInterval
    exampleBaseWeight_le_adjMatrix (fun _ ↦ zero_mul _) (fun _ ↦ mul_zero _) hk

/-- Limiting compromise probability matrix `P_∞` coincides with `P_3` on the 4-node DAG. -/
theorem exampleBase_probReachLimit_eq_three :
    probReachLimit exampleBaseWeight (· * ·) = probReach exampleBaseWeight (· * ·) 3 :=
  isAcyclic_probReachLimit_eq exampleDigraph_isAcyclic mul_mem_unitInterval_local
    exampleBaseWeight_mem_unitInterval exampleBaseWeight_le_adjMatrix
    (fun _ ↦ zero_mul _) (fun _ ↦ mul_zero _)

/-- Exact value of `LMS_2` and rounding proximity to `0.35` on the base 4-node DAG. -/
theorem exampleBase_lms_two :
    lms (probReach exampleBaseWeight (· * ·) 2) = 10421 / 30000 ∧
      |lms (probReach exampleBaseWeight (· * ·) 2) - 35 / 100| ≤ 3 / 1000 := by
  have hlms : lms (probReach exampleBaseWeight (· * ·) 2) = 10421 / 30000 := by
    rw [lms_apply, exampleBase_probReach_two]
    simp only [Fin.sum_univ_four, Fintype.card_fin, Matrix.of_apply]; norm_num
  exact ⟨hlms, by rw [hlms]; norm_num⟩

/-- Exact value of `BRE_2` and rounding proximity to `51.06%` on the base 4-node DAG. -/
theorem exampleBase_bre_two :
    bre (probReach exampleBaseWeight (· * ·) 2) = 20421 / 400 ∧
      |bre (probReach exampleBaseWeight (· * ·) 2) - 5106 / 100| ≤ 1 / 100 := by
  have hbre : bre (probReach exampleBaseWeight (· * ·) 2) = 20421 / 400 := by
    rw [bre_apply, exampleBase_probReach_two]
    simp only [Fin.sum_univ_four, Fintype.card_fin, Matrix.of_apply]; norm_num
  exact ⟨hbre, by rw [hbre]; norm_num⟩

/-- Pivot-potential matrix adding a direct `ssh` edge `(0, 3)` to `exampleBaseWeight`. -/
noncomputable def exampleDirectWeight : Matrix (Fin 4) (Fin 4) ℝ :=
  pivotPotential (fun i j ↦ if i = 0 ∧ j = 3 then {.ssh} else exampleEdgeServices i j)
    examplePivotRate

/-- Definitional unfolding of `exampleDirectWeight`. -/
theorem exampleDirectWeight_def :
    exampleDirectWeight =
      pivotPotential (fun i j ↦ if i = 0 ∧ j = 3 then {.ssh} else exampleEdgeServices i j)
        examplePivotRate := by rfl

/-- Entrywise evaluation of `exampleDirectWeight`. -/
@[simp] theorem exampleDirectWeight_apply (i j : Fin 4) :
    exampleDirectWeight i j = if i = 0 ∧ j = 3 then (4 / 5 : ℝ) else exampleBaseWeight i j := by
  rw [exampleDirectWeight_def, pivotPotential_apply]
  split_ifs with h
  · rw [probUnionFinset_singleton, examplePivotRate_ssh]
  · rw [exampleBaseWeight_def, pivotPotential_apply]

/-- Every entry of `exampleDirectWeight` lies in `[0, 1]`. -/
theorem exampleDirectWeight_mem_unitInterval (i j : Fin 4) :
    exampleDirectWeight i j ∈ unitInterval :=
  pivotPotential_mem_unitInterval _ examplePivotRate_mem_unitInterval i j

end BaseExample

/-! ### Part 2: Lifted Running Example -/

section LiftedExample

/-- Node service assignments `S(v)` for the 4-vertex lifted running example. -/
def exampleNodeServices (v : Fin 4) : Finset ExampleService :=
  if v = 0 then {.ssh, .mssql} else if v = 1 then {.ssh}
  else if v = 2 then {.mssql} else {.ssh}

/-- Definitional unfolding of `exampleNodeServices`. -/
theorem exampleNodeServices_def :
    exampleNodeServices = fun v : Fin 4 ↦
      if v = 0 then {.ssh, .mssql} else if v = 1 then {.ssh}
      else if v = 2 then {.mssql} else {.ssh} := by rfl

/-- Service assignment at node `0`. -/
@[simp] theorem exampleNodeServices_zero : exampleNodeServices 0 = {.ssh, .mssql} := by rfl
/-- Service assignment at node `1`. -/
@[simp] theorem exampleNodeServices_one : exampleNodeServices 1 = {.ssh} := by rfl
/-- Service assignment at node `2`. -/
@[simp] theorem exampleNodeServices_two : exampleNodeServices 2 = {.mssql} := by rfl
/-- Service assignment at node `3`. -/
@[simp] theorem exampleNodeServices_three : exampleNodeServices 3 = {.ssh} := by rfl

/-- Every node in the lifted running example has a nonempty service set. -/
theorem exampleNodeServices_nonempty (v : Fin 4) : (exampleNodeServices v).Nonempty := by
  rcases fin4_cases v with rfl | rfl | rfl | rfl <;> simp

private def exampleLiftedToFin5 (x : LiftedState exampleNodeServices) : Fin 5 :=
  if x.1 = 0 then (if x.2.1 = .ssh then 0 else 1)
  else if x.1 = 1 then 2 else if x.1 = 2 then 3 else 4

private def exampleLiftedOfFin5 (r : Fin 5) : LiftedState exampleNodeServices :=
  if r = 0 then ⟨0, ⟨.ssh, by simp⟩⟩ else if r = 1 then ⟨0, ⟨.mssql, by simp⟩⟩
  else if r = 2 then ⟨1, ⟨.ssh, by simp⟩⟩ else if r = 3 then ⟨2, ⟨.mssql, by simp⟩⟩
  else ⟨3, ⟨.ssh, by simp⟩⟩

/-- Canonical equivalence ordering the 5 lifted states as
`(0, ssh), (0, mssql), (1, ssh), (2, mssql), (3, ssh)`. -/
def exampleLiftedEquiv : LiftedState exampleNodeServices ≃ Fin 5 where
  toFun := exampleLiftedToFin5
  invFun := exampleLiftedOfFin5
  left_inv x := by
    rcases x with ⟨v, ⟨s, hs⟩⟩
    rcases fin4_cases v with rfl | rfl | rfl | rfl <;> cases s <;>
      simp [exampleLiftedToFin5, exampleLiftedOfFin5] at hs ⊢
  right_inv r := by rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Lifted state at index `0` is `(0, ssh)`. -/
@[simp] theorem exampleLiftedEquiv_symm_zero :
    exampleLiftedEquiv.symm 0 = ⟨0, ⟨.ssh, by simp⟩⟩ := by rfl
/-- Lifted state at index `1` is `(0, mssql)`. -/
@[simp] theorem exampleLiftedEquiv_symm_one :
    exampleLiftedEquiv.symm 1 = ⟨0, ⟨.mssql, by simp⟩⟩ := by rfl
/-- Lifted state at index `2` is `(1, ssh)`. -/
@[simp] theorem exampleLiftedEquiv_symm_two :
    exampleLiftedEquiv.symm 2 = ⟨1, ⟨.ssh, by simp⟩⟩ := by rfl
/-- Lifted state at index `3` is `(2, mssql)`. -/
@[simp] theorem exampleLiftedEquiv_symm_three :
    exampleLiftedEquiv.symm 3 = ⟨2, ⟨.mssql, by simp⟩⟩ := by rfl
/-- Lifted state at index `4` is `(3, ssh)`. -/
@[simp] theorem exampleLiftedEquiv_symm_four :
    exampleLiftedEquiv.symm 4 = ⟨3, ⟨.ssh, by simp⟩⟩ := by rfl

private theorem probUnionFinset_liftedUniv (f : LiftedState exampleNodeServices → ℝ) :
    probUnionFinset Finset.univ f =
      1 - (1 - f (exampleLiftedEquiv.symm 0)) * (1 - f (exampleLiftedEquiv.symm 1)) *
        (1 - f (exampleLiftedEquiv.symm 2)) * (1 - f (exampleLiftedEquiv.symm 3)) *
        (1 - f (exampleLiftedEquiv.symm 4)) := by
  rw [probUnionFinset_apply]
  have hprod : (∏ x : LiftedState exampleNodeServices, (1 - f x)) =
      ∏ r : Fin 5, (1 - f (exampleLiftedEquiv.symm r)) :=
    Fintype.prod_equiv exampleLiftedEquiv _ (fun r ↦ 1 - f (exampleLiftedEquiv.symm r))
      fun x ↦ by simp
  rw [hprod, Fin.prod_univ_five]

private def node0ServiceEquiv : {s // s ∈ exampleNodeServices 0} ≃ Fin 2 where
  toFun s := if s.1 = .ssh then 0 else 1
  invFun r := if r = 0 then ⟨.ssh, by simp⟩ else ⟨.mssql, by simp⟩
  left_inv s := by rcases s with ⟨s, _⟩; cases s <;> rfl
  right_inv r := by fin_cases r <;> rfl

private theorem probUnionFinset_node0 (f : {s // s ∈ exampleNodeServices 0} → ℝ) :
    probUnionFinset (exampleNodeServices 0).attach f =
      probUnion (f ⟨.ssh, by simp⟩) (f ⟨.mssql, by simp⟩) := by
  rw [probUnionFinset_apply, Finset.attach_eq_univ, probUnion_apply]
  have hprod : (∏ s : {s // s ∈ exampleNodeServices 0}, (1 - f s)) =
      ∏ r : Fin 2, (1 - f (node0ServiceEquiv.symm r)) :=
    Fintype.prod_equiv node0ServiceEquiv _ (fun r ↦ 1 - f (node0ServiceEquiv.symm r))
      fun s ↦ by simp
  rw [hprod, Fin.prod_univ_two]; rfl

private theorem probUnionFinset_singleton_attach {α : Type*} {s : Finset α} {a : α}
    (hs : s = {a}) (ha : a ∈ s) (f : {x // x ∈ s} → ℝ) :
    probUnionFinset s.attach f = f ⟨a, ha⟩ := by
  rw [probUnionFinset_apply]
  have hprod : ∏ x ∈ s.attach, (1 - f x) = 1 - f ⟨a, ha⟩ := by
    rw [Finset.prod_eq_single ⟨a, ha⟩]
    · intro b _ hb; exact absurd (Subtype.ext (Finset.mem_singleton.mp (hs ▸ b.2))) hb
    · intro hnot; exact absurd (Finset.mem_attach s ⟨a, ha⟩) hnot
  rw [hprod]; ring

private theorem collapse_exampleNodeServices_eq
    (M : Matrix (LiftedState exampleNodeServices) (LiftedState exampleNodeServices) ℝ)
    (f : Fin 5 → Fin 5 → ℝ)
    (hM : ∀ r c : Fin 5, M (exampleLiftedEquiv.symm r) (exampleLiftedEquiv.symm c) = f r c)
    (u v : Fin 4) :
    collapseMatrix exampleNodeServices M u v =
      let row (k : Fin 5) := if v = 0 then probUnion (f k 0) (f k 1)
        else if v = 1 then f k 2 else if v = 2 then f k 3 else f k 4
      if u = 0 then
        if v = 0 then probUnion (probUnion (f 0 0) (f 0 1)) (probUnion (f 1 0) (f 1 1))
        else if v = 1 then probUnion (f 0 2) (f 1 2)
        else if v = 2 then probUnion (f 0 3) (f 1 3) else probUnion (f 0 4) (f 1 4)
      else if u = 1 then row 2 else if u = 2 then row 3 else row 4 := by
  rw [collapseMatrix_apply]
  rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases v with rfl | rfl | rfl | rfl <;>
    simp only [probUnionFinset_node0,
      probUnionFinset_singleton_attach exampleNodeServices_one (by simp),
      probUnionFinset_singleton_attach exampleNodeServices_two (by simp),
      probUnionFinset_singleton_attach exampleNodeServices_three (by simp),
      ← exampleLiftedEquiv_symm_zero, ← exampleLiftedEquiv_symm_one,
      ← exampleLiftedEquiv_symm_two, ← exampleLiftedEquiv_symm_three,
      ← exampleLiftedEquiv_symm_four, hM] <;>
    rfl

/-- Explicit entries of the lifted one-hop matrix `W↑` in the canonical 5-state ordering. -/
theorem exampleLifted_weight_entries (r c : Fin 5) :
    liftedWeight exampleDigraph exampleNodeServices examplePivotRate
      (exampleLiftedEquiv.symm r) (exampleLiftedEquiv.symm c) =
      if (r = 0 ∧ (c = 2 ∨ c = 3)) ∨ (r = 2 ∧ (c = 3 ∨ c = 4)) then (4 / 5 : ℝ)
      else if (r = 1 ∧ (c = 2 ∨ c = 3)) ∨ (r = 3 ∧ c = 4) then (3 / 10 : ℝ) else 0 := by
  rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases c with rfl | rfl | rfl | rfl | rfl <;>
    simp only [exampleLiftedEquiv_symm_zero, exampleLiftedEquiv_symm_one,
      exampleLiftedEquiv_symm_two, exampleLiftedEquiv_symm_three,
      exampleLiftedEquiv_symm_four] <;>
    rw [liftedWeight_apply] <;> simp [exampleDigraph_adj]

/-- Explicit entries of the lifted 1-hop compromise matrix `P↑_1`. -/
theorem exampleLifted_probReach_one (r c : Fin 5) :
    probReach (liftedWeight exampleDigraph exampleNodeServices examplePivotRate)
      (· * ·) 1 (exampleLiftedEquiv.symm r) (exampleLiftedEquiv.symm c) =
      if r = c then (1 : ℝ)
      else if (r = 0 ∧ (c = 2 ∨ c = 3)) ∨ (r = 2 ∧ (c = 3 ∨ c = 4)) then 4 / 5
      else if (r = 1 ∧ (c = 2 ∨ c = 3)) ∨ (r = 3 ∧ c = 4) then 3 / 10 else 0 := by
  rw [probReach_one, probMatUnion_apply, probUnion_apply, exampleLifted_weight_entries]
  fin_cases r <;> fin_cases c <;> simp

/-- Exact collapsed node-level 1-hop reach matrix `P_1` for the lifted running example. -/
theorem exampleLifted_nodeReach_one :
    liftedNodeReach exampleDigraph exampleNodeServices examplePivotRate (· * ·) 1 =
      Matrix.of fun u v : Fin 4 ↦
        if u = v then (1 : ℝ)
        else if (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) then 43 / 50
        else if (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) then 4 / 5
        else if u = 2 ∧ v = 3 then 3 / 10 else 0 := by
  ext u v
  rw [liftedNodeReach_apply, collapse_exampleNodeServices_eq _ _ exampleLifted_probReach_one]
  rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases v with rfl | rfl | rfl | rfl <;> simp [probUnion_apply] <;> norm_num

/-- Explicit entries of the lifted 2-hop composition power `W↑_2 = W↑ ⊗ W↑`. -/
theorem exampleLifted_probPower_two (r c : Fin 5) :
    probPower (liftedWeight exampleDigraph exampleNodeServices examplePivotRate)
      (· * ·) 2 (exampleLiftedEquiv.symm r) (exampleLiftedEquiv.symm c) =
      if r = 0 ∧ c = 3 then (16 / 25 : ℝ) else if r = 0 ∧ c = 4 then 454 / 625
      else if r = 1 ∧ c = 3 then 6 / 25 else if r = 1 ∧ c = 4 then 771 / 2500
      else if r = 2 ∧ c = 4 then 6 / 25 else 0 := by
  rw [probPower_succ _ _ (by norm_num), probPower_one, probMatMul_apply, probUnionFinset_liftedUniv]
  simp_rw [exampleLifted_weight_entries]
  fin_cases r <;> fin_cases c <;> simp <;> norm_num

/-- Two-decimal rounding certificates for the non-exact entries of `W↑_2`. -/
theorem exampleLifted_probPower_two_approx :
    |probPower (liftedWeight exampleDigraph exampleNodeServices examplePivotRate) (· * ·) 2
        (exampleLiftedEquiv.symm 0) (exampleLiftedEquiv.symm 4) - 73 / 100| < 5 / 1000 ∧
      |probPower (liftedWeight exampleDigraph exampleNodeServices examplePivotRate) (· * ·) 2
        (exampleLiftedEquiv.symm 1) (exampleLiftedEquiv.symm 4) - 31 / 100| < 5 / 1000 := by
  simp only [exampleLifted_probPower_two]; refine ⟨?_, ?_⟩ <;> simp <;> norm_num

/-- Explicit entries of the lifted cumulative 2-hop compromise matrix `P↑_2 = P↑_1 ⊕ W↑_2`. -/
theorem exampleLifted_probReach_two (r c : Fin 5) :
    probReach (liftedWeight exampleDigraph exampleNodeServices examplePivotRate)
      (· * ·) 2 (exampleLiftedEquiv.symm r) (exampleLiftedEquiv.symm c) =
      if r = c then (1 : ℝ)
      else if (r = 0 ∧ c = 2) ∨ (r = 2 ∧ c = 3) then 4 / 5
      else if r = 0 ∧ c = 3 then 116 / 125 else if r = 0 ∧ c = 4 then 454 / 625
      else if (r = 1 ∧ c = 2) ∨ (r = 3 ∧ c = 4) then 3 / 10
      else if r = 1 ∧ c = 3 then 117 / 250 else if r = 1 ∧ c = 4 then 771 / 2500
      else if r = 2 ∧ c = 4 then 106 / 125 else 0 := by
  rw [probReach_succ, probMatUnion_apply, probUnion_apply, exampleLifted_probReach_one,
    exampleLifted_probPower_two]
  fin_cases r <;> fin_cases c <;> simp <;> norm_num

/-- Two-decimal rounding certificates for the off-diagonal non-exact entries of `P↑_2`. -/
theorem exampleLifted_probReach_two_approx :
    |probReach (liftedWeight exampleDigraph exampleNodeServices examplePivotRate) (· * ·) 2
        (exampleLiftedEquiv.symm 0) (exampleLiftedEquiv.symm 3) - 93 / 100| < 5 / 1000 ∧
      |probReach (liftedWeight exampleDigraph exampleNodeServices examplePivotRate) (· * ·) 2
        (exampleLiftedEquiv.symm 0) (exampleLiftedEquiv.symm 4) - 73 / 100| < 5 / 1000 ∧
      |probReach (liftedWeight exampleDigraph exampleNodeServices examplePivotRate) (· * ·) 2
        (exampleLiftedEquiv.symm 1) (exampleLiftedEquiv.symm 3) - 47 / 100| < 5 / 1000 ∧
      |probReach (liftedWeight exampleDigraph exampleNodeServices examplePivotRate) (· * ·) 2
        (exampleLiftedEquiv.symm 1) (exampleLiftedEquiv.symm 4) - 31 / 100| < 5 / 1000 ∧
      |probReach (liftedWeight exampleDigraph exampleNodeServices examplePivotRate) (· * ·) 2
        (exampleLiftedEquiv.symm 2) (exampleLiftedEquiv.symm 4) - 85 / 100| < 5 / 1000 := by
  simp only [exampleLifted_probReach_two]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num

/-- Exact collapsed node-level 2-hop reach matrix `P_2` for the lifted running example. -/
theorem exampleLifted_nodeReach_two :
    liftedNodeReach exampleDigraph exampleNodeServices examplePivotRate (· * ·) 2 =
      Matrix.of fun u v : Fin 4 ↦
        if u = v then (1 : ℝ) else if u = 0 ∧ v = 1 then 43 / 50
        else if u = 0 ∧ v = 2 then 30053 / 31250 else if u = 0 ∧ v = 3 then 1266841 / 1562500
        else if u = 1 ∧ v = 2 then 4 / 5 else if u = 1 ∧ v = 3 then 106 / 125
        else if u = 2 ∧ v = 3 then 3 / 10 else 0 := by
  ext u v
  rw [liftedNodeReach_apply, collapse_exampleNodeServices_eq _ _ exampleLifted_probReach_two]
  rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases v with rfl | rfl | rfl | rfl <;> simp [probUnion_apply] <;> norm_num

/-- Two-decimal rounding certificates for the collapsed node-level matrix `P_2`. -/
theorem exampleLifted_nodeReach_two_approx :
    |liftedNodeReach exampleDigraph exampleNodeServices examplePivotRate (· * ·) 2 0 2 -
        96 / 100| < 5 / 1000 ∧
      |liftedNodeReach exampleDigraph exampleNodeServices examplePivotRate (· * ·) 2 0 3 -
        81 / 100| < 5 / 1000 ∧
      |liftedNodeReach exampleDigraph exampleNodeServices examplePivotRate (· * ·) 2 1 3 -
        85 / 100| < 5 / 1000 := by
  rw [exampleLifted_nodeReach_two]; simp only [Matrix.of_apply]; refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- In the lifted running example, the 3-hop path `0 → 1 → 2 → 3` strictly increases `(0, 3)`
compromise probability from `K = 2` to `K = 3`. -/
theorem exampleLifted_nodeReach_two_lt_three :
    liftedNodeReach exampleDigraph exampleNodeServices examplePivotRate (· * ·) 2 0 3 <
        liftedNodeReach exampleDigraph exampleNodeServices examplePivotRate (· * ·) 3 0 3 ∧
      liftedNodeReach exampleDigraph exampleNodeServices examplePivotRate (· * ·) 3 ≠
        liftedNodeReach exampleDigraph exampleNodeServices examplePivotRate (· * ·) 2 := by
  let W := liftedWeight exampleDigraph exampleNodeServices examplePivotRate
  have hpow04 : probPower W (· * ·) 3 (exampleLiftedEquiv.symm 0) (exampleLiftedEquiv.symm 4) =
      24 / 125 := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, probPower_succ_succ, show (1 + 1 : ℕ) = 2 by rfl,
      probMatMul_apply, probUnionFinset_liftedUniv]
    dsimp only [W]
    simp_rw [exampleLifted_probPower_two, exampleLifted_weight_entries]; norm_num
  have hreach04 : probReach W (· * ·) 3 (exampleLiftedEquiv.symm 0) (exampleLiftedEquiv.symm 4) =
      60854 / 78125 := by
    rw [probReach_succ, probMatUnion_apply, probUnion_apply]
    dsimp only [W] at hpow04 ⊢
    rw [exampleLifted_probReach_two, hpow04]
    norm_num
  have hW_lt : ∀ x y : LiftedState exampleNodeServices, W x y < 1 := fun x y ↦ by
    dsimp only [W]
    by_cases hadj : exampleDigraph.Adj x.1 y.1
    · rw [liftedWeight_apply_of_adj _ _ hadj]; exact examplePivotRate_lt_one x.2.1
    · rw [liftedWeight_apply_of_not_adj _ _ hadj]; norm_num
  have hlt1 := probReach_offDiag_lt_one (liftedWeight_mem_unitInterval exampleDigraph
    exampleNodeServices examplePivotRate_mem_unitInterval) hW_lt 3
    (i := exampleLiftedEquiv.symm 1) (j := exampleLiftedEquiv.symm 4)
    (fun h ↦ by
      have h1 := congrArg Sigma.fst h
      rw [exampleLiftedEquiv_symm_one, exampleLiftedEquiv_symm_four] at h1
      exact absurd h1 (by decide))
  have hle1 := probReach_le_succ mul_mem_unitInterval_local (liftedWeight_mem_unitInterval
    exampleDigraph exampleNodeServices examplePivotRate_mem_unitInterval) 2
    (exampleLiftedEquiv.symm 1) (exampleLiftedEquiv.symm 4)
  have h3_eq : liftedNodeReach exampleDigraph exampleNodeServices examplePivotRate (· * ·) 3 0 3 =
      probUnion (60854 / 78125)
        (probReach W (· * ·) 3 (exampleLiftedEquiv.symm 1) (exampleLiftedEquiv.symm 4)) := by
    rw [liftedNodeReach_apply, collapseMatrix_apply, probUnionFinset_node0]
    simp only [probUnionFinset_singleton_attach exampleNodeServices_three (by simp),
      ← exampleLiftedEquiv_symm_zero, ← exampleLiftedEquiv_symm_one,
      ← exampleLiftedEquiv_symm_four]
    dsimp only [W] at hreach04 ⊢
    rw [hreach04]
  have h2_eq : liftedNodeReach exampleDigraph exampleNodeServices examplePivotRate (· * ·) 2 0 3 =
      1266841 / 1562500 := by rw [exampleLifted_nodeReach_two]; simp
  have h214 : probReach W (· * ·) 2 (exampleLiftedEquiv.symm 1) (exampleLiftedEquiv.symm 4) =
      771 / 2500 := by
    dsimp only [W]
    rw [exampleLifted_probReach_two]; norm_num
  have hlt_entry :
      liftedNodeReach exampleDigraph exampleNodeServices examplePivotRate (· * ·) 2 0 3 <
        liftedNodeReach exampleDigraph exampleNodeServices examplePivotRate (· * ·) 3 0 3 := by
    rw [h2_eq, h3_eq, probUnion_apply]; nlinarith
  exact ⟨hlt_entry, fun heq ↦ by linarith [congr_fun (congr_fun heq 0) 3]⟩

/-- On `exampleDigraph`, `liftedNodeReach` stabilizes at `k = 3 = |V| - 1`. -/
theorem exampleLifted_nodeReach_stabilizes {k : ℕ} (hk : 3 ≤ k) :
    liftedNodeReach exampleDigraph exampleNodeServices examplePivotRate (· * ·) k =
      liftedNodeReach exampleDigraph exampleNodeServices examplePivotRate (· * ·) 3 :=
  isAcyclic_liftedNodeReach_eq_card_sub_one exampleDigraph_isAcyclic exampleNodeServices
    examplePivotRate_mem_unitInterval (fun _ ↦ zero_mul _) (fun _ ↦ mul_zero _) hk

/-- Exact value of `LMS_2` for the collapsed node-level matrix `P_2`. -/
theorem exampleLifted_lms_two :
    lms (liftedNodeReach exampleDigraph exampleNodeServices examplePivotRate (· * ·) 2) =
      7156991 / 18750000 := by
  rw [lms_apply, exampleLifted_nodeReach_two]
  simp only [Fin.sum_univ_four, Fintype.card_fin, Matrix.of_apply]; norm_num

/-- Exact value of `BRE_2` for the collapsed node-level matrix `P_2`. -/
theorem exampleLifted_bre_two :
    bre (liftedNodeReach exampleDigraph exampleNodeServices examplePivotRate (· * ·) 2) =
      13406991 / 250000 := by
  rw [bre_apply, exampleLifted_nodeReach_two]
  simp only [Fin.sum_univ_four, Fintype.card_fin, Matrix.of_apply]; norm_num

end LiftedExample

/-! ### Part 3: Strict Monotonicity, Utility Asymmetry, and Service-Class Contrast -/

section StrictMonotonicityAndContrast

private theorem probUnion_lt_of_lt_left {a₁ a₂ b₁ b₂ : ℝ} (ha₂ : a₂ ≤ 1) (hb₂ : b₂ < 1)
    (ha : a₁ < a₂) (hb : b₁ ≤ b₂) : probUnion a₁ b₁ < probUnion a₂ b₂ := by
  rw [probUnion_apply, probUnion_apply]
  have h1 := mul_lt_mul_of_pos_right (sub_lt_sub_left ha 1) (sub_pos.mpr hb₂)
  have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_left hb 1) (sub_nonneg.mpr (ha.le.trans ha₂))
  linarith

private theorem probUnionFinset_lt_of_lt {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ m ∈ s, f m ∈ unitInterval) (hg : ∀ m ∈ s, g m ∈ unitInterval)
    (hfg : ∀ m ∈ s, f m ≤ g m) {m₀ : ι} (hm₀ : m₀ ∈ s) (hlt₀ : f m₀ < g m₀)
    (hlt_union : probUnionFinset s g < 1) :
    probUnionFinset s f < probUnionFinset s g := by
  classical
  simp only [probUnionFinset_apply] at hlt_union ⊢
  have hterm_pos : ∀ m ∈ s, 0 < 1 - g m := fun m hm ↦ by
    by_contra hle
    have hge : 1 - g m ≤ 0 := not_lt.mp hle
    have hm0 : 1 - g m = 0 := le_antisymm hge (sub_nonneg.mpr (hg m hm).2)
    have hprod0 := Finset.prod_eq_zero (f := fun x ↦ 1 - g x) hm hm0
    linarith
  have hrest_pos :=
    Finset.prod_pos (s := s.erase m₀) fun m hm ↦ hterm_pos m (Finset.mem_of_mem_erase hm)
  have hrest_le : ∏ m ∈ s.erase m₀, (1 - g m) ≤ ∏ m ∈ s.erase m₀, (1 - f m) :=
    Finset.prod_le_prod₀ (fun m hm ↦ sub_nonneg.mpr (hg m (Finset.mem_of_mem_erase hm)).2)
      fun m hm ↦ sub_le_sub_left (hfg m (Finset.mem_of_mem_erase hm)) 1
  have hlt1 := mul_lt_mul_of_pos_right (sub_lt_sub_left hlt₀ 1) hrest_pos
  have hle1 := mul_le_mul_of_nonneg_left hrest_le (sub_nonneg.mpr (hf m₀ hm₀).2)
  linarith [(Finset.mul_prod_erase s (fun m ↦ 1 - g m) hm₀).symm,
    (Finset.mul_prod_erase s (fun m ↦ 1 - f m) hm₀).symm]

private theorem probReach_lt_of_entry_lt_aux {V : Type*} [Fintype V] [DecidableEq V]
    {W₁ W₂ : Matrix V V ℝ} (hW₁ : ∀ i j, W₁ i j ∈ unitInterval)
    (hW₂ : ∀ i j, W₂ i j ∈ unitInterval) (hW : ∀ i j, W₁ i j ≤ W₂ i j)
    {K : ℕ} {u₀ v₀ : V} (huv : u₀ ≠ v₀) (hW_lt : W₁ u₀ v₀ < W₂ u₀ v₀)
    (h2_lt : probReach W₂ (· * ·) K u₀ v₀ < 1) :
    ∀ k : ℕ, 1 ≤ k → k ≤ K → probReach W₁ (· * ·) k u₀ v₀ < probReach W₂ (· * ·) k u₀ v₀
  | 0, hk, _ => by omega
  | 1, _, _ => by
    rw [probReach_one, probReach_one, probMatUnion_apply, probMatUnion_apply,
      Matrix.one_apply_ne huv, probUnion_zero_left, probUnion_zero_left]
    exact hW_lt
  | k + 2, _, hkK => by
    have ih := probReach_lt_of_entry_lt_aux hW₁ hW₂ hW huv hW_lt h2_lt (k + 1)
      (Nat.le_add_left 1 k) (Nat.le_of_succ_le hkK)
    have hpow_le := probPower_mono_weight mul_mem_unitInterval_local mul_mono_unitInterval_local
      hW₁ hW₂ hW (k + 2) u₀ v₀
    have hreach2_lt :=
      (probReach_mono mul_mem_unitInterval_local hW₂ hkK u₀ v₀).trans_lt h2_lt
    have ha₂_le := (probReach_mem_unitInterval mul_mem_unitInterval_local hW₂ (k + 1) u₀ v₀).2
    have hb₂_lt : probPower W₂ (· * ·) (k + 2) u₀ v₀ < 1 := by
      by_contra hge
      have hb₂_eq := le_antisymm
        (probPower_mem_unitInterval mul_mem_unitInterval_local hW₂ (k + 2) u₀ v₀).2 (not_lt.mp hge)
      rw [probReach_succ, probMatUnion_apply, hb₂_eq, probUnion_one_right] at hreach2_lt
      exact lt_irrefl 1 hreach2_lt
    simp only [probReach_succ, probMatUnion_apply] at ha₂_le ih ⊢
    exact probUnion_lt_of_lt_left ha₂_le hb₂_lt ih hpow_le

/-- Strict entrywise monotonicity of `probReach`: increasing one entry of `W` strictly
increases the corresponding entry of `P_K` whenever `K ≥ 1` and `(P_K)_{u₀, v₀} < 1`. -/
theorem probReach_lt_of_entry_lt {V : Type*} [Fintype V] [DecidableEq V]
    {W₁ W₂ : Matrix V V ℝ} (hW₁ : ∀ i j, W₁ i j ∈ unitInterval)
    (hW₂ : ∀ i j, W₂ i j ∈ unitInterval) (hW : ∀ i j, W₁ i j ≤ W₂ i j)
    {K : ℕ} (hK : 1 ≤ K) {u₀ v₀ : V} (hW_lt : W₁ u₀ v₀ < W₂ u₀ v₀)
    (hlt : probReach W₁ (· * ·) K u₀ v₀ < 1) :
    probReach W₁ (· * ·) K u₀ v₀ < probReach W₂ (· * ·) K u₀ v₀ := by
  have huv : u₀ ≠ v₀ := fun heq ↦ by
    subst heq; rw [probReach_diag_eq_one] at hlt; exact lt_irrefl 1 hlt
  by_cases h2 : probReach W₂ (· * ·) K u₀ v₀ < 1
  · exact probReach_lt_of_entry_lt_aux hW₁ hW₂ hW huv hW_lt h2 K hK le_rfl
  · exact hlt.trans_le (not_lt.mp h2)

private theorem lms_lt_of_le_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    {P Q : Matrix V V ℝ} (hPQ : ∀ i j, i ≠ j → P i j ≤ Q i j) {u₀ v₀ : V}
    (huv : u₀ ≠ v₀) (hlt : P u₀ v₀ < Q u₀ v₀) : lms P < lms Q := by
  have hnontriv : Nontrivial V := ⟨⟨u₀, v₀, huv⟩⟩
  have hden_pos : 0 < (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have h1 : (1 : ℝ) < Fintype.card V := Nat.one_lt_cast.mpr Fintype.one_lt_card; nlinarith
  have hrow : (∑ j : V, if u₀ ≠ j then P u₀ j else 0) <
      ∑ j : V, if u₀ ≠ j then Q u₀ j else 0 :=
    Finset.sum_lt_sum (fun j _ ↦ by split_ifs with h <;> [exact hPQ u₀ j h; exact le_rfl])
      ⟨v₀, Finset.mem_univ v₀, by simp [huv, hlt]⟩
  have hsum : (∑ i : V, ∑ j : V, if i ≠ j then P i j else 0) <
      ∑ i : V, ∑ j : V, if i ≠ j then Q i j else 0 :=
    Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      split_ifs with h <;> [exact hPQ i j h; exact le_rfl]) ⟨u₀, Finset.mem_univ u₀, hrow⟩
  rw [lms_apply, lms_apply]; exact div_lt_div_of_pos_right hsum hden_pos

private theorem bre_lt_of_le_of_lt {V : Type*} [Fintype V] {P Q : Matrix V V ℝ}
    (hPQ : ∀ i j, P i j ≤ Q i j) {u₀ v₀ : V} (hlt : P u₀ v₀ < Q u₀ v₀) : bre P < bre Q := by
  have hden_pos : 0 < (Fintype.card V : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨u₀⟩))
  have hsum := Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hPQ i j)
    ⟨u₀, Finset.mem_univ u₀, Finset.sum_lt_sum (fun j _ ↦ hPQ u₀ j)
      ⟨v₀, Finset.mem_univ v₀, hlt⟩⟩
  rw [bre_apply, bre_apply]
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hsum hden_pos) (by norm_num)

/-- Strict monotonicity of `LMS_K` when an off-diagonal entry of `W` strictly increases and
`(P_K)_{u₀, v₀} < 1`. -/
theorem lms_probReach_lt_of_offDiag_lt {V : Type*} [Fintype V] [DecidableEq V]
    {W₁ W₂ : Matrix V V ℝ} (hW₁ : ∀ i j, W₁ i j ∈ unitInterval)
    (hW₂ : ∀ i j, W₂ i j ∈ unitInterval) (hW : ∀ i j, W₁ i j ≤ W₂ i j)
    {K : ℕ} (hK : 1 ≤ K) {u₀ v₀ : V} (huv : u₀ ≠ v₀) (hW_lt : W₁ u₀ v₀ < W₂ u₀ v₀)
    (hlt : probReach W₁ (· * ·) K u₀ v₀ < 1) :
    lms (probReach W₁ (· * ·) K) < lms (probReach W₂ (· * ·) K) :=
  lms_lt_of_le_of_lt (fun i j _ ↦ probReach_mono_weight mul_mem_unitInterval_local
    mul_mono_unitInterval_local hW₁ hW₂ hW K i j)
    huv (probReach_lt_of_entry_lt hW₁ hW₂ hW hK hW_lt hlt)

/-- Strict monotonicity of `BRE_K` when an entry of `W` strictly increases and
`(P_K)_{u₀, v₀} < 1`. -/
theorem bre_probReach_lt_of_entry_lt {V : Type*} [Fintype V] [DecidableEq V]
    {W₁ W₂ : Matrix V V ℝ} (hW₁ : ∀ i j, W₁ i j ∈ unitInterval)
    (hW₂ : ∀ i j, W₂ i j ∈ unitInterval) (hW : ∀ i j, W₁ i j ≤ W₂ i j)
    {K : ℕ} (hK : 1 ≤ K) {u₀ v₀ : V} (hW_lt : W₁ u₀ v₀ < W₂ u₀ v₀)
    (hlt : probReach W₁ (· * ·) K u₀ v₀ < 1) :
    bre (probReach W₁ (· * ·) K) < bre (probReach W₂ (· * ·) K) :=
  bre_lt_of_le_of_lt (fun i j ↦ probReach_mono_weight mul_mem_unitInterval_local
    mul_mono_unitInterval_local hW₁ hW₂ hW K i j)
    (probReach_lt_of_entry_lt hW₁ hW₂ hW hK hW_lt hlt)

/-- Utility asymmetry on the base 4-node DAG: low- vs high-privilege edge and 2-hop path
comparisons, and strict increase in `LMS_2` and `BRE_2` upon adding a direct `ssh` edge
`(0, 3)`. -/
theorem exampleBase_utility_asymmetry :
    exampleBaseWeight 0 2 < exampleBaseWeight 0 1 ∧
      exampleBaseWeight 0 2 * exampleBaseWeight 2 3 <
        exampleBaseWeight 0 1 * exampleBaseWeight 1 3 ∧
      probReach exampleBaseWeight (· * ·) 2 2 3 <
        probReach exampleBaseWeight (· * ·) 2 1 3 ∧
      probReach exampleBaseWeight (· * ·) 2 0 3 < exampleDirectWeight 0 3 ∧
      lms (probReach exampleBaseWeight (· * ·) 2) <
        lms (probReach exampleDirectWeight (· * ·) 2) ∧
      bre (probReach exampleBaseWeight (· * ·) 2) <
        bre (probReach exampleDirectWeight (· * ·) 2) := by
  have hle : ∀ i j : Fin 4, exampleBaseWeight i j ≤ exampleDirectWeight i j := fun i j ↦ by
    rw [exampleDirectWeight_apply]; split_ifs with h
    · rw [h.1, h.2, exampleBaseWeight_apply]; norm_num
    · exact le_rfl
  have h03_lt : exampleBaseWeight 0 3 < exampleDirectWeight 0 3 := by
    rw [exampleDirectWeight_apply, exampleBaseWeight_apply]; norm_num
  have hp03_lt : probReach exampleBaseWeight (· * ·) 2 0 3 < 1 := by
    rw [exampleBase_probReach_two]; simp only [Matrix.of_apply]; norm_num
  refine ⟨by simp; norm_num, by simp; norm_num,
    by rw [exampleBase_probReach_two]; simp; norm_num,
    by rw [exampleBase_probReach_two, exampleDirectWeight_apply]; simp; norm_num,
    lms_probReach_lt_of_offDiag_lt exampleBaseWeight_mem_unitInterval
      exampleDirectWeight_mem_unitInterval hle (by norm_num) (by decide) h03_lt hp03_lt,
    bre_probReach_lt_of_entry_lt exampleBaseWeight_mem_unitInterval
      exampleDirectWeight_mem_unitInterval hle (by norm_num) h03_lt hp03_lt⟩

private theorem liftedNodeReach_lt_of_rate_or_adj {V Service : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Service] {D₁ D₂ : Digraph V} (hD : D₁ ≤ D₂) (S : V → Finset Service)
    {π₁ π₂ : Service → ℝ} (hπ₁ : ∀ s, π₁ s ∈ unitInterval) (hπ₂ : ∀ s, π₂ s ∈ unitInterval)
    (hπ : ∀ s, π₁ s ≤ π₂ s) (hS : ∀ v, (S v).Nonempty) {K : ℕ} (hK : 1 ≤ K) {u₀ v₀ : V}
    (hadj₂ : D₂.Adj u₀ v₀) (hlt : liftedNodeReach D₁ S π₁ (· * ·) K u₀ v₀ < 1)
    (hex : ∃ s₀ ∈ S u₀, (¬ D₁.Adj u₀ v₀ ∧ 0 < π₂ s₀) ∨ (π₁ s₀ < π₂ s₀)) :
    liftedNodeReach D₁ S π₁ (· * ·) K u₀ v₀ < liftedNodeReach D₂ S π₂ (· * ·) K u₀ v₀ := by
  classical
  obtain ⟨s₀, hs₀, hcond⟩ := hex
  obtain ⟨t₀, ht₀⟩ := hS v₀
  let x₀ : LiftedState S := ⟨u₀, ⟨s₀, hs₀⟩⟩
  let y₀ : LiftedState S := ⟨v₀, ⟨t₀, ht₀⟩⟩
  have hW_le : ∀ x y, liftedWeight D₁ S π₁ x y ≤ liftedWeight D₂ S π₂ x y := fun x y ↦ by
    by_cases h1 : D₁.Adj x.1 y.1
    · rw [liftedWeight_apply_of_adj S π₁ h1, liftedWeight_apply_of_adj S π₂ (hD h1)]
      exact hπ x.2.1
    · rw [liftedWeight_apply_of_not_adj S π₁ h1]
      exact (liftedWeight_mem_unitInterval D₂ S hπ₂ x y).1
  have hW_lt : liftedWeight D₁ S π₁ x₀ y₀ < liftedWeight D₂ S π₂ x₀ y₀ := by
    rw [liftedWeight_apply_of_adj S π₂ hadj₂]
    rcases hcond with ⟨hn1, hpos2⟩ | hlt_pi
    · rwa [liftedWeight_apply_of_not_adj S π₁ hn1]
    · by_cases h1 : D₁.Adj u₀ v₀
      · rwa [liftedWeight_apply_of_adj S π₁ h1]
      · rw [liftedWeight_apply_of_not_adj S π₁ h1]; exact (hπ₁ s₀).1.trans_lt hlt_pi
  let P₁ := probReach (liftedWeight D₁ S π₁) (· * ·) K
  let P₂ := probReach (liftedWeight D₂ S π₂) (· * ·) K
  have hP1_mem := probReach_mem_unitInterval mul_mem_unitInterval_local
    (liftedWeight_mem_unitInterval D₁ S hπ₁) K
  have hP2_mem := probReach_mem_unitInterval mul_mem_unitInterval_local
    (liftedWeight_mem_unitInterval D₂ S hπ₂) K
  have hx₀y₀_le : P₁ x₀ y₀ ≤ liftedNodeReach D₁ S π₁ (· * ·) K u₀ v₀ := by
    rw [liftedNodeReach_apply, collapseMatrix_apply]
    exact (le_probUnionFinset_of_mem (fun t _ ↦ hP1_mem x₀ ⟨v₀, t⟩)
      (Finset.mem_attach _ ⟨t₀, ht₀⟩)).trans (le_probUnionFinset_of_mem
        (fun s _ ↦ probUnionFinset_mem_unitInterval fun t _ ↦ hP1_mem ⟨u₀, s⟩ ⟨v₀, t⟩)
        (Finset.mem_attach _ ⟨s₀, hs₀⟩))
  have hP_lt := probReach_lt_of_entry_lt (liftedWeight_mem_unitInterval D₁ S hπ₁)
    (liftedWeight_mem_unitInterval D₂ S hπ₂) hW_le hK hW_lt (hx₀y₀_le.trans_lt hlt)
  by_cases h2 : liftedNodeReach D₂ S π₂ (· * ·) K u₀ v₀ < 1
  · have hP_le := probReach_mono_weight mul_mem_unitInterval_local mul_mono_unitInterval_local
      (liftedWeight_mem_unitInterval D₁ S hπ₁) (liftedWeight_mem_unitInterval D₂ S hπ₂) hW_le K
    simp only [liftedNodeReach_apply, collapseMatrix_apply] at h2 ⊢
    refine probUnionFinset_lt_of_lt
      (fun s _ ↦ probUnionFinset_mem_unitInterval fun t _ ↦ hP1_mem ⟨u₀, s⟩ ⟨v₀, t⟩)
      (fun s _ ↦ probUnionFinset_mem_unitInterval fun t _ ↦ hP2_mem ⟨u₀, s⟩ ⟨v₀, t⟩)
      (fun s _ ↦ probUnionFinset_le_of_forall_le
        (fun t _ ↦ hP2_mem ⟨u₀, s⟩ ⟨v₀, t⟩) fun t _ ↦ hP_le ⟨u₀, s⟩ ⟨v₀, t⟩)
      (Finset.mem_attach _ ⟨s₀, hs₀⟩) ?_ h2
    have hinner_lt : probUnionFinset (S v₀).attach (fun t ↦ P₂ x₀ ⟨v₀, t⟩) < 1 := by
      by_contra hge
      have heq1 := le_antisymm
        (probUnionFinset_mem_unitInterval fun t _ ↦ hP2_mem x₀ ⟨v₀, t⟩).2 (not_lt.mp hge)
      have houter1 := (probUnionFinset_eq_one_iff (S u₀).attach
        (fun s ↦ probUnionFinset (S v₀).attach fun t ↦ P₂ ⟨u₀, s⟩ ⟨v₀, t⟩)).mpr
        ⟨⟨s₀, hs₀⟩, Finset.mem_attach _ _, heq1⟩
      linarith
    exact probUnionFinset_lt_of_lt (fun t _ ↦ hP1_mem x₀ ⟨v₀, t⟩) (fun t _ ↦ hP2_mem x₀ ⟨v₀, t⟩)
      (fun t _ ↦ hP_le x₀ ⟨v₀, t⟩) (Finset.mem_attach _ ⟨t₀, ht₀⟩) hP_lt hinner_lt
  · exact hlt.trans_le (not_lt.mp h2)

/-- Strict monotonicity of `LMS_K` under service-class lifting when adding an arc or raising a
landing service's pivot rate at a node with `(P_K)_{u₀, v₀} < 1`. -/
theorem lms_liftedNodeReach_lt_of_rate_or_adj {V Service : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Service] {D₁ D₂ : Digraph V} (hD : D₁ ≤ D₂) (S : V → Finset Service)
    {π₁ π₂ : Service → ℝ} (hπ₁ : ∀ s, π₁ s ∈ unitInterval) (hπ₂ : ∀ s, π₂ s ∈ unitInterval)
    (hπ : ∀ s, π₁ s ≤ π₂ s) (hS : ∀ v, (S v).Nonempty) {K : ℕ} (hK : 1 ≤ K) {u₀ v₀ : V}
    (huv : u₀ ≠ v₀) (hadj₂ : D₂.Adj u₀ v₀) (hlt : liftedNodeReach D₁ S π₁ (· * ·) K u₀ v₀ < 1)
    (hex : ∃ s₀ ∈ S u₀, (¬ D₁.Adj u₀ v₀ ∧ 0 < π₂ s₀) ∨ (π₁ s₀ < π₂ s₀)) :
    lms (liftedNodeReach D₁ S π₁ (· * ·) K) < lms (liftedNodeReach D₂ S π₂ (· * ·) K) :=
  lms_lt_of_le_of_lt (fun u v _ ↦ liftedNodeReach_mono_digraph_rate hD S
    mul_mem_unitInterval_local mul_mono_unitInterval_local hπ₁ hπ₂ hπ K u v)
    huv (liftedNodeReach_lt_of_rate_or_adj hD S hπ₁ hπ₂ hπ hS hK hadj₂ hlt hex)

/-- Strict monotonicity of `BRE_K` under service-class lifting when adding an arc or raising a
landing service's pivot rate at a node with `(P_K)_{u₀, v₀} < 1`. -/
theorem bre_liftedNodeReach_lt_of_rate_or_adj {V Service : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Service] {D₁ D₂ : Digraph V} (hD : D₁ ≤ D₂) (S : V → Finset Service)
    {π₁ π₂ : Service → ℝ} (hπ₁ : ∀ s, π₁ s ∈ unitInterval) (hπ₂ : ∀ s, π₂ s ∈ unitInterval)
    (hπ : ∀ s, π₁ s ≤ π₂ s) (hS : ∀ v, (S v).Nonempty) {K : ℕ} (hK : 1 ≤ K) {u₀ v₀ : V}
    (hadj₂ : D₂.Adj u₀ v₀) (hlt : liftedNodeReach D₁ S π₁ (· * ·) K u₀ v₀ < 1)
    (hex : ∃ s₀ ∈ S u₀, (¬ D₁.Adj u₀ v₀ ∧ 0 < π₂ s₀) ∨ (π₁ s₀ < π₂ s₀)) :
    bre (liftedNodeReach D₁ S π₁ (· * ·) K) < bre (liftedNodeReach D₂ S π₂ (· * ·) K) :=
  bre_lt_of_le_of_lt (fun u v ↦ liftedNodeReach_mono_digraph_rate hD S
    mul_mem_unitInterval_local mul_mono_unitInterval_local hπ₁ hπ₂ hπ K u v)
    (liftedNodeReach_lt_of_rate_or_adj hD S hπ₁ hπ₂ hπ hS hK hadj₂ hlt hex)

/-- Sparse 4-node enterprise digraph for the application-only Epic Cache channel (`0 → 1`). -/
def epicCacheDigraph : Digraph (Fin 4) where Adj u v := u = 0 ∧ v = 1

/-- Definitional unfolding of `epicCacheDigraph`. -/
theorem epicCacheDigraph_def : epicCacheDigraph = ⟨fun u v : Fin 4 ↦ u = 0 ∧ v = 1⟩ := by rfl

/-- Adjacency characterization for `epicCacheDigraph`. -/
@[simp] theorem epicCacheDigraph_adj (u v : Fin 4) :
    epicCacheDigraph.Adj u v ↔ u = 0 ∧ v = 1 := by rfl

/-- Decidable adjacency instance for `epicCacheDigraph`. -/
instance instDecidableRelEpicCacheDigraphAdj : DecidableRel epicCacheDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u = 0 ∧ v = 1))

/-- Dense 4-node tournament DAG for the interactive RDP remote-admin channel (`u < v`). -/
def rdpDigraph : Digraph (Fin 4) where Adj u v := u < v

/-- Definitional unfolding of `rdpDigraph`. -/
theorem rdpDigraph_def : rdpDigraph = ⟨fun u v : Fin 4 ↦ u < v⟩ := by rfl

/-- Adjacency characterization for `rdpDigraph`. -/
@[simp] theorem rdpDigraph_adj (u v : Fin 4) : rdpDigraph.Adj u v ↔ u < v := by rfl

/-- Decidable adjacency instance for `rdpDigraph`. -/
instance instDecidableRelRdpDigraphAdj : DecidableRel rdpDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u < v))

/-- `epicCacheDigraph` is a subgraph of `rdpDigraph`. -/
theorem epicCacheDigraph_le_rdpDigraph : epicCacheDigraph ≤ rdpDigraph := fun _ _ huv ↦ by
  rw [epicCacheDigraph_adj] at huv; rw [rdpDigraph_adj, huv.1, huv.2]; decide

/-- `rdpDigraph` is directed acyclic. -/
theorem rdpDigraph_isAcyclic : rdpDigraph.IsAcyclic := fun v hv ↦ by
  have hlt : ∀ {x y : Fin 4}, Relation.TransGen rdpDigraph.Adj x y → x < y := fun hxy ↦ by
    induction hxy with
    | single h => exact (rdpDigraph_adj _ _).mp h
    | tail _ h ih => exact ih.trans ((rdpDigraph_adj _ _).mp h)
  exact lt_irrefl v (hlt hv)

/-- `epicCacheDigraph` is directed acyclic. -/
theorem epicCacheDigraph_isAcyclic : epicCacheDigraph.IsAcyclic :=
  Digraph.Hom.isAcyclic_of_codomain ⟨id, fun h ↦ epicCacheDigraph_le_rdpDigraph h⟩
    rdpDigraph_isAcyclic

/-- Pivot rate for the application-only Epic Cache service (`0.3`). -/
noncomputable def epicCacheRate : ℝ := 3 / 10
/-- Definitional unfolding of `epicCacheRate`. -/
theorem epicCacheRate_def : epicCacheRate = 3 / 10 := by rfl
/-- `epicCacheRate` lies in `[0, 1]`. -/
theorem epicCacheRate_mem_unitInterval : epicCacheRate ∈ unitInterval := by
  rw [epicCacheRate_def]; constructor <;> norm_num

/-- Pivot rate for the interactive RDP service (`0.8`). -/
noncomputable def rdpRate : ℝ := 4 / 5
/-- Definitional unfolding of `rdpRate`. -/
theorem rdpRate_def : rdpRate = 4 / 5 := by rfl
/-- `rdpRate` lies in `[0, 1]`. -/
theorem rdpRate_mem_unitInterval : rdpRate ∈ unitInterval := by
  rw [rdpRate_def]; constructor <;> norm_num

private theorem collapse_unitSingleton {V : Type*}
    (M : Matrix (LiftedState fun _ : V ↦ ({()} : Finset Unit))
      (LiftedState fun _ : V ↦ ({()} : Finset Unit)) ℝ) (u v : V) :
    collapseMatrix (fun _ : V ↦ ({()} : Finset Unit)) M u v =
      M ⟨u, ⟨(), Finset.mem_singleton_self ()⟩⟩ ⟨v, ⟨(), Finset.mem_singleton_self ()⟩⟩ := by
  rw [collapseMatrix_apply,
    probUnionFinset_singleton_attach (a := ()) rfl (Finset.mem_singleton_self ())]
  exact probUnionFinset_singleton_attach (a := ()) rfl (Finset.mem_singleton_self ()) _

/-- Service-class contrast: both `LMS_K` and `BRE_K` are strictly smaller on the sparse Epic
Cache graph with rate `3 / 10` than on the dense RDP DAG with rate `4 / 5` for every `K ≥ 1`. -/
theorem fieldExample_serviceClass_contrast {K : ℕ} (hK : 1 ≤ K) :
    let S : Fin 4 → Finset Unit := fun _ ↦ {()}
    lms (liftedNodeReach epicCacheDigraph S (fun _ ↦ epicCacheRate) (· * ·) K) <
        lms (liftedNodeReach rdpDigraph S (fun _ ↦ rdpRate) (· * ·) K) ∧
      bre (liftedNodeReach epicCacheDigraph S (fun _ ↦ epicCacheRate) (· * ·) K) <
        bre (liftedNodeReach rdpDigraph S (fun _ ↦ rdpRate) (· * ·) K) := by
  intro S
  have hpi₁ : ∀ _ : Unit, epicCacheRate ∈ unitInterval := fun _ ↦ epicCacheRate_mem_unitInterval
  have hpi₂ : ∀ _ : Unit, rdpRate ∈ unitInterval := fun _ ↦ rdpRate_mem_unitInterval
  have hpi : ∀ _ : Unit, epicCacheRate ≤ rdpRate := fun _ ↦ by
    rw [epicCacheRate_def, rdpRate_def]; norm_num
  have hS : ∀ v : Fin 4, (S v).Nonempty := fun _ ↦ ⟨(), Finset.mem_singleton_self ()⟩
  have hadj : rdpDigraph.Adj 0 1 := by rw [rdpDigraph_adj]; decide
  have hW_lt : ∀ x y : LiftedState S,
      liftedWeight epicCacheDigraph S (fun _ ↦ epicCacheRate) x y < 1 := fun x y ↦ by
    by_cases h : epicCacheDigraph.Adj x.1 y.1
    · rw [liftedWeight_apply_of_adj S _ h, epicCacheRate_def]; norm_num
    · rw [liftedWeight_apply_of_not_adj S _ h]; norm_num
  have hlt_node :
      liftedNodeReach epicCacheDigraph S (fun _ ↦ epicCacheRate) (· * ·) K 0 1 < 1 := by
    rw [liftedNodeReach_apply]
    change collapseMatrix (fun _ : Fin 4 ↦ ({()} : Finset Unit))
      (probReach (liftedWeight epicCacheDigraph S fun _ ↦ epicCacheRate) (· * ·) K) 0 1 < 1
    rw [collapse_unitSingleton]
    exact probReach_offDiag_lt_one (liftedWeight_mem_unitInterval epicCacheDigraph S hpi₁)
      hW_lt K (fun heq ↦ absurd (congrArg Sigma.fst heq) (by decide))
  have hex : ∃ s₀ ∈ S 0, (¬ epicCacheDigraph.Adj 0 1 ∧ 0 < rdpRate) ∨ epicCacheRate < rdpRate :=
    ⟨(), Finset.mem_singleton_self (), Or.inr (by rw [epicCacheRate_def, rdpRate_def]; norm_num)⟩
  exact ⟨lms_liftedNodeReach_lt_of_rate_or_adj epicCacheDigraph_le_rdpDigraph S hpi₁ hpi₂ hpi
      hS hK (by decide) hadj hlt_node hex,
    bre_liftedNodeReach_lt_of_rate_or_adj epicCacheDigraph_le_rdpDigraph S hpi₁ hpi₂ hpi
      hS hK hadj hlt_node hex⟩

end StrictMonotonicityAndContrast

end Papers.arxiv_2508_21005
