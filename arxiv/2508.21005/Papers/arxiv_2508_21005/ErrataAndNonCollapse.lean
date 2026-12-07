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
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Errata Counterexamples and Non-Collapse Witnesses (`arXiv:2508.21005v2`)

Formalizes joint standing-hypothesis non-vacuity and counterexamples for compiled statement
discrepancies in Tyagi and Murugesan (`arXiv:2508.21005v2`), under standard Lean axioms.

## Main declarations

- **Non-vacuity**: `standing_hypotheses_jointly_inhabited`.
- **Errata refutations**: `erratum_boolPow_not_iff_le_simplePath`,
  `erratum_cycle_truncation_false`, `erratum_stopping_test_false`,
  `halfWeightTwo_probPower_two_diag_ne_zero`, `oneEdgeWeightTwo_fixed_point_rhs_offDiag`, and
  `erratum_fixed_point_eq_false`.
- **Non-collapse witnesses**: `collapsedOneHop`, `noncollapse_undercount_example`,
  `noncollapse_overcount_example`, and `claim_intermediate_collapse_always_undercounts_false`.

## Source correspondence

- Section 3.2 (`Claim (standard)`), Section 6.3 (`subsec:convergence`), Section 6.4
  (`subsec:algebraic-path`), and Section 6.7 (`subsec:service-class-lifting`).

## Formalization Notes

- Refutes the Section 3.2 claim on `boolPow`, the Section 6.3 general-graph stopping test and
  `n - 1` cycle truncation, the Section 6.4 fixed-point equality `P = P ⊕ (P ⊗ W)`, and the
  Section 6.7 claim that intermediate collapse always undercounts lifted reachability.
-/

public section

namespace Papers.arxiv_2508_21005

open scoped BigOperators

/-! ### 1. Joint Non-Vacuity of Standing Hypotheses -/
section NonVacuity
private theorem mul_mem_unit {a b : ℝ} (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) :
    a * b ∈ unitInterval :=
  ⟨mul_nonneg ha.1 hb.1, le_trans (mul_le_of_le_one_left hb.1 ha.2) hb.2⟩

private theorem isAcyclic_of_adj_lt {n : ℕ} {D : Digraph (Fin n)}
    (hlt : ∀ u v, D.Adj u v → u < v) : D.IsAcyclic := by
  intro v hv
  have h : ∀ {x y : Fin n}, Relation.TransGen D.Adj x y → x < y := by
    intro x y hxy; induction hxy with
    | single ha => exact hlt _ _ ha
    | tail _ ha ih => exact ih.trans (hlt _ _ ha)
  exact lt_irrefl v (h hv)

private theorem lms_pos_of_entry_pos {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {P : Matrix V V ℝ} (hP : ∀ i j, i ≠ j → 0 ≤ P i j)
    {a b : V} (hab : a ≠ b) (hpos : 0 < P a b) : 0 < lms P := by
  rw [lms_apply]
  have h1 : (1 : ℝ) < Fintype.card V := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hden : 0 < (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by nlinarith
  have hrow : ∀ i : V, 0 ≤ ∑ j : V, if i ≠ j then P i j else 0 := fun i ↦
    Finset.sum_nonneg fun j _ ↦ by split_ifs with hij; exacts [hP i j hij, le_rfl]
  have hterm : P a b ≤ ∑ j : V, if a ≠ j then P a j else 0 := by
    simpa [hab] using Finset.single_le_sum (f := fun j ↦ if a ≠ j then P a j else 0)
      (fun j _ ↦ by split_ifs with hij; exacts [hP a j hij, le_rfl]) (Finset.mem_univ b)
  exact div_pos (lt_of_lt_of_le (lt_of_lt_of_le hpos hterm)
    (Finset.single_le_sum (fun i _ ↦ hrow i) (Finset.mem_univ a))) hden

private theorem lms_lt_one_of_offDiag_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {P : Matrix V V ℝ} (hP : ∀ i j, i ≠ j → P i j < 1) : lms P < 1 := by
  rw [lms_apply]
  have hcard : 1 < Fintype.card V := Fintype.one_lt_card
  have h1 : (1 : ℝ) < Fintype.card V := Nat.one_lt_cast.mpr hcard
  have hden : 0 < (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by nlinarith
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  have hrow : ∀ i : V, (∑ j : V, if i ≠ j then (1 : ℝ) else 0) = (Fintype.card V : ℝ) - 1 :=
    fun i ↦ by
      have heq : (∑ j : V, if i ≠ j then (1 : ℝ) else 0) =
          ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := by
        rw [← Finset.sum_filter]; congr 1; ext j; simp [Finset.mem_erase, ne_comm]
      rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub hcard.le, Nat.cast_one]
  have hones : (∑ i : V, ∑ j : V, if i ≠ j then (1 : ℝ) else 0) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hle : ∀ i : V, (∑ j : V, if i ≠ j then P i j else 0) ≤
      ∑ j : V, if i ≠ j then (1 : ℝ) else 0 := fun i ↦
    Finset.sum_le_sum fun j _ ↦ by split_ifs with hij; exacts [(hP i j hij).le, le_rfl]
  have hlt_row : (∑ j : V, if a ≠ j then P a j else 0) <
      ∑ j : V, if a ≠ j then (1 : ℝ) else 0 :=
    Finset.sum_lt_sum (fun j _ ↦ by split_ifs with hij; exacts [(hP a j hij).le, le_rfl])
      ⟨b, Finset.mem_univ b, by simpa [hab] using hP a b hab⟩
  have hsum_lt : (∑ i : V, ∑ j : V, if i ≠ j then P i j else 0) <
      ∑ i : V, ∑ j : V, if i ≠ j then (1 : ℝ) else 0 :=
    Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨a, Finset.mem_univ a, hlt_row⟩
  rw [hones] at hsum_lt; exact (div_lt_one hden).mpr hsum_lt

private noncomputable def dagFourWeight : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then (4 / 5 : ℝ)
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then (3 / 10 : ℝ) else 0
private def dagFourServices : Fin 4 → Finset Bool :=
  fun i ↦ if i = 0 then {true, false} else if i = 2 then {false} else {true}
private noncomputable def dagFourRate : Bool → ℝ := fun b ↦ if b then 4 / 5 else 3 / 10
private theorem dagFourWeight_mem (i j : Fin 4) : dagFourWeight i j ∈ unitInterval := by
  fin_cases i <;> fin_cases j <;> simp [dagFourWeight] <;> norm_num
private theorem dagFourWeight_lt_one (i j : Fin 4) : dagFourWeight i j < 1 := by
  fin_cases i <;> fin_cases j <;> simp [dagFourWeight] <;> norm_num
private theorem dagFourWeight_le_adj (i j : Fin 4) :
    dagFourWeight i j ≤ exampleDigraph.adjMatrix ℝ i j := by
  fin_cases i <;> fin_cases j <;> simp [dagFourWeight] <;> norm_num
private theorem dagFourRate_mem (s : Bool) : dagFourRate s ∈ unitInterval := by
  cases s <;> simp [dagFourRate] <;> norm_num
private theorem dagFourRate_lt_one (s : Bool) : dagFourRate s < 1 := by
  cases s <;> simp [dagFourRate] <;> norm_num

/-- Joint non-vacuity witness on `exampleDigraph`, simultaneously satisfying all node-level and
`Bool`-labeled service-lifted hypotheses under standard Lean axioms. -/
theorem standing_hypotheses_jointly_inhabited :
    ∃ (D : Digraph (Fin 4)) (W : Matrix (Fin 4) (Fin 4) ℝ)
      (S : Fin 4 → Finset Bool) (π : Bool → ℝ),
      Nontrivial (Fin 4) ∧ D.IsLoopless ∧ D.IsAcyclic ∧
      (∀ i j, W i j ∈ unitInterval) ∧ (∀ i j, W i j ≤ D.adjMatrix ℝ i j) ∧
      0 < lms (probReach W (· * ·) 2) ∧ lms (probReach W (· * ·) 2) < 1 ∧
      100 / (4 : ℝ) < bre (probReach W (· * ·) 2) ∧ bre (probReach W (· * ·) 2) < 100 ∧
      (∀ v, (S v).Nonempty) ∧ (∀ s, π s ∈ unitInterval) ∧
      0 < lms (liftedNodeReach D S π (· * ·) 2) ∧
      lms (liftedNodeReach D S π (· * ·) 2) < 1 := by
  have hlms_pos : 0 < lms (probReach dagFourWeight (· * ·) 2) := by
    have hp := probPower_le_probReach (fun _ ha _ hb ↦ mul_mem_unit ha hb)
      dagFourWeight_mem 1 0 1
    rw [probPower_one] at hp
    have hw : dagFourWeight 0 1 = 4 / 5 := by simp [dagFourWeight]
    have hm := probReach_mono (fun _ ha _ hb ↦ mul_mem_unit ha hb)
      dagFourWeight_mem (by decide : 1 ≤ 2) 0 1
    exact lms_pos_of_entry_pos (fun i j _ ↦ (probReach_mem_unitInterval
      (fun _ ha _ hb ↦ mul_mem_unit ha hb) dagFourWeight_mem 2 i j).1)
      (by decide : (0 : Fin 4) ≠ 1) (by linarith)
  have hlms_lt : lms (probReach dagFourWeight (· * ·) 2) < 1 :=
    lms_lt_one_of_offDiag_lt_one fun i j hij ↦
      probReach_offDiag_lt_one dagFourWeight_mem dagFourWeight_lt_one 2 hij
  have hbre := bre_eq_lms_of_diag_one (probReach_diag_eq_one dagFourWeight (· * ·) 2)
  rw [show (Fintype.card (Fin 4) : ℝ) = 4 by norm_num] at hbre
  refine ⟨exampleDigraph, dagFourWeight, dagFourServices, dagFourRate, inferInstance,
    exampleDigraph_isLoopless, exampleDigraph_isAcyclic, dagFourWeight_mem,
    dagFourWeight_le_adj, hlms_pos, hlms_lt, by rw [hbre]; linarith, by rw [hbre]; linarith,
    fun v ↦ by fin_cases v <;> simp [dagFourServices], dagFourRate_mem, ?_, ?_⟩
  · let v : Fin 2 → Fin 4 := fun r ↦ if r = 0 then 0 else 1
    let s : ∀ r : Fin 2, {sv : Bool // sv ∈ dagFourServices (v r)} :=
      fun r ↦ ⟨true, by fin_cases r <;> simp [v, dagFourServices]⟩
    have hge := liftedNodeReach_ge_finWalk_prod (D := exampleDigraph) dagFourRate_mem
      (K := 2) (L := 1) (by decide) v rfl rfl (fun r ↦ by fin_cases r; simp [v]) s
    have hprod : (∏ r : Fin 1, dagFourRate (s r.castSucc).1) = 4 / 5 := by simp [s, dagFourRate]
    dsimp [v] at hge
    exact lms_pos_of_entry_pos (fun i j _ ↦ (liftedNodeReach_mem_unitInterval exampleDigraph
      dagFourServices (fun _ ha _ hb ↦ mul_mem_unit ha hb) dagFourRate_mem 2 i j).1)
      (by decide : (0 : Fin 4) ≠ 1) (by linarith)
  · refine lms_lt_one_of_offDiag_lt_one fun i j hij ↦ ?_
    rw [liftedNodeReach_apply, collapseMatrix_apply]
    refine probUnionFinset_lt_one fun s _ ↦ probUnionFinset_lt_one fun t _ ↦ ?_
    refine probReach_offDiag_lt_one
      (liftedWeight_mem_unitInterval exampleDigraph dagFourServices dagFourRate_mem)
      (fun x y ↦ ?_) 2 (fun heq ↦ hij (congrArg Sigma.fst heq))
    by_cases hadj : exampleDigraph.Adj x.1 y.1
    · rw [liftedWeight_apply_of_adj dagFourServices dagFourRate hadj]
      exact dagFourRate_lt_one x.2.1
    · rw [liftedWeight_apply_of_not_adj dagFourServices dagFourRate hadj]; norm_num
end NonVacuity

/-! ### 2. Erratum 1: Boolean Powers vs Bounded Simple Paths -/
section ErratumOne
/-- Counterexample refuting the claim that `(A^[k])_{ij} = true` iff a simple directed path from
`i` to `j` of length at most `k` exists, even on nonempty loopless acyclic finite digraphs. -/
theorem erratum_boolPow_not_iff_le_simplePath :
    ¬ (∀ (n : ℕ) [NeZero n] (D : Digraph (Fin n)), D.IsLoopless → D.IsAcyclic →
        ∀ (k : ℕ), 1 ≤ k → ∀ (i j : Fin n),
          boolPow (D.adjMatrix Bool) k i j = true ↔
            ∃ p : TauCeti.ArrowWalk D.AdjHom i j, p.IsPath ∧ p.length ≤ k) := by
  intro h
  obtain ⟨_, hex, hfalse⟩ := claim_standard_counterexample
  have htrue := (h 4 exampleDigraph exampleDigraph_isLoopless
    exampleDigraph_isAcyclic 2 (by decide) 0 1).mpr hex
  rw [htrue] at hfalse; exact Bool.noConfusion hfalse
end ErratumOne

/-! ### 3. Erratum 2: Cycles, `n - 1` Truncation, and Stopping Test -/
section ErratumTwo
/-- `Digraph.directedCycleTwo` has no self-loops. -/
theorem directedCycleTwo_isLoopless : Digraph.directedCycleTwo.IsLoopless :=
  fun _ h ↦ (Digraph.directedCycleTwo_adj _ _).mp h rfl

/-- Uniform off-diagonal weight matrix `1 / 2` on `Digraph.directedCycleTwo`. -/
noncomputable def halfWeightTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j then 1 / 2 else 0

/-- Definitional unfolding of `halfWeightTwo`. -/
theorem halfWeightTwo_def :
    halfWeightTwo = Matrix.of fun i j ↦ if i ≠ j then (1 / 2 : ℝ) else 0 := by rfl

/-- Entrywise evaluation of `halfWeightTwo`. -/
@[simp] theorem halfWeightTwo_apply (i j : Fin 2) :
    halfWeightTwo i j = if i ≠ j then (1 / 2 : ℝ) else 0 := by rfl

/-- Every entry of `halfWeightTwo` belongs to `[0, 1]`. -/
theorem halfWeightTwo_mem_unitInterval (i j : Fin 2) : halfWeightTwo i j ∈ unitInterval := by
  fin_cases i <;> fin_cases j <;> simp; all_goals norm_num

/-- Every entry of `halfWeightTwo` is strictly less than `1`. -/
theorem halfWeightTwo_lt_one (i j : Fin 2) : halfWeightTwo i j < 1 := by
  fin_cases i <;> fin_cases j <;> simp; all_goals norm_num

/-- `halfWeightTwo` is entrywise bounded by the adjacency matrix of `Digraph.directedCycleTwo`. -/
theorem halfWeightTwo_le_adjMatrix (i j : Fin 2) :
    halfWeightTwo i j ≤ Digraph.directedCycleTwo.adjMatrix ℝ i j := by
  fin_cases i <;> fin_cases j <;> simp [Digraph.adjMatrix_apply]; all_goals norm_num

/-- Exact 1-hop compromise probability matrix `P_1` for `halfWeightTwo`. -/
theorem halfWeightTwo_probReach_one :
    probReach halfWeightTwo (· * ·) 1 =
      Matrix.of fun i j ↦ if i ≠ j then (1 / 2 : ℝ) else 1 := by
  ext i j; rw [probReach_one, probMatUnion_apply, probUnion_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Exact 2-hop probabilistic power `W_2` for `halfWeightTwo` (nonzero on the diagonal). -/
theorem halfWeightTwo_probPower_two :
    probPower halfWeightTwo (· * ·) 2 =
      Matrix.of fun i j ↦ if i = j then (1 / 4 : ℝ) else 0 := by
  ext i j; rw [probPower_succ_succ, probPower_one, probMatMul_apply, probUnionFinset_apply,
    Fin.prod_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- `P_2 = P_1` on `halfWeightTwo`, triggering a premature fixed-point match `P_{k+1} = P_k`. -/
theorem halfWeightTwo_probReach_two_eq_one :
    probReach halfWeightTwo (· * ·) 2 = probReach halfWeightTwo (· * ·) 1 := by
  ext i j; rw [probReach_succ, probMatUnion_apply, probUnion_apply,
    halfWeightTwo_probReach_one, halfWeightTwo_probPower_two]
  fin_cases i <;> fin_cases j <;> simp

/-- Exact 3-hop probabilistic power `W_3` for `halfWeightTwo`, reviving off-diagonal mass. -/
theorem halfWeightTwo_probPower_three :
    probPower halfWeightTwo (· * ·) 3 =
      Matrix.of fun i j ↦ if i ≠ j then (1 / 8 : ℝ) else 0 := by
  ext i j; rw [probPower_succ_succ, probMatMul_apply, probUnionFinset_apply, Fin.prod_univ_two,
    halfWeightTwo_probPower_two]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- At hop `3`, the `(0, 1)` entry of `P_3` strictly increases to `9 / 16`. -/
theorem halfWeightTwo_probReach_three_offDiag :
    probReach halfWeightTwo (· * ·) 3 0 1 = 9 / 16 := by
  rw [probReach_succ, probMatUnion_apply, probUnion_apply, halfWeightTwo_probReach_two_eq_one,
    halfWeightTwo_probReach_one, halfWeightTwo_probPower_three]
  simp; norm_num

/-- Counterexample refuting stabilization by `|V| - 1` hops on general loopless digraphs. -/
theorem erratum_cycle_truncation_false :
    ¬ (∀ (n : ℕ) [NeZero n] (D : Digraph (Fin n)), D.IsLoopless →
        ∀ (W : Matrix (Fin n) (Fin n) ℝ),
          (∀ i j, W i j ∈ unitInterval) → (∀ i j, W i j < 1) →
          (∀ i j, W i j ≤ D.adjMatrix ℝ i j) →
          ∀ (k : ℕ), Fintype.card (Fin n) - 1 ≤ k →
            probReach W (· * ·) k = probReach W (· * ·) (Fintype.card (Fin n) - 1)) := by
  intro h
  have heq := h 2 Digraph.directedCycleTwo directedCycleTwo_isLoopless halfWeightTwo
    halfWeightTwo_mem_unitInterval halfWeightTwo_lt_one halfWeightTwo_le_adjMatrix 3 (by decide)
  rw [show Fintype.card (Fin 2) - 1 = 1 by decide] at heq
  have h01 := congr_fun (congr_fun heq 0) 1
  rw [halfWeightTwo_probReach_three_offDiag, halfWeightTwo_probReach_one] at h01
  simp at h01; norm_num at h01

/-- Counterexample refuting the stopping test: `P_2 = P_1` holds on `halfWeightTwo`, yet
`W_2 0 0 = 1 / 4 ≠ 0` and `P_3 0 1 = 9 / 16 ≠ 1 / 2 = P_1 0 1`. -/
theorem erratum_stopping_test_false :
    ¬ (∀ (n : ℕ) [NeZero n] (D : Digraph (Fin n)), D.IsLoopless →
        ∀ (W : Matrix (Fin n) (Fin n) ℝ),
          (∀ i j, W i j ∈ unitInterval) → (∀ i j, W i j < 1) →
          (∀ i j, W i j ≤ D.adjMatrix ℝ i j) →
          ∀ (k : ℕ), 1 ≤ k → probReach W (· * ·) (k + 1) = probReach W (· * ·) k →
            ∀ m ≥ k, probReach W (· * ·) m = probReach W (· * ·) k) := by
  intro h
  have heq := h 2 Digraph.directedCycleTwo directedCycleTwo_isLoopless halfWeightTwo
    halfWeightTwo_mem_unitInterval halfWeightTwo_lt_one halfWeightTwo_le_adjMatrix 1
    le_rfl halfWeightTwo_probReach_two_eq_one 3 (by decide)
  have h01 := congr_fun (congr_fun heq 0) 1
  rw [halfWeightTwo_probReach_three_offDiag, halfWeightTwo_probReach_one] at h01
  simp at h01; norm_num at h01

/-- Even though `P_2 = P_1` on `halfWeightTwo`, `W_2` is nonzero on the diagonal. -/
theorem halfWeightTwo_probPower_two_diag_ne_zero :
    probPower halfWeightTwo (· * ·) 2 0 0 = 1 / 4 ∧ probPower halfWeightTwo (· * ·) 2 ≠ 0 := by
  have h00 : probPower halfWeightTwo (· * ·) 2 0 0 = 1 / 4 := by
    rw [halfWeightTwo_probPower_two]; simp
  refine ⟨h00, fun hz ↦ ?_⟩
  have hzero := congr_fun (congr_fun hz 0) 0
  rw [Matrix.zero_apply, h00] at hzero; norm_num at hzero
end ErratumTwo

/-! ### 4. Erratum 3: Fixed-Point Equation `P = P ⊕ (P ⊗ W)` -/
section ErratumThree
/-- Two-vertex acyclic digraph with a single directed edge `0 → 1`. -/
def oneEdgeDagTwo : Digraph (Fin 2) where Adj u v := u = 0 ∧ v = 1
/-- Definitional unfolding of `oneEdgeDagTwo`. -/
theorem oneEdgeDagTwo_def : oneEdgeDagTwo = ⟨fun u v : Fin 2 ↦ u = 0 ∧ v = 1⟩ := by rfl
/-- Adjacency characterization for `oneEdgeDagTwo`. -/
@[simp] theorem oneEdgeDagTwo_adj (u v : Fin 2) :
    oneEdgeDagTwo.Adj u v ↔ u = 0 ∧ v = 1 := by rfl
/-- Decidable adjacency instance for `oneEdgeDagTwo`. -/
instance instDecidableRelOneEdgeDagTwoAdj : DecidableRel oneEdgeDagTwo.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u = 0 ∧ v = 1))
/-- `oneEdgeDagTwo` is directed acyclic. -/
theorem oneEdgeDagTwo_isAcyclic : oneEdgeDagTwo.IsAcyclic :=
  isAcyclic_of_adj_lt fun _ _ ⟨h0, h1⟩ ↦ by subst h0 h1; decide
/-- `oneEdgeDagTwo` is loopless. -/
theorem oneEdgeDagTwo_isLoopless : oneEdgeDagTwo.IsLoopless := oneEdgeDagTwo_isAcyclic.isLoopless

/-- Weight matrix on `oneEdgeDagTwo` assigning `1 / 2` to arc `0 → 1`. -/
noncomputable def oneEdgeWeightTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 / 2 else 0
/-- Definitional unfolding of `oneEdgeWeightTwo`. -/
theorem oneEdgeWeightTwo_def :
    oneEdgeWeightTwo = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else 0 := by rfl
/-- Entrywise evaluation of `oneEdgeWeightTwo`. -/
@[simp] theorem oneEdgeWeightTwo_apply (i j : Fin 2) :
    oneEdgeWeightTwo i j = if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else 0 := by rfl

/-- Every entry of `oneEdgeWeightTwo` lies in `[0, 1]`. -/
theorem oneEdgeWeightTwo_mem_unitInterval (i j : Fin 2) :
    oneEdgeWeightTwo i j ∈ unitInterval := by
  fin_cases i <;> fin_cases j <;> simp; norm_num

/-- Every entry of `oneEdgeWeightTwo` is strictly less than `1`. -/
theorem oneEdgeWeightTwo_lt_one (i j : Fin 2) : oneEdgeWeightTwo i j < 1 := by
  fin_cases i <;> fin_cases j <;> simp; norm_num

/-- `oneEdgeWeightTwo` is entrywise bounded by the adjacency matrix of `oneEdgeDagTwo`. -/
theorem oneEdgeWeightTwo_le_adjMatrix (i j : Fin 2) :
    oneEdgeWeightTwo i j ≤ oneEdgeDagTwo.adjMatrix ℝ i j := by
  fin_cases i <;> fin_cases j <;> simp [Digraph.adjMatrix_apply]; norm_num

/-- On `oneEdgeWeightTwo`, `P_k = P_1` for all `k ≥ 1`. -/
theorem oneEdgeWeightTwo_probReach_eq_one {k : ℕ} (hk : 1 ≤ k) :
    probReach oneEdgeWeightTwo (· * ·) k = probReach oneEdgeWeightTwo (· * ·) 1 := by
  have hcard : Fintype.card (Fin 2) - 1 = 1 := by decide
  rw [← hcard]
  exact isAcyclic_probReach_eq_card_sub_one oneEdgeDagTwo_isAcyclic
    oneEdgeWeightTwo_mem_unitInterval oneEdgeWeightTwo_le_adjMatrix
    (fun _ ↦ zero_mul _) (fun _ ↦ mul_zero _) (hcard ▸ hk)

/-- The limiting reachability matrix `P_∞` of `oneEdgeWeightTwo` equals `P_1`. -/
theorem oneEdgeWeightTwo_probReachLimit_eq :
    probReachLimit oneEdgeWeightTwo (· * ·) = probReach oneEdgeWeightTwo (· * ·) 1 := by
  have hcard : Fintype.card (Fin 2) - 1 = 1 := by decide
  rw [← hcard]
  exact isAcyclic_probReachLimit_eq oneEdgeDagTwo_isAcyclic (fun _ ha _ hb ↦ mul_mem_unit ha hb)
    oneEdgeWeightTwo_mem_unitInterval oneEdgeWeightTwo_le_adjMatrix
    (fun _ ↦ zero_mul _) (fun _ ↦ mul_zero _)

/-- Explicit evaluation of `P_∞` vs `P_∞ ⊕ (P_∞ ⊗ W)` at `(0, 1)` on `oneEdgeWeightTwo`. -/
theorem oneEdgeWeightTwo_fixed_point_rhs_offDiag :
    probReachLimit oneEdgeWeightTwo (· * ·) 0 1 = 1 / 2 ∧
      probMatUnion (probReachLimit oneEdgeWeightTwo (· * ·))
        (probMatMul (· * ·) (probReachLimit oneEdgeWeightTwo (· * ·))
          oneEdgeWeightTwo) 0 1 = 3 / 4 := by
  have hp1 : ∀ i j : Fin 2, probReach oneEdgeWeightTwo (· * ·) 1 i j =
      if i = j then 1 else if i = 0 ∧ j = 1 then 1 / 2 else 0 := fun i j ↦ by
    rw [probReach_one, probMatUnion_apply, probUnion_apply]; fin_cases i <;> fin_cases j <;> simp
  rw [oneEdgeWeightTwo_probReachLimit_eq]
  refine ⟨by rw [hp1]; simp, ?_⟩
  rw [probMatUnion_apply, probUnion_apply, probMatMul_apply, probUnionFinset_apply,
    Fin.prod_univ_two]
  simp_rw [hp1]; simp; norm_num

/-- Counterexample refuting the algebraic-path fixed-point equation `P = P ⊕ (P ⊗ W)` at
stabilization, even on a 2-vertex loopless DAG with sub-unit weights where `P_k = P_∞` for all
`k ≥ 1`. -/
theorem erratum_fixed_point_eq_false :
    ¬ (∀ (n : ℕ) [NeZero n] (D : Digraph (Fin n)), D.IsLoopless → D.IsAcyclic →
        ∀ W : Matrix (Fin n) (Fin n) ℝ,
          (∀ i j, W i j ∈ unitInterval) → (∀ i j, W i j < 1) →
          (∀ i j, W i j ≤ D.adjMatrix ℝ i j) →
          (∀ k ≥ 1, probReach W (· * ·) k = probReachLimit W (· * ·)) →
          probReachLimit W (· * ·) =
            probMatUnion (probReachLimit W (· * ·))
              (probMatMul (· * ·) (probReachLimit W (· * ·)) W)) := by
  intro h
  have heq := h 2 oneEdgeDagTwo oneEdgeDagTwo_isLoopless oneEdgeDagTwo_isAcyclic
    oneEdgeWeightTwo oneEdgeWeightTwo_mem_unitInterval oneEdgeWeightTwo_lt_one
    oneEdgeWeightTwo_le_adjMatrix
    (fun k hk ↦ by rw [oneEdgeWeightTwo_probReach_eq_one hk, oneEdgeWeightTwo_probReachLimit_eq])
  have h01 := congr_fun (congr_fun heq 0) 1
  obtain ⟨hl, hr⟩ := oneEdgeWeightTwo_fixed_point_rhs_offDiag
  rw [hl, hr] at h01; norm_num at h01
end ErratumThree

/-! ### 5. Non-Collapse Counterexamples (Section 6.7) -/
section NonCollapse
/-- One-hop node-level matrix obtained by collapsing `liftedWeight D S π` immediately before
iteration (intermediate collapse). -/
noncomputable def collapsedOneHop {V Service : Type*} (D : Digraph V) (S : V → Finset Service)
    (π : Service → ℝ) : Matrix V V ℝ := collapseMatrix S (liftedWeight D S π)

/-- Definitional unfolding of `collapsedOneHop`. -/
theorem collapsedOneHop_def {V Service : Type*} (D : Digraph V) (S : V → Finset Service)
    (π : Service → ℝ) : collapsedOneHop D S π = collapseMatrix S (liftedWeight D S π) := by rfl

/-- Entrywise evaluation of `collapsedOneHop`. -/
@[simp] theorem collapsedOneHop_apply {V Service : Type*} (D : Digraph V) (S : V → Finset Service)
    (π : Service → ℝ) (u v : V) :
    collapsedOneHop D S π u v = collapseMatrix S (liftedWeight D S π) u v := by rfl

private def subtypeSingletonEquiv {α : Type*} {s : Finset α} {a : α} (hs : s = {a}) :
    {x : α // x ∈ s} ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨a, hs ▸ Finset.mem_singleton_self a⟩
  left_inv x := by rcases x with ⟨b, hb⟩; rw [hs, Finset.mem_singleton] at hb; subst hb; rfl
  right_inv k := (Fin.eq_zero k).symm
private def subtypeBoolPairEquiv {s : Finset Bool} (hs : s = ({true, false} : Finset Bool)) :
    {x : Bool // x ∈ s} ≃ Fin 2 where
  toFun x := if x.1 then 0 else 1
  invFun k := if k = 0 then ⟨true, hs ▸ by simp⟩ else ⟨false, hs ▸ by simp⟩
  left_inv x := by rcases x with ⟨b, _⟩; cases b <;> rfl
  right_inv k := by fin_cases k <;> rfl
private theorem probUnionFinset_attach_singleton_eq {α : Type*} {s : Finset α} {a : α}
    (hs : s = {a}) (f : {x : α // x ∈ s} → ℝ) :
    probUnionFinset s.attach f = f ⟨a, hs ▸ Finset.mem_singleton_self a⟩ := by
  rw [probUnionFinset_apply, Finset.attach_eq_univ,
    Fintype.prod_equiv (subtypeSingletonEquiv hs) (fun x ↦ 1 - f x)
      (fun k ↦ 1 - f ((subtypeSingletonEquiv hs).symm k)) (fun _ ↦ by simp),
    Fin.prod_univ_one]
  dsimp [subtypeSingletonEquiv]; ring
private theorem probUnionFinset_attach_boolPair_eq {s : Finset Bool}
    (hs : s = ({true, false} : Finset Bool)) (f : {x : Bool // x ∈ s} → ℝ) :
    probUnionFinset s.attach f =
      probUnion (f ⟨true, hs ▸ by simp⟩) (f ⟨false, hs ▸ by simp⟩) := by
  rw [probUnionFinset_apply, Finset.attach_eq_univ,
    Fintype.prod_equiv (subtypeBoolPairEquiv hs) (fun x ↦ 1 - f x)
      (fun k ↦ 1 - f ((subtypeBoolPairEquiv hs).symm k)) (fun _ ↦ by simp),
    Fin.prod_univ_two, probUnion_apply]
  rfl
private theorem probMatMul_mul_eq_of_equiv {α : Type*} [Fintype α] {N : ℕ}
    (e : α ≃ Fin N) (X Y : Matrix α α ℝ) (x y : α) :
    probMatMul (· * ·) X Y x y = 1 - ∏ k : Fin N, (1 - X x (e.symm k) * Y (e.symm k) y) := by
  rw [probMatMul_apply, probUnionFinset_apply]
  congr 1; exact Fintype.prod_equiv e (fun m ↦ 1 - X x m * Y m y)
    (fun k ↦ 1 - X x (e.symm k) * Y (e.symm k) y) fun _ ↦ by simp
private def dagLiftedEquiv : LiftedState dagFourServices ≃ Fin 5 where
  toFun x := if x.1 = 0 then (if x.2.1 then 0 else 1)
    else if x.1 = 1 then 2 else if x.1 = 2 then 3 else 4
  invFun k := if k = 0 then ⟨0, ⟨true, by decide⟩⟩ else if k = 1 then ⟨0, ⟨false, by decide⟩⟩
    else if k = 2 then ⟨1, ⟨true, by decide⟩⟩ else if k = 3 then ⟨2, ⟨false, by decide⟩⟩
    else ⟨3, ⟨true, by decide⟩⟩
  left_inv x := by
    rcases x with ⟨v, ⟨b, hb⟩⟩
    fin_cases v <;> cases b <;> first | rfl | (simp [dagFourServices] at hb)
  right_inv k := by fin_cases k <;> rfl
private theorem dagFour_attach_0 (f : {b : Bool // b ∈ dagFourServices 0} → ℝ) :
    probUnionFinset (dagFourServices 0).attach f =
      probUnion (f ⟨true, by decide⟩) (f ⟨false, by decide⟩) :=
  probUnionFinset_attach_boolPair_eq (by decide) f
private theorem dagFour_attach_1 (f : {b : Bool // b ∈ dagFourServices 1} → ℝ) :
    probUnionFinset (dagFourServices 1).attach f = f ⟨true, by decide⟩ :=
  probUnionFinset_attach_singleton_eq (by decide) f
private theorem dagFour_attach_2 (f : {b : Bool // b ∈ dagFourServices 2} → ℝ) :
    probUnionFinset (dagFourServices 2).attach f = f ⟨false, by decide⟩ :=
  probUnionFinset_attach_singleton_eq (by decide) f
private theorem dagFour_attach_3 (f : {b : Bool // b ∈ dagFourServices 3} → ℝ) :
    probUnionFinset (dagFourServices 3).attach f = f ⟨true, by decide⟩ :=
  probUnionFinset_attach_singleton_eq (by decide) f
private theorem collapsed_exampleDigraph_entry (u v : Fin 4) :
    collapsedOneHop exampleDigraph dagFourServices dagFourRate u v =
      if (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) then 43 / 50
      else if (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) then 4 / 5
      else if u = 2 ∧ v = 3 then 3 / 10 else 0 := by
  have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by fin_cases u <;> simp
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by fin_cases v <;> simp
  rw [collapsedOneHop_apply, collapseMatrix_apply]
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    simp [dagFour_attach_0, dagFour_attach_1, dagFour_attach_2, dagFour_attach_3,
      liftedWeight_apply, dagFourRate, probUnion_apply] <;> norm_num

/-- Undercounting witness on `exampleDigraph`: intermediate collapse strictly undercounts
the true 2-hop lifted node reach (`1200775 / 1562500 < 1266841 / 1562500`). -/
theorem noncollapse_undercount_example :
    let S : Fin 4 → Finset Bool :=
      fun i ↦ if i = 0 then {true, false} else if i = 2 then {false} else {true}
    let π : Bool → ℝ := fun b ↦ if b then 4 / 5 else 3 / 10
    probReach (collapsedOneHop exampleDigraph S π) (· * ·) 2 0 3 = 1200775 / 1562500 ∧
      liftedNodeReach exampleDigraph S π (· * ·) 2 0 3 = 1266841 / 1562500 ∧
      probReach (collapsedOneHop exampleDigraph S π) (· * ·) 2 0 3 <
        liftedNodeReach exampleDigraph S π (· * ·) 2 0 3 := by
  dsimp only
  have hS : (fun i : Fin 4 ↦ if i = 0 then ({true, false} : Finset Bool)
      else if i = 2 then {false} else {true}) = dagFourServices := rfl
  have hπ : (fun b : Bool ↦ if b then (4 / 5 : ℝ) else 3 / 10) = dagFourRate := rfl
  rw [hS, hπ]
  have hcol : probReach (collapsedOneHop exampleDigraph dagFourServices dagFourRate)
      (· * ·) 2 0 3 = 1200775 / 1562500 := by
    rw [probReach_succ, probMatUnion_apply, probUnion_apply, probReach_one,
      probMatUnion_apply, probUnion_apply, probPower_succ_succ, probPower_one,
      probMatMul_apply, probUnionFinset_apply, Fin.prod_univ_four]
    simp only [collapsed_exampleDigraph_entry]; simp; norm_num
  have hpow2 : ∀ s : {b : Bool // b ∈ dagFourServices 0},
      probReach (liftedWeight exampleDigraph dagFourServices dagFourRate) (· * ·) 2
        ⟨0, s⟩ ⟨3, ⟨true, by decide⟩⟩ = if s.1 then 454 / 625 else 771 / 2500 := by
    intro ⟨b, _⟩
    rw [probReach_succ, probMatUnion_apply, probUnion_apply, probReach_one,
      probMatUnion_apply, probUnion_apply, probPower_succ_succ, probPower_one,
      probMatMul_mul_eq_of_equiv dagLiftedEquiv, Fin.prod_univ_five]
    cases b <;> simp [dagLiftedEquiv, liftedWeight_apply, dagFourRate] <;> norm_num
  have hlift : liftedNodeReach exampleDigraph dagFourServices dagFourRate (· * ·) 2 0 3 =
      1266841 / 1562500 := by
    rw [liftedNodeReach_apply, collapseMatrix_apply, dagFour_attach_0, dagFour_attach_3,
      dagFour_attach_3, hpow2 ⟨true, by decide⟩, hpow2 ⟨false, by decide⟩, probUnion_apply]
    norm_num
  refine ⟨hcol, hlift, ?_⟩; rw [hcol, hlift]; norm_num

/-- Three-vertex directed path `0 → 1 → 2`. -/
def chainDigraphThree : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)
/-- Definitional unfolding of `chainDigraphThree`. -/
theorem chainDigraphThree_def :
    chainDigraphThree = ⟨fun u v : Fin 3 ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩ := by rfl
/-- Adjacency characterization for `chainDigraphThree`. -/
@[simp] theorem chainDigraphThree_adj (u v : Fin 3) :
    chainDigraphThree.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := by rfl
/-- Decidable adjacency instance for `chainDigraphThree`. -/
instance instDecidableRelChainDigraphThreeAdj : DecidableRel chainDigraphThree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)))
/-- `chainDigraphThree` is directed acyclic. -/
theorem chainDigraphThree_isAcyclic : chainDigraphThree.IsAcyclic :=
  isAcyclic_of_adj_lt fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
/-- `chainDigraphThree` is loopless. -/
theorem chainDigraphThree_isLoopless : chainDigraphThree.IsLoopless :=
  chainDigraphThree_isAcyclic.isLoopless

/-- Service-class assignment on `chainDigraphThree`: `0 ↦ {true}`, `1 ↦ {true, false}`,
`2 ↦ {true}`. -/
def chainServicesThree : Fin 3 → Finset Bool :=
  fun i ↦ if i = 1 then {true, false} else {true}
/-- Definitional unfolding of `chainServicesThree`. -/
theorem chainServicesThree_def :
    chainServicesThree = fun i : Fin 3 ↦ if i = 1 then {true, false} else {true} := by rfl
/-- Entrywise evaluation of `chainServicesThree`. -/
@[simp] theorem chainServicesThree_apply (i : Fin 3) :
    chainServicesThree i = if i = 1 then {true, false} else {true} := by rfl
/-- Every vertex in `chainDigraphThree` has a nonempty service set under `chainServicesThree`. -/
theorem chainServicesThree_nonempty (v : Fin 3) : (chainServicesThree v).Nonempty := by
  fin_cases v <;> simp

/-- Uniform `1 / 2` service pivot probability function on `Bool`. -/
noncomputable def uniformHalf : Bool → ℝ := fun _ ↦ 1 / 2
/-- Definitional unfolding of `uniformHalf`. -/
theorem uniformHalf_def : uniformHalf = fun _ : Bool ↦ (1 / 2 : ℝ) := by rfl
/-- Evaluation of `uniformHalf`. -/
@[simp] theorem uniformHalf_apply (b : Bool) : uniformHalf b = 1 / 2 := by rfl
/-- Every value of `uniformHalf` lies in `[0, 1]`. -/
theorem uniformHalf_mem_unitInterval (b : Bool) : uniformHalf b ∈ unitInterval := by
  simp; norm_num

/-- Every value of `uniformHalf` is strictly less than `1`. -/
theorem uniformHalf_lt_one (b : Bool) : uniformHalf b < 1 := by
  simp; norm_num

private def chainLiftedEquiv : LiftedState chainServicesThree ≃ Fin 4 where
  toFun x := if x.1 = 0 then 0 else if x.1 = 1 then (if x.2.1 then 1 else 2) else 3
  invFun k := if k = 0 then ⟨0, ⟨true, by decide⟩⟩ else if k = 1 then ⟨1, ⟨true, by decide⟩⟩
    else if k = 2 then ⟨1, ⟨false, by decide⟩⟩ else ⟨2, ⟨true, by decide⟩⟩
  left_inv x := by
    rcases x with ⟨v, ⟨b, hb⟩⟩; fin_cases v <;> cases b <;> first | rfl | simp at hb
  right_inv k := by fin_cases k <;> rfl
private theorem chain_attach_0 (f : {b : Bool // b ∈ chainServicesThree 0} → ℝ) :
    probUnionFinset (chainServicesThree 0).attach f = f ⟨true, by decide⟩ :=
  probUnionFinset_attach_singleton_eq (by decide) f
private theorem chain_attach_1 (f : {b : Bool // b ∈ chainServicesThree 1} → ℝ) :
    probUnionFinset (chainServicesThree 1).attach f =
      probUnion (f ⟨true, by decide⟩) (f ⟨false, by decide⟩) :=
  probUnionFinset_attach_boolPair_eq (by decide) f
private theorem chain_attach_2 (f : {b : Bool // b ∈ chainServicesThree 2} → ℝ) :
    probUnionFinset (chainServicesThree 2).attach f = f ⟨true, by decide⟩ :=
  probUnionFinset_attach_singleton_eq (by decide) f
private theorem collapsed_chainDigraphThree_entry (u v : Fin 3) :
    collapsedOneHop chainDigraphThree chainServicesThree uniformHalf u v =
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) then 3 / 4 else 0 := by
  have hu : u = 0 ∨ u = 1 ∨ u = 2 := by fin_cases u <;> simp
  have hv : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> simp
  rw [collapsedOneHop_apply, collapseMatrix_apply]
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    simp [chain_attach_0, chain_attach_1, chain_attach_2, liftedWeight_apply,
      probUnion_apply] <;> norm_num

/-- Overcounting witness on `chainDigraphThree`: intermediate collapse strictly overcounts
the true 2-hop lifted node reach (`7 / 16 < 9 / 16`). -/
theorem noncollapse_overcount_example :
    liftedNodeReach chainDigraphThree chainServicesThree uniformHalf (· * ·) 2 0 2 = 7 / 16 ∧
      probReach (collapsedOneHop chainDigraphThree chainServicesThree uniformHalf)
        (· * ·) 2 0 2 = 9 / 16 ∧
      liftedNodeReach chainDigraphThree chainServicesThree uniformHalf (· * ·) 2 0 2 <
        probReach (collapsedOneHop chainDigraphThree chainServicesThree uniformHalf)
          (· * ·) 2 0 2 := by
  have hlift : liftedNodeReach chainDigraphThree chainServicesThree uniformHalf
      (· * ·) 2 0 2 = 7 / 16 := by
    rw [liftedNodeReach_apply, collapseMatrix_apply, chain_attach_0, chain_attach_2,
      probReach_succ, probMatUnion_apply, probUnion_apply, probReach_one,
      probMatUnion_apply, probUnion_apply, probPower_succ_succ, probPower_one,
      probMatMul_mul_eq_of_equiv chainLiftedEquiv, Fin.prod_univ_four]
    simp [chainLiftedEquiv, liftedWeight_apply]; norm_num
  have hcol : probReach (collapsedOneHop chainDigraphThree chainServicesThree uniformHalf)
      (· * ·) 2 0 2 = 9 / 16 := by
    rw [probReach_succ, probMatUnion_apply, probUnion_apply, probReach_one,
      probMatUnion_apply, probUnion_apply, probPower_succ_succ, probPower_one,
      probMatMul_apply, probUnionFinset_apply, Fin.prod_univ_three]
    simp only [collapsed_chainDigraphThree_entry]; simp; norm_num
  refine ⟨hlift, hcol, ?_⟩; rw [hlift, hcol]; norm_num

/-- Counterexample refuting the claim that intermediate collapse always undercounts lifted
reachability, keeping all standing hypotheses (`IsLoopless`, `IsAcyclic`, nonempty service
sets, and sub-unit `[0, 1)`-valued service pivot potentials). -/
theorem claim_intermediate_collapse_always_undercounts_false :
    ¬ (∀ (n : ℕ) [NeZero n] (D : Digraph (Fin n)), D.IsLoopless → D.IsAcyclic →
        ∀ (Service : Type) [DecidableEq Service] (S : Fin n → Finset Service)
          (π : Service → ℝ),
          (∀ v, (S v).Nonempty) → (∀ s, π s ∈ unitInterval) → (∀ s, π s < 1) →
          ∀ (K : ℕ) (u v : Fin n),
            probReach (collapsedOneHop D S π) (· * ·) K u v ≤
              liftedNodeReach D S π (· * ·) K u v) := by
  intro h
  have hle := h 3 chainDigraphThree chainDigraphThree_isLoopless chainDigraphThree_isAcyclic
    Bool chainServicesThree uniformHalf chainServicesThree_nonempty uniformHalf_mem_unitInterval
    uniformHalf_lt_one 2 0 2
  have hlt := noncollapse_overcount_example.2.2; linarith
end NonCollapse

end Papers.arxiv_2508_21005
