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
public import Papers.arxiv_2508_21005.ProbabilisticModel
public import TauCeti.Combinatorics.Digraph.ArrowWalk
public import TauCeti.Combinatorics.Network.Walk

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Algebra.Monoid

/-! # Propagation Bounds and Service-Class Lifting (`arXiv:2508.21005v2`)

Formalizes propagation bounds and service-class node splitting from Tyagi and Murugesan
(`arXiv:2508.21005v2`) on canonical `Digraph`, `TauCeti.ArrowWalk`, `unitInterval`, and `Matrix`
carriers under standard Lean axioms.

## Main declarations

- **Binary refinement and unweighted-limit recovery**: `probReach_pos_imp_boolReach`,
  `probReach_le_boolReach_indicator`, `probReachLimit_pos_imp_reflTransGen`,
  `probPower_adjMatrix_real`, `probReach_adjMatrix_real`,
  `probReachLimit_adjMatrix_real_eq_one_iff`, and `probReachLimit_adjMatrix_real_eq_zero_iff`.
- **Single-walk lower bounds**: `walkWeight`, `walkWeight_le_probPower`,
  `walkWeight_le_probReach`, `arrowWalk_prod_le_probReach`, `finWalkToArrowWalk`,
  `finWalk_weight_le_probReach`, and `finWalk_prod_le_probReach`.
- **Service-class lifting**: `LiftedState`, `liftedDigraph`, `liftedDigraphProj`, `liftedWeight`,
  `collapseMatrix`, `liftedNodeReach`, and persistence theorems for boundedness, monotonicity,
  convergence, acyclic truncation at `|V| - 1` (`isAcyclic_liftedNodeReach_eq_card_sub_one`,
  `isAcyclic_liftedNodeReachLimit_eq`), stopping-test soundness
  (`isAcyclic_liftedNodeReach_stabilizes_of_eq`), diagonal unit mass, Boolean refinement,
  unweighted unit-rate recovery (`liftedNodeReach_unit_rates`), single-walk lower bounds
  (`liftedNodeReach_ge_finWalk_prod`), and `LMS_K` / `BRE_K` monotonicity.

## Source correspondence

- `\label{sec:formal-properties}`, and
  `\label{subsec:k-hop-series}` (Sections 6.5–6.6): unweighted-limit recovery of Boolean
  reachability, refinement of Boolean reachability, and Proposition 1 (generalized from simple
  paths of length `1 ≤ L ≤ K` to arbitrary directed walks of length `L ≤ K`);
- `\label{subsec:service-class-lifting}` (Section 6.7): service-class node splitting and
  persistence of model properties.

## Formalization Notes

- None in the bounds and lifting properties themselves (see `ErrataAndNonCollapse.lean` and
  `README.md#formalization-notes` for the Section 6.7 intermediate-collapse remark).
-/

public section

namespace Papers.arxiv_2508_21005

open scoped BigOperators

private theorem mul_mem_unitInterval {a b : ℝ} (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) :
    a * b ∈ unitInterval := by
  refine ⟨mul_nonneg ha.1 hb.1, ?_⟩
  calc
    a * b ≤ 1 * b := mul_le_mul_of_nonneg_right ha.2 hb.1
    _ = b := one_mul b
    _ ≤ 1 := hb.2

private theorem mul_mono_unitInterval {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : a₁ ∈ unitInterval)
    (_ha₂ : a₂ ∈ unitInterval) (hb₁ : b₁ ∈ unitInterval) (_hb₂ : b₂ ∈ unitInterval)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : a₁ * b₁ ≤ a₂ * b₂ :=
  mul_le_mul ha hb hb₁.1 (ha₁.1.trans ha)

private theorem adjMatrix_real_mem_unitInterval {V : Type*} (D : Digraph V) (i j : V) :
    D.adjMatrix ℝ i j ∈ unitInterval := by
  by_cases h : D.Adj i j
  · rw [D.adjMatrix_apply_of_adj h]
    exact ⟨zero_le_one, le_rfl⟩
  · rw [D.adjMatrix_apply_of_not_adj h]
    exact ⟨le_rfl, zero_le_one⟩

/-! ### 1. Refinement of Binary Reachability and Upper Bounds (Sec 6.5–6.6) -/

section BinaryRefinement

private theorem probPower_eq_zero_of_boolPow_eq_false {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (hW_le : ∀ i j, W i j ≤ D.adjMatrix ℝ i j)
    (h0l : ∀ b, mulOp 0 b = 0) (h0r : ∀ a, mulOp a 0 = 0) :
    ∀ k i j, boolPow (D.adjMatrix Bool) k i j = false → probPower W mulOp k i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hij
    rw [boolPow_zero, boolId_apply, decide_eq_false_iff_not] at hij
    rw [probPower_zero, Matrix.one_apply_ne hij]
  | succ k ih =>
    cases k with
    | zero =>
      intro i j hij
      rw [boolPow_one] at hij
      have hadj : ¬ D.Adj i j := by
        intro h
        rw [← adjMatrix_bool_eq_true_iff D i j] at h
        rw [h] at hij
        exact Bool.false_ne_true hij.symm
      have hle := hW_le i j
      rw [D.adjMatrix_apply_of_not_adj hadj] at hle
      rw [probPower_one]
      exact le_antisymm hle (hW i j)
    | succ m =>
      intro i j hij
      rw [boolPow_succ, ← Bool.not_eq_true, boolMatMul_eq_true_iff] at hij
      push Not at hij
      rw [probPower_succ_succ, probMatMul_apply, probUnionFinset_apply]
      have hzero : ∀ x : V, mulOp (probPower W mulOp (m + 1) i x) (W x j) = 0 := by
        intro x
        by_cases hx : boolPow (D.adjMatrix Bool) (m + 1) i x = true
        · have hadj : ¬ D.Adj x j := by
            rw [← adjMatrix_bool_eq_true_iff D x j]
            exact hij x hx
          have hle := hW_le x j
          rw [D.adjMatrix_apply_of_not_adj hadj] at hle
          rw [le_antisymm hle (hW x j), h0r]
        · rw [ih i x (Bool.eq_false_iff.mpr hx), h0l]
      have hprod : ∏ x : V, (1 - mulOp (probPower W mulOp (m + 1) i x) (W x j)) = 1 :=
        Finset.prod_eq_one fun x _ ↦ by rw [hzero x, sub_zero]
      linarith

private theorem probReach_eq_zero_of_boolReach_eq_false {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (hW_le : ∀ i j, W i j ≤ D.adjMatrix ℝ i j)
    (h0l : ∀ b, mulOp 0 b = 0) (h0r : ∀ a, mulOp a 0 = 0) :
    ∀ K i j, boolReach (D.adjMatrix Bool) K i j = false → probReach W mulOp K i j = 0 := by
  intro K
  induction K with
  | zero =>
    intro i j hij
    rw [boolReach_zero, boolId_apply, decide_eq_false_iff_not] at hij
    rw [probReach_zero, Matrix.one_apply_ne hij]
  | succ k ih =>
    intro i j hij
    rw [boolReach_succ, ← Bool.not_eq_true, boolMatOr_eq_true_iff] at hij
    push Not at hij
    rw [probReach_succ, probMatUnion_apply, probUnion_apply,
      ih i j (Bool.eq_false_iff.mpr hij.1),
      probPower_eq_zero_of_boolPow_eq_false hW hW_le h0l h0r (k + 1) i j
        (Bool.eq_false_iff.mpr hij.2)]
    norm_num

/-- Soundness of probabilistic compromise matrices with respect to Boolean `K`-hop reachability:
if `(P_K)_{ij} > 0`, then `(R_K)_{ij} = true`. -/
theorem probReach_pos_imp_boolReach {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (hW_le : ∀ i j, W i j ≤ D.adjMatrix ℝ i j)
    (h0l : ∀ b, mulOp 0 b = 0) (h0r : ∀ a, mulOp a 0 = 0)
    {K : ℕ} {i j : V} (hpos : 0 < probReach W mulOp K i j) :
    boolReach (D.adjMatrix Bool) K i j = true := by
  by_contra hnot
  have hz := probReach_eq_zero_of_boolReach_eq_false hW hW_le h0l h0r K i j
    (Bool.eq_false_iff.mpr hnot)
  linarith

/-- Entrywise upper bound by Boolean reachability: `0 ≤ (P_K)_{ij}` and `(P_K)_{ij}` is bounded
above by the `(0, 1)`-indicator of `(R_K)_{ij} = true`. -/
theorem probReach_le_boolReach_indicator {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hW : ∀ i j, W i j ∈ unitInterval) (hW_le : ∀ i j, W i j ≤ D.adjMatrix ℝ i j)
    (h0l : ∀ b, mulOp 0 b = 0) (h0r : ∀ a, mulOp a 0 = 0) (K : ℕ) (i j : V) :
    0 ≤ probReach W mulOp K i j ∧
      probReach W mulOp K i j ≤ if boolReach (D.adjMatrix Bool) K i j = true then 1 else 0 := by
  have hmem := probReach_mem_unitInterval hMul hW K i j
  refine ⟨hmem.1, ?_⟩
  split_ifs with hreach
  · exact hmem.2
  · have hz := probReach_eq_zero_of_boolReach_eq_false (fun x y ↦ (hW x y).1) hW_le h0l h0r
      K i j (Bool.eq_false_iff.mpr hreach)
    exact hz.le

/-- Soundness of the limiting compromise matrix `P_∞` with respect to transitive reachability in
`D`. -/
theorem probReachLimit_pos_imp_reflTransGen {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hW : ∀ i j, W i j ∈ unitInterval) (hW_le : ∀ i j, W i j ≤ D.adjMatrix ℝ i j)
    (h0l : ∀ b, mulOp 0 b = 0) (h0r : ∀ a, mulOp a 0 = 0)
    {i j : V} (hpos : 0 < probReachLimit W mulOp i j) :
    Relation.ReflTransGen D.Adj i j := by
  by_contra hnot
  have hzero : ∀ k : ℕ, probReach W mulOp k i j = 0 := by
    intro k
    have hbf : boolReach (D.adjMatrix Bool) k i j = false := by
      rw [Bool.eq_false_iff]
      intro htrue
      exact hnot ((boolReach_adjMatrix_eq_true_iff_reachesWithin D k i j).mp htrue).reflTransGen
    exact probReach_eq_zero_of_boolReach_eq_false (fun x y ↦ (hW x y).1) hW_le h0l h0r k i j hbf
  have hlim0 : probReachLimit W mulOp i j = 0 := by
    rw [probReachLimit_apply]
    simp_rw [hzero]
    simp
  linarith

/-- In the unweighted unit-weight limit `W = D.adjMatrix ℝ` under `(· * ·)`, the `k`-hop power
matrix `W_k` coincides with the `(0, 1)`-indicator of the Boolean matrix power `A^[k]`. -/
theorem probPower_adjMatrix_real {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (k : ℕ) (i j : V) :
    probPower (D.adjMatrix ℝ) (· * ·) k i j =
      if boolPow (D.adjMatrix Bool) k i j = true then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    rw [probPower_zero, boolPow_zero, boolId_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, Matrix.one_apply_ne]
  | succ k ih =>
    cases k with
    | zero =>
      rw [probPower_one, boolPow_one]
      by_cases hadj : D.Adj i j
      · have htrue : D.adjMatrix Bool i j = true := (adjMatrix_bool_eq_true_iff D i j).mpr hadj
        rw [D.adjMatrix_apply_of_adj hadj, htrue]
        simp
      · have hfalse : D.adjMatrix Bool i j = false := by
          rw [Bool.eq_false_iff]
          intro h
          rw [adjMatrix_bool_eq_true_iff] at h
          exact hadj h
        rw [D.adjMatrix_apply_of_not_adj hadj, hfalse]
        simp
    | succ m =>
      rw [probPower_succ_succ, probMatMul_apply, boolPow_succ]
      have hterm : ∀ x : V,
          probPower (D.adjMatrix ℝ) (· * ·) (m + 1) i x * D.adjMatrix ℝ x j =
            if boolPow (D.adjMatrix Bool) (m + 1) i x = true ∧
              D.adjMatrix Bool x j = true
            then 1 else 0 := by
        intro x
        rw [ih i x]
        by_cases h1 : boolPow (D.adjMatrix Bool) (m + 1) i x = true
        · by_cases h2 : D.adjMatrix Bool x j = true
          · have hadj : D.Adj x j := (adjMatrix_bool_eq_true_iff D x j).mp h2
            simp [h1, h2, D.adjMatrix_apply_of_adj hadj]
          · have hadj : ¬ D.Adj x j := by
              rw [← adjMatrix_bool_eq_true_iff D x j]
              exact h2
            simp [h1, h2, D.adjMatrix_apply_of_not_adj hadj]
        · simp [h1]
      split_ifs with hex
      · rw [boolMatMul_eq_true_iff] at hex
        obtain ⟨x, hx1, hx2⟩ := hex
        rw [probUnionFinset_eq_one_iff]
        refine ⟨x, Finset.mem_univ x, ?_⟩
        rw [hterm x]
        simp [hx1, hx2]
      · rw [boolMatMul_eq_true_iff] at hex
        push Not at hex
        rw [probUnionFinset_apply]
        have hprod : ∏ x : V,
            (1 - probPower (D.adjMatrix ℝ) (· * ·) (m + 1) i x * D.adjMatrix ℝ x j) = 1 := by
          refine Finset.prod_eq_one fun x _ ↦ ?_
          rw [hterm x]
          have hnot : ¬ (boolPow (D.adjMatrix Bool) (m + 1) i x = true ∧
              D.adjMatrix Bool x j = true) := fun h ↦ hex x h.1 h.2
          rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot, sub_zero]
        linarith

/-- In the unweighted unit-weight limit `W = D.adjMatrix ℝ` under `(· * ·)`, the `K`-hop
probabilistic reachability matrix `P_K` recovers the `(0, 1)`-indicator of Boolean `K`-hop
reachability `R_K`. -/
theorem probReach_adjMatrix_real {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (K : ℕ) (i j : V) :
    probReach (D.adjMatrix ℝ) (· * ·) K i j =
      if boolReach (D.adjMatrix Bool) K i j = true then 1 else 0 := by
  induction K with
  | zero =>
    rw [probReach_zero, boolReach_zero, boolId_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, Matrix.one_apply_ne]
  | succ k ih =>
    rw [probReach_succ, probMatUnion_apply, ih, probPower_adjMatrix_real D (k + 1) i j,
      boolReach_succ, boolMatOr_apply]
    cases boolReach (D.adjMatrix Bool) k i j <;>
      cases boolPow (D.adjMatrix Bool) (k + 1) i j <;> simp

/-- In the unweighted unit-weight limit `W = D.adjMatrix ℝ` under `(· * ·)`, the limiting entry
`(P_∞)_{ij}` equals `1` iff `j` is reachable from `i` in `D`. -/
theorem probReachLimit_adjMatrix_real_eq_one_iff {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (i j : V) :
    probReachLimit (D.adjMatrix ℝ) (· * ·) i j = 1 ↔ Relation.ReflTransGen D.Adj i j := by
  have hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, a * b ∈ unitInterval :=
    fun _ ha _ hb ↦ mul_mem_unitInterval ha hb
  have hW : ∀ x y, D.adjMatrix ℝ x y ∈ unitInterval := adjMatrix_real_mem_unitInterval D
  constructor
  · intro heq
    have hpos : 0 < probReachLimit (D.adjMatrix ℝ) (· * ·) i j := by linarith
    exact probReachLimit_pos_imp_reflTransGen hW (fun _ _ ↦ le_rfl)
      (fun b ↦ zero_mul b) (fun a ↦ mul_zero a) hpos
  · intro hreach
    have hbool : boolReach (D.adjMatrix Bool) (Fintype.card V - 1) i j = true :=
      (boolReach_adjMatrix_card_sub_one_iff_reflTransGen D i j).mpr hreach
    have hval : probReach (D.adjMatrix ℝ) (· * ·) (Fintype.card V - 1) i j = 1 := by
      rw [probReach_adjMatrix_real, hbool]
      simp
    have hle : 1 ≤ probReachLimit (D.adjMatrix ℝ) (· * ·) i j :=
      hval ▸ probReach_le_probReachLimit hMul hW (Fintype.card V - 1) i j
    exact le_antisymm (probReachLimit_mem_unitInterval hMul hW i j).2 hle

/-- In the unweighted unit-weight limit `W = D.adjMatrix ℝ` under `(· * ·)`, the limiting entry
`(P_∞)_{ij}` equals `0` iff `j` is not reachable from `i` in `D`. -/
theorem probReachLimit_adjMatrix_real_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (i j : V) :
    probReachLimit (D.adjMatrix ℝ) (· * ·) i j = 0 ↔ ¬ Relation.ReflTransGen D.Adj i j := by
  constructor
  · intro hzero hreach
    have hone := (probReachLimit_adjMatrix_real_eq_one_iff D i j).mpr hreach
    linarith
  · intro hnot
    have hzero : ∀ k : ℕ, probReach (D.adjMatrix ℝ) (· * ·) k i j = 0 := by
      intro k
      have hbf : boolReach (D.adjMatrix Bool) k i j = false := by
        rw [Bool.eq_false_iff]
        intro htrue
        exact hnot ((boolReach_adjMatrix_eq_true_iff_reachesWithin D k i j).mp htrue).reflTransGen
      rw [probReach_adjMatrix_real, hbf]
      simp
    rw [probReachLimit_apply]
    simp_rw [hzero]
    simp

end BinaryRefinement

/-! ### 2. Single-Path Product Lower Bound (Sec 6.6) -/

section SinglePathLowerBound

private def foldWalkWeight (mulOp : ℝ → ℝ → ℝ) : List ℝ → ℝ
  | [] => 1
  | a :: l => l.foldl mulOp a

private theorem foldl_mem_unitInterval {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval) :
    ∀ (l : List ℝ) (a : ℝ), a ∈ unitInterval → (∀ x ∈ l, x ∈ unitInterval) →
      l.foldl mulOp a ∈ unitInterval
  | [], _, ha, _ => ha
  | b :: t, a, ha, hl =>
    foldl_mem_unitInterval hMulUnit t (mulOp a b)
      (hMulUnit a ha b (hl b List.mem_cons_self))
      fun x hx ↦ hl x (List.mem_cons_of_mem b hx)

private theorem foldWalkWeight_mem_unitInterval {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval) :
    ∀ (l : List ℝ), (∀ x ∈ l, x ∈ unitInterval) → foldWalkWeight mulOp l ∈ unitInterval
  | [], _ => ⟨zero_le_one, le_rfl⟩
  | a :: l, hl =>
    foldl_mem_unitInterval hMulUnit l a (hl a List.mem_cons_self)
      fun x hx ↦ hl x (List.mem_cons_of_mem a hx)

private theorem foldWalkWeight_mul_eq_prod :
    ∀ (l : List ℝ), foldWalkWeight (· * ·) l = l.prod
  | [] => rfl
  | a :: l => by
    change l.foldl (· * ·) a = (a :: l).prod
    induction l generalizing a with
    | nil => simp
    | cons b t ih =>
      rw [List.foldl_cons, ih (a * b), List.prod_cons, List.prod_cons, List.prod_cons, mul_assoc]

private theorem foldWalkWeight_concat {mulOp : ℝ → ℝ → ℝ} (a b : ℝ) (l : List ℝ) :
    foldWalkWeight mulOp (a :: (l ++ [b])) = mulOp (foldWalkWeight mulOp (a :: l)) b := by
  change (l ++ [b]).foldl mulOp a = mulOp (l.foldl mulOp a) b
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Left-associated weight composition of a directed walk along matrix `W` under scalar step
operator `mulOp`, taking value `1` on empty walks and `W u v` on single-arc walks. -/
def walkWeight {V : Type*} {D : Digraph V} (W : Matrix V V ℝ) (mulOp : ℝ → ℝ → ℝ)
    {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) : ℝ :=
  foldWalkWeight mulOp (p.arrows.map fun a ↦ W a.1 a.2.1)

/-- Definitional base equation of `walkWeight` on the empty walk. -/
@[simp]
theorem walkWeight_nil {V : Type*} {D : Digraph V} (W : Matrix V V ℝ) (mulOp : ℝ → ℝ → ℝ)
    (u : V) : walkWeight W mulOp (TauCeti.ArrowWalk.nil (Q := D.AdjHom) u) = 1 := by
  simp [walkWeight, TauCeti.ArrowWalk.arrows_nil, foldWalkWeight]

/-- Definitional equation of `walkWeight` on a single-arc walk. -/
@[simp]
theorem walkWeight_single {V : Type*} {D : Digraph V} (W : Matrix V V ℝ) (mulOp : ℝ → ℝ → ℝ)
    {u v : V} (e : D.AdjHom u v) :
    walkWeight W mulOp ((TauCeti.ArrowWalk.nil u).cons e) = W u v := by
  simp [walkWeight, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil, foldWalkWeight]

/-- Definitional step equation of `walkWeight` when extending a nonempty walk by one arc. -/
@[simp]
theorem walkWeight_cons_cons {V : Type*} {D : Digraph V} (W : Matrix V V ℝ) (mulOp : ℝ → ℝ → ℝ)
    {u w z v : V} (q : TauCeti.ArrowWalk D.AdjHom u w) (e₁ : D.AdjHom w z)
    (e₂ : D.AdjHom z v) :
    walkWeight W mulOp ((q.cons e₁).cons e₂) =
      mulOp (walkWeight W mulOp (q.cons e₁)) (W z v) := by
  simp only [walkWeight, TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_cons,
    List.map_nil]
  cases hmap : q.arrows.map (fun a : Σ x y, D.AdjHom x y ↦ W a.1 a.2.1) with
  | nil =>
    simp [foldWalkWeight]
  | cons a l =>
    rw [List.cons_append]
    exact foldWalkWeight_concat a (W z v) (l ++ [W w z])

/-- Under `hMulUnit`, the walk weight of any directed walk lies in `[0, 1]`. -/
theorem walkWeight_mem_unitInterval {V : Type*} {D : Digraph V} {W : Matrix V V ℝ}
    {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hW : ∀ i j, W i j ∈ unitInterval) {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) : walkWeight W mulOp p ∈ unitInterval := by
  refine foldWalkWeight_mem_unitInterval hMulUnit _ fun x hx ↦ ?_
  rw [List.mem_map] at hx
  rcases hx with ⟨a, _, rfl⟩
  exact hW a.1 a.2.1

/-- Under `(· * ·)`, `walkWeight` equals the list product of edge weights along the walk. -/
theorem walkWeight_mul_eq_prod {V : Type*} {D : Digraph V} (W : Matrix V V ℝ) {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    walkWeight W (· * ·) p = (p.arrows.map fun a ↦ W a.1 a.2.1).prod :=
  foldWalkWeight_mul_eq_prod _

/-- Each directed walk of length `p.length` contributes at least `walkWeight W mulOp p` to the
`p.length`-hop power matrix `W_{p.length}`. -/
theorem walkWeight_le_probPower {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hMulMono : ∀ a₁ a₂ b₁ b₂, a₁ ∈ unitInterval → a₂ ∈ unitInterval →
      b₁ ∈ unitInterval → b₂ ∈ unitInterval → a₁ ≤ a₂ → b₁ ≤ b₂ → mulOp a₁ b₁ ≤ mulOp a₂ b₂)
    (hW : ∀ i j, W i j ∈ unitInterval) {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    walkWeight W mulOp p ≤ probPower W mulOp p.length u v := by
  induction p with
  | nil => simp
  | @cons w z q e ih =>
    cases q with
    | nil =>
      change walkWeight W mulOp ((TauCeti.ArrowWalk.nil (Q := D.AdjHom) u).cons e) ≤
        probPower W mulOp 1 u z
      simp
    | @cons x _ q' e' =>
      change walkWeight W mulOp
          (TauCeti.ArrowWalk.cons (Q := D.AdjHom)
            (TauCeti.ArrowWalk.cons (Q := D.AdjHom) q' e') e) ≤
        probPower W mulOp
          (TauCeti.ArrowWalk.length (Q := D.AdjHom)
            (TauCeti.ArrowWalk.cons (Q := D.AdjHom) q' e') + 1) u z
      rw [walkWeight_cons_cons]
      have hlen : TauCeti.ArrowWalk.length (Q := D.AdjHom)
          (TauCeti.ArrowWalk.cons (Q := D.AdjHom) q' e') =
          TauCeti.ArrowWalk.length (Q := D.AdjHom) q' + 1 := rfl
      rw [hlen, probPower_succ_succ, probMatMul_apply]
      have hle1 : mulOp
          (walkWeight W mulOp (TauCeti.ArrowWalk.cons (Q := D.AdjHom) q' e')) (W w z) ≤
          mulOp (probPower W mulOp
            (TauCeti.ArrowWalk.length (Q := D.AdjHom) q' + 1) u w) (W w z) :=
        hMulMono _ _ _ _
          (walkWeight_mem_unitInterval hMulUnit hW
            (TauCeti.ArrowWalk.cons (Q := D.AdjHom) q' e'))
          (probPower_mem_unitInterval hMulUnit hW
            (TauCeti.ArrowWalk.length (Q := D.AdjHom) q' + 1) u w)
          (hW w z) (hW w z) ih le_rfl
      have hle2 : mulOp (probPower W mulOp
            (TauCeti.ArrowWalk.length (Q := D.AdjHom) q' + 1) u w) (W w z) ≤
          probUnionFinset Finset.univ
            (fun m ↦ mulOp (probPower W mulOp
              (TauCeti.ArrowWalk.length (Q := D.AdjHom) q' + 1) u m) (W m z)) :=
        le_probUnionFinset_of_mem
          (fun m _ ↦ hMulUnit _ (probPower_mem_unitInterval hMulUnit hW
            (TauCeti.ArrowWalk.length (Q := D.AdjHom) q' + 1) u m) _ (hW m z))
          (Finset.mem_univ w)
      exact hle1.trans hle2

/-- Single-walk product lower bound for general step operators `mulOp`: if `p` is a directed walk
from `i` to `j` with `p.length ≤ K`, then `(P_K)_{ij} ≥ walkWeight W mulOp p`. -/
theorem walkWeight_le_probReach {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hMulMono : ∀ a₁ a₂ b₁ b₂, a₁ ∈ unitInterval → a₂ ∈ unitInterval →
      b₁ ∈ unitInterval → b₂ ∈ unitInterval → a₁ ≤ a₂ → b₁ ≤ b₂ → mulOp a₁ b₁ ≤ mulOp a₂ b₂)
    (hW : ∀ i j, W i j ∈ unitInterval) {K : ℕ} {i j : V}
    {p : TauCeti.ArrowWalk D.AdjHom i j} (hK : p.length ≤ K) :
    walkWeight W mulOp p ≤ probReach W mulOp K i j := by
  calc
    walkWeight W mulOp p ≤ probPower W mulOp p.length i j :=
      walkWeight_le_probPower hMulUnit hMulMono hW p
    _ ≤ probReach W mulOp p.length i j := probPower_le_probReach hMulUnit hW p.length i j
    _ ≤ probReach W mulOp K i j := probReach_mono hMulUnit hW hK i j

/-- Single-walk product lower bound under scalar multiplication `(· * ·)` (`ArrowWalk` form,
valid for arbitrary directed walks of length `≤ K`). -/
theorem arrowWalk_prod_le_probReach {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {W : Matrix V V ℝ} (hW : ∀ i j, W i j ∈ unitInterval) {K : ℕ} {i j : V}
    {p : TauCeti.ArrowWalk D.AdjHom i j} (hK : p.length ≤ K) :
    (p.arrows.map fun a ↦ W a.1 a.2.1).prod ≤ probReach W (· * ·) K i j := by
  rw [← walkWeight_mul_eq_prod W p]
  exact walkWeight_le_probReach (fun _ ha _ hb ↦ mul_mem_unitInterval ha hb)
    (fun _ _ _ _ ha₁ ha₂ hb₁ hb₂ ↦ mul_mono_unitInterval ha₁ ha₂ hb₁ hb₂) hW hK

/-- Convert an indexed directed walk `v : Fin (L + 1) → V` into a `TauCeti.ArrowWalk` from
`v 0` to `v (Fin.last L)`. -/
def finWalkToArrowWalk {V : Type*} {D : Digraph V} :
    ∀ {L : ℕ} (v : Fin (L + 1) → V),
      (∀ r : Fin L, D.Adj (v r.castSucc) (v r.succ)) →
      TauCeti.ArrowWalk D.AdjHom (v 0) (v (Fin.last L))
  | 0, v, _ => TauCeti.ArrowWalk.nil (v 0)
  | L + 1, v, hstep =>
    let v' : Fin (L + 1) → V := fun r ↦ v r.castSucc
    have hstep' : ∀ r : Fin L, D.Adj (v' r.castSucc) (v' r.succ) := fun r ↦ hstep r.castSucc
    (finWalkToArrowWalk v' hstep').cons ⟨hstep (Fin.last L)⟩

/-- Base equation of `finWalkToArrowWalk` at length `0`. -/
theorem finWalkToArrowWalk_zero {V : Type*} {D : Digraph V} (v : Fin 1 → V)
    (hstep : ∀ r : Fin 0, D.Adj (v r.castSucc) (v r.succ)) :
    finWalkToArrowWalk v hstep = TauCeti.ArrowWalk.nil (v 0) := by rfl

/-- Recursive step equation of `finWalkToArrowWalk` at length `L + 1`. -/
theorem finWalkToArrowWalk_succ {V : Type*} {D : Digraph V} {L : ℕ} (v : Fin (L + 2) → V)
    (hstep : ∀ r : Fin (L + 1), D.Adj (v r.castSucc) (v r.succ)) :
    finWalkToArrowWalk v hstep =
      (finWalkToArrowWalk (fun r : Fin (L + 1) ↦ v r.castSucc)
        (fun r ↦ hstep r.castSucc)).cons ⟨hstep (Fin.last L)⟩ := by rfl

/-- Length of `finWalkToArrowWalk v hstep` equals `L`. -/
@[simp]
theorem finWalkToArrowWalk_length {V : Type*} {D : Digraph V} :
    ∀ {L : ℕ} (v : Fin (L + 1) → V) (hstep : ∀ r : Fin L, D.Adj (v r.castSucc) (v r.succ)),
      (finWalkToArrowWalk v hstep).length = L
  | 0, _, _ => rfl
  | L + 1, v, hstep => by
    change (finWalkToArrowWalk (fun r : Fin (L + 1) ↦ v r.castSucc)
      (fun r ↦ hstep r.castSucc)).length + 1 = L + 1
    rw [finWalkToArrowWalk_length]

/-- Under `(· * ·)`, the edge-weight product of `finWalkToArrowWalk v hstep` equals
`∏ r : Fin L, W (v r.castSucc) (v r.succ)`. -/
theorem finWalkToArrowWalk_prod {V : Type*} {D : Digraph V} (W : Matrix V V ℝ) :
    ∀ {L : ℕ} (v : Fin (L + 1) → V) (hstep : ∀ r : Fin L, D.Adj (v r.castSucc) (v r.succ)),
      ((finWalkToArrowWalk v hstep).arrows.map fun a ↦ W a.1 a.2.1).prod =
        ∏ r : Fin L, W (v r.castSucc) (v r.succ)
  | 0, _, _ => by simp [finWalkToArrowWalk, TauCeti.ArrowWalk.arrows_nil]
  | L + 1, v, hstep => by
    have ih := finWalkToArrowWalk_prod W (fun r : Fin (L + 1) ↦ v r.castSucc)
      (fun r ↦ hstep r.castSucc)
    change (((finWalkToArrowWalk (fun r : Fin (L + 1) ↦ v r.castSucc)
        (fun r ↦ hstep r.castSucc)).cons ⟨hstep (Fin.last L)⟩).arrows.map
      fun a ↦ W a.1 a.2.1).prod = _
    rw [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.prod_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, ih, Fin.prod_univ_castSucc]
    rfl

/-- Single-walk weight lower bound for general step operators `mulOp` (`Fin (L + 1) → V`
indexed-walk form, valid for arbitrary directed walks of length `L ≤ K`). -/
theorem finWalk_weight_le_probReach {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {W : Matrix V V ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hMulMono : ∀ a₁ a₂ b₁ b₂, a₁ ∈ unitInterval → a₂ ∈ unitInterval →
      b₁ ∈ unitInterval → b₂ ∈ unitInterval → a₁ ≤ a₂ → b₁ ≤ b₂ → mulOp a₁ b₁ ≤ mulOp a₂ b₂)
    (hW : ∀ i j, W i j ∈ unitInterval) {K L : ℕ} (hLK : L ≤ K) {i j : V}
    (v : Fin (L + 1) → V) (h0 : v 0 = i) (hlast : v (Fin.last L) = j)
    (hstep : ∀ r : Fin L, D.Adj (v r.castSucc) (v r.succ)) :
    walkWeight W mulOp (finWalkToArrowWalk v hstep) ≤ probReach W mulOp K i j := by
  have hlen : (finWalkToArrowWalk v hstep).length ≤ K :=
    (finWalkToArrowWalk_length v hstep).symm ▸ hLK
  have hle := walkWeight_le_probReach hMulUnit hMulMono hW hlen
  subst h0 hlast
  exact hle

/-- Single-walk product lower bound under scalar multiplication `(· * ·)` (`Fin (L + 1) → V`
indexed-walk form, valid for arbitrary directed walks of length `L ≤ K`). -/
theorem finWalk_prod_le_probReach {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {W : Matrix V V ℝ} (hW : ∀ i j, W i j ∈ unitInterval)
    {K L : ℕ} (hLK : L ≤ K) {i j : V} (v : Fin (L + 1) → V)
    (h0 : v 0 = i) (hlast : v (Fin.last L) = j)
    (hstep : ∀ r : Fin L, D.Adj (v r.castSucc) (v r.succ)) :
    ∏ r : Fin L, W (v r.castSucc) (v r.succ) ≤ probReach W (· * ·) K i j := by
  have hle := finWalk_weight_le_probReach (fun _ ha _ hb ↦ mul_mem_unitInterval ha hb)
    (fun _ _ _ _ ha₁ ha₂ hb₁ hb₂ ↦ mul_mono_unitInterval ha₁ ha₂ hb₁ hb₂)
    hW hLK v h0 hlast hstep
  rwa [walkWeight_mul_eq_prod, finWalkToArrowWalk_prod] at hle

end SinglePathLowerBound

/-! ### 3. Service-Class Lifting via Node Splitting (Sec 6.7) -/

section ServiceClassLifting

/-- Lifted state space `V↑ = {(v, s) : s ∈ S(v)}` for service-class node splitting. -/
abbrev LiftedState {V Service : Type*} (S : V → Finset Service) : Type _ :=
  (v : V) × {s : Service // s ∈ S v}

/-- Lifted directed graph on `LiftedState S` induced by base adjacency `D.Adj x.1 y.1`. -/
def liftedDigraph {V Service : Type*} (D : Digraph V) (S : V → Finset Service) :
    Digraph (LiftedState S) where
  Adj x y := D.Adj x.1 y.1

/-- Definitional unfolding of `liftedDigraph`. -/
lemma liftedDigraph_def {V Service : Type*} (D : Digraph V) (S : V → Finset Service) :
    liftedDigraph D S = ⟨fun x y : LiftedState S ↦ D.Adj x.1 y.1⟩ := by rfl

/-- Adjacency characterization for `liftedDigraph`. -/
@[simp]
theorem liftedDigraph_adj {V Service : Type*} (D : Digraph V) (S : V → Finset Service)
    (x y : LiftedState S) : (liftedDigraph D S).Adj x y ↔ D.Adj x.1 y.1 := by rfl

/-- Projection from `liftedDigraph D S` onto `D` as a digraph homomorphism. -/
def liftedDigraphProj {V Service : Type*} (D : Digraph V) (S : V → Finset Service) :
    (liftedDigraph D S).Hom D where
  toFun x := x.1
  map_rel' h := h

/-- Acyclicity of `D` implies acyclicity of `liftedDigraph D S`. -/
theorem isAcyclic_liftedDigraph {V Service : Type*} {D : Digraph V}
    (S : V → Finset Service) (hD : D.IsAcyclic) : (liftedDigraph D S).IsAcyclic :=
  Digraph.Hom.isAcyclic_of_codomain (liftedDigraphProj D S) hD

/-- Looplessness of `D` implies looplessness of `liftedDigraph D S`. -/
theorem isLoopless_liftedDigraph {V Service : Type*} {D : Digraph V}
    (S : V → Finset Service) (hD : D.IsLoopless) : (liftedDigraph D S).IsLoopless :=
  fun x hx ↦ hD x.1 hx

/-- Lifted one-hop transition matrix `W↑`: entry `(u, s_in) → (v, s_out)` equals `π s_in` when
`D.Adj u v` and `0` otherwise. -/
noncomputable def liftedWeight {V Service : Type*} (D : Digraph V) (S : V → Finset Service)
    (π : Service → ℝ) : Matrix (LiftedState S) (LiftedState S) ℝ :=
  Matrix.of fun x y ↦ by classical exact if D.Adj x.1 y.1 then π x.2.1 else 0

/-- Evaluative characterization of `liftedWeight` for a decidable adjacency relation. -/
@[simp]
theorem liftedWeight_apply {V Service : Type*} (D : Digraph V) [DecidableRel D.Adj]
    (S : V → Finset Service) (π : Service → ℝ) (x y : LiftedState S) :
    liftedWeight D S π x y = if D.Adj x.1 y.1 then π x.2.1 else 0 := by
  classical simp [liftedWeight]

/-- Evaluation of `liftedWeight` on an adjacent pair of vertices. -/
theorem liftedWeight_apply_of_adj {V Service : Type*} {D : Digraph V} (S : V → Finset Service)
    (π : Service → ℝ) {x y : LiftedState S} (h : D.Adj x.1 y.1) :
    liftedWeight D S π x y = π x.2.1 := by
  classical simp [liftedWeight, h]

/-- Evaluation of `liftedWeight` on a non-adjacent pair of vertices. -/
theorem liftedWeight_apply_of_not_adj {V Service : Type*} {D : Digraph V}
    (S : V → Finset Service) (π : Service → ℝ) {x y : LiftedState S} (h : ¬ D.Adj x.1 y.1) :
    liftedWeight D S π x y = 0 := by
  classical simp [liftedWeight, h]

/-- Every entry of `liftedWeight D S π` lies in `[0, 1]` whenever `π` maps into `[0, 1]`. -/
theorem liftedWeight_mem_unitInterval {V Service : Type*} (D : Digraph V)
    (S : V → Finset Service) {π : Service → ℝ} (hπ : ∀ s, π s ∈ unitInterval)
    (x y : LiftedState S) : liftedWeight D S π x y ∈ unitInterval := by
  by_cases h : D.Adj x.1 y.1
  · rw [liftedWeight_apply_of_adj S π h]; exact hπ x.2.1
  · rw [liftedWeight_apply_of_not_adj S π h]; exact ⟨le_rfl, zero_le_one⟩

/-- Every entry of `liftedWeight D S π` is strictly less than `1` whenever every service rate
satisfies `π s < 1`. -/
theorem liftedWeight_lt_one {V Service : Type*} (D : Digraph V) (S : V → Finset Service)
    {π : Service → ℝ} (hπ : ∀ s, π s < 1) (x y : LiftedState S) :
    liftedWeight D S π x y < 1 := by
  by_cases h : D.Adj x.1 y.1
  · rw [liftedWeight_apply_of_adj S π h]; exact hπ x.2.1
  · rw [liftedWeight_apply_of_not_adj S π h]; exact zero_lt_one

/-- Entrywise upper bound `W↑ ≤ A↑` against the adjacency matrix of `liftedDigraph D S`. -/
theorem liftedWeight_le_adjMatrix {V Service : Type*} (D : Digraph V)
    (S : V → Finset Service) {π : Service → ℝ} (hπ : ∀ s, π s ∈ unitInterval)
    (x y : LiftedState S) :
    liftedWeight D S π x y ≤ (liftedDigraph D S).adjMatrix ℝ x y := by
  by_cases h : D.Adj x.1 y.1
  · have h' : (liftedDigraph D S).Adj x y := h
    rw [liftedWeight_apply_of_adj S π h, Digraph.adjMatrix_apply_of_adj h']
    exact (hπ x.2.1).2
  · have h' : ¬ (liftedDigraph D S).Adj x y := h
    rw [liftedWeight_apply_of_not_adj S π h, Digraph.adjMatrix_apply_of_not_adj h']

/-- Double noisy-OR collapse from lifted state matrices back to node-level matrices. -/
noncomputable def collapseMatrix {V Service : Type*} (S : V → Finset Service)
    (M : Matrix (LiftedState S) (LiftedState S) ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦
    probUnionFinset (S u).attach fun s ↦
      probUnionFinset (S v).attach fun t ↦ M ⟨u, s⟩ ⟨v, t⟩

/-- Definitional unfolding of `collapseMatrix`. -/
lemma collapseMatrix_def {V Service : Type*} (S : V → Finset Service)
    (M : Matrix (LiftedState S) (LiftedState S) ℝ) :
    collapseMatrix S M =
      Matrix.of fun u v ↦
        probUnionFinset (S u).attach fun s ↦
          probUnionFinset (S v).attach fun t ↦ M ⟨u, s⟩ ⟨v, t⟩ := by rfl

/-- Entrywise evaluation of `collapseMatrix`. -/
@[simp]
theorem collapseMatrix_apply {V Service : Type*} (S : V → Finset Service)
    (M : Matrix (LiftedState S) (LiftedState S) ℝ) (u v : V) :
    collapseMatrix S M u v =
      probUnionFinset (S u).attach fun s ↦
        probUnionFinset (S v).attach fun t ↦ M ⟨u, s⟩ ⟨v, t⟩ := by rfl

/-- Node-level `K`-hop compromise probability matrix obtained by iterating in lifted space and
collapsing once via double noisy-OR. -/
noncomputable def liftedNodeReach {V Service : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Service] (D : Digraph V) (S : V → Finset Service) (π : Service → ℝ)
    (mulOp : ℝ → ℝ → ℝ) (K : ℕ) : Matrix V V ℝ :=
  collapseMatrix S (probReach (liftedWeight D S π) mulOp K)

/-- Entrywise evaluation of `liftedNodeReach`. -/
@[simp]
theorem liftedNodeReach_apply {V Service : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Service] (D : Digraph V) (S : V → Finset Service) (π : Service → ℝ)
    (mulOp : ℝ → ℝ → ℝ) (K : ℕ) (u v : V) :
    liftedNodeReach D S π mulOp K u v =
      collapseMatrix S (probReach (liftedWeight D S π) mulOp K) u v := by rfl

/-- Boundedness of `collapseMatrix` on `[0, 1]`-valued lifted matrices. -/
theorem collapseMatrix_mem_unitInterval {V Service : Type*} (S : V → Finset Service)
    {M : Matrix (LiftedState S) (LiftedState S) ℝ} (hM : ∀ x y, M x y ∈ unitInterval)
    (u v : V) : collapseMatrix S M u v ∈ unitInterval := by
  rw [collapseMatrix_apply]
  exact probUnionFinset_mem_unitInterval fun s _ ↦
    probUnionFinset_mem_unitInterval fun t _ ↦ hM ⟨u, s⟩ ⟨v, t⟩

/-- Entrywise monotonicity of `collapseMatrix` on `[0, 1]`-valued lifted matrices. -/
theorem collapseMatrix_mono {V Service : Type*} (S : V → Finset Service)
    {M₁ M₂ : Matrix (LiftedState S) (LiftedState S) ℝ}
    (hM₂ : ∀ x y, M₂ x y ∈ unitInterval) (hle : ∀ x y, M₁ x y ≤ M₂ x y) (u v : V) :
    collapseMatrix S M₁ u v ≤ collapseMatrix S M₂ u v := by
  simp only [collapseMatrix_apply]
  refine probUnionFinset_le_of_forall_le
    (fun s _ ↦ probUnionFinset_mem_unitInterval fun t _ ↦ hM₂ ⟨u, s⟩ ⟨v, t⟩) ?_
  intro s _
  exact probUnionFinset_le_of_forall_le (fun t _ ↦ hM₂ ⟨u, s⟩ ⟨v, t⟩) fun t _ ↦ hle ⟨u, s⟩ ⟨v, t⟩

/-- Persistence of `[0, 1]` boundedness for node-level lifted reach matrices. -/
theorem liftedNodeReach_mem_unitInterval {V Service : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Service] (D : Digraph V) (S : V → Finset Service) {π : Service → ℝ}
    {mulOp : ℝ → ℝ → ℝ}
    (hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hπ : ∀ s, π s ∈ unitInterval) (K : ℕ) (u v : V) :
    liftedNodeReach D S π mulOp K u v ∈ unitInterval :=
  collapseMatrix_mem_unitInterval S
    (probReach_mem_unitInterval hMul (liftedWeight_mem_unitInterval D S hπ) K) u v

/-- Persistence of hop-count monotonicity for node-level lifted reach matrices. -/
theorem liftedNodeReach_mono {V Service : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Service] {D : Digraph V} {S : V → Finset Service} {π : Service → ℝ}
    {mulOp : ℝ → ℝ → ℝ}
    (hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hπ : ∀ s, π s ∈ unitInterval) {k l : ℕ} (hkl : k ≤ l) (u v : V) :
    liftedNodeReach D S π mulOp k u v ≤ liftedNodeReach D S π mulOp l u v :=
  collapseMatrix_mono S
    (probReach_mem_unitInterval hMul (liftedWeight_mem_unitInterval D S hπ) l)
    (probReach_mono hMul (liftedWeight_mem_unitInterval D S hπ) hkl) u v

/-- Persistence of monotonicity in pivot rates and base digraph inclusion under lifting. -/
theorem liftedNodeReach_mono_digraph_rate {V Service : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Service] {D₁ D₂ : Digraph V} (hD : D₁ ≤ D₂) (S : V → Finset Service)
    {π₁ π₂ : Service → ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hMulMono : ∀ a₁ a₂ b₁ b₂, a₁ ∈ unitInterval → a₂ ∈ unitInterval →
      b₁ ∈ unitInterval → b₂ ∈ unitInterval → a₁ ≤ a₂ → b₁ ≤ b₂ → mulOp a₁ b₁ ≤ mulOp a₂ b₂)
    (hπ₁ : ∀ s, π₁ s ∈ unitInterval) (hπ₂ : ∀ s, π₂ s ∈ unitInterval)
    (hπ : ∀ s, π₁ s ≤ π₂ s) (K : ℕ) (u v : V) :
    liftedNodeReach D₁ S π₁ mulOp K u v ≤ liftedNodeReach D₂ S π₂ mulOp K u v := by
  refine collapseMatrix_mono S
    (probReach_mem_unitInterval hMulUnit (liftedWeight_mem_unitInterval D₂ S hπ₂) K)
    (probReach_mono_weight hMulUnit hMulMono (liftedWeight_mem_unitInterval D₁ S hπ₁)
      (liftedWeight_mem_unitInterval D₂ S hπ₂) (fun x y ↦ ?_) K) u v
  by_cases h1 : D₁.Adj x.1 y.1
  · rw [liftedWeight_apply_of_adj S π₁ h1, liftedWeight_apply_of_adj S π₂ (hD h1)]
    exact hπ x.2.1
  · rw [liftedWeight_apply_of_not_adj S π₁ h1]
    exact (liftedWeight_mem_unitInterval D₂ S hπ₂ x y).1

/-- Convergence of `liftedNodeReach` to the collapsed limit matrix as `k → ∞`. -/
theorem liftedNodeReach_tendsto_limit {V Service : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Service] {D : Digraph V} {S : V → Finset Service} {π : Service → ℝ}
    {mulOp : ℝ → ℝ → ℝ}
    (hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hπ : ∀ s, π s ∈ unitInterval) (u v : V) :
    Filter.Tendsto (fun k ↦ liftedNodeReach D S π mulOp k u v) Filter.atTop
      (nhds (collapseMatrix S (probReachLimit (liftedWeight D S π) mulOp) u v)) := by
  simp only [liftedNodeReach_apply, collapseMatrix_apply, probUnionFinset_apply]
  refine tendsto_const_nhds.sub (tendsto_finsetProd (S u).attach fun s _ ↦ ?_)
  refine tendsto_const_nhds.sub
    (tendsto_const_nhds.sub (tendsto_finsetProd (S v).attach fun t _ ↦ ?_))
  exact tendsto_const_nhds.sub
    (tendsto_probReach_probReachLimit hMul (liftedWeight_mem_unitInterval D S hπ)
      (⟨u, s⟩ : LiftedState S) (⟨v, t⟩ : LiftedState S))

/-- Diagonal entries of `liftedNodeReach` equal `1` at every node with a nonempty service set. -/
theorem liftedNodeReach_diag_eq_one {V Service : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Service] (D : Digraph V) {S : V → Finset Service} (π : Service → ℝ)
    (mulOp : ℝ → ℝ → ℝ) (K : ℕ) {u : V} (hu : (S u).Nonempty) :
    liftedNodeReach D S π mulOp K u u = 1 := by
  obtain ⟨s₀, hs₀⟩ := hu
  rw [liftedNodeReach_apply, collapseMatrix_apply, probUnionFinset_eq_one_iff]
  refine ⟨⟨s₀, hs₀⟩, Finset.mem_attach _ _, ?_⟩
  rw [probUnionFinset_eq_one_iff]
  exact ⟨⟨s₀, hs₀⟩, Finset.mem_attach _ _,
    probReach_diag_eq_one (liftedWeight D S π) mulOp K ⟨u, ⟨s₀, hs₀⟩⟩⟩

/-- On an acyclic base digraph `D`, the `k`-hop lifted power `W↑_k` vanishes for all
`k ≥ Fintype.card V`. -/
theorem isAcyclic_liftedProbPower_eq_zero {V Service : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Service] {D : Digraph V} (hD : D.IsAcyclic) (S : V → Finset Service)
    {π : Service → ℝ} {mulOp : ℝ → ℝ → ℝ} (hπ : ∀ s, π s ∈ unitInterval)
    (h0l : ∀ b, mulOp 0 b = 0) (h0r : ∀ a, mulOp a 0 = 0)
    {k : ℕ} (hk : Fintype.card V ≤ k) :
    probPower (liftedWeight D S π) mulOp k = 0 := by
  ext x y
  rw [Matrix.zero_apply]
  by_contra hne
  have hbool : boolPow ((liftedDigraph D S).adjMatrix Bool) k x y = true := by
    by_contra hbf
    exact hne (probPower_eq_zero_of_boolPow_eq_false
      (fun a b ↦ (liftedWeight_mem_unitInterval D S hπ a b).1)
      (liftedWeight_le_adjMatrix D S hπ) h0l h0r k x y (Bool.eq_false_iff.mpr hbf))
  obtain ⟨p, hplen⟩ := (boolPow_adjMatrix_eq_true_iff_exists_arrowWalk
    (liftedDigraph D S) k x y).mp hbool
  let q := (liftedDigraphProj D S).mapArrowWalk p
  have hqpath : q.IsPath := hD.isPath_arrowWalk q
  have hqnodup : q.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def q).mp hqpath
  have hqlen : q.vertices.length = k + 1 := by
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
      TauCeti.ArrowWalk.length_arrows, Digraph.Hom.length_mapArrowWalk, hplen]
  have hcard : q.vertices.length ≤ Fintype.card V := hqnodup.length_le_card
  omega

/-- On an acyclic base digraph `D`, `liftedNodeReach` stabilizes by `k = Fintype.card V - 1`. -/
theorem isAcyclic_liftedNodeReach_eq_card_sub_one {V Service : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Service] {D : Digraph V} (hD : D.IsAcyclic) (S : V → Finset Service)
    {π : Service → ℝ} {mulOp : ℝ → ℝ → ℝ} (hπ : ∀ s, π s ∈ unitInterval)
    (h0l : ∀ b, mulOp 0 b = 0) (h0r : ∀ a, mulOp a 0 = 0)
    {k : ℕ} (hk : Fintype.card V - 1 ≤ k) :
    liftedNodeReach D S π mulOp k = liftedNodeReach D S π mulOp (Fintype.card V - 1) := by
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    ext u; exact isEmptyElim u
  · have hpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hV
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    have hreach : probReach (liftedWeight D S π) mulOp (Fintype.card V - 1 + d) =
        probReach (liftedWeight D S π) mulOp (Fintype.card V - 1) := by
      induction d with
      | zero => rfl
      | succ d ih =>
        have hpow : probPower (liftedWeight D S π) mulOp (Fintype.card V - 1 + d + 1) = 0 :=
          isAcyclic_liftedProbPower_eq_zero hD S hπ h0l h0r (by omega)
        rw [show Fintype.card V - 1 + (d + 1) = (Fintype.card V - 1 + d) + 1 by omega,
          probReach_succ, hpow, probMatUnion_zero_right, ih]
    simp only [liftedNodeReach, hreach]

/-- On an acyclic base digraph `D`, the collapsed limit of lifted reachability equals the
finite `(|V| - 1)`-hop lifted node-level reach matrix. -/
theorem isAcyclic_liftedNodeReachLimit_eq {V Service : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Service] {D : Digraph V} (hD : D.IsAcyclic) (S : V → Finset Service)
    {π : Service → ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hπ : ∀ s, π s ∈ unitInterval) (h0l : ∀ b, mulOp 0 b = 0)
    (h0r : ∀ a, mulOp a 0 = 0) :
    collapseMatrix S (probReachLimit (liftedWeight D S π) mulOp) =
      liftedNodeReach D S π mulOp (Fintype.card V - 1) := by
  ext u v
  have ht1 : Filter.Tendsto (fun k ↦ liftedNodeReach D S π mulOp k u v) Filter.atTop
      (nhds (collapseMatrix S (probReachLimit (liftedWeight D S π) mulOp) u v)) :=
    liftedNodeReach_tendsto_limit hMulUnit hπ u v
  have ht2 : Filter.Tendsto (fun k ↦ liftedNodeReach D S π mulOp k u v) Filter.atTop
      (nhds (liftedNodeReach D S π mulOp (Fintype.card V - 1) u v)) := by
    refine tendsto_const_nhds.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨Fintype.card V - 1, fun k hk ↦ ?_⟩
    rw [isAcyclic_liftedNodeReach_eq_card_sub_one hD S hπ h0l h0r hk]
  exact tendsto_nhds_unique ht1 ht2

private theorem finset_prod_eq_of_le_of_pos {ι : Type*} {s : Finset ι}
    {f g : ι → ℝ} (hf_pos : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i ≤ g i)
    (hprod : ∏ i ∈ s, f i = ∏ i ∈ s, g i) {i₀ : ι} (hi₀ : i₀ ∈ s) :
    f i₀ = g i₀ := by
  classical
  by_contra hne
  have hlt : f i₀ < g i₀ := lt_of_le_of_ne (hfg i₀ hi₀) hne
  have hrest_pos : 0 < ∏ i ∈ s.erase i₀, f i :=
    Finset.prod_pos fun i hi ↦ hf_pos i (Finset.mem_of_mem_erase hi)
  have hrest_le : ∏ i ∈ s.erase i₀, f i ≤ ∏ i ∈ s.erase i₀, g i :=
    Finset.prod_le_prod₀ (fun i hi ↦ (hf_pos i (Finset.mem_of_mem_erase hi)).le)
      fun i hi ↦ hfg i (Finset.mem_of_mem_erase hi)
  have hg_nonneg : 0 ≤ g i₀ := (hf_pos i₀ hi₀).le.trans (hfg i₀ hi₀)
  have hlt_prod : f i₀ * ∏ i ∈ s.erase i₀, f i < g i₀ * ∏ i ∈ s.erase i₀, g i :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt hrest_pos)
      (mul_le_mul_of_nonneg_left hrest_le hg_nonneg)
  rw [← Finset.mul_prod_erase s f hi₀, ← Finset.mul_prod_erase s g hi₀] at hprod
  exact hlt_prod.ne hprod

/-- Stopping-test soundness under service-class lifting: if `D` is acyclic and every pivot rate
satisfies `π s < 1`, then `P_{k+1} = P_k` at the collapsed node level implies `P_m = P_k` for
all `m ≥ k`. -/
theorem isAcyclic_liftedNodeReach_stabilizes_of_eq {V Service : Type*} [Fintype V]
    [DecidableEq V] [DecidableEq Service] {D : Digraph V} (hD : D.IsAcyclic)
    {S : V → Finset Service} {π : Service → ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hMulLt : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, b < 1 → mulOp a b < 1)
    (hπ : ∀ s, π s ∈ unitInterval) (hπ_lt : ∀ s, π s < 1)
    (h0l : ∀ b, mulOp 0 b = 0) (h0r : ∀ a, mulOp a 0 = 0) {k : ℕ}
    (hstop : liftedNodeReach D S π mulOp (k + 1) = liftedNodeReach D S π mulOp k) :
    ∀ m : ℕ, k ≤ m → liftedNodeReach D S π mulOp m = liftedNodeReach D S π mulOp k := by
  have hzero : probPower (liftedWeight D S π) mulOp (k + 1) = 0 := by
    ext x y
    rw [Matrix.zero_apply]
    rcases x with ⟨u, s⟩
    rcases y with ⟨v, t⟩
    by_cases huv : u = v
    · by_contra hne
      have hbool : boolPow ((liftedDigraph D S).adjMatrix Bool) (k + 1) ⟨u, s⟩ ⟨v, t⟩ = true := by
        by_contra hbf
        exact hne (probPower_eq_zero_of_boolPow_eq_false
          (fun a b ↦ (liftedWeight_mem_unitInterval D S hπ a b).1)
          (liftedWeight_le_adjMatrix D S hπ) h0l h0r (k + 1) ⟨u, s⟩ ⟨v, t⟩
          (Bool.eq_false_iff.mpr hbf))
      obtain ⟨p, hplen⟩ := (boolPow_adjMatrix_eq_true_iff_exists_arrowWalk
        (liftedDigraph D S) (k + 1) ⟨u, s⟩ ⟨v, t⟩).mp hbool
      subst huv
      have hq0 := Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hD u
        ((liftedDigraphProj D S).mapArrowWalk p)
      change ((liftedDigraphProj D S).mapArrowWalk p).length = 0 at hq0
      rw [Digraph.Hom.length_mapArrowWalk, hplen] at hq0
      exact Nat.succ_ne_zero k hq0
    · have heq_uv :
          liftedNodeReach D S π mulOp (k + 1) u v = liftedNodeReach D S π mulOp k u v :=
        congr_fun (congr_fun hstop u) v
      rw [liftedNodeReach_apply, liftedNodeReach_apply, collapseMatrix_apply,
        collapseMatrix_apply] at heq_uv
      rw [← probUnionFinset_product_eq_nested, ← probUnionFinset_product_eq_nested,
        probUnionFinset_apply, probUnionFinset_apply] at heq_uv
      have hprod_eq :
          ∏ p ∈ (S u).attach ×ˢ (S v).attach,
            (1 - probReach (liftedWeight D S π) mulOp (k + 1) ⟨u, p.1⟩ ⟨v, p.2⟩) =
          ∏ p ∈ (S u).attach ×ˢ (S v).attach,
            (1 - probReach (liftedWeight D S π) mulOp k ⟨u, p.1⟩ ⟨v, p.2⟩) := by
        linarith
      have hne_pair : ∀ (a : {sv : Service // sv ∈ S u}) (b : {tv : Service // tv ∈ S v}),
          (⟨u, a⟩ : LiftedState S) ≠ ⟨v, b⟩ := by
        intro a b hab
        exact huv (congr_arg Sigma.fst hab)
      have h_entry :
          1 - probReach (liftedWeight D S π) mulOp (k + 1) ⟨u, s⟩ ⟨v, t⟩ =
            1 - probReach (liftedWeight D S π) mulOp k ⟨u, s⟩ ⟨v, t⟩ := by
        refine finset_prod_eq_of_le_of_pos (i₀ := (s, t)) ?_ ?_ hprod_eq
          (Finset.mem_product.mpr ⟨Finset.mem_attach _ s, Finset.mem_attach _ t⟩)
        · intro p _
          have hlt1 := probReach_offDiag_lt_one_of hMulUnit hMulLt
            (liftedWeight_mem_unitInterval D S hπ) (liftedWeight_lt_one D S hπ_lt)
            (k + 1) (hne_pair p.1 p.2)
          exact sub_pos.mpr hlt1
        · intro p _
          exact sub_le_sub_left
            (probReach_le_succ hMulUnit (liftedWeight_mem_unitInterval D S hπ) k
              ⟨u, p.1⟩ ⟨v, p.2⟩) 1
      have hstop_xy :
          probReach (liftedWeight D S π) mulOp (k + 1) ⟨u, s⟩ ⟨v, t⟩ =
            probReach (liftedWeight D S π) mulOp k ⟨u, s⟩ ⟨v, t⟩ := by
        linarith
      have hlt_k : probReach (liftedWeight D S π) mulOp k ⟨u, s⟩ ⟨v, t⟩ < 1 :=
        probReach_offDiag_lt_one_of hMulUnit hMulLt
          (liftedWeight_mem_unitInterval D S hπ) (liftedWeight_lt_one D S hπ_lt)
          k (hne_pair s t)
      have hsub :
          (1 - probReach (liftedWeight D S π) mulOp k ⟨u, s⟩ ⟨v, t⟩) *
            probPower (liftedWeight D S π) mulOp (k + 1) ⟨u, s⟩ ⟨v, t⟩ = 0 := by
        rw [← probReach_succ_sub_eq, hstop_xy, sub_self]
      exact (mul_eq_zero.mp hsub).resolve_left (ne_of_gt (sub_pos.mpr hlt_k))
  intro m hm
  have hreach_eq := probReach_stabilizes_of_power_eq_zero h0l k hzero m hm
  simp only [liftedNodeReach, hreach_eq]

/-- Refinement of binary reachability under service-class lifting: `(P_K)_{uv} > 0` implies
`(R_K)_{uv} = true`. -/
theorem liftedNodeReach_pos_imp_boolReach {V Service : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Service] {D : Digraph V} {S : V → Finset Service} {π : Service → ℝ}
    {mulOp : ℝ → ℝ → ℝ} (hπ : ∀ s, π s ∈ unitInterval)
    (h0l : ∀ b, mulOp 0 b = 0) (h0r : ∀ a, mulOp a 0 = 0)
    {K : ℕ} {u v : V} (hpos : 0 < liftedNodeReach D S π mulOp K u v)
    (hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval) :
    boolReach (D.adjMatrix Bool) K u v = true := by
  rw [liftedNodeReach_apply, collapseMatrix_apply] at hpos
  have houter := (probUnionFinset_pos_iff fun s _ ↦ probUnionFinset_mem_unitInterval
    fun t _ ↦ probReach_mem_unitInterval hMul (liftedWeight_mem_unitInterval D S hπ) K
      ⟨u, s⟩ ⟨v, t⟩).mp hpos
  obtain ⟨s, _, hpos_inner⟩ := houter
  have hinner := (probUnionFinset_pos_iff fun t _ ↦ probReach_mem_unitInterval hMul
    (liftedWeight_mem_unitInterval D S hπ) K ⟨u, s⟩ ⟨v, t⟩).mp hpos_inner
  obtain ⟨t, _, hpos_lift⟩ := hinner
  have hbool : boolReach ((liftedDigraph D S).adjMatrix Bool) K ⟨u, s⟩ ⟨v, t⟩ = true :=
    probReach_pos_imp_boolReach (fun a b ↦ (liftedWeight_mem_unitInterval D S hπ a b).1)
      (liftedWeight_le_adjMatrix D S hπ) h0l h0r hpos_lift
  rw [boolReach_adjMatrix_eq_true_iff_reachesWithin, Relation.reachesWithin_iff] at hbool
  obtain ⟨j, hjK, hj⟩ := hbool
  obtain ⟨p, hp⟩ := (boolPow_adjMatrix_eq_true_iff_exists_arrowWalk (liftedDigraph D S) j
    ⟨u, s⟩ ⟨v, t⟩).mp ((boolPow_adjMatrix_eq_true_iff (liftedDigraph D S) j ⟨u, s⟩ ⟨v, t⟩).mpr hj)
  let q := (liftedDigraphProj D S).mapArrowWalk p
  rw [boolReach_adjMatrix_eq_true_iff_reachesWithin, Relation.reachesWithin_iff]
  refine ⟨j, hjK, (boolPow_adjMatrix_eq_true_iff D j u v).mp ?_⟩
  refine (boolPow_adjMatrix_eq_true_iff_exists_arrowWalk D j u v).mpr ⟨q, ?_⟩
  change ((liftedDigraphProj D S).mapArrowWalk p).length = j
  rw [Digraph.Hom.length_mapArrowWalk, hp]

/-- Entrywise Boolean upper bound under service-class lifting. -/
theorem liftedNodeReach_le_boolReach_indicator {V Service : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Service] {D : Digraph V} {S : V → Finset Service} {π : Service → ℝ}
    {mulOp : ℝ → ℝ → ℝ}
    (hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hπ : ∀ s, π s ∈ unitInterval) (h0l : ∀ b, mulOp 0 b = 0) (h0r : ∀ a, mulOp a 0 = 0)
    (K : ℕ) (u v : V) :
    0 ≤ liftedNodeReach D S π mulOp K u v ∧
      liftedNodeReach D S π mulOp K u v ≤
        if boolReach (D.adjMatrix Bool) K u v = true then 1 else 0 := by
  have hmem := liftedNodeReach_mem_unitInterval D S hMul hπ K u v
  refine ⟨hmem.1, ?_⟩
  split_ifs with hreach
  · exact hmem.2
  · by_contra hlt
    push Not at hlt
    exact hreach (liftedNodeReach_pos_imp_boolReach hπ h0l h0r hlt hMul)

/-- Single-walk product lower bound under service-class lifting: any directed walk `v_0 → ... → v_L`
with `L ≤ K` and choice of landing services `s_r ∈ S(v_r)` yields `(P_K)_{v_0, v_L} ≥
∏ r : Fin L, π (s r.castSucc)`. -/
theorem liftedNodeReach_ge_finWalk_prod {V Service : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Service] {D : Digraph V} {S : V → Finset Service} {π : Service → ℝ}
    (hπ : ∀ s, π s ∈ unitInterval) {K L : ℕ} (hLK : L ≤ K)
    {u w : V} (v : Fin (L + 1) → V)
    (h0 : v 0 = u) (hlast : v (Fin.last L) = w)
    (hstep : ∀ r : Fin L, D.Adj (v r.castSucc) (v r.succ))
    (s : ∀ r : Fin (L + 1), {sv : Service // sv ∈ S (v r)}) :
    ∏ r : Fin L, π (s r.castSucc).1 ≤ liftedNodeReach D S π (· * ·) K u w := by
  let x : Fin (L + 1) → LiftedState S := fun r ↦ ⟨v r, s r⟩
  have hxstep : ∀ r : Fin L, (liftedDigraph D S).Adj (x r.castSucc) (x r.succ) := fun r ↦
    hstep r
  have hlow := finWalk_prod_le_probReach (liftedWeight_mem_unitInterval D S hπ) hLK x
    rfl rfl hxstep
  have hprod : (∏ r : Fin L, liftedWeight D S π (x r.castSucc) (x r.succ)) =
      ∏ r : Fin L, π (s r.castSucc).1 := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    exact liftedWeight_apply_of_adj S π (hstep r)
  rw [hprod] at hlow
  let s0 : {sv : Service // sv ∈ S u} := h0 ▸ s 0
  let sL : {sv : Service // sv ∈ S w} := hlast ▸ s (Fin.last L)
  have heq_entry : probReach (liftedWeight D S π) (· * ·) K (x 0) (x (Fin.last L)) =
      probReach (liftedWeight D S π) (· * ·) K ⟨u, s0⟩ ⟨w, sL⟩ := by
    subst h0 hlast; rfl
  rw [heq_entry] at hlow
  have hcol1 : probReach (liftedWeight D S π) (· * ·) K ⟨u, s0⟩ ⟨w, sL⟩ ≤
      probUnionFinset (S w).attach
        (fun t ↦ probReach (liftedWeight D S π) (· * ·) K ⟨u, s0⟩ ⟨w, t⟩) :=
    le_probUnionFinset_of_mem
      (fun t _ ↦ probReach_mem_unitInterval (fun _ ha _ hb ↦ mul_mem_unitInterval ha hb)
        (liftedWeight_mem_unitInterval D S hπ) K ⟨u, s0⟩ ⟨w, t⟩)
      (Finset.mem_attach _ sL)
  have hcol2 : probUnionFinset (S w).attach
        (fun t ↦ probReach (liftedWeight D S π) (· * ·) K ⟨u, s0⟩ ⟨w, t⟩) ≤
      liftedNodeReach D S π (· * ·) K u w := by
    rw [liftedNodeReach_apply, collapseMatrix_apply]
    exact le_probUnionFinset_of_mem
      (fun a _ ↦ probUnionFinset_mem_unitInterval fun t _ ↦
        probReach_mem_unitInterval (fun _ ha _ hb ↦ mul_mem_unitInterval ha hb)
          (liftedWeight_mem_unitInterval D S hπ) K ⟨u, a⟩ ⟨w, t⟩)
      (Finset.mem_attach _ s0)
  exact hlow.trans (hcol1.trans hcol2)

private theorem exists_finWalk_of_reachesExact {V : Type*} {D : Digraph V} :
    ∀ {L : ℕ} {u v : V}, Relation.ReachesExact D.Adj L u v →
      ∃ w : Fin (L + 1) → V, w 0 = u ∧ w (Fin.last L) = v ∧
        ∀ r : Fin L, D.Adj (w r.castSucc) (w r.succ)
  | 0, u, v, h => by
    rw [Relation.reachesExact_zero] at h
    subst h
    exact ⟨fun _ ↦ u, rfl, rfl, fun r ↦ Fin.elim0 r⟩
  | L + 1, u, v, h => by
    rw [Relation.reachesExact_succ_right] at h
    obtain ⟨z, huz, hzv⟩ := h
    obtain ⟨w, hw0, hwlast, hwstep⟩ := exists_finWalk_of_reachesExact huz
    let w' : Fin (L + 2) → V := fun r ↦
      if hr : r.1 ≤ L then w ⟨r.1, Nat.lt_succ_of_le hr⟩ else v
    refine ⟨w', ?_, ?_, fun r ↦ ?_⟩
    · dsimp only [w']
      split_ifs with hr
      · exact hw0
      · exfalso; apply hr; exact Nat.zero_le L
    · dsimp only [w']
      split_ifs with hr
      · exfalso; rw [Fin.val_last] at hr; omega
      · rfl
    · have hle : r.castSucc.1 ≤ L := Nat.le_of_lt_succ r.isLt
      have h1 : w' r.castSucc = w ⟨r.1, r.isLt⟩ := by
        dsimp only [w']
        split_ifs with hr
        · rfl
        · exact absurd hle hr
      by_cases hlt : r.1 < L
      · have h2 : w' r.succ = w ⟨r.1 + 1, Nat.succ_lt_succ hlt⟩ := by
          dsimp only [w']
          split_ifs with hr
          · rfl
          · exfalso; apply hr; rw [Fin.val_succ]; exact hlt
        rw [h1, h2]
        exact hwstep ⟨r.1, hlt⟩
      · have hreq : r.1 = L := by omega
        have h2 : w' r.succ = v := by
          dsimp only [w']
          split_ifs with hr
          · exfalso; rw [Fin.val_succ] at hr; omega
          · rfl
        have hlast_idx : (⟨r.1, r.isLt⟩ : Fin (L + 1)) = Fin.last L := Fin.ext hreq
        rw [h1, hlast_idx, hwlast, h2]
        exact hzv

/-- In the unweighted unit-rate limit `π = fun _ ↦ 1` with nonempty service sets everywhere,
lifted node-level `K`-hop reachability under `(· * ·)` recovers Boolean `K`-hop reachability
`R_K`. -/
theorem liftedNodeReach_unit_rates {V Service : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Service] (D : Digraph V) {S : V → Finset Service}
    (hS : ∀ v, (S v).Nonempty) (K : ℕ) (u v : V) :
    liftedNodeReach D S (fun _ ↦ 1) (· * ·) K u v =
      if boolReach (D.adjMatrix Bool) K u v = true then 1 else 0 := by
  have hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, a * b ∈ unitInterval :=
    fun _ ha _ hb ↦ mul_mem_unitInterval ha hb
  have hπ : ∀ _ : Service, (1 : ℝ) ∈ unitInterval := fun _ ↦ ⟨zero_le_one, le_rfl⟩
  by_cases hreach : boolReach (D.adjMatrix Bool) K u v = true
  · simp only [hreach, ↓reduceIte]
    have hle := (liftedNodeReach_mem_unitInterval D S hMulUnit hπ K u v).2
    rw [boolReach_adjMatrix_eq_true_iff_reachesWithin, Relation.reachesWithin_iff] at hreach
    obtain ⟨L, hLK, hre⟩ := hreach
    obtain ⟨w, hw0, hwlast, hwstep⟩ := exists_finWalk_of_reachesExact hre
    let s : ∀ r : Fin (L + 1), {sv : Service // sv ∈ S (w r)} := fun r ↦
      ⟨(hS (w r)).choose, (hS (w r)).choose_spec⟩
    have hge := liftedNodeReach_ge_finWalk_prod hπ hLK w hw0 hwlast hwstep s
    have hprod1 : (∏ r : Fin L, (1 : ℝ)) = 1 := Finset.prod_eq_one fun _ _ ↦ rfl
    rw [hprod1] at hge
    exact le_antisymm hle hge
  · have hbound := liftedNodeReach_le_boolReach_indicator (D := D) (S := S)
      (π := fun _ ↦ 1) hMulUnit hπ (fun b ↦ zero_mul b) (fun a ↦ mul_zero a) K u v
    split_ifs at hbound ⊢
    exact le_antisymm hbound.2 hbound.1

/-- Monotonicity of `LMS_K` in hop count `K` under service-class lifting. -/
theorem lms_liftedNodeReach_mono {V Service : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Service] {D : Digraph V} {S : V → Finset Service} {π : Service → ℝ}
    {mulOp : ℝ → ℝ → ℝ}
    (hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hπ : ∀ s, π s ∈ unitInterval) {k l : ℕ} (hkl : k ≤ l) :
    lms (liftedNodeReach D S π mulOp k) ≤ lms (liftedNodeReach D S π mulOp l) :=
  lms_mono fun u v _ ↦ liftedNodeReach_mono hMul hπ hkl u v

/-- Monotonicity of `BRE_K` in hop count `K` under service-class lifting. -/
theorem bre_liftedNodeReach_mono {V Service : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Service] {D : Digraph V} {S : V → Finset Service} {π : Service → ℝ}
    {mulOp : ℝ → ℝ → ℝ}
    (hMul : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hπ : ∀ s, π s ∈ unitInterval) {k l : ℕ} (hkl : k ≤ l) :
    bre (liftedNodeReach D S π mulOp k) ≤ bre (liftedNodeReach D S π mulOp l) :=
  bre_mono fun u v ↦ liftedNodeReach_mono hMul hπ hkl u v

/-- Monotonicity of `LMS_K` in digraph inclusion and service rates under service-class lifting. -/
theorem lms_liftedNodeReach_mono_digraph_rate {V Service : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Service] {D₁ D₂ : Digraph V} (hD : D₁ ≤ D₂) (S : V → Finset Service)
    {π₁ π₂ : Service → ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hMulMono : ∀ a₁ a₂ b₁ b₂, a₁ ∈ unitInterval → a₂ ∈ unitInterval →
      b₁ ∈ unitInterval → b₂ ∈ unitInterval → a₁ ≤ a₂ → b₁ ≤ b₂ → mulOp a₁ b₁ ≤ mulOp a₂ b₂)
    (hπ₁ : ∀ s, π₁ s ∈ unitInterval) (hπ₂ : ∀ s, π₂ s ∈ unitInterval)
    (hπ : ∀ s, π₁ s ≤ π₂ s) (K : ℕ) :
    lms (liftedNodeReach D₁ S π₁ mulOp K) ≤ lms (liftedNodeReach D₂ S π₂ mulOp K) :=
  lms_mono fun u v _ ↦
    liftedNodeReach_mono_digraph_rate hD S hMulUnit hMulMono hπ₁ hπ₂ hπ K u v

/-- Monotonicity of `BRE_K` in digraph inclusion and service rates under service-class lifting. -/
theorem bre_liftedNodeReach_mono_digraph_rate {V Service : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Service] {D₁ D₂ : Digraph V} (hD : D₁ ≤ D₂) (S : V → Finset Service)
    {π₁ π₂ : Service → ℝ} {mulOp : ℝ → ℝ → ℝ}
    (hMulUnit : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, mulOp a b ∈ unitInterval)
    (hMulMono : ∀ a₁ a₂ b₁ b₂, a₁ ∈ unitInterval → a₂ ∈ unitInterval →
      b₁ ∈ unitInterval → b₂ ∈ unitInterval → a₁ ≤ a₂ → b₁ ≤ b₂ → mulOp a₁ b₁ ≤ mulOp a₂ b₂)
    (hπ₁ : ∀ s, π₁ s ∈ unitInterval) (hπ₂ : ∀ s, π₂ s ∈ unitInterval)
    (hπ : ∀ s, π₁ s ≤ π₂ s) (K : ℕ) :
    bre (liftedNodeReach D₁ S π₁ mulOp K) ≤ bre (liftedNodeReach D₂ S π₂ mulOp K) :=
  bre_mono fun u v ↦
    liftedNodeReach_mono_digraph_rate hD S hMulUnit hMulMono hπ₁ hπ₂ hπ K u v

end ServiceClassLifting

end Papers.arxiv_2508_21005
