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
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Computability.Complexity.MiddleStep
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Combinatorics.Digraph.ArrowWalk
public import TauCeti.Combinatorics.Network.Walk

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases

/-!
# Boolean Matrix Algebra, K-Hop Reachability, and Running DAG Example

This module formalizes the graph-theoretic Boolean reachability foundations from
Tyagi and Murugesan (`arXiv:2508.21005v2`) on canonical `Digraph`, `TauCeti.ArrowWalk`,
`Relation.ReachesExact`, and `Relation.ReachesWithin` carriers under standard Lean axioms.

## Main declarations

1. **Boolean matrix algebra and closure**: `boolId`, `boolMatOr`, `boolMatMul`, semiring-style
   laws, Boolean powers `boolPow`, cumulative bounded reachability `boolReach`, iterative
   frontier closure `boolReachRec` with `boolReachRec_eq_boolReach`, and fixed-point stabilization
   (`boolReach_stabilizes_of_eq`, `boolReachRec_stabilizes_of_eq`).
2. **Walk and simple-path characterizations**: exact `k`-step walk characterizations of `boolPow`
   on `D.adjMatrix Bool` (`boolPow_adjMatrix_eq_true_iff`,
   `boolPow_adjMatrix_eq_true_iff_exists_arrowWalk`), simple-path and bounded-walk
   characterizations of `boolReach` (`boolReach_adjMatrix_eq_true_iff_reachesWithin`,
   `boolReach_adjMatrix_eq_true_iff_exists_isPath`), and full transitive-closure completeness at
   `Fintype.card V - 1` (`boolReach_adjMatrix_card_sub_one_iff_reflTransGen`).
3. **Running 4-node DAG example and exact-length counterexample**: explicit formalization of
   `exampleDigraph`, acyclicity, real and Boolean adjacency matrices, `boolPow` at `k = 2`,
   `boolReach` at `K = 2`, and `claim_standard_counterexample`.

## Source correspondence

- `\label{sec:graph-foundations}` (Sections 3.1–3.2): Boolean matrix operators, powers, and
  cumulative reachability closure;
- `\label{fig:step1-A}`, `\label{fig:reachability-le2}`: running 4-node
  DAG and its Boolean reachability matrices.

## Formalization Notes

- Section 3.2 (`Claim (standard)`): claims `A^[k] i j = 1` iff a simple path of length `≤ k`
  exists; refuted on `exampleDigraph` by `claim_standard_counterexample` (repaired via exact-length
  walks for `boolPow` and simple paths of length `≤ K` for `boolReach`).
-/

public section

namespace Papers.arxiv_2508_21005

/-! ### Boolean Matrix Algebra and Closure -/

section BooleanMatrices

private theorem finset_sup_bool_eq_true_iff {α : Type*} (s : Finset α) (f : α → Bool) :
    s.sup f = true ↔ ∃ m ∈ s, f m = true := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm, hfm⟩ ↦ ?_⟩
  · by_contra! hc
    have hle : s.sup f ≤ false := Finset.sup_le fun m hm ↦ by
      cases hfm : f m
      · rfl
      · exact (hc m hm hfm).elim
    rw [h] at hle
    exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hle)
  · exact le_antisymm (Bool.le_true _) (hfm ▸ Finset.le_sup hm)

/-- The `V × V` Boolean identity matrix with `true` on the diagonal and `false` elsewhere. -/
def boolId {V : Type*} [DecidableEq V] : Matrix V V Bool :=
  Matrix.of fun i j ↦ decide (i = j)

/-- Definitional unfolding of `boolId`. -/
lemma boolId_def {V : Type*} [DecidableEq V] :
    boolId (V := V) = Matrix.of fun i j ↦ decide (i = j) := by rfl

/-- Entrywise evaluation of `boolId`. -/
@[simp] theorem boolId_apply {V : Type*} [DecidableEq V] (i j : V) :
    (boolId : Matrix V V Bool) i j = decide (i = j) := by rfl

/-- An entry of `boolId` is `true` iff the row and column indices coincide. -/
theorem boolId_eq_true_iff {V : Type*} [DecidableEq V] (i j : V) :
    (boolId : Matrix V V Bool) i j = true ↔ i = j := by
  simp

/-- Entrywise Boolean disjunction (`X ∨ Y`) of two `V × V` Boolean matrices. -/
def boolMatOr {V : Type*} (X Y : Matrix V V Bool) : Matrix V V Bool :=
  Matrix.of fun i j ↦ X i j || Y i j

/-- Definitional unfolding of `boolMatOr`. -/
lemma boolMatOr_def {V : Type*} (X Y : Matrix V V Bool) :
    boolMatOr X Y = Matrix.of fun i j ↦ X i j || Y i j := by rfl

/-- Entrywise evaluation of `boolMatOr`. -/
@[simp] theorem boolMatOr_apply {V : Type*} (X Y : Matrix V V Bool) (i j : V) :
    boolMatOr X Y i j = (X i j || Y i j) := by rfl

/-- An entry of `boolMatOr X Y` is `true` iff either `X` or `Y` has `true` at that entry. -/
theorem boolMatOr_eq_true_iff {V : Type*} (X Y : Matrix V V Bool) (i j : V) :
    boolMatOr X Y i j = true ↔ X i j = true ∨ Y i j = true := by
  simp

/-- Commutativity of `boolMatOr`. -/
theorem boolMatOr_comm {V : Type*} (X Y : Matrix V V Bool) :
    boolMatOr X Y = boolMatOr Y X := by
  ext i j
  simp [Bool.or_comm]

/-- Associativity of `boolMatOr`. -/
theorem boolMatOr_assoc {V : Type*} (X Y Z : Matrix V V Bool) :
    boolMatOr (boolMatOr X Y) Z = boolMatOr X (boolMatOr Y Z) := by
  ext i j
  simp [Bool.or_assoc]

/-- Idempotence of `boolMatOr`. -/
@[simp] theorem boolMatOr_idem {V : Type*} (X : Matrix V V Bool) :
    boolMatOr X X = X := by
  ext i j
  simp

/-- Boolean matrix product `(X ⋄ Y) i j = ⋁ m, X i m && Y m j`. -/
def boolMatMul {V : Type*} [Fintype V] (X Y : Matrix V V Bool) : Matrix V V Bool :=
  Matrix.of fun i j ↦ Finset.univ.sup fun m ↦ X i m && Y m j

/-- Definitional unfolding of `boolMatMul`. -/
lemma boolMatMul_def {V : Type*} [Fintype V] (X Y : Matrix V V Bool) :
    boolMatMul X Y = Matrix.of fun i j ↦ Finset.univ.sup fun m ↦ X i m && Y m j := by rfl

/-- Entrywise evaluation of `boolMatMul`. -/
@[simp] theorem boolMatMul_apply {V : Type*} [Fintype V] (X Y : Matrix V V Bool) (i j : V) :
    boolMatMul X Y i j = Finset.univ.sup fun m ↦ X i m && Y m j := by rfl

/-- Entry `(i, j)` of `boolMatMul X Y` is `true` iff some intermediate index `m` satisfies
`X i m = true` and `Y m j = true`. -/
theorem boolMatMul_eq_true_iff {V : Type*} [Fintype V] (X Y : Matrix V V Bool) (i j : V) :
    boolMatMul X Y i j = true ↔ ∃ m : V, X i m = true ∧ Y m j = true := by
  simp [finset_sup_bool_eq_true_iff]

/-- Left identity law for `boolMatMul` and `boolId`. -/
@[simp] theorem boolMatMul_boolId_left {V : Type*} [Fintype V] [DecidableEq V]
    (X : Matrix V V Bool) :
    boolMatMul boolId X = X := by
  ext i j
  apply Bool.eq_iff_iff.mpr
  rw [boolMatMul_eq_true_iff]
  simp

/-- Right identity law for `boolMatMul` and `boolId`. -/
@[simp] theorem boolMatMul_boolId_right {V : Type*} [Fintype V] [DecidableEq V]
    (X : Matrix V V Bool) :
    boolMatMul X boolId = X := by
  ext i j
  apply Bool.eq_iff_iff.mpr
  rw [boolMatMul_eq_true_iff]
  simp

/-- Associativity of `boolMatMul`. -/
theorem boolMatMul_assoc {V : Type*} [Fintype V] (X Y Z : Matrix V V Bool) :
    boolMatMul (boolMatMul X Y) Z = boolMatMul X (boolMatMul Y Z) := by
  ext i j
  apply Bool.eq_iff_iff.mpr
  simp only [boolMatMul_eq_true_iff]
  exact ⟨fun ⟨m, ⟨n, hxn, hnm⟩, hmj⟩ ↦ ⟨n, hxn, m, hnm, hmj⟩,
    fun ⟨n, hxn, m, hnm, hmj⟩ ↦ ⟨m, ⟨n, hxn, hnm⟩, hmj⟩⟩

/-- Left distributivity of `boolMatMul` over `boolMatOr`. -/
theorem boolMatMul_boolMatOr_left {V : Type*} [Fintype V] (X Y Z : Matrix V V Bool) :
    boolMatMul (boolMatOr X Y) Z = boolMatOr (boolMatMul X Z) (boolMatMul Y Z) := by
  ext i j
  apply Bool.eq_iff_iff.mpr
  simp only [boolMatMul_eq_true_iff, boolMatOr_eq_true_iff]
  exact ⟨fun ⟨m, hm, hmz⟩ ↦ hm.elim (fun hx ↦ Or.inl ⟨m, hx, hmz⟩) (fun hy ↦ Or.inr ⟨m, hy, hmz⟩),
    fun h ↦ h.elim (fun ⟨m, hx, hmz⟩ ↦ ⟨m, Or.inl hx, hmz⟩)
      (fun ⟨m, hy, hmz⟩ ↦ ⟨m, Or.inr hy, hmz⟩)⟩

/-- Right distributivity of `boolMatMul` over `boolMatOr`. -/
theorem boolMatMul_boolMatOr_right {V : Type*} [Fintype V] (X Y Z : Matrix V V Bool) :
    boolMatMul X (boolMatOr Y Z) = boolMatOr (boolMatMul X Y) (boolMatMul X Z) := by
  ext i j
  apply Bool.eq_iff_iff.mpr
  simp only [boolMatMul_eq_true_iff, boolMatOr_eq_true_iff]
  exact ⟨fun ⟨m, hxm, hm⟩ ↦ hm.elim (fun hy ↦ Or.inl ⟨m, hxm, hy⟩) (fun hz ↦ Or.inr ⟨m, hxm, hz⟩),
    fun h ↦ h.elim (fun ⟨m, hxm, hy⟩ ↦ ⟨m, hxm, Or.inl hy⟩)
      (fun ⟨m, hxm, hz⟩ ↦ ⟨m, hxm, Or.inr hz⟩)⟩

/-- Boolean matrix powers `A^[k]` defined by `A^[0] = boolId` and
`A^[k + 1] = boolMatMul (A^[k]) A`. -/
def boolPow {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V Bool) :
    ℕ → Matrix V V Bool
  | 0 => boolId
  | k + 1 => boolMatMul (boolPow A k) A

/-- Zero-th Boolean matrix power is `boolId`. -/
@[simp] theorem boolPow_zero {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V Bool) :
    boolPow A 0 = boolId := by rfl

/-- Successor Boolean matrix power multiplies on the right by `A`. -/
@[simp] theorem boolPow_succ {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V Bool)
    (k : ℕ) :
    boolPow A (k + 1) = boolMatMul (boolPow A k) A := by rfl

/-- First Boolean matrix power equals `A`. -/
theorem boolPow_one {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V Bool) :
    boolPow A 1 = A := by
  rw [boolPow_succ, boolPow_zero, boolMatMul_boolId_left]

/-- Additivity of exponents for `boolPow`. -/
theorem boolPow_add {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V Bool) (m n : ℕ) :
    boolPow A (m + n) = boolMatMul (boolPow A m) (boolPow A n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, boolPow_succ, ih, boolMatMul_assoc, boolPow_succ]

/-- Left-multiplication form for successor Boolean matrix powers. -/
theorem boolPow_succ_left {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V Bool)
    (k : ℕ) :
    boolPow A (k + 1) = boolMatMul A (boolPow A k) := by
  rw [Nat.add_comm, boolPow_add, boolPow_one]

/-- Cumulative `K`-hop Boolean reachability matrix `I ∨ A ∨ ... ∨ A^[K]`. -/
def boolReach {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V Bool) :
    ℕ → Matrix V V Bool
  | 0 => boolId
  | k + 1 => boolMatOr (boolReach A k) (boolPow A (k + 1))

/-- Zero-hop Boolean reachability is `boolId`. -/
@[simp] theorem boolReach_zero {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V Bool) :
    boolReach A 0 = boolId := by rfl

/-- Successor step of `boolReach`. -/
@[simp] theorem boolReach_succ {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V Bool)
    (k : ℕ) :
    boolReach A (k + 1) = boolMatOr (boolReach A k) (boolPow A (k + 1)) := by rfl

/-- One-hop Boolean reachability equals `boolMatOr boolId A`. -/
theorem boolReach_one {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V Bool) :
    boolReach A 1 = boolMatOr boolId A := by
  rw [boolReach_succ, boolReach_zero, boolPow_one]

/-- Entry `(u, v)` of `boolReach A K` is `true` iff some `j ≤ K` satisfies
`boolPow A j u v = true`. -/
theorem boolReach_eq_true_iff {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V Bool)
    (K : ℕ) (u v : V) :
    boolReach A K u v = true ↔ ∃ j ≤ K, boolPow A j u v = true := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [boolReach_succ, boolMatOr_eq_true_iff, ih]
    constructor
    · rintro (⟨j, hjk, hj⟩ | hk1)
      · exact ⟨j, Nat.le_succ_of_le hjk, hj⟩
      · exact ⟨k + 1, le_rfl, hk1⟩
    · rintro ⟨j, hj, hjv⟩
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact Or.inl ⟨j, Nat.lt_succ_iff.mp hlt, hjv⟩
      · exact Or.inr hjv

/-- Each Boolean power `boolPow A j` with `j ≤ K` is entrywise bounded by `boolReach A K`. -/
theorem boolPow_le_boolReach {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V Bool)
    {j K : ℕ} (hj : j ≤ K) (u v : V) :
    boolPow A j u v ≤ boolReach A K u v := by
  rw [Bool.le_iff_imp]
  intro h
  exact (boolReach_eq_true_iff A K u v).mpr ⟨j, hj, h⟩

/-- Monotonicity of `boolReach` in the hop budget `K`. -/
theorem boolReach_mono {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V Bool)
    {K L : ℕ} (hKL : K ≤ L) (u v : V) :
    boolReach A K u v ≤ boolReach A L u v := by
  rw [Bool.le_iff_imp, boolReach_eq_true_iff, boolReach_eq_true_iff]
  rintro ⟨j, hjK, hj⟩
  exact ⟨j, hjK.trans hKL, hj⟩

/-- Diagonal entries of `boolReach A K` are always `true`. -/
@[simp] theorem boolReach_self {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V Bool)
    (K : ℕ) (u : V) :
    boolReach A K u u = true :=
  le_antisymm (Bool.le_true _)
    ((by simp : boolPow A 0 u u = true) ▸ boolPow_le_boolReach A (Nat.zero_le K) u u)

/-- Iterative Boolean frontier reachability recursion `R₀ = boolId`,
`R_{k+1} = R_k ∨ (R_k ⋄ A)`. -/
def boolReachRec {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V Bool) :
    ℕ → Matrix V V Bool
  | 0 => boolId
  | k + 1 => boolMatOr (boolReachRec A k) (boolMatMul (boolReachRec A k) A)

/-- Zero-hop recursive reachability is `boolId`. -/
@[simp] theorem boolReachRec_zero {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V Bool) :
    boolReachRec A 0 = boolId := by rfl

/-- Successor step of `boolReachRec`. -/
@[simp] theorem boolReachRec_succ {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V Bool) (k : ℕ) :
    boolReachRec A (k + 1) = boolMatOr (boolReachRec A k) (boolMatMul (boolReachRec A k) A) := by
  rfl

/-- One-hop recursive reachability equals `boolMatOr boolId A`. -/
theorem boolReachRec_one {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V Bool) :
    boolReachRec A 1 = boolMatOr boolId A := by
  rw [boolReachRec_succ, boolReachRec_zero, boolMatMul_boolId_left]

/-- The iterative frontier recursion `boolReachRec A k` equals the cumulative Boolean power union
`boolReach A k` at every step `k : ℕ`. -/
theorem boolReachRec_eq_boolReach {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V Bool) (k : ℕ) :
    boolReachRec A k = boolReach A k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [boolReachRec_succ, ih]
    ext u v
    apply Bool.eq_iff_iff.mpr
    rw [boolMatOr_eq_true_iff, boolMatMul_eq_true_iff, boolReach_eq_true_iff,
      boolReach_eq_true_iff]
    constructor
    · rintro (⟨j, hjk, hj⟩ | ⟨w, hw, hwv⟩)
      · exact ⟨j, Nat.le_succ_of_le hjk, hj⟩
      · obtain ⟨j, hjk, hjw⟩ := (boolReach_eq_true_iff A k u w).mp hw
        refine ⟨j + 1, Nat.succ_le_succ hjk, ?_⟩
        rw [boolPow_succ, boolMatMul_eq_true_iff]
        exact ⟨w, hjw, hwv⟩
    · rintro ⟨j, hj, hjv⟩
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact Or.inl ⟨j, Nat.lt_succ_iff.mp hlt, hjv⟩
      · rw [boolPow_succ, boolMatMul_eq_true_iff] at hjv
        obtain ⟨w, huw, hwv⟩ := hjv
        exact Or.inr ⟨w, (boolReach_eq_true_iff A k u w).mpr ⟨k, le_rfl, huw⟩, hwv⟩

/-- Once `boolReachRec A (k + 1) = boolReachRec A k`, all subsequent iterates stay equal to
`boolReachRec A k`. -/
theorem boolReachRec_stabilizes_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V Bool) {k : ℕ} (hk : boolReachRec A (k + 1) = boolReachRec A k) :
    ∀ m : ℕ, k ≤ m → boolReachRec A m = boolReachRec A k := by
  intro m hkm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  clear hkm
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, boolReachRec_succ, ih, ← boolReachRec_succ, hk]

/-- Early-stopping fixed-point property for `boolReach`: if `boolReach A (k + 1) = boolReach A k`,
then `boolReach A m = boolReach A k` for all `m ≥ k`. -/
theorem boolReach_stabilizes_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V Bool) {k : ℕ} (hk : boolReach A (k + 1) = boolReach A k) :
    ∀ m : ℕ, k ≤ m → boolReach A m = boolReach A k := by
  intro m hkm
  have hk' : boolReachRec A (k + 1) = boolReachRec A k := by
    simpa only [boolReachRec_eq_boolReach] using hk
  rw [← boolReachRec_eq_boolReach A m, ← boolReachRec_eq_boolReach A k]
  exact boolReachRec_stabilizes_of_eq A hk' m hkm

end BooleanMatrices

/-! ### Digraph Walk and Simple-Path Characterizations -/

section DigraphWalks

/-- Entry `(u, v)` of the Boolean adjacency matrix `D.adjMatrix Bool` is `true` iff `D.Adj u v`.
-/
theorem adjMatrix_bool_eq_true_iff {V : Type*} (D : Digraph V) (u v : V) :
    D.adjMatrix Bool u v = true ↔ D.Adj u v := by
  classical
  rw [Digraph.adjMatrix_apply]
  split_ifs with h
  · simp [h, Bool.one_eq_true]
  · simp [h]

private theorem reachesExact_iff_exists_arrowWalk {V : Type*} (D : Digraph V) (k : ℕ)
    (u v : V) :
    Relation.ReachesExact D.Adj k u v ↔
      ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.length = k := by
  constructor
  · intro h
    induction k generalizing v with
    | zero =>
      cases h
      exact ⟨TauCeti.ArrowWalk.nil u, rfl⟩
    | succ k ih =>
      obtain ⟨w, huw, hwv⟩ := (Relation.reachesExact_succ_right D.Adj k u v).mp h
      obtain ⟨p, hp⟩ := ih w huw
      exact ⟨p.cons ⟨hwv⟩, by simp [hp]⟩
  · rintro ⟨p, rfl⟩
    induction p with
    | nil => exact Relation.reachesExact_zero_self D.Adj u
    | cons _ e ih => exact ih.tail e.down

/-- Entry `(u, v)` of `boolPow (D.adjMatrix Bool) k` is `true` iff `Relation.ReachesExact D.Adj k
u v`. -/
theorem boolPow_adjMatrix_eq_true_iff {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (k : ℕ) (u v : V) :
    boolPow (D.adjMatrix Bool) k u v = true ↔ Relation.ReachesExact D.Adj k u v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [boolPow_succ, boolMatMul_eq_true_iff, Relation.reachesExact_succ_right]
    exact exists_congr fun w ↦ and_congr (ih w) (adjMatrix_bool_eq_true_iff D w v)

/-- Entry `(u, v)` of `boolPow (D.adjMatrix Bool) k` is `true` iff there exists a directed walk
from `u` to `v` of exact length `k`. -/
theorem boolPow_adjMatrix_eq_true_iff_exists_arrowWalk {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (k : ℕ) (u v : V) :
    boolPow (D.adjMatrix Bool) k u v = true ↔
      ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.length = k :=
  (boolPow_adjMatrix_eq_true_iff D k u v).trans (reachesExact_iff_exists_arrowWalk D k u v)

/-- If `boolPow (D.adjMatrix Bool) k u v = true`, pruning cycles yields a simple directed path
from `u` to `v` of length at most `k`. -/
theorem boolPow_adjMatrix_implies_exists_isPath {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {k : ℕ} {u v : V} (h : boolPow (D.adjMatrix Bool) k u v = true) :
    ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.IsPath ∧ p.length ≤ k := by
  classical
  obtain ⟨q, rfl⟩ := (boolPow_adjMatrix_eq_true_iff_exists_arrowWalk D k u v).mp h
  obtain ⟨p, hp, hsub⟩ := q.exists_isPath_arrows_subset
  refine ⟨p, hp, ?_⟩
  calc
    p.length = p.arrows.length := (TauCeti.ArrowWalk.length_arrows p).symm
    _ = p.arrows.toFinset.card := (List.toFinset_card_of_nodup hp.nodup_arrows).symm
    _ ≤ q.arrows.toFinset.card :=
      Finset.card_le_card fun x hx ↦ List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx))
    _ ≤ q.arrows.length := List.toFinset_card_le q.arrows
    _ = q.length := TauCeti.ArrowWalk.length_arrows q

/-- Entry `(u, v)` of `boolReach (D.adjMatrix Bool) K` is `true` iff
`Relation.ReachesWithin D.Adj K u v`. -/
theorem boolReach_adjMatrix_eq_true_iff_reachesWithin {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (K : ℕ) (u v : V) :
    boolReach (D.adjMatrix Bool) K u v = true ↔ Relation.ReachesWithin D.Adj K u v := by
  rw [boolReach_eq_true_iff, Relation.reachesWithin_iff]
  exact exists_congr fun j ↦ and_congr_right fun _ ↦ boolPow_adjMatrix_eq_true_iff D j u v

/-- Entry `(u, v)` of `boolReach (D.adjMatrix Bool) K` is `true` iff there exists a simple
directed path from `u` to `v` of length at most `K`. -/
theorem boolReach_adjMatrix_eq_true_iff_exists_isPath {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (K : ℕ) (u v : V) :
    boolReach (D.adjMatrix Bool) K u v = true ↔
      ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.IsPath ∧ p.length ≤ K := by
  rw [boolReach_adjMatrix_eq_true_iff_reachesWithin]
  constructor
  · rintro ⟨j, hjK, hj⟩
    obtain ⟨p, hp, hplen⟩ := boolPow_adjMatrix_implies_exists_isPath D
      ((boolPow_adjMatrix_eq_true_iff D j u v).mpr hj)
    exact ⟨p, hp, hplen.trans hjK⟩
  · rintro ⟨p, -, hplen⟩
    exact ⟨p.length, hplen, (reachesExact_iff_exists_arrowWalk D p.length u v).mpr ⟨p, rfl⟩⟩

/-- Cumulative reachability up to `Fintype.card V - 1` hops coincides with the full reflexive-
transitive closure `Relation.ReflTransGen D.Adj`. -/
theorem boolReach_adjMatrix_card_sub_one_iff_reflTransGen {V : Type*} [Fintype V]
    [DecidableEq V] (D : Digraph V) (u v : V) :
    boolReach (D.adjMatrix Bool) (Fintype.card V - 1) u v = true ↔
      Relation.ReflTransGen D.Adj u v :=
  (boolReach_adjMatrix_eq_true_iff_reachesWithin D (Fintype.card V - 1) u v).trans
    (Relation.reachesWithin_card_sub_one_iff_reflTransGen u v)

/-- For any finite digraph `D`, cumulative Boolean reachability stabilizes by step
`Fintype.card V - 1`. -/
theorem boolReach_adjMatrix_eq_of_card_sub_one_le {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {m : ℕ} (hm : Fintype.card V - 1 ≤ m) :
    boolReach (D.adjMatrix Bool) m = boolReach (D.adjMatrix Bool) (Fintype.card V - 1) := by
  ext u v
  apply Bool.eq_iff_iff.mpr
  rw [boolReach_adjMatrix_eq_true_iff_reachesWithin,
    boolReach_adjMatrix_card_sub_one_iff_reflTransGen]
  exact ⟨fun h ↦ h.reflTransGen, fun h ↦
    (Relation.reachesWithin_card_sub_one_iff_reflTransGen u v).mpr h |>.mono_steps hm⟩

end DigraphWalks

/-! ### Running 4-Node DAG Example and Claim Counterexample -/

section ExampleDigraph

/-- The 4-vertex directed acyclic graph on `Fin 4` with arcs
`(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)`. -/
def exampleDigraph : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
      (u = 2 ∧ v = 3)

/-- Definitional unfolding of `exampleDigraph`. -/
lemma exampleDigraph_def :
    exampleDigraph = ⟨fun u v : Fin 4 ↦
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
        (u = 2 ∧ v = 3)⟩ := by rfl

/-- Adjacency characterization for `exampleDigraph`. -/
@[simp] theorem exampleDigraph_adj (u v : Fin 4) :
    exampleDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
        (u = 2 ∧ v = 3) := by rfl

/-- Decidable adjacency instance for `exampleDigraph`. -/
instance instDecidableRelExampleDigraphAdj : DecidableRel exampleDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
      (u = 2 ∧ v = 3)))

private theorem exampleDigraph_lt_of_adj {u v : Fin 4} (h : exampleDigraph.Adj u v) :
    u < v := by
  rw [exampleDigraph_adj] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- `exampleDigraph` is directed acyclic. -/
theorem exampleDigraph_isAcyclic : exampleDigraph.IsAcyclic := by
  intro v hv
  have hlt : ∀ {x y : Fin 4}, Relation.TransGen exampleDigraph.Adj x y → x < y := by
    intro x y hxy
    induction hxy with
    | single hadj => exact exampleDigraph_lt_of_adj hadj
    | tail _ hadj ih => exact ih.trans (exampleDigraph_lt_of_adj hadj)
  exact lt_irrefl v (hlt hv)

/-- `exampleDigraph` is loopless. -/
theorem exampleDigraph_isLoopless : exampleDigraph.IsLoopless :=
  exampleDigraph_isAcyclic.isLoopless

/-- Explicit Boolean adjacency matrix of `exampleDigraph`. -/
theorem exampleDigraph_adjMatrix_bool :
    exampleDigraph.adjMatrix Bool = Matrix.of fun i j : Fin 4 ↦
      decide ((i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨
        (i = 2 ∧ j = 3)) := by
  ext i j
  rw [Digraph.adjMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [Bool.one_eq_true, Bool.zero_eq_false]

/-- Explicit real adjacency matrix of `exampleDigraph`. -/
theorem exampleDigraph_adjMatrix_real :
    exampleDigraph.adjMatrix ℝ = Matrix.of fun i j : Fin 4 ↦
      if (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨
        (i = 2 ∧ j = 3) then (1 : ℝ) else 0 := by
  ext i j
  rw [Digraph.adjMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit Boolean square `(exampleDigraph.adjMatrix Bool)^[2]`. -/
theorem exampleDigraph_boolPow_two :
    boolPow (exampleDigraph.adjMatrix Bool) 2 = Matrix.of fun i j : Fin 4 ↦
      decide ((i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3)) := by
  rw [boolPow_succ _ 1, boolPow_one, exampleDigraph_adjMatrix_bool]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit 2-hop Boolean reachability matrix `boolReach (exampleDigraph.adjMatrix Bool) 2`. -/
theorem exampleDigraph_boolReach_two :
    boolReach (exampleDigraph.adjMatrix Bool) 2 = Matrix.of fun i j : Fin 4 ↦
      decide (i ≤ j) := by
  rw [boolReach_succ _ 1, boolReach_one, exampleDigraph_boolPow_two,
    exampleDigraph_adjMatrix_bool]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- On `exampleDigraph`, cumulative Boolean reachability reaches its fixed point at `K = 2`
(one step earlier than `Fintype.card (Fin 4) - 1 = 3`). -/
theorem exampleDigraph_boolReach_three_eq_two :
    boolReach (exampleDigraph.adjMatrix Bool) 3 =
      boolReach (exampleDigraph.adjMatrix Bool) 2 := by
  rw [boolReach_succ _ 2, boolPow_succ _ 2, exampleDigraph_boolReach_two,
    exampleDigraph_boolPow_two, exampleDigraph_adjMatrix_bool]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Counterexample to the claim that `A^[k] i j = true` iff a simple path from `i` to `j` of
length at most `k` exists: in the loopless acyclic digraph `exampleDigraph`, there is a simple
path from `0` to `1` of length `1 ≤ 2`, yet `boolPow (exampleDigraph.adjMatrix Bool) 2 0 1 =
false`. -/
theorem claim_standard_counterexample :
    exampleDigraph.IsLoopless ∧
      (∃ p : TauCeti.ArrowWalk exampleDigraph.AdjHom 0 1, p.IsPath ∧ p.length ≤ 2) ∧
      boolPow (exampleDigraph.adjMatrix Bool) 2 0 1 = false := by
  refine ⟨exampleDigraph_isLoopless, ?_, ?_⟩
  · refine ⟨(TauCeti.ArrowWalk.nil 0).cons ⟨by simp⟩, ?_, by simp⟩
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_nil]
    simp
  · rw [exampleDigraph_boolPow_two]
    decide

end ExampleDigraph

end Papers.arxiv_2508_21005
