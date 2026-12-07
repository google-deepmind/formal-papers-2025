module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Noschese, Lothar Reichel, "Network
   connectivity analysis via shortest paths", arXiv:2509.03230 (v2),
   https://arxiv.org/abs/2509.03230. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03230.Centrality

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Iterative Computation of $K$-Path Matrices and Center Optimality

This module formalizes the matrix algorithm `ConnectivityMatrices` from Section 3
(lines 340–398) and the center optimality observation (Remark 2, lines 499–503) of
Silvia Noschese and Lothar Reichel, *"Network connectivity analysis via shortest paths"*
(`arXiv:2509.03230v2`):

1. **Iterative matrix algorithm `ConnectivityMatrices`**:
   - Initialization `connectivityMatricesInit A = (A, A + 1)`, single-step update
     `connectivityMatricesStep A h state` with zero-diagonal product `B - diag(diag(B))` and
     early termination when `L` has no zero entries (`connectivityMatricesStep_of_forall_ne_zero`
     and `connectivityMatrices_stabilize_of_forall_ne_zero`), loop `connectivityMatricesLoop A K`
     for `h = 2, ..., K`, and post-processing `connectivityMatrices A K` adding `I` to `C`,
     replacing remaining zeros in `L` by `⊤` (`∞`), and subtracting `I`
     (`connectivityMatrices_snd_eq_sub_one`).
   - Loop-invariant proof (`connectivityMatricesLoop_invariant`) and main correctness theorems
     (`connectivityMatrices_eq` for `1 ≤ K` and `connectivityMatrices_full_eq` for
     `K = Fintype.card V - 1`) establishing that for every loopless finite digraph `D`,
     `connectivityMatrices (D.adjMatrix ℕ) K = (kPathCounterMatrix D K ℕ, kPathLengthMatrix D K)`
     and `connectivityMatrices (D.adjMatrix ℕ) (Fintype.card V - 1)` equals
     `(pathCounterMatrix D ℕ, pathLengthMatrix D)`.
2. **Center optimality for edge $K$-connectivity centrality (Remark 2)**:
   - Proof (`edgeKConnectivityCentrality_le_of_mem_center` and
     `edgeConnectivityCentrality_le_of_mem_center`) that any directed pair `(i₀, j₀)` from
     `connectivityKOutCenter D K` to `connectivityKInCenter D K` maximizes
     `edgeKConnectivityCentrality D K`.

## Main declarations

- `connectivityMatricesInit`, `connectivityMatricesStep`, `connectivityMatricesLoop`,
  `connectivityMatrices`
- `connectivityMatrices_stabilize_of_forall_ne_zero`, `connectivityMatrices_snd_eq_sub_one`
- `kPathCounterOffDiag`, `kPathCounterMatrixOffDiag`
- `adjMatrix_mul_kPathCounterMatrixOffDiag_eq_walkCount`, `connectivityMatrices_eq`,
  `connectivityMatrices_full_eq`
- `edgeKConnectivityCentrality_le_of_mem_center`, `edgeConnectivityCentrality_le_of_mem_center`

## Source correspondence

- `paperR5_after_galley_proof.tex` (`arXiv:2509.03230v2`):
  - Section 3, `ConnectivityMatrices` (lines 340–398): `connectivityMatricesInit`,
    `connectivityMatricesStep`, `connectivityMatricesLoop`, `connectivityMatrices`,
    `connectivityMatrices_stabilize_of_forall_ne_zero`, `connectivityMatrices_snd_eq_sub_one`,
    `connectivityMatrices_eq`, `connectivityMatrices_full_eq`.
  - Section 4, Remark 2 (lines 499–503): `edgeKConnectivityCentrality_le_of_mem_center`,
    `edgeConnectivityCentrality_le_of_mem_center`.
-/

public section

open Finset Function Relation
open scoped Matrix

namespace Papers.arxiv_2509_03230

/-! ### The `ConnectivityMatrices` Iterative Algorithm -/

section AlgorithmDefinitions

/-- Initial matrix pair `(C₀, L₀) = (A, A + I)` at step `h = 1` of `ConnectivityMatrices`. -/
@[expose] def connectivityMatricesInit {V : Type*} [DecidableEq V] (A : Matrix V V ℕ) :
    Matrix V V ℕ × Matrix V V ℕ :=
  (A, A + 1)

/-- Definitional unfolding of `connectivityMatricesInit`. -/
lemma connectivityMatricesInit_def {V : Type*} [DecidableEq V] (A : Matrix V V ℕ) :
    connectivityMatricesInit A = (A, A + 1) :=
  rfl

/-- First component of `connectivityMatricesInit A` is `A`. -/
@[simp] theorem connectivityMatricesInit_fst {V : Type*} [DecidableEq V] (A : Matrix V V ℕ) :
    (connectivityMatricesInit A).1 = A :=
  rfl

/-- Second component of `connectivityMatricesInit A` is `A + 1`. -/
@[simp] theorem connectivityMatricesInit_snd {V : Type*} [DecidableEq V] (A : Matrix V V ℕ) :
    (connectivityMatricesInit A).2 = A + 1 :=
  rfl

section StepAndLoop

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One iteration step `h` of `ConnectivityMatrices`: if `state.2` has no zero entries, the state
is returned unchanged; otherwise `B = A * state.1` has its diagonal zeroed out (`B'`), and any
entry `(i, j)` with `state.1 i j = 0` and `0 < B' i j` is updated to `C i j = B' i j` and
`L i j = h`. -/
@[expose] def connectivityMatricesStep (A : Matrix V V ℕ) (h : ℕ)
    (state : Matrix V V ℕ × Matrix V V ℕ) : Matrix V V ℕ × Matrix V V ℕ :=
  let _ : ∀ i, Decidable (∀ j, state.2 i j ≠ 0) := fun _ ↦ Fintype.decidableForallFintype
  let _ : Decidable (∀ i j, state.2 i j ≠ 0) := Fintype.decidableForallFintype
  if ∀ i j, state.2 i j ≠ 0 then
    state
  else
    let B := A * state.1
    let B' : Matrix V V ℕ := Matrix.of fun i j ↦ if i = j then 0 else B i j
    (Matrix.of fun i j ↦ if state.1 i j = 0 ∧ 0 < B' i j then B' i j else state.1 i j,
     Matrix.of fun i j ↦ if state.1 i j = 0 ∧ 0 < B' i j then h else state.2 i j)

/-- Definitional unfolding of `connectivityMatricesStep`. -/
lemma connectivityMatricesStep_def (A : Matrix V V ℕ) (h : ℕ)
    (state : Matrix V V ℕ × Matrix V V ℕ) :
    connectivityMatricesStep A h state =
      let _ : ∀ i, Decidable (∀ j, state.2 i j ≠ 0) := fun _ ↦ Fintype.decidableForallFintype
      let _ : Decidable (∀ i j, state.2 i j ≠ 0) := Fintype.decidableForallFintype
      if ∀ i j, state.2 i j ≠ 0 then
        state
      else
        let B := A * state.1
        let B' : Matrix V V ℕ := Matrix.of fun i j ↦ if i = j then 0 else B i j
        (Matrix.of fun i j ↦ if state.1 i j = 0 ∧ 0 < B' i j then B' i j else state.1 i j,
         Matrix.of fun i j ↦ if state.1 i j = 0 ∧ 0 < B' i j then h else state.2 i j) :=
  rfl

/-- When all entries of `state.2` are nonzero, `connectivityMatricesStep` leaves `state`
unchanged. -/
theorem connectivityMatricesStep_of_forall_ne_zero (A : Matrix V V ℕ) (h : ℕ)
    {state : Matrix V V ℕ × Matrix V V ℕ} (hne : ∀ i j, state.2 i j ≠ 0) :
    connectivityMatricesStep A h state = state := by
  let _ : ∀ i, Decidable (∀ j, state.2 i j ≠ 0) := fun _ ↦ Fintype.decidableForallFintype
  let _ : Decidable (∀ i j, state.2 i j ≠ 0) := Fintype.decidableForallFintype
  rw [connectivityMatricesStep_def, ite_eq_left_iff.mpr (fun hnot ↦ absurd hne hnot)]

/-- Iteration loop of `ConnectivityMatrices` running step `h` for `h = 2, ..., K`. -/
@[expose] def connectivityMatricesLoop (A : Matrix V V ℕ) : ℕ → Matrix V V ℕ × Matrix V V ℕ
  | 0 => connectivityMatricesInit A
  | 1 => connectivityMatricesInit A
  | m + 2 => connectivityMatricesStep A (m + 2) (connectivityMatricesLoop A (m + 1))

/-- At `K = 0`, `connectivityMatricesLoop A 0` returns the initial pair `(A, A + 1)`. -/
@[simp] theorem connectivityMatricesLoop_zero (A : Matrix V V ℕ) :
    connectivityMatricesLoop A 0 = connectivityMatricesInit A :=
  rfl

/-- At `K = 1`, `connectivityMatricesLoop A 1` returns the initial pair `(A, A + 1)`. -/
@[simp] theorem connectivityMatricesLoop_one (A : Matrix V V ℕ) :
    connectivityMatricesLoop A 1 = connectivityMatricesInit A :=
  rfl

/-- For `1 ≤ m`, `connectivityMatricesLoop A (m + 1)` applies `connectivityMatricesStep A (m + 1)`
to `connectivityMatricesLoop A m`. -/
theorem connectivityMatricesLoop_succ_of_one_le (A : Matrix V V ℕ) {m : ℕ} (hm : 1 ≤ m) :
    connectivityMatricesLoop A (m + 1) =
      connectivityMatricesStep A (m + 1) (connectivityMatricesLoop A m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rfl

/-- Full `ConnectivityMatrices` algorithm on adjacency matrix `A` with path-length bound `K`:
executes `connectivityMatricesLoop A K`, then sets `C := C + I`, replaces remaining zeros in `L`
with `⊤` (`∞`), and subtracts `I` so the diagonal of `L` is `0`. -/
@[expose] def connectivityMatrices (A : Matrix V V ℕ) (K : ℕ) : Matrix V V ℕ × Matrix V V ℕ∞ :=
  let state := connectivityMatricesLoop A K
  (state.1 + 1,
   Matrix.of fun i j ↦
     if i = j then 0 else if state.2 i j = 0 then ⊤ else (state.2 i j : ℕ∞))

/-- Definitional unfolding of `connectivityMatrices`. -/
lemma connectivityMatrices_def (A : Matrix V V ℕ) (K : ℕ) :
    connectivityMatrices A K =
      let state := connectivityMatricesLoop A K
      (state.1 + 1,
       Matrix.of fun i j ↦
         if i = j then 0 else if state.2 i j = 0 then ⊤ else (state.2 i j : ℕ∞)) :=
  rfl

/-- First output matrix of `connectivityMatrices A K`. -/
@[simp] theorem connectivityMatrices_fst (A : Matrix V V ℕ) (K : ℕ) :
    (connectivityMatrices A K).1 = (connectivityMatricesLoop A K).1 + 1 :=
  rfl

/-- Entry `(i, j)` of the second output matrix of `connectivityMatrices A K`. -/
@[simp] theorem connectivityMatrices_snd_apply (A : Matrix V V ℕ) (K : ℕ) (i j : V) :
    (connectivityMatrices A K).2 i j =
      if i = j then 0
      else if (connectivityMatricesLoop A K).2 i j = 0 then ⊤
      else ((connectivityMatricesLoop A K).2 i j : ℕ∞) :=
  rfl

/-- Early-termination property of `ConnectivityMatrices` (`while any(any(L == 0))`): once all
entries of `(connectivityMatricesLoop A m).2` are nonzero at some step `m ≥ 1`, both
`connectivityMatricesLoop A K` and `connectivityMatrices A K` stabilize for all `K ≥ m`. -/
theorem connectivityMatrices_stabilize_of_forall_ne_zero (A : Matrix V V ℕ) {m : ℕ} (hm : 1 ≤ m)
    (hne : ∀ i j, (connectivityMatricesLoop A m).2 i j ≠ 0) {K : ℕ} (hK : m ≤ K) :
    connectivityMatricesLoop A K = connectivityMatricesLoop A m ∧
      connectivityMatrices A K = connectivityMatrices A m := by
  have hloop : connectivityMatricesLoop A K = connectivityMatricesLoop A m := by
    induction K, hK using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [connectivityMatricesLoop_succ_of_one_le A (le_trans hm hk), ih,
        connectivityMatricesStep_of_forall_ne_zero A (k + 1) hne]
  exact ⟨hloop, by simp only [connectivityMatrices_def, hloop]⟩

end StepAndLoop

end AlgorithmDefinitions

/-! ### Correctness Proof for Loopless Digraphs -/

section CorrectnessProof

/-- Off-diagonal entries of the `K`-path counter matrix (`0` on the diagonal, `kPathCounter D K i j`
for `i ≠ j`). -/
@[expose] noncomputable def kPathCounterOffDiag {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (K : ℕ) (i j : V) : ℕ :=
  if i = j then 0 else kPathCounter D K i j

/-- Definitional unfolding of `kPathCounterOffDiag`. -/
lemma kPathCounterOffDiag_def {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (K : ℕ) (i j : V) :
    kPathCounterOffDiag D K i j = if i = j then 0 else kPathCounter D K i j :=
  rfl

/-- Diagonal entries of `kPathCounterOffDiag` are `0`. -/
@[simp] theorem kPathCounterOffDiag_self {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (K : ℕ) (i : V) :
    kPathCounterOffDiag D K i i = 0 := by
  simp [kPathCounterOffDiag_def]

/-- Off-diagonal entries of `kPathCounterOffDiag` equal `kPathCounter`. -/
theorem kPathCounterOffDiag_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (K : ℕ) {i j : V} (hne : i ≠ j) :
    kPathCounterOffDiag D K i j = kPathCounter D K i j := by
  simp [kPathCounterOffDiag_def, hne]

/-- The off-diagonal `K`-path counter matrix `C^{(K)} - I` over `ℕ`. -/
@[expose] noncomputable def kPathCounterMatrixOffDiag {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (K : ℕ) : Matrix V V ℕ :=
  Matrix.of (kPathCounterOffDiag D K)

/-- Definitional unfolding of `kPathCounterMatrixOffDiag`. -/
lemma kPathCounterMatrixOffDiag_def {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (K : ℕ) :
    kPathCounterMatrixOffDiag D K = Matrix.of (kPathCounterOffDiag D K) :=
  rfl

/-- Entry `(i, j)` of `kPathCounterMatrixOffDiag D K`. -/
@[simp] theorem kPathCounterMatrixOffDiag_apply {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (K : ℕ) (i j : V) :
    kPathCounterMatrixOffDiag D K i j = kPathCounterOffDiag D K i j :=
  rfl

/-- Key algebraic step: for `1 ≤ h` and `D.edist i j = h + 1`, multiplying `D.adjMatrix ℕ` by
`kPathCounterMatrixOffDiag D h` yields `walkCount D (h + 1) i j`. -/
theorem adjMatrix_mul_kPathCounterMatrixOffDiag_eq_walkCount {V : Type*} [Fintype V]
    [DecidableEq V] (D : Digraph V) {h : ℕ} (hh : 1 ≤ h) {i j : V}
    (hed : D.edist i j = ((h + 1 : ℕ) : ℕ∞)) :
    ((D.adjMatrix ℕ) * kPathCounterMatrixOffDiag D h) i j = walkCount D (h + 1) i j := by
  classical
  rw [walkCount_eq_adjMatrix_pow_nat, pow_succ', Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [D.adjMatrix_apply, kPathCounterMatrixOffDiag_apply, ← walkCount_eq_adjMatrix_pow_nat]
  by_cases hadj : D.Adj i u
  · simp only [hadj, ↓reduceIte, one_mul]
    have htri : ((h + 1 : ℕ) : ℕ∞) ≤ 1 + D.edist u j := by
      calc
        ((h + 1 : ℕ) : ℕ∞) = D.edist i j := hed.symm
        _ ≤ D.edist i u + D.edist u j := D.edist_triangle i u j
        _ ≤ 1 + D.edist u j := add_le_add_left (D.edist_le_of_adj hadj) _
    have hge : (h : ℕ∞) ≤ D.edist u j := by
      have hcast : ((h + 1 : ℕ) : ℕ∞) = 1 + (h : ℕ∞) := by push_cast; ring
      rw [hcast] at htri
      exact (WithTop.add_le_add_iff_left (by simp : (1 : ℕ∞) ≠ ⊤)).mp htri
    have hne_uj : u ≠ j := by
      rintro rfl
      rw [D.edist_self] at hge
      have hpos : (0 : ℕ∞) < (h : ℕ∞) := Nat.cast_pos.mpr (by omega)
      exact not_lt_of_ge hge hpos
    rw [kPathCounterOffDiag_of_ne D h hne_uj]
    rcases eq_or_lt_of_le hge with heq | hlt
    · have hle : D.edist u j ≤ (h : ℕ∞) := heq.symm.le
      have hdist : D.dist u j = h := by
        rw [D.dist_def, ← heq, ENat.toNat_natCast]
      rw [kPathCounter_of_le hle, hdist]
    · rw [kPathCounter_of_gt hlt, walkCount_eq_zero_of_lt_edist D hlt]
  · simp [hadj]

/-- When `((h + 1 : ℕ) : ℕ∞) < D.edist i j`, the `(i, j)` entry of
`(D.adjMatrix ℕ) * kPathCounterMatrixOffDiag D h` vanishes. -/
private theorem adjMatrix_mul_kPathCounterMatrixOffDiag_eq_zero_of_gt {V : Type*} [Fintype V]
    [DecidableEq V] (D : Digraph V) (h : ℕ) {i j : V}
    (hgt : ((h + 1 : ℕ) : ℕ∞) < D.edist i j) :
    ((D.adjMatrix ℕ) * kPathCounterMatrixOffDiag D h) i j = 0 := by
  classical
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [D.adjMatrix_apply, kPathCounterMatrixOffDiag_apply]
  by_cases hadj : D.Adj i u
  · simp only [hadj, ↓reduceIte, one_mul]
    have htri : ((h + 1 : ℕ) : ℕ∞) < 1 + D.edist u j := by
      calc
        ((h + 1 : ℕ) : ℕ∞) < D.edist i j := hgt
        _ ≤ D.edist i u + D.edist u j := D.edist_triangle i u j
        _ ≤ 1 + D.edist u j := add_le_add_left (D.edist_le_of_adj hadj) _
    have hlt : (h : ℕ∞) < D.edist u j := by
      have hcast : ((h + 1 : ℕ) : ℕ∞) = 1 + (h : ℕ∞) := by push_cast; ring
      rw [hcast] at htri
      exact (WithTop.add_lt_add_iff_left (by simp : (1 : ℕ∞) ≠ ⊤)).mp htri
    rw [kPathCounterOffDiag_def]
    split_ifs with huj
    · rfl
    · exact kPathCounter_of_gt hlt
  · simp [hadj]

/-- Loop invariant satisfied after step `h` (`1 ≤ h`) of `ConnectivityMatrices` on a loopless
digraph `D`. -/
private def LoopInvariant {V : Type*} [Fintype V] (D : Digraph V) (h : ℕ)
    (state : Matrix V V ℕ × Matrix V V ℕ) : Prop :=
  (∀ i, state.1 i i = 0) ∧
  (∀ i, state.2 i i = 1) ∧
  (∀ i j, i ≠ j → state.1 i j = kPathCounter D h i j) ∧
  (∀ i j, i ≠ j → state.2 i j = if D.edist i j ≤ (h : ℕ∞) then D.dist i j else 0)

/-- The initial state `(A, A + 1)` satisfies `LoopInvariant D 1` for every loopless digraph `D`. -/
private theorem loopInvariant_init {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsLoopless) :
    LoopInvariant D 1 (connectivityMatricesInit (D.adjMatrix ℕ)) := by
  classical
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · simp [hD.not_adj_self i]
  · simp [hD.not_adj_self i]
  · by_cases hadj : D.Adj i j
    · simp [hadj, kPathCounter_one_of_adj le_rfl hij hadj]
    · have hgt : (1 : ℕ∞) < D.edist i j := by
        by_contra hle
        push Not at hle
        have heq : D.edist i j = 1 :=
          le_antisymm hle (Order.one_le_iff_pos.mpr (D.edist_pos_of_ne hij))
        exact hadj (D.edist_eq_one_iff.mp heq).1
      simp [hadj, kPathCounter_of_gt hgt]
  · by_cases hadj : D.Adj i j
    · have hed : D.edist i j = 1 := D.edist_eq_one_of_adj_of_ne hadj hij
      have hle : D.edist i j ≤ (1 : ℕ∞) := by rw [hed]
      have hdist : D.dist i j = 1 := by rw [D.dist_def, hed]; rfl
      simp [hij, hadj, hle, hdist]
    · have hgt : (1 : ℕ∞) < D.edist i j := by
        by_contra hle
        push Not at hle
        have heq : D.edist i j = 1 :=
          le_antisymm hle (Order.one_le_iff_pos.mpr (D.edist_pos_of_ne hij))
        exact hadj (D.edist_eq_one_iff.mp heq).1
      simp [hij, hadj, not_le_of_gt hgt]

/-- One step `h + 1` preserves `LoopInvariant` from `h` (`1 ≤ h`) to `h + 1`. -/
private theorem loopInvariant_step {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {h : ℕ} (hh : 1 ≤ h)
    {state : Matrix V V ℕ × Matrix V V ℕ} (hinv : LoopInvariant D h state) :
    LoopInvariant D (h + 1) (connectivityMatricesStep (D.adjMatrix ℕ) (h + 1) state) := by
  rcases hinv with ⟨hC_diag, hL_diag, hC_off, hL_off⟩
  by_cases hdone : ∀ i j, state.2 i j ≠ 0
  · rw [connectivityMatricesStep_of_forall_ne_zero (D.adjMatrix ℕ) (h + 1) hdone]
    refine ⟨hC_diag, hL_diag, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · have hne0 : state.2 i j ≠ 0 := hdone i j
      rw [hL_off i j hij] at hne0
      have hle_h : D.edist i j ≤ (h : ℕ∞) := by
        by_contra hnot
        simp [hnot] at hne0
      have hle_h1 : D.edist i j ≤ ((h + 1 : ℕ) : ℕ∞) :=
        hle_h.trans (Nat.cast_le.mpr (Nat.le_succ h))
      rw [hC_off i j hij, kPathCounter_of_le hle_h, kPathCounter_of_le hle_h1]
    · have hne0 : state.2 i j ≠ 0 := hdone i j
      rw [hL_off i j hij] at hne0 ⊢
      have hle_h : D.edist i j ≤ (h : ℕ∞) := by
        by_contra hnot
        simp [hnot] at hne0
      have hle_h1 : D.edist i j ≤ ((h + 1 : ℕ) : ℕ∞) :=
        hle_h.trans (Nat.cast_le.mpr (Nat.le_succ h))
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hle_h hnot),
        ite_eq_left_iff.mpr (fun hnot ↦ absurd hle_h1 hnot)]
  · let _ : ∀ i, Decidable (∀ j, state.2 i j ≠ 0) := fun _ ↦ Fintype.decidableForallFintype
    let _ : Decidable (∀ i j, state.2 i j ≠ 0) := Fintype.decidableForallFintype
    rw [connectivityMatricesStep_def, ite_eq_right_iff.mpr (fun hall ↦ absurd hall hdone)]
    have hC_mat : state.1 = kPathCounterMatrixOffDiag D h := by
      ext u v
      rw [kPathCounterMatrixOffDiag_apply, kPathCounterOffDiag_def]
      split_ifs with huv
      · subst huv; exact hC_diag u
      · exact hC_off u v huv
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · simp [hC_diag i]
    · simp [hL_diag i]
    · simp only [Matrix.of_apply, hij, ↓reduceIte]
      rcases lt_trichotomy (D.edist i j) ((h + 1 : ℕ) : ℕ∞) with hlt | heq | hgt
      · have hle_h : D.edist i j ≤ (h : ℕ∞) := by
          cases h_ed : D.edist i j with
          | top => simp [h_ed] at hlt
          | coe d =>
            rw [h_ed] at hlt
            exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt))
        have hle_h1 : D.edist i j ≤ ((h + 1 : ℕ) : ℕ∞) := hlt.le
        have hpos : 0 < state.1 i j := by
          rw [hC_off i j hij]
          exact one_le_kPathCounter_of_le hle_h
        have hcond : ¬ (state.1 i j = 0 ∧ 0 < ((D.adjMatrix ℕ) * state.1) i j) := by omega
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hcond), hC_off i j hij,
          kPathCounter_of_le hle_h, kPathCounter_of_le hle_h1]
      · have hgt_h : (h : ℕ∞) < D.edist i j := by
          rw [heq]; exact Nat.cast_lt.mpr (Nat.lt_succ_self h)
        have hzero : state.1 i j = 0 := by
          rw [hC_off i j hij]; exact kPathCounter_of_gt hgt_h
        have hmul : ((D.adjMatrix ℕ) * state.1) i j = walkCount D (h + 1) i j := by
          rw [hC_mat]; exact adjMatrix_mul_kPathCounterMatrixOffDiag_eq_walkCount D hh heq
        have hdist : D.dist i j = h + 1 := by
          rw [D.dist_def, heq, ENat.toNat_natCast]
        have hkpc : kPathCounter D (h + 1) i j = walkCount D (h + 1) i j := by
          rw [kPathCounter_of_le heq.le, hdist]
        have hpos : 0 < ((D.adjMatrix ℕ) * state.1) i j := by
          rw [hmul, ← hkpc]
          exact one_le_kPathCounter_of_le heq.le
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hzero, hpos⟩ hn), hmul, hkpc]
      · have hgt_h : (h : ℕ∞) < D.edist i j :=
          lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_self h)) hgt
        have hmul : ((D.adjMatrix ℕ) * state.1) i j = 0 := by
          rw [hC_mat]; exact adjMatrix_mul_kPathCounterMatrixOffDiag_eq_zero_of_gt D h hgt
        have hcond : ¬ (state.1 i j = 0 ∧ 0 < ((D.adjMatrix ℕ) * state.1) i j) := by omega
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hcond), hC_off i j hij,
          kPathCounter_of_gt hgt_h, kPathCounter_of_gt hgt]
    · simp only [Matrix.of_apply, hij, ↓reduceIte]
      rcases lt_trichotomy (D.edist i j) ((h + 1 : ℕ) : ℕ∞) with hlt | heq | hgt
      · have hle_h : D.edist i j ≤ (h : ℕ∞) := by
          cases h_ed : D.edist i j with
          | top => simp [h_ed] at hlt
          | coe d =>
            rw [h_ed] at hlt
            exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt))
        have hle_h1 : D.edist i j ≤ ((h + 1 : ℕ) : ℕ∞) := hlt.le
        have hpos : 0 < state.1 i j := by
          rw [hC_off i j hij]
          exact one_le_kPathCounter_of_le hle_h
        have hcond : ¬ (state.1 i j = 0 ∧ 0 < ((D.adjMatrix ℕ) * state.1) i j) := by omega
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hcond), hL_off i j hij,
          ite_eq_left_iff.mpr (fun hnot ↦ absurd hle_h hnot),
          ite_eq_left_iff.mpr (fun hnot ↦ absurd hle_h1 hnot)]
      · have hgt_h : (h : ℕ∞) < D.edist i j := by
          rw [heq]; exact Nat.cast_lt.mpr (Nat.lt_succ_self h)
        have hzero : state.1 i j = 0 := by
          rw [hC_off i j hij]; exact kPathCounter_of_gt hgt_h
        have hmul : ((D.adjMatrix ℕ) * state.1) i j = walkCount D (h + 1) i j := by
          rw [hC_mat]; exact adjMatrix_mul_kPathCounterMatrixOffDiag_eq_walkCount D hh heq
        have hdist : D.dist i j = h + 1 := by
          rw [D.dist_def, heq, ENat.toNat_natCast]
        have hkpc : kPathCounter D (h + 1) i j = walkCount D (h + 1) i j := by
          rw [kPathCounter_of_le heq.le, hdist]
        have hpos : 0 < ((D.adjMatrix ℕ) * state.1) i j := by
          rw [hmul, ← hkpc]
          exact one_le_kPathCounter_of_le heq.le
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hzero, hpos⟩ hn),
          ite_eq_left_iff.mpr (fun hnot ↦ absurd heq.le hnot), hdist]
      · have hgt_h : (h : ℕ∞) < D.edist i j :=
          lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_self h)) hgt
        have hmul : ((D.adjMatrix ℕ) * state.1) i j = 0 := by
          rw [hC_mat]; exact adjMatrix_mul_kPathCounterMatrixOffDiag_eq_zero_of_gt D h hgt
        have hcond : ¬ (state.1 i j = 0 ∧ 0 < ((D.adjMatrix ℕ) * state.1) i j) := by omega
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hcond), hL_off i j hij,
          ite_eq_right_iff.mpr (fun hle' ↦ absurd hle' (not_le_of_gt hgt_h)),
          ite_eq_right_iff.mpr (fun hle' ↦ absurd hle' (not_le_of_gt hgt))]

/-- Induction along `connectivityMatricesLoop`: for every loopless digraph `D` and `1 ≤ K`,
`connectivityMatricesLoop (D.adjMatrix ℕ) K` satisfies `LoopInvariant D K`. -/
private theorem connectivityMatricesLoop_invariant {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsLoopless) {K : ℕ} (hK : 1 ≤ K) :
    LoopInvariant D K (connectivityMatricesLoop (D.adjMatrix ℕ) K) := by
  induction K, hK using Nat.le_induction with
  | base => exact loopInvariant_init hD
  | succ m hm ih =>
    rw [connectivityMatricesLoop_succ_of_one_le (D.adjMatrix ℕ) hm]
    exact loopInvariant_step D hm ih

private lemma kPathCounterMatrix_apply {V : Type*} [Fintype V] (D : Digraph V) (K : ℕ)
    (R : Type*) [NatCast R] (i j : V) :
    kPathCounterMatrix D K R i j = (kPathCounter D K i j : R) :=
  rfl

private lemma kPathLengthMatrix_apply {V : Type*} (D : Digraph V) (K : ℕ) (i j : V) :
    kPathLengthMatrix D K i j = kPathLength D K i j :=
  rfl

/-- **Correctness of `ConnectivityMatrices` (Section 2)**: for any loopless finite digraph `D`
and any `1 ≤ K`, `connectivityMatrices (D.adjMatrix ℕ) K` computes the pair
`(kPathCounterMatrix D K ℕ, kPathLengthMatrix D K)`. -/
theorem connectivityMatrices_eq {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsLoopless) {K : ℕ} (hK : 1 ≤ K) :
    connectivityMatrices (D.adjMatrix ℕ) K =
      (kPathCounterMatrix D K ℕ, kPathLengthMatrix D K) := by
  obtain ⟨hC_diag, _, hC_off, hL_off⟩ := connectivityMatricesLoop_invariant hD hK
  ext i j
  · simp only [connectivityMatrices_fst, Matrix.add_apply, Matrix.one_apply,
      kPathCounterMatrix_apply, Nat.cast_id]
    by_cases hij : i = j
    · subst hij
      simp [hC_diag i]
    · simp [hij, hC_off i j hij]
  · simp only [connectivityMatrices_snd_apply, kPathLengthMatrix_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp only [hij, ↓reduceIte, hL_off i j hij, kPathLength_def]
      by_cases hle : D.edist i j ≤ (K : ℕ∞)
      · have hne_top : D.edist i j ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top K) hle
        have hpos : 0 < D.dist i j := by
          obtain ⟨p, hp⟩ := D.exists_arrowWalk_length_eq_edist_of_ne_top hne_top
          have hdist_eq : D.dist i j = p.length := by
            rw [D.dist_def, ← hp, ENat.toNat_natCast]
          have hne0 : p.length ≠ 0 :=
            fun h0 ↦ hij (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ _ _ p h0)
          omega
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hle hnot),
          ite_eq_left_iff.mpr (fun hnot ↦ absurd hle hnot),
          ite_eq_right_iff.mpr (by omega), D.dist_def, ENat.natCast_toNat hne_top]
      · rw [ite_eq_right_iff.mpr (fun hle' ↦ absurd hle' hle),
          ite_eq_right_iff.mpr (fun hle' ↦ absurd hle' hle)]
        simp

/-- For any loopless finite digraph `D` and any `K : ℕ` (including `K = 0`), the diagonal of
`(connectivityMatricesLoop (D.adjMatrix ℕ) K).2` is constantly `1`. -/
private theorem connectivityMatricesLoop_snd_self {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsLoopless) (K : ℕ) (i : V) :
    (connectivityMatricesLoop (D.adjMatrix ℕ) K).2 i i = 1 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact (loopInvariant_init hD).2.1 i
  · exact (connectivityMatricesLoop_invariant hD hK).2.1 i

/-- Post-processing identity for `ConnectivityMatrices` (Section 2, lines 393–394): replacing all
zeros in `L₀ = (connectivityMatricesLoop (D.adjMatrix ℕ) K).2` by `⊤` (`∞`) and subtracting the
`ℕ∞` identity matrix `1` (`L(L == 0) = inf; L = L - eye(n)`) yields
`(connectivityMatrices (D.adjMatrix ℕ) K).2`. -/
theorem connectivityMatrices_snd_eq_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsLoopless) (K : ℕ) :
    let L₀ := (connectivityMatricesLoop (D.adjMatrix ℕ) K).2
    let L_inf : Matrix V V ℕ∞ :=
      Matrix.of fun i j ↦ if L₀ i j = 0 then (⊤ : ℕ∞) else (L₀ i j : ℕ∞)
    L_inf - 1 = (connectivityMatrices (D.adjMatrix ℕ) K).2 := by
  intro L₀ L_inf
  ext i j
  simp only [L_inf, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply,
    connectivityMatrices_snd_apply]
  by_cases hij : i = j
  · subst hij
    have hdiag : L₀ i i = 1 := connectivityMatricesLoop_snd_self hD K i
    simp [hdiag]
  · simp [hij, L₀]

/-- **Full-horizon correctness of `ConnectivityMatrices` (Section 2)**: for any loopless finite
digraph `D`, running `ConnectivityMatrices` for `K = Fintype.card V - 1` yields the full path
counter and path length matrices `(pathCounterMatrix D ℕ, pathLengthMatrix D)`. -/
theorem connectivityMatrices_full_eq {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsLoopless) :
    connectivityMatrices (D.adjMatrix ℕ) (Fintype.card V - 1) =
      (pathCounterMatrix D ℕ, pathLengthMatrix D) := by
  by_cases hcard0 : Fintype.card V = 0
  · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard0
    ext i <;> exact IsEmpty.elim' hempty i
  · by_cases hcard1 : Fintype.card V = 1
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hK0 : Fintype.card V - 1 = 0 := by omega
      change connectivityMatrices (D.adjMatrix ℕ) (Fintype.card V - 1) =
        (kPathCounterMatrix D (Fintype.card V - 1) ℕ,
         kPathLengthMatrix D (Fintype.card V - 1))
      rw [hK0]
      ext i j
      · have hij : i = j := Subsingleton.elim i j
        subst hij
        have hdiag : D.adjMatrix ℕ i i = 0 := (loopInvariant_init hD).1 i
        simp [kPathCounterMatrix_apply, hdiag]
      · have hij : i = j := Subsingleton.elim i j
        subst hij
        simp [kPathLengthMatrix_apply]
    · exact connectivityMatrices_eq hD (by omega)

end CorrectnessProof

/-! ### Center Optimality for Edge $K$-Connectivity Centrality -/

section CenterOptimality

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem connectivityKOutCentrality_nonneg (D : Digraph V) (K : ℕ) (i : V) :
    0 ≤ connectivityKOutCentrality D K i :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (invLength_nonneg _)

private theorem connectivityKInCentrality_nonneg (D : Digraph V) (K : ℕ) (i : V) :
    0 ≤ connectivityKInCentrality D K i :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (invLength_nonneg _)

/-- **Center optimality**: if `i₀` lies in the $\hat{h}^{K_{\rm out}}$-center
and `j₀` lies in the $\hat{h}^{K_{\rm in}}$-center, then `(i₀, j₀)` maximizes the edge
$K$-connectivity centrality $\hat{h}_{u,v}^{(K)}$ over all vertex pairs `(u, v)`. -/
theorem edgeKConnectivityCentrality_le_of_mem_center (D : Digraph V) (K : ℕ)
    {i₀ j₀ : V} (hi₀ : i₀ ∈ connectivityKOutCenter D K) (hj₀ : j₀ ∈ connectivityKInCenter D K)
    (u v : V) :
    edgeKConnectivityCentrality D K u v ≤ edgeKConnectivityCentrality D K i₀ j₀ :=
  mul_le_mul (hi₀ u) (hj₀ v)
    (connectivityKInCentrality_nonneg D K v) (connectivityKOutCentrality_nonneg D K i₀)

/-- Center optimality for the full edge connectivity centrality $\hat{h}_{u,v}$. -/
theorem edgeConnectivityCentrality_le_of_mem_center (D : Digraph V)
    {i₀ j₀ : V} (hi₀ : i₀ ∈ connectivityKOutCenter D (Fintype.card V - 1))
    (hj₀ : j₀ ∈ connectivityKInCenter D (Fintype.card V - 1))
    (u v : V) :
    edgeConnectivityCentrality D u v ≤ edgeConnectivityCentrality D i₀ j₀ :=
  edgeKConnectivityCentrality_le_of_mem_center D (Fintype.card V - 1) hi₀ hj₀ u v

end CenterOptimality

end Papers.arxiv_2509_03230
