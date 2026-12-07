module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, Natalya Ter-Saakov,
   Doron Zeilberger, "Cutting 4 by $n$ grids into two congruent pieces", arXiv:2510.16153 (v2),
   https://arxiv.org/abs/2510.16153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16153.TransferAutomaton

import Mathlib.Tactic.FinCases

/-!
# Matrix Reconstruction, Automaton Determinism, and Prefix Connectivity

Defines matrix reconstruction `matrixOfWalk` from left-half state sequences of the $9$-state
finite state machine, proves determinism of outgoing automaton transitions and injectivity of
`matrixOfWalk` on valid accepting walks, and establishes the prefix monochrome-connectivity
invariant `PrefixStateInv` together with seam gluing (`isStipulatedGrahamMatrix_matrixOfWalk`)
under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2510_16153.colOfMatrix`, `Papers.arxiv_2510_16153.snocCol`,
  `Papers.arxiv_2510_16153.prefixMatrix`, `Papers.arxiv_2510_16153.matrixOfWalk`,
  `Papers.arxiv_2510_16153.isComplementSymmetric_matrixOfWalk`,
  `Papers.arxiv_2510_16153.stipulationBottomLeftHalfZero_matrixOfWalk`,
  `Papers.arxiv_2510_16153.stipulationFirstColZeroMajority_matrixOfWalk`:
  matrix reconstruction from a left-half state sequence and symmetry/stipulation proofs.
- `Papers.arxiv_2510_16153.stateCol_injOn_isStartState`,
  `Papers.arxiv_2510_16153.transferMatrixNat_deterministic`,
  `Papers.arxiv_2510_16153.matrixOfWalk_injective_on_validWalk`: determinism of the $9$-state
  automaton and injectivity.
- `Papers.arxiv_2510_16153.ReachesLastColAnchors`, `Papers.arxiv_2510_16153.PrefixStateInv`,
  `Papers.arxiv_2510_16153.prefixStateInv_base`, `Papers.arxiv_2510_16153.prefixStateInv_step`,
  `Papers.arxiv_2510_16153.isStipulatedGrahamMatrix_matrixOfWalk`: the prefix
  monochrome-connectivity invariant, base/step induction, and seam gluing for valid walks.

## Source correspondence
- `decoupage.tex` (`arXiv:2510.16153v2`): Subsection "How did we find this beautiful
  generating function?" (lines 284–327) and Section "The grammar" (lines 331–511).
-/

public section

namespace Papers.arxiv_2510_16153

open Combinatorics.Grid
open scoped Finset Matrix

section MatrixReconstruction

/-- Column `j` of a $4 \times (t + 1)$ $\{0, 1\}$-matrix as a vector `Fin 4 → Fin 2`. -/
@[expose] def colOfMatrix {t : ℕ} (M : Matrix (Fin 4) (Fin (t + 1)) (Fin 2)) (j : Fin (t + 1)) :
    Fin 4 → Fin 2 := fun i ↦ M i j

/-- Definitional unfolding of `colOfMatrix`. -/
lemma colOfMatrix_def {t : ℕ} (M : Matrix (Fin 4) (Fin (t + 1)) (Fin 2)) (j : Fin (t + 1)) :
    colOfMatrix M j = fun i ↦ M i j := rfl

/-- Entry evaluation for `colOfMatrix`. -/
@[simp, grind =] lemma colOfMatrix_apply {t : ℕ} (M : Matrix (Fin 4) (Fin (t + 1)) (Fin 2))
    (j : Fin (t + 1)) (i : Fin 4) : colOfMatrix M j i = M i j := rfl

/-- Append a column vector `c : Fin 4 → Fin 2` to the right of a $4 \times (t + 1)$ matrix. -/
@[expose] def snocCol {t : ℕ} (M : Matrix (Fin 4) (Fin (t + 1)) (Fin 2)) (c : Fin 4 → Fin 2) :
    Matrix (Fin 4) (Fin (t + 2)) (Fin 2) :=
  Matrix.of fun (i : Fin 4) (j : Fin (t + 2)) ↦ Fin.lastCases (c i) (fun j₀ ↦ M i j₀) j

/-- Definitional unfolding of `snocCol`. -/
lemma snocCol_def {t : ℕ} (M : Matrix (Fin 4) (Fin (t + 1)) (Fin 2)) (c : Fin 4 → Fin 2) :
    snocCol M c = Matrix.of fun i j ↦ Fin.lastCases (c i) (fun j₀ ↦ M i j₀) j := rfl

/-- Evaluation of `snocCol` on old column indices. -/
@[simp, grind =] lemma snocCol_castSucc {t : ℕ} (M : Matrix (Fin 4) (Fin (t + 1)) (Fin 2))
    (c : Fin 4 → Fin 2) (i : Fin 4) (j : Fin (t + 1)) :
    snocCol M c i j.castSucc = M i j := by simp [snocCol_def]

/-- Evaluation of `snocCol` on the newly appended rightmost column. -/
@[simp, grind =] lemma snocCol_last {t : ℕ} (M : Matrix (Fin 4) (Fin (t + 1)) (Fin 2))
    (c : Fin 4 → Fin 2) (i : Fin 4) :
    snocCol M c i (Fin.last (t + 1)) = c i := by simp [snocCol_def]

/-- Leading $4 \times (t + 1)$ prefix submatrix of a $4 \times (n + 1)$ matrix for $t \le n$. -/
@[expose] def prefixMatrix {n : ℕ} (t : ℕ) (ht : t ≤ n) (M : Matrix (Fin 4) (Fin (n + 1)) (Fin 2)) :
    Matrix (Fin 4) (Fin (t + 1)) (Fin 2) :=
  Matrix.of fun (i : Fin 4) (j : Fin (t + 1)) ↦ M i ⟨(j : ℕ), by omega⟩

/-- Definitional unfolding of `prefixMatrix`. -/
lemma prefixMatrix_def {n : ℕ} (t : ℕ) (ht : t ≤ n) (M : Matrix (Fin 4) (Fin (n + 1)) (Fin 2)) :
    prefixMatrix t ht M =
      Matrix.of fun (i : Fin 4) (j : Fin (t + 1)) ↦ M i ⟨(j : ℕ), by omega⟩ := rfl

/-- Entry evaluation for `prefixMatrix`. -/
@[simp, grind =] lemma prefixMatrix_apply {n : ℕ} (t : ℕ) (ht : t ≤ n)
    (M : Matrix (Fin 4) (Fin (n + 1)) (Fin 2)) (i : Fin 4) (j : Fin (t + 1)) :
    prefixMatrix t ht M i j = M i ⟨(j : ℕ), by omega⟩ := rfl

private lemma prefixMatrix_succ {n t : ℕ} (ht : t + 1 ≤ n)
    (M : Matrix (Fin 4) (Fin (n + 1)) (Fin 2)) : prefixMatrix (t + 1) ht M =
      snocCol (prefixMatrix t (by omega) M) (colOfMatrix M ⟨t + 1, by omega⟩) := by
  ext i j; refine Fin.lastCases ?_ ?_ j <;> simp

/-- Reconstruct a $4 \times (n + 1)$ $\{0, 1\}$-matrix from a left-half state sequence
`w : Fin (n / 2 + 1) → Fin 9` by decoding `stateCol (w j)` on columns $j \le n / 2$ and
applying $180^\circ$ complement symmetry on columns $j > n / 2$. -/
@[expose] def matrixOfWalk (n : ℕ) (w : Fin (n / 2 + 1) → Fin 9) :
    Matrix (Fin 4) (Fin (n + 1)) (Fin 2) :=
  Matrix.of fun (i : Fin 4) (j : Fin (n + 1)) ↦
    if h : (j : ℕ) ≤ n / 2 then stateCol (w ⟨(j : ℕ), Nat.lt_succ_of_le h⟩) i
    else 1 - stateCol (w ⟨n - (j : ℕ), by omega⟩) i.rev

/-- Definitional unfolding of `matrixOfWalk`. -/
lemma matrixOfWalk_def (n : ℕ) (w : Fin (n / 2 + 1) → Fin 9) :
    matrixOfWalk n w = Matrix.of fun (i : Fin 4) (j : Fin (n + 1)) ↦
      if h : (j : ℕ) ≤ n / 2 then stateCol (w ⟨(j : ℕ), Nat.lt_succ_of_le h⟩) i
      else 1 - stateCol (w ⟨n - (j : ℕ), by omega⟩) i.rev := rfl

/-- Left-half entry evaluation for `matrixOfWalk` ($j \le n / 2$). -/
lemma matrixOfWalk_apply_le {n : ℕ} (w : Fin (n / 2 + 1) → Fin 9) (i : Fin 4)
    (j : Fin (n + 1)) (hj : (j : ℕ) ≤ n / 2) :
    matrixOfWalk n w i j = stateCol (w ⟨(j : ℕ), Nat.lt_succ_of_le hj⟩) i := by
  rw [matrixOfWalk_def]; simp [hj]

/-- Right-half entry evaluation for `matrixOfWalk` ($n / 2 < j$). -/
lemma matrixOfWalk_apply_gt {n : ℕ} (w : Fin (n / 2 + 1) → Fin 9) (i : Fin 4)
    (j : Fin (n + 1)) (hj : n / 2 < (j : ℕ)) :
    matrixOfWalk n w i j = 1 - stateCol (w ⟨n - (j : ℕ), by omega⟩) i.rev := by
  rw [matrixOfWalk_def]; simp [Nat.not_le.mpr hj]

private lemma fin2_one_sub_one_sub (x : Fin 2) : (1 : Fin 2) - (1 - x) = x := by
  fin_cases x <;> decide
private lemma fin2_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

/-- `matrixOfWalk n w` is $180^\circ$ complement-symmetric whenever $n + 1$ is even or the middle
state `w (Fin.last (n / 2))` is green. -/
theorem isComplementSymmetric_matrixOfWalk {n : ℕ} {w : Fin (n / 2 + 1) → Fin 9}
    (hmid : Even (n + 1) ∨ isGreenState (w (Fin.last (n / 2)))) :
    IsComplementSymmetric (matrixOfWalk n w) := by
  rw [isComplementSymmetric_def]; intro i j
  have hjrev : (j.rev : ℕ) = n - (j : ℕ) := by simp [Fin.val_rev]
  by_cases hj : (j : ℕ) ≤ n / 2
  · rw [matrixOfWalk_apply_le w i j hj]
    by_cases hjr : (j.rev : ℕ) ≤ n / 2
    · have hneven : ¬ Even (n + 1) := by rintro ⟨k, hk⟩; omega
      have hidx1 : (⟨(j : ℕ), Nat.lt_succ_of_le hj⟩ : Fin (n / 2 + 1)) = Fin.last (n / 2) := by
        ext; dsimp only [Fin.val_last]; omega
      have hidx2 : (⟨(j.rev : ℕ), Nat.lt_succ_of_le hjr⟩ : Fin (n / 2 + 1)) =
          Fin.last (n / 2) := by ext; dsimp only [Fin.val_last]; omega
      rw [matrixOfWalk_apply_le w i.rev j.rev hjr, hidx1, hidx2]
      exact (stateCol_complement_rev_iff_isGreenState _).mpr (hmid.resolve_left hneven) i
    · rw [matrixOfWalk_apply_gt w i.rev j.rev (Nat.lt_of_not_ge hjr),
        Fin.rev_rev, fin2_one_sub_one_sub]
      congr 2; ext; dsimp only; omega
  · rw [matrixOfWalk_apply_gt w i j (Nat.lt_of_not_ge hj),
      matrixOfWalk_apply_le w i.rev j.rev (by omega)]
    congr 2; exact congrArg w (Fin.ext (by have := j.isLt; dsimp only; omega))

/-- Every `matrixOfWalk` satisfies the first symmetry-breaking stipulation: the strict left half
of the bottom row consists entirely of $0$'s. -/
theorem stipulationBottomLeftHalfZero_matrixOfWalk {n : ℕ} (w : Fin (n / 2 + 1) → Fin 9) :
    StipulationBottomLeftHalfZero (matrixOfWalk n w) := by
  rw [stipulationBottomLeftHalfZero_def]; intro j hj
  rw [matrixOfWalk_apply_le w 3 j (by omega), stateCol_bottom]

/-- Whenever `w 0` is a start state $\{0, 4, 6\}$, `matrixOfWalk n w` satisfies the second
symmetry-breaking stipulation: column $0$ has at least as many $0$'s as $1$'s. -/
theorem stipulationFirstColZeroMajority_matrixOfWalk {n : ℕ} {w : Fin (n / 2 + 1) → Fin 9}
    (hstart : isStartState (w 0)) : StipulationFirstColZeroMajority (matrixOfWalk n w) := by
  rw [stipulationFirstColZeroMajority_def]; intro j hj
  have hidx0 : (⟨(j : ℕ), Nat.lt_succ_of_le (by omega)⟩ : Fin (n / 2 + 1)) = 0 := by ext; exact hj
  simp_rw [fun i ↦ (matrixOfWalk_apply_le w i j (by omega)).trans (by rw [hidx0])]
  rw [isStartState_iff] at hstart; rcases hstart with h | h | h <;> rw [h] <;> decide

end MatrixReconstruction

section AutomatonDeterminism

/-- Distinct rectangular start states $\{0, 4, 6\}$ have distinct column vectors. -/
theorem stateCol_injOn_isStartState {s₁ s₂ : Fin 9} (h₁ : isStartState s₁) (h₂ : isStartState s₂)
    (hcol : stateCol s₁ = stateCol s₂) : s₁ = s₂ := by
  rw [isStartState_iff] at h₁ h₂; revert h₁ h₂ hcol; fin_cases s₁ <;> fin_cases s₂ <;> decide

/-- Outgoing transitions from any state $s$ of the $9$-state automaton are uniquely determined by
the observed column vector `stateCol s'`. -/
theorem transferMatrixNat_deterministic {s s₁ s₂ : Fin 9}
    (h₁ : transferMatrixNat s s₁ = 1) (h₂ : transferMatrixNat s s₂ = 1)
    (hcol : stateCol s₁ = stateCol s₂) : s₁ = s₂ := by
  revert h₁ h₂ hcol; fin_cases s <;> fin_cases s₁ <;> fin_cases s₂ <;> decide

/-- `matrixOfWalk` is injective on valid accepting walks `IsValidWalk n`. -/
theorem matrixOfWalk_injective_on_validWalk {n : ℕ} {w₁ w₂ : Fin (n / 2 + 1) → Fin 9}
    (hw₁ : IsValidWalk n w₁) (hw₂ : IsValidWalk n w₂)
    (hmat : matrixOfWalk n w₁ = matrixOfWalk n w₂) : w₁ = w₂ := by
  have hcol : ∀ k (hk : k < n / 2 + 1), stateCol (w₁ ⟨k, hk⟩) = stateCol (w₂ ⟨k, hk⟩) := by
    intro k hk; ext i; have hij := congrFun (congrFun hmat i) ⟨k, by omega⟩
    rw [matrixOfWalk_apply_le w₁ i _ (Nat.lt_succ_iff.mp hk),
      matrixOfWalk_apply_le w₂ i _ (Nat.lt_succ_iff.mp hk)] at hij; exact congrArg Fin.val hij
  have hpoint : ∀ k (hk : k < n / 2 + 1), w₁ ⟨k, hk⟩ = w₂ ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro hk; exact stateCol_injOn_isStartState hw₁.1 hw₂.1 (hcol 0 hk)
    | succ k ih =>
      intro hk
      have h2 := hw₂.2.1 ⟨k, by omega⟩
      have hstep : (⟨k, by omega⟩ : Fin (n / 2)).castSucc = ⟨k, by omega⟩ := rfl
      rw [hstep, ← ih (by omega)] at h2
      exact transferMatrixNat_deterministic (hw₁.2.1 ⟨k, by omega⟩) h2 (hcol (k + 1) hk)
  funext t; exact hpoint t.1 t.2

end AutomatonDeterminism

section PrefixConnectivity

/-- Reachability of at least one of the two last-column anchor rows `r₁` or `r₂` inside `S`. -/
abbrev ReachesLastColAnchors (t : ℕ) (S : Finset (Fin 4 × Fin (t + 1))) (r₁ r₂ : Fin 4) : Prop :=
  ∀ u (hu : u ∈ S), ∃ r : Fin 4, (r = r₁ ∨ r = r₂) ∧ ∃ hr : (r, Fin.last t) ∈ S,
    ((rectGridGraph 4 (t + 1)).induce (S : Set _)).Reachable ⟨u, hu⟩ ⟨(r, Fin.last t), hr⟩

/-- Exact monochrome-connectivity invariant maintained on the leading $4 \times (t + 1)$ prefix
matrix `M` after reading automaton state `s : Fin 9`. -/
@[expose] def PrefixStateInv (t : ℕ) (M : Matrix (Fin 4) (Fin (t + 1)) (Fin 2))
    (s : Fin 9) : Prop :=
  colOfMatrix M (Fin.last t) = stateCol s ∧ match (s : ℕ) with
    | 0 => ∀ i : Fin 4, ∀ j : Fin (t + 1), M i j = 0
    | 7 => ((rectGridGraph 4 (t + 1)).induce (oneCells M : Set _)).Connected ∧
      ReachesLastColAnchors t (zeroCells M) 1 3
    | 8 => ((rectGridGraph 4 (t + 1)).induce (zeroCells M : Set _)).Connected ∧
      ReachesLastColAnchors t (oneCells M) 0 2
    | _ => ((rectGridGraph 4 (t + 1)).induce (zeroCells M : Set _)).Connected ∧
      ((rectGridGraph 4 (t + 1)).induce (oneCells M : Set _)).Connected

/-- Definitional unfolding of `PrefixStateInv`. -/
lemma prefixStateInv_def (t : ℕ) (M : Matrix (Fin 4) (Fin (t + 1)) (Fin 2)) (s : Fin 9) :
    PrefixStateInv t M s ↔ colOfMatrix M (Fin.last t) = stateCol s ∧ match (s : ℕ) with
        | 0 => ∀ i : Fin 4, ∀ j : Fin (t + 1), M i j = 0
        | 7 => ((rectGridGraph 4 (t + 1)).induce (oneCells M : Set _)).Connected ∧
          ReachesLastColAnchors t (zeroCells M) 1 3
        | 8 => ((rectGridGraph 4 (t + 1)).induce (zeroCells M : Set _)).Connected ∧
          ReachesLastColAnchors t (oneCells M) 0 2
        | _ => ((rectGridGraph 4 (t + 1)).induce (zeroCells M : Set _)).Connected ∧
          ((rectGridGraph 4 (t + 1)).induce (oneCells M : Set _)).Connected := Iff.rfl

private abbrev entrySet {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) (val : Fin 2) :
    Finset (Fin m × Fin n) := Finset.univ.filter fun u : Fin m × Fin n ↦ M u.1 u.2 = val
private lemma mem_entrySet {m n : ℕ} {M : Matrix (Fin m) (Fin n) (Fin 2)} {val : Fin 2}
    {u : Fin m × Fin n} : u ∈ entrySet M val ↔ M u.1 u.2 = val := by simp
private def induceHomOfDistLe {m₁ n₁ m₂ n₂ : ℕ} {S₁ : Finset (Fin m₁ × Fin n₁)}
    {S₂ : Finset (Fin m₂ × Fin n₂)} (f : Fin m₁ × Fin n₁ → Fin m₂ × Fin n₂)
    (hf_mem : ∀ x ∈ S₁, f x ∈ S₂)
    (hf_dist : ∀ x y, rectGridDist x y = 1 → rectGridDist (f x) (f y) = 1) :
    (rectGridGraph m₁ n₁).induce (S₁ : Set _) →g (rectGridGraph m₂ n₂).induce (S₂ : Set _) where
  toFun u := ⟨f u.1, hf_mem u.1 u.2⟩
  map_rel' hadj := by
    rw [SimpleGraph.comap_adj, rectGridGraph_adj] at hadj ⊢; exact hf_dist _ _ hadj
private def snocCellHom {t : ℕ} (M : Matrix (Fin 4) (Fin (t + 1)) (Fin 2)) (c : Fin 4 → Fin 2)
    (val : Fin 2) : (rectGridGraph 4 (t + 1)).induce (entrySet M val : Set _) →g
      (rectGridGraph 4 (t + 2)).induce (entrySet (snocCol M c) val : Set _) :=
  induceHomOfDistLe (fun u ↦ (u.1, u.2.castSucc))
    (fun _ hu ↦ mem_entrySet.mpr (by simpa using mem_entrySet.mp hu))
    (fun x y h ↦ by simpa [rectGridDist_def] using h)
private def prefixEntryHom {n t : ℕ} (val : Fin 2) (ht : t ≤ n)
    (M : Matrix (Fin 4) (Fin (n + 1)) (Fin 2)) :
    (rectGridGraph 4 (t + 1)).induce (entrySet (prefixMatrix t ht M) val : Set _) →g
      (rectGridGraph 4 (n + 1)).induce (entrySet M val : Set _) :=
  induceHomOfDistLe (fun u ↦ (u.1, ⟨(u.2 : ℕ), by omega⟩))
    (fun _ hu ↦ mem_entrySet.mpr (by simpa using mem_entrySet.mp hu))
    (fun x y h ↦ by simpa [rectGridDist_def] using h)
private lemma entrySet_adj_horiz {m n : ℕ} {S : Finset (Fin m × Fin n)} {r : Fin m} {c₁ c₂ : Fin n}
    (h1 : (r, c₁) ∈ S) (h2 : (r, c₂) ∈ S) (h : (c₁ : ℕ) + 1 = c₂ ∨ (c₂ : ℕ) + 1 = c₁) :
    ((rectGridGraph m n).induce (S : Set _)).Reachable ⟨(r, c₁), h1⟩ ⟨(r, c₂), h2⟩ :=
  SimpleGraph.Adj.reachable
    (SimpleGraph.comap_adj.mpr (rectGridGraph_adj_iff.mpr (Or.inl ⟨rfl, h⟩)))
private lemma entrySet_adj_vert {m n : ℕ} {S : Finset (Fin m × Fin n)} {r₁ r₂ : Fin m} {c : Fin n}
    (h1 : (r₁, c) ∈ S) (h2 : (r₂, c) ∈ S) (h : (r₁ : ℕ) + 1 = r₂ ∨ (r₂ : ℕ) + 1 = r₁) :
    ((rectGridGraph m n).induce (S : Set _)).Reachable ⟨(r₁, c), h1⟩ ⟨(r₂, c), h2⟩ :=
  SimpleGraph.Adj.reachable
    (SimpleGraph.comap_adj.mpr (rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, h⟩)))
private abbrev GridConn {m n : ℕ} (S : Finset (Fin m × Fin n)) : Prop :=
  ((rectGridGraph m n).induce (S : Set _)).Connected
private lemma prefixStateInv_of_ne {t : ℕ} {M : Matrix (Fin 4) (Fin (t + 1)) (Fin 2)}
    {s : Fin 9} (hs0 : s ≠ 0) (hs7 : s ≠ 7) (hs8 : s ≠ 8) : PrefixStateInv t M s ↔
      colOfMatrix M (Fin.last t) = stateCol s ∧ GridConn (zeroCells M) ∧ GridConn (oneCells M) := by
  rw [prefixStateInv_def]; revert hs0 hs7 hs8; fin_cases s <;> simp
private lemma connected_snoc_entry {t : ℕ} {M : Matrix (Fin 4) (Fin (t + 1)) (Fin 2)}
    {c : Fin 4 → Fin 2} (val : Fin 2) (hconn : GridConn (entrySet M val))
    {r₀ : Fin 4} (hr₀_old : M r₀ (Fin.last t) = val) (hr₀_new : c r₀ = val)
    (hnew : ∀ r : Fin 4, c r = val → ∃ r' : Fin 4, M r' (Fin.last t) = val ∧ c r' = val ∧
        ∀ hr hr', ((rectGridGraph 4 (t + 2)).induce (entrySet (snocCol M c) val : Set _)).Reachable
          ⟨(r, Fin.last (t + 1)), hr⟩ ⟨(r', Fin.last (t + 1)), hr'⟩) :
    GridConn (entrySet (snocCol M c) val) := by
  let f := snocCellHom M c val
  let p₀ : (entrySet (snocCol M c) val : Set _) :=
    ⟨(r₀, Fin.last (t + 1)), mem_entrySet.mpr (by simp [hr₀_new])⟩
  have hreach_old : ∀ u (hu : u ∈ entrySet M val),
      ((rectGridGraph 4 (t + 2)).induce (entrySet (snocCol M c) val : Set _)).Reachable
        (f ⟨u, hu⟩) p₀ := fun u hu ↦
    ((hconn ⟨u, hu⟩ ⟨(r₀, Fin.last t), mem_entrySet.mpr hr₀_old⟩).map f).trans
      (entrySet_adj_horiz _ _ (Or.inl (by simp [Fin.val_last])))
  rw [GridConn, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨p₀, fun ⟨⟨r, j⟩, hv⟩ ↦ ?_⟩; revert hv
  refine Fin.lastCases (fun hv ↦ ?_) (fun j₀ hv ↦ (hreach_old (r, j₀)
    (mem_entrySet.mpr (by simpa using mem_entrySet.mp hv))).symm) j
  obtain ⟨r', hr'_old, hr'_new, hr'_reach⟩ := hnew r (by simpa using mem_entrySet.mp hv)
  exact ((hr'_reach hv (mem_entrySet.mpr (by simp [hr'_new]))).trans
    ((entrySet_adj_horiz _ _ (Or.inr (by simp [Fin.val_last]))).trans
      (hreach_old (r', Fin.last t) (mem_entrySet.mpr hr'_old)))).symm
private lemma reachable_col_vert {m : ℕ} {S : Finset (Fin 4 × Fin m)} {c : Fin m}
    {r₁ r₂ : Fin 4} (hmid : ∀ r : Fin 4, (r₁ ≤ r ∧ r ≤ r₂) ∨ (r₂ ≤ r ∧ r ≤ r₁) → (r, c) ∈ S)
    (h1 : (r₁, c) ∈ S) (h2 : (r₂, c) ∈ S) :
    ((rectGridGraph 4 m).induce (S : Set _)).Reachable ⟨(r₁, c), h1⟩ ⟨(r₂, c), h2⟩ := by
  have step_up : ∀ (a b : Fin 4), (a : ℕ) ≤ b → ∀ (ha : (a, c) ∈ S) (hb : (b, c) ∈ S),
      (∀ r : Fin 4, a ≤ r → r ≤ b → (r, c) ∈ S) →
      ((rectGridGraph 4 m).induce (S : Set _)).Reachable ⟨(a, c), ha⟩ ⟨(b, c), hb⟩ := by
    intro a b hab; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab; induction d generalizing a with
    | zero => intro ha hb _; cases Fin.ext (by omega : (a : ℕ) = (b : ℕ)); rfl
    | succ d ih =>
      intro ha hb hall
      let a' : Fin 4 := ⟨(a : ℕ) + 1, by omega⟩
      have ha' := hall a' (Fin.le_def.mpr (by simp [a'])) (Fin.le_def.mpr (by simp [a']; omega))
      exact (entrySet_adj_vert ha ha' (Or.inl (by simp [a']))).trans
        (ih a' (by simp [a']; omega) (by simp [a']; omega) ha' hb
          (fun r hlr hrb ↦ hall r (le_trans (Fin.le_def.mpr (by simp [a'])) hlr) hrb))
  rcases le_total r₁ r₂ with hle | hle
  · exact step_up r₁ r₂ hle h1 h2 (fun r h1' h2' ↦ hmid r (Or.inl ⟨h1', h2'⟩))
  · exact (step_up r₂ r₁ hle h2 h1 (fun r h2' h1' ↦ hmid r (Or.inr ⟨h2', h1'⟩))).symm
/-- Base case of `PrefixStateInv` at column $0$ for any start state `s`. -/
theorem prefixStateInv_base {s : Fin 9} (hs : isStartState s) :
    PrefixStateInv 0 (Matrix.of fun (i : Fin 4) (_ : Fin 1) ↦ stateCol s i) s := by
  rw [isStartState_iff] at hs; rcases hs with rfl | rfl | rfl
  · refine ⟨rfl, fun i j ↦ ?_⟩; fin_cases i <;> fin_cases j <;> decide
  all_goals
    refine ⟨rfl, ?_, ?_⟩ <;> rw [SimpleGraph.connected_iff_exists_forall_reachable]
    · refine ⟨⟨(3, 0), by decide⟩, fun ⟨⟨r, j⟩, hu⟩ ↦ ?_⟩; fin_cases j
      exact reachable_col_vert
        (fun r' hmid ↦ by revert hu hmid; fin_cases r <;> fin_cases r' <;> decide) (by decide) hu
    · refine ⟨⟨(0, 0), by decide⟩, fun ⟨⟨r, j⟩, hu⟩ ↦ ?_⟩; fin_cases j
      exact reachable_col_vert
        (fun r' hmid ↦ by revert hu hmid; fin_cases r <;> fin_cases r' <;> decide) (by decide) hu
private lemma stateCol_has_one {s : Fin 9} (hs : s ≠ 0) : ∃ r₀ : Fin 4, stateCol s r₀ = 1 := by
  revert hs; fin_cases s <;> decide
private lemma stateCol_zero_interval {s : Fin 9} (hs : s = 0 ∨ s = 4 ∨ s = 5 ∨ s = 6) :
    ∀ r₁ r₂ : Fin 4, stateCol s r₁ = 0 → stateCol s r₂ = 0 →
      ∀ r : Fin 4, (r₁ ≤ r ∧ r ≤ r₂) ∨ (r₂ ≤ r ∧ r ≤ r₁) → stateCol s r = 0 := by
  revert hs; fin_cases s <;> decide
private lemma stateCol_zero_mid_adj {s s' : Fin 9} (hs' : s' = 1 ∨ s' = 2 ∨ s' = 3)
    (htr : transferMatrixNat s s' = 1) :
    stateCol s 0 = 0 ∧ stateCol s' 0 = 0 ∧ ∀ r : Fin 4, stateCol s' r = 0 →
      ∃ r' : Fin 4, stateCol s r' = 0 ∧ stateCol s' r' = 0 ∧
        ∀ r'' : Fin 4, (r ≤ r'' ∧ r'' ≤ r') ∨ (r' ≤ r'' ∧ r'' ≤ r) → stateCol s' r'' = 0 := by
  revert hs' htr; fin_cases s <;> fin_cases s' <;> decide
private lemma stateCol_one_interval {s : Fin 9} (hs : s ≠ 0 ∧ s ≠ 7 ∧ s ≠ 8) :
    ∀ r₁ r₂ : Fin 4, stateCol s r₁ = 1 → stateCol s r₂ = 1 →
      ∀ r : Fin 4, (r₁ ≤ r ∧ r ≤ r₂) ∨ (r₂ ≤ r ∧ r ≤ r₁) → stateCol s r = 1 := by
  revert hs; fin_cases s <;> decide
private lemma transferMatrixNat_zero_share {s s' : Fin 9} (htr : transferMatrixNat s s' = 1) :
    ∃ r₀ : Fin 4, stateCol s r₀ = 0 ∧ stateCol s' r₀ = 0 := by
  revert htr; fin_cases s <;> fin_cases s' <;> decide
private lemma transferMatrixNat_one_share {s s' : Fin 9} (hs : s ≠ 0)
    (htr : transferMatrixNat s s' = 1) :
    ∃ r₀ : Fin 4, stateCol s r₀ = 1 ∧ stateCol s' r₀ = 1 := by
  revert hs htr; fin_cases s <;> fin_cases s' <;> decide
private lemma snoc_two_anchor_of_conn {t : ℕ} {M : Matrix (Fin 4) (Fin (t + 1)) (Fin 2)}
    {c : Fin 4 → Fin 2} (val : Fin 2) (r_a r_b : Fin 4) (hconn : GridConn (entrySet M val))
    (hnew_sub : ∀ r : Fin 4, c r = val → r = r_a ∨ r = r_b)
    {r₀ : Fin 4} (hr₀ : r₀ = r_a ∨ r₀ = r_b) (hr₀_old : M r₀ (Fin.last t) = val)
    (hr₀_new : c r₀ = val) :
    ReachesLastColAnchors (t + 1) (entrySet (snocCol M c) val) r_a r_b := by
  rintro ⟨r, j⟩ hu; revert hu; refine Fin.lastCases
    (fun hu ↦ ⟨r, hnew_sub r (by simpa using mem_entrySet.mp hu), hu, SimpleGraph.Reachable.refl _⟩)
    (fun j₀ hu ↦ ⟨r₀, hr₀, mem_entrySet.mpr (by simp [hr₀_new]),
      ((hconn ⟨(r, j₀), mem_entrySet.mpr (by simpa using mem_entrySet.mp hu)⟩
        ⟨(r₀, Fin.last t), mem_entrySet.mpr hr₀_old⟩).map (snocCellHom M c val)).trans
        (entrySet_adj_horiz _ _ (Or.inl (by simp)))⟩) j
private lemma snoc_two_anchor_connected {t : ℕ} {M : Matrix (Fin 4) (Fin (t + 1)) (Fin 2)}
    {c : Fin 4 → Fin 2} (val : Fin 2) (r_a r_b : Fin 4)
    (hprev : ReachesLastColAnchors t (entrySet M val) r_a r_b)
    (hca : c r_a = val) (hcb : c r_b = val)
    (hmid_ab : ∀ r : Fin 4, (r_a ≤ r ∧ r ≤ r_b) ∨ (r_b ≤ r ∧ r ≤ r_a) → c r = val)
    (hcol_c : ∀ r : Fin 4, c r = val →
      ∀ r' : Fin 4, (r ≤ r' ∧ r' ≤ r_b) ∨ (r_b ≤ r' ∧ r' ≤ r) → c r' = val) :
    GridConn (entrySet (snocCol M c) val) := by
  have ha_new : (r_a, Fin.last (t + 1)) ∈ entrySet (snocCol M c) val :=
    mem_entrySet.mpr (by simp [hca])
  have hb_new : (r_b, Fin.last (t + 1)) ∈ entrySet (snocCol M c) val :=
    mem_entrySet.mpr (by simp [hcb])
  have hab_reach := reachable_col_vert
    (fun r hmid ↦ mem_entrySet.mpr (by simp [hmid_ab r hmid])) ha_new hb_new
  rw [GridConn, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨(r_b, Fin.last (t + 1)), hb_new⟩, fun ⟨⟨r, j⟩, hu⟩ ↦ ?_⟩; revert hu
  refine Fin.lastCases (fun hu ↦ reachable_col_vert (fun r' hmid ↦ mem_entrySet.mpr
    (by simp [hcol_c r (by simpa using mem_entrySet.mp hu) r' hmid.symm])) hb_new hu)
    (fun j₀ hu ↦ ?_) j
  obtain ⟨r₁, hr₁, hr₁_mem, hr₁_reach⟩ :=
    hprev (r, j₀) (mem_entrySet.mpr (by simpa using mem_entrySet.mp hu))
  have hadj := entrySet_adj_horiz (S := entrySet (snocCol M c) val)
    (snocCellHom M c val ⟨(r₁, Fin.last t), hr₁_mem⟩).2
    (mem_entrySet.mpr (by rw [snocCol_last]; rcases hr₁ with rfl | rfl <;> assumption))
    (Or.inl (by simp [Fin.val_last]))
  rcases hr₁ with rfl | rfl
  · exact ((hr₁_reach.map (snocCellHom M c val)).trans (hadj.trans hab_reach)).symm
  · exact ((hr₁_reach.map (snocCellHom M c val)).trans hadj).symm
private lemma snoc_two_anchor_stay {t : ℕ} {M : Matrix (Fin 4) (Fin (t + 1)) (Fin 2)}
    {c : Fin 4 → Fin 2} (val : Fin 2) (r_a r_b : Fin 4)
    (hprev : ReachesLastColAnchors t (entrySet M val) r_a r_b)
    (hnew_sub : ∀ r : Fin 4, c r = val → r = r_a ∨ r = r_b)
    (hca : c r_a = val) (hcb : c r_b = val) :
    ReachesLastColAnchors (t + 1) (entrySet (snocCol M c) val) r_a r_b := by
  rintro ⟨r, j⟩ hu; revert hu; refine Fin.lastCases
    (fun hu ↦ ⟨r, hnew_sub r (by simpa using mem_entrySet.mp hu), hu, SimpleGraph.Reachable.refl _⟩)
    (fun j₀ hu ↦ ?_) j
  obtain ⟨r₁, hr₁, hr₁_mem, hr₁_reach⟩ :=
    hprev (r, j₀) (mem_entrySet.mpr (by simpa using mem_entrySet.mp hu))
  exact ⟨r₁, hr₁, mem_entrySet.mpr (by rw [snocCol_last]; rcases hr₁ with rfl | rfl <;> assumption),
    (hr₁_reach.map (snocCellHom M c val)).trans (entrySet_adj_horiz _ _ (Or.inl (by simp)))⟩
/-- Inductive step of `PrefixStateInv` when appending `stateCol s'` along a valid edge. -/
theorem prefixStateInv_step {t : ℕ} {M : Matrix (Fin 4) (Fin (t + 1)) (Fin 2)}
    {s s' : Fin 9} (hinv : PrefixStateInv t M s) (htr : transferMatrixNat s s' = 1) :
    PrefixStateInv (t + 1) (snocCol M (stateCol s')) s' := by
  have hcol_last : ∀ i : Fin 4, M i (Fin.last t) = stateCol s i := fun i ↦ congrFun hinv.1 i
  have hcol_new : colOfMatrix (snocCol M (stateCol s')) (Fin.last (t + 1)) = stateCol s' := by
    ext i; simp
  have hzero_conn_of : ∀ (s' : Fin 9), transferMatrixNat s s' = 1 → GridConn (zeroCells M) →
      s' ≠ 7 → s' ≠ 8 → GridConn (zeroCells (snocCol M (stateCol s'))) :=
    fun s' htr hzc hs7 hs8 ↦ by
    rcases (by revert hs7 hs8; fin_cases s' <;> decide :
        (s' = 0 ∨ s' = 4 ∨ s' = 5 ∨ s' = 6) ∨ (s' = 1 ∨ s' = 2 ∨ s' = 3)) with hs_int | hs_mid
    · let ⟨r₀, h0_s, h0_s'⟩ := transferMatrixNat_zero_share htr
      exact connected_snoc_entry 0 hzc (by rw [hcol_last]; exact h0_s) h0_s' fun r hcr ↦
        ⟨r₀, by rw [hcol_last]; exact h0_s, h0_s', fun hr hr' ↦ reachable_col_vert (fun r' hmid ↦
          mem_zeroCells.mpr
            (by simp [stateCol_zero_interval hs_int r r₀ hcr h0_s' r' hmid])) hr hr'⟩
    · obtain ⟨h0_s, h0_s', hmid⟩ := stateCol_zero_mid_adj hs_mid htr
      exact connected_snoc_entry 0 hzc (by rw [hcol_last]; exact h0_s) h0_s' fun r hcr ↦
        let ⟨r', h0_sr', h0_s'r', hint⟩ := hmid r hcr
        ⟨r', by rw [hcol_last]; exact h0_sr', h0_s'r', fun hr hr' ↦ reachable_col_vert
          (fun r'' h12 ↦ mem_zeroCells.mpr (by simp [hint r'' h12])) hr hr'⟩
  have hsame_row_conn : ∀ (val : Fin 2) (c : Fin 4 → Fin 2), GridConn (entrySet M val) →
      (∀ r : Fin 4, c r = val → M r (Fin.last t) = val) → GridConn (entrySet (snocCol M c) val) :=
    fun val c hconn hsame ↦ by
      rw [GridConn, SimpleGraph.connected_iff_exists_forall_reachable] at hconn ⊢
      obtain ⟨u₀, hu₀⟩ := hconn; refine ⟨snocCellHom M c val u₀, fun ⟨⟨r, j⟩, hu⟩ ↦ ?_⟩; revert hu
      refine Fin.lastCases (fun hu ↦ ((hu₀ ⟨(r, Fin.last t), mem_entrySet.mpr
          (hsame r (by simpa using mem_entrySet.mp hu))⟩).map (snocCellHom M c val)).trans
        (entrySet_adj_horiz _ _ (Or.inl (by simp [Fin.val_last]))))
        (fun j₀ hu ↦ (hu₀ ⟨(r, j₀), mem_entrySet.mpr (by simpa using mem_entrySet.mp hu)⟩).map _) j
  have hone_conn_of : ∀ (s s' : Fin 9), (∀ i : Fin 4, M i (Fin.last t) = stateCol s i) →
      transferMatrixNat s s' = 1 → GridConn (oneCells M) → s ≠ 0 → s' ≠ 0 → s' ≠ 7 → s' ≠ 8 →
      GridConn (oneCells (snocCol M (stateCol s'))) :=
    fun s s' hcol_last htr hoc hs0 hs'0 hs'7 hs'8 ↦
      let ⟨r₀, h1_s, h1_s'⟩ := transferMatrixNat_one_share hs0 htr
      connected_snoc_entry 1 hoc (by rw [hcol_last]; exact h1_s) h1_s' fun r hcr ↦
        ⟨r₀, by rw [hcol_last]; exact h1_s, h1_s', fun hr hr' ↦ reachable_col_vert (fun r' hmid ↦
          mem_oneCells.mpr
            (by simp [stateCol_one_interval ⟨hs'0, hs'7, hs'8⟩ r r₀ hcr h1_s' r' hmid]))
          hr hr'⟩
  have hzero_all_conn : (∀ i j, M i j = 0) → GridConn (zeroCells M) := fun hall ↦ by
    have hzc : (zeroCells M : Set (Fin 4 × Fin (t + 1))) = Set.univ := by ext u; simp [hall u.1 u.2]
    let g : rectGridGraph 4 (t + 1) →g (rectGridGraph 4 (t + 1)).induce Set.univ :=
      { toFun := fun x ↦ ⟨x, trivial⟩, map_rel' := fun hadj ↦ hadj }
    rw [GridConn, hzc, SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨⟨(0, 0), trivial⟩,
      fun ⟨u, _⟩ ↦ ((connected_rectGridGraph (m := 4) (n := t + 1)) _ _).map g⟩
  by_cases hs0 : s = 0
  · subst hs0; rw [prefixStateInv_def] at hinv
    have hlast1 : ∀ r j, (r, j) ∈ oneCells (snocCol M (stateCol s')) → j = Fin.last (t + 1) := by
      intro r j; refine Fin.lastCases (fun _ ↦ rfl) (fun j₀ hu ↦ ?_) j
      have h1 : M r j₀ = 1 := by simpa using mem_oneCells.mp hu
      rw [hinv.2 r j₀] at h1; simp at h1
    rcases (by revert htr; fin_cases s' <;> simp [transferMatrixNat_apply] :
        s' = 0 ∨ s' = 8 ∨ (s' ≠ 0 ∧ s' ≠ 7 ∧ s' ≠ 8)) with rfl | rfl | ⟨hs'0, hs'7, hs'8⟩
    · refine ⟨hcol_new, fun i j ↦ Fin.lastCases ?_ (fun j₀ ↦ by simp [hinv.2 i j₀]) j⟩
      simp only [Fin.isValue, snocCol_last]; fin_cases i <;> decide
    · refine ⟨hcol_new,
        hsame_row_conn 0 (stateCol 8) (hzero_all_conn hinv.2) (fun r _ ↦ hinv.2 r (Fin.last t)), ?_⟩
      rintro ⟨r, j⟩ hu; obtain rfl := hlast1 r j hu
      have hcr : stateCol 8 r = 1 := by simpa using mem_oneCells.mp hu
      exact ⟨r, by revert hcr; fin_cases r <;> decide, hu, SimpleGraph.Reachable.refl _⟩
    · rw [prefixStateInv_of_ne hs'0 hs'7 hs'8]
      refine ⟨hcol_new, hzero_conn_of s' htr (hzero_all_conn hinv.2) hs'7 hs'8, ?_⟩
      obtain ⟨r₀, hr₀⟩ := stateCol_has_one hs'0
      rw [GridConn, SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨(r₀, Fin.last (t + 1)), mem_oneCells.mpr (by rw [snocCol_last, hr₀])⟩,
        fun ⟨⟨r, j⟩, hu⟩ ↦ ?_⟩
      obtain rfl := hlast1 r j hu; have hcr : stateCol s' r = 1 := by simpa using mem_oneCells.mp hu
      exact reachable_col_vert (fun r' hmid ↦ mem_oneCells.mpr
        (by simp [stateCol_one_interval ⟨hs'0, hs'7, hs'8⟩ r₀ r hr₀ hcr r' hmid]))
        (mem_oneCells.mpr (by rw [snocCol_last, hr₀])) hu
  · have hs'0 : s' ≠ 0 := by revert hs0 htr; fin_cases s <;> fin_cases s' <;> decide
    by_cases hs'7 : s' = 7
    · subst hs'7; rcases (by revert hs0 htr; fin_cases s <;> decide : s = 5 ∨ s = 7) with rfl | rfl
      · exact ⟨hcol_new, hsame_row_conn 1 (stateCol 7) hinv.2.2
            (fun r hcr ↦ by rw [hcol_last]; revert hcr; fin_cases r <;> decide),
          snoc_two_anchor_of_conn 0 1 3 hinv.2.1 (fun r hcr ↦ by revert hcr; fin_cases r <;> decide)
            (Or.inr rfl) (by rw [hcol_last]; decide) (by decide)⟩
      · exact ⟨hcol_new,
          hsame_row_conn 1 (stateCol 7) hinv.2.1 (fun r hcr ↦ by rw [hcol_last]; exact hcr),
          snoc_two_anchor_stay 0 1 3 hinv.2.2 (fun r hcr ↦ by revert hcr; fin_cases r <;> decide)
            (by decide) (by decide)⟩
    · by_cases hs'8 : s' = 8
      · subst hs'8
        rcases (by revert hs0 htr; fin_cases s <;> simp [transferMatrixNat_apply] :
            s = 2 ∨ s = 4 ∨ s = 8) with rfl | rfl | rfl
        · exact ⟨hcol_new, hsame_row_conn 0 (stateCol 8) hinv.2.1
              (fun r hcr ↦ by rw [hcol_last]; revert hcr; fin_cases r <;> decide),
            snoc_two_anchor_of_conn 1 0 2 hinv.2.2
              (fun r hcr ↦ by revert hcr; fin_cases r <;> decide)
              (Or.inr rfl) (by rw [hcol_last]; decide) (by decide)⟩
        · exact ⟨hcol_new, hsame_row_conn 0 (stateCol 8) hinv.2.1
              (fun r hcr ↦ by rw [hcol_last]; revert hcr; fin_cases r <;> decide),
            snoc_two_anchor_of_conn 1 0 2 hinv.2.2
              (fun r hcr ↦ by revert hcr; fin_cases r <;> decide)
              (Or.inl rfl) (by rw [hcol_last]; decide) (by decide)⟩
        · exact ⟨hcol_new,
            hsame_row_conn 0 (stateCol 8) hinv.2.1 (fun r hcr ↦ by rw [hcol_last]; exact hcr),
            snoc_two_anchor_stay 1 0 2 hinv.2.2 (fun r hcr ↦ by revert hcr; fin_cases r <;> decide)
              (by decide) (by decide)⟩
      · rw [prefixStateInv_of_ne hs'0 hs'7 hs'8]
        by_cases hs7 : s = 7
        · subst hs7; have hs'4 : s' = 4 := by revert hs'0 hs'7 hs'8 htr; fin_cases s' <;> decide
          subst hs'4
          exact ⟨hcol_new, snoc_two_anchor_connected 0 1 3 hinv.2.2 (by decide) (by decide)
              (fun r hmid ↦ by revert hmid; fin_cases r <;> decide)
              (fun r hcr r' hmid ↦ by revert hcr hmid; fin_cases r <;> fin_cases r' <;> decide),
            hone_conn_of 7 4 hcol_last htr hinv.2.1 (by decide) (by decide) (by decide) (by decide)⟩
        · by_cases hs8 : s = 8
          · subst hs8; have hs'5 : s' = 5 := by revert hs'0 hs'7 hs'8 htr; fin_cases s' <;> decide
            subst hs'5; exact ⟨hcol_new, hzero_conn_of 5 htr hinv.2.1 (by decide) (by decide),
              snoc_two_anchor_connected 1 0 2 hinv.2.2 (by decide) (by decide)
                (fun r hmid ↦ by revert hmid; fin_cases r <;> decide)
                (fun r hcr r' hmid ↦ by revert hcr hmid; fin_cases r <;> fin_cases r' <;> decide)⟩
          · rw [prefixStateInv_of_ne hs0 hs7 hs8] at hinv
            exact ⟨hcol_new, hzero_conn_of s' htr hinv.2.1 hs'7 hs'8,
              hone_conn_of s s' hcol_last htr hinv.2.2 hs0 hs'0 hs'7 hs'8⟩
private lemma prefixStateInv_walk {n : ℕ} {w : Fin (n / 2 + 1) → Fin 9}
    (hstart : isStartState (w 0)) (hwalk : IsTransferWalk w) : ∀ (t : ℕ) (ht : t ≤ n / 2),
      PrefixStateInv t (prefixMatrix t (by omega) (matrixOfWalk n w))
        (w ⟨t, Nat.lt_succ_of_le ht⟩)
  | 0, _ => by
    have h0 : prefixMatrix 0 (by omega) (matrixOfWalk n w) =
        Matrix.of fun (i : Fin 4) (_ : Fin 1) ↦ stateCol (w 0) i := by
      ext i j; fin_cases j; exact congrArg Fin.val (matrixOfWalk_apply_le w i 0 (Nat.zero_le _))
    rw [h0]; exact prefixStateInv_base hstart
  | t + 1, ht => by
    rw [prefixMatrix_succ (by omega), show colOfMatrix (matrixOfWalk n w) ⟨t + 1, by omega⟩ =
      stateCol (w ⟨t + 1, Nat.lt_succ_of_le ht⟩) by
        ext i; simp [matrixOfWalk_apply_le w i ⟨t + 1, by omega⟩ ht]]
    exact prefixStateInv_step (prefixStateInv_walk hstart hwalk t (by omega)) (hwalk ⟨t, by omega⟩)
private lemma rot180_mem_zeroCells {m n : ℕ} {M : Matrix (Fin m) (Fin n) (Fin 2)}
    (hcs : IsComplementSymmetric M) {x : Fin m × Fin n} (hx : x ∈ oneCells M) :
    (x.1.rev, x.2.rev) ∈ zeroCells M := by
  have h := hcs x.1.rev x.2.rev; rw [Fin.rev_rev, Fin.rev_rev, mem_oneCells.mp hx] at h
  rw [mem_zeroCells]; revert h; generalize M x.1.rev x.2.rev = v; fin_cases v <;> decide
private lemma rot180_reachable_zeroCells {m n : ℕ} {M : Matrix (Fin m) (Fin n) (Fin 2)}
    (hcs : IsComplementSymmetric M) {u v : Fin m × Fin n}
    (hu : u ∈ oneCells M) (hv : v ∈ oneCells M)
    (hreach : ((rectGridGraph m n).induce (oneCells M : Set _)).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    ((rectGridGraph m n).induce (zeroCells M : Set _)).Reachable
      ⟨(u.1.rev, u.2.rev), rot180_mem_zeroCells hcs hu⟩
      ⟨(v.1.rev, v.2.rev), rot180_mem_zeroCells hcs hv⟩ := by
  let f : (rectGridGraph m n).induce (oneCells M : Set _) →g
      (rectGridGraph m n).induce (zeroCells M : Set _) :=
    { toFun := fun x ↦ ⟨(x.1.1.rev, x.1.2.rev), rot180_mem_zeroCells hcs x.2⟩,
      map_rel' := fun hadj ↦ (rectRot180Iso m n).map_rel_iff.mpr hadj }
  exact hreach.map f
private lemma reachable_zeroCells_cast {m n : ℕ} {M : Matrix (Fin m) (Fin n) (Fin 2)}
    {a b : Fin m × Fin n} (ha : a ∈ zeroCells M) (hb : b ∈ zeroCells M) (hab : a = b) :
    ((rectGridGraph m n).induce (zeroCells M : Set _)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  subst hab; rfl

/-- Every valid accepting automaton walk `w : Fin (n / 2 + 1) → Fin 9` reconstructs a stipulated
$4 \times (n + 1)$ Graham matrix `matrixOfWalk n w`. -/
theorem isStipulatedGrahamMatrix_matrixOfWalk {n : ℕ} {w : Fin (n / 2 + 1) → Fin 9}
    (hw : IsValidWalk n w) : IsStipulatedGrahamMatrix (matrixOfWalk n w) := by
  have hcs : IsComplementSymmetric (matrixOfWalk n w) := isComplementSymmetric_matrixOfWalk
    (if hev : Even (n + 1) then Or.inl hev else Or.inr (by simpa [hev] using hw.2.2))
  refine ⟨⟨hcs, ?_⟩, stipulationBottomLeftHalfZero_matrixOfWalk w,
    stipulationFirstColZeroMajority_matrixOfWalk hw.1⟩
  rw [hcs.connected_oneCells_iff, and_self, SimpleGraph.connected_iff_exists_forall_reachable]
  set M := matrixOfWalk n w; let L := prefixMatrix (n / 2) (by omega) M
  have hinv0 : PrefixStateInv (n / 2) L (w (Fin.last (n / 2))) :=
    prefixStateInv_walk hw.1 hw.2.1 (n / 2) le_rfl
  generalize hs_eq : w (Fin.last (n / 2)) = s at hinv0
  have hinv := hinv0; rw [prefixStateInv_def] at hinv
  let gL := prefixEntryHom 0 (t := n / 2) (by omega) M
  have hcol_k : ∀ i : Fin 4, M i ⟨n / 2, by omega⟩ = stateCol s i := fun i ↦ by
    dsimp only [M]; rw [matrixOfWalk_apply_le w i ⟨n / 2, by omega⟩ le_rfl, ← hs_eq]; rfl
  have hrev1 : ∀ (x : Fin 4 × Fin (n + 1)) (hx' : n / 2 < (x.2 : ℕ)), x ∈ zeroCells M →
      (x.1.rev, (⟨(x.2.rev : ℕ), by
        have := x.2.isLt; simp only [Fin.val_rev, Nat.succ_sub_succ_eq_sub]; omega⟩ :
          Fin (n / 2 + 1))) ∈ oneCells L :=
    fun x hx' hx ↦ by
    have h := hcs x.1.rev x.2.rev; rw [Fin.rev_rev, Fin.rev_rev, mem_zeroCells.mp hx] at h
    rw [mem_oneCells]
    change prefixMatrix (n / 2) (by omega) M x.1.rev ⟨(x.2.rev : ℕ), _⟩ = 1
    rw [prefixMatrix_apply]
    have hfin : (⟨(x.2.rev : ℕ), by have := x.2.isLt; omega⟩ : Fin (n + 1)) = x.2.rev := Fin.ext rfl
    rw [hfin]; simpa [M] using h
  have hright_of_oneConn : GridConn (oneCells L) →
      ∀ u v : Fin 4 × Fin (n + 1), n / 2 < (u.2 : ℕ) → n / 2 < (v.2 : ℕ) →
        ∀ (hu : u ∈ zeroCells M) (hv : v ∈ zeroCells M),
          ((rectGridGraph 4 (n + 1)).induce (zeroCells M : Set _)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
    fun hoc u v huk hvk hu hv ↦ by
      have : (u.2 : ℕ) ≤ n := Nat.lt_succ_iff.mp u.2.isLt
      have : (v.2 : ℕ) ≤ n := Nat.lt_succ_iff.mp v.2.isLt
      exact (reachable_zeroCells_cast hu _
          (by ext <;> simp [Fin.val_rev, Nat.succ_sub_succ_eq_sub]; omega)).trans
        ((rot180_reachable_zeroCells hcs _ _ ((hoc ⟨_, hrev1 u huk hu⟩ ⟨_, hrev1 v hvk hv⟩).map
          (prefixEntryHom 1 (t := n / 2) (by omega) M))).trans
          (reachable_zeroCells_cast _ hv
            (by ext <;> simp [Fin.val_rev, Nat.succ_sub_succ_eq_sub]; omega)))
  by_cases hev : Even (n + 1)
  · have hs_ne3 : s ≠ 3 :=
      (isEvenAcceptState_iff_ne_three s).mp (hs_eq ▸ by simpa [hev] using hw.2.2)
    rcases hev with ⟨m, hm⟩
    have hcol_k1 : ∀ i : Fin 4, M i ⟨n / 2 + 1, by omega⟩ = 1 - stateCol s i.rev := fun i ↦ by
      dsimp only [M]; rw [matrixOfWalk_apply_gt w i ⟨n / 2 + 1, by omega⟩ (by simp), ← hs_eq]
      congr 1; congr 1; congr 1; ext; dsimp only [Fin.val_last]; omega
    rcases (by revert hs_ne3; fin_cases s <;> decide :
        s = 0 ∨ (s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 5 ∨ s = 6) ∨ s = 7 ∨ s = 8) with
      hs0 | hs_mid | hs7 | hs8
    · rw [hs0] at hinv
      have hleft_zero : ∀ i : Fin 4, ∀ j : Fin (n + 1), (j : ℕ) ≤ n / 2 → M i j = 0 :=
        fun i j hj ↦ by simpa [L] using hinv.2 i ⟨(j : ℕ), Nat.lt_succ_of_le hj⟩
      refine ⟨⟨(0, 0), mem_zeroCells.mpr (hleft_zero 0 0 (by simp))⟩, fun ⟨⟨r, j⟩, hu⟩ ↦ ?_⟩
      have hj : (j : ℕ) ≤ n / 2 := by
        by_contra hgt; have := j.isLt; have h := hcs r j
        rw [hleft_zero r.rev j.rev (by simp [Fin.val_rev, Nat.succ_sub_succ_eq_sub]; omega),
          mem_zeroCells.mp hu] at h; revert h; decide
      let gFull : rectGridGraph 4 (n / 2 + 1) →g
          (rectGridGraph 4 (n + 1)).induce (zeroCells M : Set _) :=
        { toFun := fun x ↦ ⟨(x.1, ⟨(x.2 : ℕ), by omega⟩),
            mem_zeroCells.mpr
              (hleft_zero x.1 ⟨(x.2 : ℕ), by omega⟩ (by have := x.2.isLt; simp; omega))⟩,
          map_rel' := fun hadj ↦ by
            change (rectGridGraph 4 (n + 1)).Adj _ _
            rw [rectGridGraph_adj] at hadj ⊢
            simpa [rectGridDist_def] using hadj }
      exact ((connected_rectGridGraph (m := 4) (n := n / 2 + 1)).preconnected (0, 0)
        (r, ⟨(j : ℕ), Nat.lt_succ_of_le hj⟩)).map gFull
    · have ⟨hzc, hoc, r_seam, hr_left, hr_right⟩ :
          GridConn (zeroCells L) ∧ GridConn (oneCells L) ∧
          ∃ r : Fin 4, stateCol s r = 0 ∧ 1 - stateCol s r.rev = 0 := by
        rcases hs_mid with rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨hinv.2.1, hinv.2.2, 2, by decide, by decide⟩
                | exact ⟨hinv.2.1, hinv.2.2, 1, by decide, by decide⟩
                | exact ⟨hinv.2.1, hinv.2.2, 3, by decide, by decide⟩
      refine ⟨⟨(r_seam, ⟨n / 2, by omega⟩), mem_zeroCells.mpr (by rw [hcol_k]; exact hr_left)⟩,
        fun ⟨⟨r, j⟩, hu⟩ ↦ ?_⟩
      by_cases hj : (j : ℕ) ≤ n / 2
      · exact (hzc ⟨(r_seam, Fin.last (n / 2)),
            mem_zeroCells.mpr (by simpa [L, hcol_k] using hr_left)⟩
          ⟨(r, ⟨(j : ℕ), Nat.lt_succ_of_le hj⟩),
            mem_zeroCells.mpr (by simpa [L] using mem_zeroCells.mp hu)⟩).map gL
      · exact (entrySet_adj_horiz _ _ (Or.inl rfl)).trans
          (hright_of_oneConn hoc (r_seam, ⟨n / 2 + 1, by omega⟩) (r, j) (by simp)
            (Nat.lt_of_not_ge hj) (mem_zeroCells.mpr (by rw [hcol_k1]; exact hr_right)) hu)
    · rw [hs7] at hinv; have hoc := hinv.2.1
      have h7R : ∀ r, 1 - stateCol 7 r.rev = 0 → (r, ⟨n / 2 + 1, by omega⟩) ∈ zeroCells M :=
        fun r hr ↦ mem_zeroCells.mpr (by dsimp only; rw [hcol_k1, hs7]; exact hr)
      refine ⟨⟨(1, ⟨n / 2 + 1, by omega⟩), h7R 1 (by decide)⟩, fun ⟨⟨r, j⟩, hu⟩ ↦ ?_⟩
      by_cases hj : (j : ℕ) ≤ n / 2
      · obtain ⟨r₁, hr₁13, _, hr₁_reach⟩ := hinv.2.2 (r, ⟨(j : ℕ), Nat.lt_succ_of_le hj⟩)
          (mem_zeroCells.mpr (by simpa [L] using mem_zeroCells.mp hu))
        have hadj : ((rectGridGraph 4 (n + 1)).induce (zeroCells M : Set _)).Reachable
            ⟨(r₁, ⟨n / 2, by omega⟩), mem_zeroCells.mpr (by
              dsimp only; rw [hcol_k, hs7]; rcases hr₁13 with rfl | rfl <;> decide)⟩
            ⟨(r₁, ⟨n / 2 + 1, by omega⟩), h7R r₁ (by rcases hr₁13 with rfl | rfl <;> decide)⟩ :=
          entrySet_adj_horiz _ _ (Or.inl rfl)
        rcases hr₁13 with rfl | rfl
        · exact ((hr₁_reach.map gL).trans hadj).symm
        · exact ((hr₁_reach.map gL).trans (hadj.trans (hright_of_oneConn hoc
            (3, ⟨n / 2 + 1, by omega⟩) (1, ⟨n / 2 + 1, by omega⟩) (by simp) (by simp)
            (h7R 3 (by decide)) (h7R 1 (by decide))))).symm
      · exact hright_of_oneConn hoc (1, ⟨n / 2 + 1, by omega⟩) (r, j)
          (by simp) (Nat.lt_of_not_ge hj) (h7R 1 (by decide)) hu
    · rw [hs8] at hinv; have hzc := hinv.2.1
      have h8L : ∀ r, stateCol 8 r = 0 → (r, Fin.last (n / 2)) ∈ zeroCells L := fun r hr ↦
        mem_zeroCells.mpr ((congrFun hinv.1 r).trans hr)
      have hL13 := (hzc ⟨(1, Fin.last (n / 2)), h8L 1 (by decide)⟩
        ⟨(3, Fin.last (n / 2)), h8L 3 (by decide)⟩).map gL
      refine ⟨⟨(3, ⟨n / 2, by omega⟩),
        mem_zeroCells.mpr (by dsimp only; rw [hcol_k, hs8]; decide)⟩, fun ⟨⟨r, j⟩, hu⟩ ↦ ?_⟩
      by_cases hj : (j : ℕ) ≤ n / 2
      · exact (hzc ⟨(3, Fin.last (n / 2)), h8L 3 (by decide)⟩
          ⟨(r, ⟨(j : ℕ), Nat.lt_succ_of_le hj⟩),
            mem_zeroCells.mpr (by simpa [L] using mem_zeroCells.mp hu)⟩).map gL
      · have hj_gt : n / 2 < (j : ℕ) := Nat.lt_of_not_ge hj
        have hj_le : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
        obtain ⟨r₁, hr₁02, _, hr₁_reach⟩ := hinv.2.2 _ (hrev1 (r, j) hj_gt hu)
        have hrM := rot180_reachable_zeroCells hcs _ _
          (hr₁_reach.map (prefixEntryHom 1 (t := n / 2) (by omega) M))
        have hstep1 : ((rectGridGraph 4 (n + 1)).induce (zeroCells M : Set _)).Reachable
            ⟨(r, j), hu⟩ ⟨(r₁.rev, ⟨n / 2 + 1, by omega⟩), mem_zeroCells.mpr (by
              dsimp only; rw [hcol_k1, hs8]; rcases hr₁02 with rfl | rfl <;> decide)⟩ :=
          (reachable_zeroCells_cast hu _
              (by ext <;> simp [Fin.val_rev, Nat.succ_sub_succ_eq_sub]; omega)).trans
            (hrM.trans (reachable_zeroCells_cast _ _
              (by ext <;> simp [Fin.val_rev, Fin.val_last, Nat.succ_sub_succ_eq_sub]; omega)))
        have hadj : ((rectGridGraph 4 (n + 1)).induce (zeroCells M : Set _)).Reachable
            ⟨(r₁.rev, ⟨n / 2 + 1, by omega⟩), mem_zeroCells.mpr (by
              dsimp only; rw [hcol_k1, hs8]; rcases hr₁02 with rfl | rfl <;> decide)⟩
            ⟨(r₁.rev, ⟨n / 2, by omega⟩), mem_zeroCells.mpr (by
              dsimp only; rw [hcol_k, hs8]; rcases hr₁02 with rfl | rfl <;> decide)⟩ :=
          entrySet_adj_horiz _ _ (Or.inr rfl)
        rcases hr₁02 with rfl | rfl
        · exact (hstep1.trans hadj).symm
        · exact (hstep1.trans (hadj.trans hL13)).symm
  · have hgreen : isGreenState s := hs_eq ▸ by simpa [hev] using hw.2.2
    rw [Nat.even_add_one, not_not] at hev; rcases hev with ⟨m_half, hm⟩
    have hrot_anchor : ∀ r : Fin 4, stateCol s r = 1 →
        (r.rev, ⟨n / 2, by omega⟩) ∈ zeroCells M := fun r hr ↦ by
      have h := hcs r.rev ⟨n / 2, by omega⟩
      have hrev_eq : (⟨n / 2, by omega⟩ : Fin (n + 1)).rev = ⟨n / 2, by omega⟩ := by
        ext; simp [Fin.val_rev, Nat.succ_sub_succ_eq_sub]; omega
      rw [Fin.rev_rev, hrev_eq, hcol_k r, hr] at h
      exact mem_zeroCells.mpr (by simpa using h)
    rw [isGreenState_iff] at hgreen; rcases hgreen with hs6 | hs7 | hs8
    · rw [hs6] at hinv; obtain ⟨hzc, hoc⟩ := hinv.2
      refine ⟨⟨(2, ⟨n / 2, by omega⟩),
        mem_zeroCells.mpr (by dsimp only; rw [hcol_k, hs6]; decide)⟩, fun ⟨⟨r, j⟩, hu⟩ ↦ ?_⟩
      by_cases hj : (j : ℕ) ≤ n / 2
      · exact (hzc ⟨(2, Fin.last (n / 2)),
            mem_zeroCells.mpr ((congrFun hinv.1 2).trans (by decide))⟩
          ⟨(r, ⟨(j : ℕ), Nat.lt_succ_of_le hj⟩),
            mem_zeroCells.mpr (by simpa [L] using mem_zeroCells.mp hu)⟩).map gL
      · have hj_gt : n / 2 < (j : ℕ) := Nat.lt_of_not_ge hj
        have hj_le : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
        have hrM := rot180_reachable_zeroCells hcs _ _
          ((hoc ⟨(1, Fin.last (n / 2)),
              mem_oneCells.mpr ((congrFun hinv.1 1).trans (by decide))⟩
            ⟨_, hrev1 (r, j) hj_gt hu⟩).map
            (prefixEntryHom 1 (t := n / 2) (by omega) M))
        exact (reachable_zeroCells_cast (hrot_anchor 1 (by rw [hs6]; decide)) _
            (by ext <;> simp [Fin.val_rev, Fin.val_last, Nat.succ_sub_succ_eq_sub]; omega)).trans
          (hrM.trans (reachable_zeroCells_cast _ hu
            (by ext <;> simp [Fin.val_rev, Nat.succ_sub_succ_eq_sub]; omega)))
    · rw [hs7] at hinv; obtain ⟨hoc, h7_anc⟩ := hinv.2; classical
      have hex : ∃ m : ℕ, m ≤ n / 2 ∧ ∀ (j : ℕ), m < j → ∀ (_ : j ≤ n / 2), w ⟨j, by omega⟩ = 7 :=
        ⟨n / 2, le_rfl, fun _ h1 h2 ↦ False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 h2))⟩
      let m := Nat.find hex; obtain ⟨hm_le, hm_after⟩ := Nat.find_spec hex
      have hm_ne7 : w ⟨m, by omega⟩ ≠ 7 := fun h7 ↦ by
        rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
        · have hs0 := hw.1; rw [show (⟨m, by omega⟩ : Fin (n / 2 + 1)) = 0 from Fin.ext hm0] at h7
          rw [isStartState_iff] at hs0
          rcases hs0 with h | h | h <;> rw [h] at h7 <;> revert h7 <;> decide
        · refine Nat.find_min hex (Nat.sub_lt hm_pos Nat.zero_lt_one) ⟨by omega, fun j h1 h2 ↦ ?_⟩
          rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h1) with hjeq | hjgt
          · exact (congrArg w (Fin.ext (by dsimp only; omega) :
              (⟨j, by omega⟩ : Fin (n / 2 + 1)) = ⟨m, by omega⟩)).trans h7
          · exact hm_after j (by omega) h2
      have hmk : m < n / 2 := Nat.lt_of_le_of_ne hm_le fun h ↦ hm_ne7 (by
        rw [show (⟨m, by omega⟩ : Fin (n / 2 + 1)) = Fin.last (n / 2) from Fin.ext h, hs_eq, hs7])
      have hm_eq5 : w ⟨m, by omega⟩ = 5 := by
        have hstep := hw.2.1 ⟨m, hmk⟩
        rw [show (⟨m, hmk⟩ : Fin (n / 2)).succ = ⟨m + 1, by omega⟩ from rfl,
          hm_after (m + 1) (by omega) (by omega)] at hstep
        change transferMatrixNat (w ⟨m, by omega⟩) 7 = 1 at hstep
        revert hm_ne7 hstep; generalize w ⟨m, by omega⟩ = x; fin_cases x <;> decide
      have hrow_mem : ∀ r : Fin 4, r = 1 ∨ r = 3 → ∀ (j : ℕ), n / 2 ≤ j →
          ∀ (_ : j ≤ n / 2 + (n / 2 - m)), (r, ⟨j, by omega⟩) ∈ zeroCells M :=
        fun r hr j hjk1 hjk2 ↦ mem_zeroCells.mpr (by
        dsimp only [M]; rcases Nat.eq_or_lt_of_le hjk1 with rfl | hjk_lt
        · rw [matrixOfWalk_apply_le w r ⟨n / 2, by omega⟩ le_rfl,
            show (⟨n / 2, Nat.lt_succ_of_le le_rfl⟩ : Fin (n / 2 + 1)) = Fin.last (n / 2) from rfl,
            hs_eq, hs7]; rcases hr with rfl | rfl <;> decide
        · rw [matrixOfWalk_apply_gt w r ⟨j, by omega⟩ (by dsimp only; omega)]
          rcases (by omega : 2 * (n / 2) - j = m ∨ m < 2 * (n / 2) - j) with htop | hgt
          · rw [show w ⟨n - j, by omega⟩ = 5 by rw [← hm_eq5]; congr 1; ext; dsimp only; omega]
            rcases hr with rfl | rfl <;> decide
          · rw [show w ⟨n - j, by omega⟩ = 7 by
              rw [← hm_after (2 * (n / 2) - j) hgt (by omega)]; congr 1; ext; dsimp only; omega]
            rcases hr with rfl | rfl <;> decide)
      have hrow_walk : ∀ (r : Fin 4) (hr : r = 1 ∨ r = 3) (d : ℕ) (hd : d ≤ n / 2 - m),
          ((rectGridGraph 4 (n + 1)).induce (zeroCells M : Set _)).Reachable
            ⟨(r, ⟨n / 2, by omega⟩), hrow_mem r hr (n / 2) le_rfl (by omega)⟩
            ⟨(r, ⟨n / 2 + d, by omega⟩), hrow_mem r hr (n / 2 + d) (by omega) (by omega)⟩ := by
        intro r hr d
        induction d with
        | zero => intro _; rfl
        | succ d ih =>
          intro hd
          exact (ih (by omega)).trans (entrySet_adj_horiz _ _ (Or.inl (by dsimp only; omega)))
      have hj0_col : ∀ i : Fin 4, 1 ≤ (i : ℕ) → M i ⟨n / 2 + (n / 2 - m), by omega⟩ = 0 :=
        fun i hi ↦ by
          dsimp only [M]
          rw [matrixOfWalk_apply_gt w i ⟨n / 2 + (n / 2 - m), by omega⟩ (by dsimp only; omega),
            show w ⟨n - (n / 2 + (n / 2 - m)), by omega⟩ = 5 by
              rw [← hm_eq5]; congr 1; ext; dsimp only; omega]
          revert hi; fin_cases i <;> decide
      have h13_bridge : ((rectGridGraph 4 (n + 1)).induce (zeroCells M : Set _)).Reachable
          ⟨(1, ⟨n / 2, by omega⟩), hrow_mem 1 (Or.inl rfl) (n / 2) le_rfl (by omega)⟩
          ⟨(3, ⟨n / 2, by omega⟩), hrow_mem 3 (Or.inr rfl) (n / 2) le_rfl (by omega)⟩ :=
        (hrow_walk 1 (Or.inl rfl) (n / 2 - m) le_rfl).trans
          ((reachable_col_vert (fun r hmid ↦ mem_zeroCells.mpr (hj0_col r (by
              rcases hmid with ⟨h1, _⟩ | ⟨_, h2⟩ <;> simp only [Fin.le_def] at * <;> omega)))
            (hrow_mem 1 (Or.inl rfl) (n / 2 + (n / 2 - m)) (by omega) le_rfl)
            (hrow_mem 3 (Or.inr rfl) (n / 2 + (n / 2 - m)) (by omega) le_rfl)).trans
            (hrow_walk 3 (Or.inr rfl) (n / 2 - m) le_rfl).symm)
      refine ⟨⟨(3, ⟨n / 2, by omega⟩), hrow_mem 3 (Or.inr rfl) (n / 2) le_rfl (by omega)⟩,
        fun ⟨⟨r, j⟩, hu⟩ ↦ ?_⟩
      by_cases hj : (j : ℕ) ≤ n / 2
      · obtain ⟨r₁, hr₁13, _, hr₁_reach⟩ := h7_anc (r, ⟨(j : ℕ), Nat.lt_succ_of_le hj⟩)
          (mem_zeroCells.mpr (by simpa [L] using mem_zeroCells.mp hu))
        rcases hr₁13 with rfl | rfl
        · exact ((hr₁_reach.map gL).trans h13_bridge).symm
        · exact (hr₁_reach.map gL).symm
      · have hj_gt : n / 2 < (j : ℕ) := Nat.lt_of_not_ge hj
        have hj_le : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
        have hrM := rot180_reachable_zeroCells hcs _ _
          ((hoc ⟨(0, Fin.last (n / 2)),
              mem_oneCells.mpr ((congrFun hinv.1 0).trans (by decide))⟩
            ⟨_, hrev1 (r, j) hj_gt hu⟩).map
            (prefixEntryHom 1 (t := n / 2) (by omega) M))
        exact (reachable_zeroCells_cast (hrot_anchor 0 (by rw [hs7]; decide)) _
            (by ext <;> simp [Fin.val_rev, Fin.val_last, Nat.succ_sub_succ_eq_sub]; omega)).trans
          (hrM.trans (reachable_zeroCells_cast _ hu
            (by ext <;> simp [Fin.val_rev, Nat.succ_sub_succ_eq_sub]; omega)))
    · rw [hs8] at hinv; obtain ⟨hzc, h8_anc⟩ := hinv.2
      have h8L : ∀ r, stateCol 8 r = 0 → (r, Fin.last (n / 2)) ∈ zeroCells L := fun r hr ↦
        mem_zeroCells.mpr ((congrFun hinv.1 r).trans hr)
      have hL13 := (hzc ⟨(1, Fin.last (n / 2)), h8L 1 (by decide)⟩
        ⟨(3, Fin.last (n / 2)), h8L 3 (by decide)⟩).map gL
      refine ⟨⟨(3, ⟨n / 2, by omega⟩),
        mem_zeroCells.mpr (by dsimp only; rw [hcol_k, hs8]; decide)⟩, fun ⟨⟨r, j⟩, hu⟩ ↦ ?_⟩
      by_cases hj : (j : ℕ) ≤ n / 2
      · exact (hzc ⟨(3, Fin.last (n / 2)), h8L 3 (by decide)⟩
          ⟨(r, ⟨(j : ℕ), Nat.lt_succ_of_le hj⟩),
            mem_zeroCells.mpr (by simpa [L] using mem_zeroCells.mp hu)⟩).map gL
      · have hj_gt : n / 2 < (j : ℕ) := Nat.lt_of_not_ge hj
        have hj_le : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
        obtain ⟨r₁, hr₁02, _, hr₁_reach⟩ := h8_anc _ (hrev1 (r, j) hj_gt hu)
        have hrM := rot180_reachable_zeroCells hcs _ _
          (hr₁_reach.map (prefixEntryHom 1 (t := n / 2) (by omega) M))
        have hstep1 : ((rectGridGraph 4 (n + 1)).induce (zeroCells M : Set _)).Reachable
            ⟨(r, j), hu⟩ ⟨(r₁.rev, ⟨n / 2, by omega⟩),
              hrot_anchor r₁ (by rw [hs8]; rcases hr₁02 with rfl | rfl <;> decide)⟩ :=
          (reachable_zeroCells_cast hu _
              (by ext <;> simp [Fin.val_rev, Nat.succ_sub_succ_eq_sub]; omega)).trans
            (hrM.trans (reachable_zeroCells_cast _ _
              (by ext <;> simp [Fin.val_rev, Fin.val_last, Nat.succ_sub_succ_eq_sub]; omega)))
        rcases hr₁02 with rfl | rfl
        · exact hstep1.symm
        · exact (hstep1.trans hL13).symm

end PrefixConnectivity


end Papers.arxiv_2510_16153
