module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romi Lifshitz, "Noise-Robust Self-Testing:
   Detecting Non-Locality in Noisy Non-Local Inputs", arXiv:2505.13537 (v1),
   https://arxiv.org/abs/2505.13537. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Papers.arxiv_2505_13537.NonLocalGames

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Mermin–Peres Magic Square Game Grid, Classical Bound, and Score Operator

Foundational Magic Square Game (MSG) specification, classical bound, Mermin–Peres 9-observable
grid, optimal quantum POVMs, and repaired scoring operator from `arXiv:2505.13537v1`
(Section II.D.3), built on `Papers.arxiv_2505_13537.NonLocalGames`.

## Main declarations

1. **Game specification and classical bound** (`msgLineCells`, `msgLineSign`, `msgLineSign_def`,
   `msgLineSign_eq_one_or_neg_one`, `sum_msgLineCells`, `sum_msgLineCells_prod`, `msgGame`,
   `msgGame_detScore_le`, `msgGame_detScore_witness`, `msg_classicalBound`): the 6-line / 9-cell
   Magic Square Game over `Fin 6 × Fin 9` with uniform question weight `1 / 18`, parity constraint
   `∏ y, bitSpin (a y) = msgLineSign x`, cell consistency `a y = b`, and classical bound
   `17 / 18`.
2. **Mermin–Peres 9-observable grid and optimal POVMs** (`sigmaI`, `sigmaX`, `sigmaY`, `sigmaZ`,
   `kron_transpose`, `kron_neg_left`, `kron_neg_right`, `kron_neg_neg`, `kron_zero_left`,
   `merminPeresGrid`, `star_merminPeresGrid`, `merminPeresGrid_mul_self`,
   `transpose_merminPeresGrid`, `merminPeresGrid_comm_line`, `merminPeresGrid_line_prod`,
   `msgAlicePOVM`, `msgBobPOVM`): two-qubit Pauli observables on `Fin 2 × Fin 2`, their symmetry,
   involution, transpose invariance, linewise commutation, and line-product laws, together with
   Alice's commuting 3-observable projective line POVMs and Bob's single-cell POVMs.
3. **Repaired score operator** (`msgScoreOperator`, `msgScoreOperator_def`): exact Kraus/POVM
   trace operator summing over parity-valid triples and consistent cell outcomes, verified under
   standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2505.13537v1`, Sec. II.D.3):
  - Magic Square Game definition, parity & consistency predicates, local bound `17/18`
    (Definitions II.31 & II.33, lines 434–451, 477–491).
  - Mermin–Peres observable grid and optimal strategy (Definition II.32, lines 453–491).
  - MSG scoring operator, Definition II.32, Eq. (12) (lines 465–475).

## Formalization notes

- **Filtered MSG score operator**: In Definition II.32, Eq. (12) (`main.tex:465–474`), the
  displayed summation omits the parity constraint `∏ j, bitSpin (a j) = msgLineSign x` on Alice's
  triple and the consistency constraint `b = a y` matching Bob's outcome to Alice's `y`-th
  outcome; here `msgScoreOperator` restricts the sum strictly to winning pairs `(a, b)`.
- **Bob's question alphabet (`Fin 9` vs. `Y = {1, 2, 3}`)**: `main.tex:434–464` writes Bob's
  question set as `Y = {1, 2, 3}` while measuring `O_{x_y}^T` (which depends on both `x` and `y`).
  Because a bipartite strategy requires Bob's local POVM to depend solely on Bob's own question,
  `msgGame` indexes Bob's question directly by grid cell `z : Fin 9`, with uniform weight `1 / 18`
  on incident pairs `z = msgLineCells x y` and `0` otherwise, preserving the distribution, classical
  bound `17 / 18`, and quantum bound `1`.
-/

public section

namespace Papers.arxiv_2505_13537

open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder
open QuantumInformation

/-! ### Magic Square Game geometry, rules, and classical bound -/

section MagicSquareGame

/-- The 6 lines of the 3×3 Magic Square grid: lines `0..2` are rows `(0,1,2), (3,4,5), (6,7,8)`
and lines `3..5` are columns `(0,3,6), (1,4,7), (2,5,8)`. -/
@[expose] def msgLineCells : Fin 6 → Fin 3 → Fin 9
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 2
  | 1, 0 => 3
  | 1, 1 => 4
  | 1, 2 => 5
  | 2, 0 => 6
  | 2, 1 => 7
  | 2, 2 => 8
  | 3, 0 => 0
  | 3, 1 => 3
  | 3, 2 => 6
  | 4, 0 => 1
  | 4, 1 => 4
  | 4, 2 => 7
  | 5, 0 => 2
  | 5, 1 => 5
  | 5, 2 => 8

/-- Target parity sign `c_x` for line `x`: `-1` on column `5` (`x = 5`), and `+1` otherwise. -/
def msgLineSign : Fin 6 → ℝ :=
  fun x ↦ if x = 5 then -1 else 1

/-- Definitional unfolding of `msgLineSign`. -/
theorem msgLineSign_def (x : Fin 6) : msgLineSign x = if x = 5 then -1 else 1 := by rfl

/-- Every line parity sign `msgLineSign x` equals either `1` or `-1`. -/
theorem msgLineSign_eq_one_or_neg_one (x : Fin 6) :
    msgLineSign x = 1 ∨ msgLineSign x = -1 := by
  fin_cases x <;> simp [msgLineSign_def]

/-- Each line `msgLineCells x` visits three distinct cells in `Fin 9`. -/
theorem msgLineCells_injective (x : Fin 6) : Function.Injective (msgLineCells x) := by
  intro y₁ y₂ hy
  fin_cases x <;> fin_cases y₁ <;> fin_cases y₂ <;> revert hy <;> decide

/-- Product of all six target parity signs equals `-1`. -/
theorem prod_msgLineSign : (∏ x : Fin 6, msgLineSign x) = -1 := by
  rw [Fin.prod_univ_six]
  norm_num [msgLineSign_def]

private def msgCellEquiv : Fin 6 × Fin 3 ≃ Bool × Fin 9 where
  toFun p := (decide (3 ≤ p.1.val), msgLineCells p.1 p.2)
  invFun q := match q.1, q.2 with
    | false, 0 => (0, 0)
    | false, 1 => (0, 1)
    | false, 2 => (0, 2)
    | false, 3 => (1, 0)
    | false, 4 => (1, 1)
    | false, 5 => (1, 2)
    | false, 6 => (2, 0)
    | false, 7 => (2, 1)
    | false, 8 => (2, 2)
    | true, 0 => (3, 0)
    | true, 1 => (4, 0)
    | true, 2 => (5, 0)
    | true, 3 => (3, 1)
    | true, 4 => (4, 1)
    | true, 5 => (5, 1)
    | true, 6 => (3, 2)
    | true, 7 => (4, 2)
    | true, 8 => (5, 2)
  left_inv p := by rcases p with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> rfl
  right_inv q := by rcases q with ⟨b, z⟩; cases b <;> fin_cases z <;> rfl

private lemma msgCellEquiv_snd (p : Fin 6 × Fin 3) :
    (msgCellEquiv p).2 = msgLineCells p.1 p.2 := by rfl

/-- Summing over cells `z : Fin 9` supported on line `x : Fin 6` reduces to summing over the
three positions `y : Fin 3` along line `x`. -/
theorem sum_msgLineCells {α : Type*} [AddCommMonoid α] (x : Fin 6) (f : Fin 9 → α) :
    (∑ z : Fin 9, if ∃ y : Fin 3, msgLineCells x y = z then f z else 0) =
      ∑ y : Fin 3, f (msgLineCells x y) := by
  classical
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun z : Fin 9 ↦ ∃ y : Fin 3, msgLineCells x y = z) =
      Finset.image (msgLineCells x) Finset.univ := by
    ext z
    simp
  rw [hfilt, Finset.sum_image (fun y₁ _ y₂ _ h ↦ msgLineCells_injective x h)]

/-- Double sum of `f (msgLineCells x y)` over all `6` lines and `3` positions covers every cell
`z : Fin 9` exactly twice (once by row, once by column). -/
theorem sum_msgLineCells_prod {α : Type*} [AddCommMonoid α] (f : Fin 9 → α) :
    (∑ x : Fin 6, ∑ y : Fin 3, f (msgLineCells x y)) =
      (∑ z : Fin 9, f z) + ∑ z : Fin 9, f z := by
  rw [← Fintype.sum_prod_type' (fun x y ↦ f (msgLineCells x y))]
  have hcomp : (∑ p : Fin 6 × Fin 3, f (msgLineCells p.1 p.2)) =
      ∑ q : Bool × Fin 9, f q.2 := by
    refine Fintype.sum_equiv msgCellEquiv _ _ fun p ↦ ?_
    rw [msgCellEquiv_snd]
  rw [hcomp, Fintype.sum_prod_type, Fintype.sum_bool]

private lemma prod_bitSpin_msgLineCells (g : Fin 9 → Bool) :
    (∏ x : Fin 6, ∏ y : Fin 3, bitSpin (g (msgLineCells x y))) = 1 := by
  rw [← Fintype.prod_prod_type' (fun x y ↦ bitSpin (g (msgLineCells x y)))]
  have hcomp : (∏ p : Fin 6 × Fin 3, bitSpin (g (msgLineCells p.1 p.2))) =
      ∏ q : Bool × Fin 9, bitSpin (g q.2) := by
    refine Fintype.prod_equiv msgCellEquiv _ _ fun p ↦ ?_
    rw [msgCellEquiv_snd]
  rw [hcomp, Fintype.prod_prod_type, Fintype.prod_bool, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun z _ ↦ bitSpin_mul_self (g z)

/-- The Magic Square Game `msgGame` on question sets `Fin 6` (rows/columns) and `Fin 9` (cells),
with Alice returning a 3-bit line assignment `Fin 3 → Bool` and Bob returning a single bit
`Bool`. -/
noncomputable def msgGame : NonLocalGame (Fin 6) (Fin 9) (Fin 3 → Bool) Bool where
  pi x z := if ∃ y : Fin 3, msgLineCells x y = z then (1 / 18 : ℝ) else 0
  pi_nonneg x z := by split_ifs <;> norm_num
  pi_sum := by
    have hsum : ∀ x : Fin 6,
        (∑ z : Fin 9, if ∃ y : Fin 3, msgLineCells x y = z then (1 / 18 : ℝ) else 0) =
          ∑ _y : Fin 3, (1 / 18 : ℝ) :=
      fun x ↦ sum_msgLineCells x (fun _ ↦ (1 / 18 : ℝ))
    simp_rw [hsum]
    norm_num
  win x z a b := by
    classical
    exact decide ((∏ y : Fin 3, bitSpin (a y)) = msgLineSign x ∧
      ∃ y : Fin 3, msgLineCells x y = z ∧ a y = b)

/-- Entrywise question probability in `msgGame`. -/
@[simp, grind =] theorem msgGame_pi_apply (x : Fin 6) (z : Fin 9) :
    msgGame.pi x z = if ∃ y : Fin 3, msgLineCells x y = z then (1 / 18 : ℝ) else 0 := by rfl

/-- Winning condition characterization for `msgGame`. -/
theorem msgGame_win_iff (x : Fin 6) (z : Fin 9) (a : Fin 3 → Bool) (b : Bool) :
    msgGame.win x z a b = true ↔
      (∏ y : Fin 3, bitSpin (a y)) = msgLineSign x ∧
        ∃ y : Fin 3, msgLineCells x y = z ∧ a y = b := by
  classical
  change decide ((∏ y : Fin 3, bitSpin (a y)) = msgLineSign x ∧
      ∃ y : Fin 3, msgLineCells x y = z ∧ a y = b) = true ↔ _
  exact decide_eq_true_iff

private lemma msgGame_detScore_eq (f : Fin 6 → (Fin 3 → Bool)) (g : Fin 9 → Bool) :
    detScore msgGame f g =
      ∑ x : Fin 6, ∑ y : Fin 3,
        if (∏ j : Fin 3, bitSpin (f x j)) = msgLineSign x ∧ f x y = g (msgLineCells x y) then
          (1 / 18 : ℝ)
        else 0 := by
  have hdet : detScore msgGame f g =
      ∑ x : Fin 6, ∑ z : Fin 9,
        if msgGame.win x z (f x) (g z) then msgGame.pi x z else 0 := by rfl
  rw [hdet]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hite : ∀ z : Fin 9,
      (if msgGame.win x z (f x) (g z) then msgGame.pi x z else 0) =
        if ∃ y : Fin 3, msgLineCells x y = z then
          (if msgGame.win x z (f x) (g z) then (1 / 18 : ℝ) else 0)
        else 0 := by
    intro z
    rw [msgGame_pi_apply]
    split_ifs <;> rfl
  simp_rw [hite, sum_msgLineCells x]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hcon : (∃ y' : Fin 3, msgLineCells x y' = msgLineCells x y ∧
      f x y' = g (msgLineCells x y)) ↔ f x y = g (msgLineCells x y) := by
    refine ⟨fun ⟨y', hy', hfg⟩ ↦ ?_, fun hfg ↦ ⟨y, rfl, hfg⟩⟩
    obtain rfl := msgLineCells_injective x hy'
    exact hfg
  by_cases hw : msgGame.win x (msgLineCells x y) (f x) (g (msgLineCells x y)) = true
  · have hw' := (msgGame_win_iff x (msgLineCells x y) (f x) (g (msgLineCells x y))).mp hw
    rw [hcon] at hw'
    simp [hw, hw']
  · have hw' : ¬ ((∏ j : Fin 3, bitSpin (f x j)) = msgLineSign x ∧
        f x y = g (msgLineCells x y)) := by
      intro h
      apply hw
      rw [msgGame_win_iff, hcon]
      exact h
    simp [hw, hw']

/-- Every deterministic classical strategy in `msgGame` wins at most `17` of the `18` line–cell
pairs (`detScore msgGame f g ≤ 17 / 18`). -/
theorem msgGame_detScore_le (f : Fin 6 → (Fin 3 → Bool)) (g : Fin 9 → Bool) :
    detScore msgGame f g ≤ 17 / 18 := by
  classical
  let W : Fin 6 × Fin 3 → Bool := fun p ↦
    decide ((∏ j : Fin 3, bitSpin (f p.1 j)) = msgLineSign p.1 ∧
      f p.1 p.2 = g (msgLineCells p.1 p.2))
  let S := Finset.univ.filter (fun p : Fin 6 × Fin 3 ↦ W p = true)
  have hcard_le : S.card ≤ 18 := by
    simpa [S] using (Finset.card_filter_le (Finset.univ : Finset (Fin 6 × Fin 3))
      (fun p ↦ W p = true))
  have hnot18 : S.card ≠ 18 := by
    intro h18
    have hEq : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using h18)
    have hall : ∀ x : Fin 6, ∀ y : Fin 3,
        (∏ j : Fin 3, bitSpin (f x j)) = msgLineSign x ∧
          f x y = g (msgLineCells x y) := by
      intro x y
      have hmem : (x, y) ∈ S := hEq ▸ Finset.mem_univ (x, y)
      exact decide_eq_true_eq.mp ((Finset.mem_filter.mp hmem).2)
    have hprod_eq :
        (∏ x : Fin 6, ∏ y : Fin 3, bitSpin (g (msgLineCells x y))) =
          ∏ x : Fin 6, msgLineSign x := by
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      have hpar := (hall x 0).1
      rw [← hpar]
      refine Finset.prod_congr rfl fun y _ ↦ ?_
      rw [(hall x y).2]
    rw [prod_bitSpin_msgLineCells, prod_msgLineSign] at hprod_eq
    norm_num at hprod_eq
  have hcard17 : S.card ≤ 17 := Nat.lt_succ_iff.mp (lt_of_le_of_ne hcard_le hnot18)
  have hsum : detScore msgGame f g = (S.card : ℝ) * (1 / 18 : ℝ) := by
    rw [msgGame_detScore_eq, ← Fintype.sum_prod_type' (fun x y ↦
      if (∏ j : Fin 3, bitSpin (f x j)) = msgLineSign x ∧ f x y = g (msgLineCells x y) then
        (1 / 18 : ℝ)
      else 0)]
    have hterm : ∀ p : Fin 6 × Fin 3,
        (if (∏ j : Fin 3, bitSpin (f p.1 j)) = msgLineSign p.1 ∧
            f p.1 p.2 = g (msgLineCells p.1 p.2) then (1 / 18 : ℝ) else 0) =
          if W p = true then (1 / 18 : ℝ) else 0 := by
      intro p
      by_cases hp : W p = true
      · have hp' := decide_eq_true_eq.mp hp
        simp [hp, hp']
      · have hp' : ¬ ((∏ j : Fin 3, bitSpin (f p.1 j)) = msgLineSign p.1 ∧
            f p.1 p.2 = g (msgLineCells p.1 p.2)) := by
          intro h; exact hp (decide_eq_true_eq.mpr h)
        simp [hp, hp']
    simp_rw [hterm, ← Finset.sum_filter]
    change ∑ _p ∈ S, (1 / 18 : ℝ) = (S.card : ℝ) * (1 / 18 : ℝ)
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hreal : (S.card : ℝ) ≤ 17 := by exact_mod_cast hcard17
  linarith

/-- Explicit deterministic strategy attaining the `17 / 18` classical score in `msgGame`. -/
theorem msgGame_detScore_witness :
    detScore msgGame (fun x y ↦ (x == 5 && y == 2)) (fun _ ↦ false) = 17 / 18 := by
  rw [msgGame_detScore_eq]
  simp only [Fin.sum_univ_six, Fin.sum_univ_three, Fin.prod_univ_three, msgLineSign_def]
  norm_num

/-- The classical (LHV) bound of the Magic Square Game equals `17 / 18`. -/
theorem msg_classicalBound : classicalBound msgGame = 17 / 18 := by
  refine le_antisymm ?_ ?_
  · exact (classicalBound_le_iff msgGame).mpr msgGame_detScore_le
  · rw [← msgGame_detScore_witness]
    exact detScore_le_classicalBound msgGame _ _

end MagicSquareGame

/-! ### Single-qubit Paulis, Mermin–Peres 9-observable grid, and optimal POVMs -/

section MerminPeresGrid

/-- The single-qubit identity matrix `I₂` in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
def sigmaI : CStarMatrix (Fin 2) (Fin 2) ℂ := 1

/-- The single-qubit Pauli-`X` matrix in `CStarMatrix (Fin 2) (Fin 2) ℂ`, bridging to
`QuantumInformation.pauliXMat`. -/
def sigmaX : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (pauliXMat.map Complex.ofReal)

/-- The single-qubit Pauli-`Y` matrix in `CStarMatrix (Fin 2) (Fin 2) ℂ`, bridging to
`QuantumInformation.pauliYMat`. -/
noncomputable def sigmaY : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix pauliYMat

/-- The single-qubit Pauli-`Z` matrix in `CStarMatrix (Fin 2) (Fin 2) ℂ`, bridging to
`QuantumInformation.pauliZMat`. -/
def sigmaZ : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (pauliZMat.map Complex.ofReal)

/-- Definitional unfolding of `sigmaI`. -/
theorem sigmaI_def : sigmaI = (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) := by rfl

/-- Definitional unfolding of `sigmaX`. -/
theorem sigmaX_def : sigmaX = CStarMatrix.ofMatrix (pauliXMat.map Complex.ofReal) := by rfl

/-- Definitional unfolding of `sigmaY`. -/
theorem sigmaY_def : sigmaY = CStarMatrix.ofMatrix pauliYMat := by rfl

/-- Definitional unfolding of `sigmaZ`. -/
theorem sigmaZ_def : sigmaZ = CStarMatrix.ofMatrix (pauliZMat.map Complex.ofReal) := by rfl

/-- Adjoint of `sigmaI`. -/
@[simp] theorem star_sigmaI : star sigmaI = sigmaI := star_one _

/-- Adjoint of `sigmaX`. -/
@[simp] theorem star_sigmaX : star sigmaX = sigmaX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaX_def, CStarMatrix.star_apply]

/-- Adjoint of `sigmaY`. -/
@[simp] theorem star_sigmaY : star sigmaY = sigmaY := by
  apply CStarMatrix.ofMatrix.symm.injective
  rw [CStarMatrix.ofMatrix_symm_star, sigmaY_def]
  exact pauliYMat_conjTranspose

/-- Adjoint of `sigmaZ`. -/
@[simp] theorem star_sigmaZ : star sigmaZ = sigmaZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaZ_def, CStarMatrix.star_apply]

/-- Involution law for `sigmaI`. -/
@[simp] theorem sigmaI_mul_self : sigmaI * sigmaI = 1 := mul_one _

/-- Involution law for `sigmaX`. -/
@[simp] theorem sigmaX_mul_self : sigmaX * sigmaX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaX_def, CStarMatrix.mul_apply, Fin.sum_univ_two]

/-- Involution law for `sigmaY`. -/
@[simp] theorem sigmaY_mul_self : sigmaY * sigmaY = 1 := by
  apply CStarMatrix.ofMatrix.symm.injective
  rw [CStarMatrix.ofMatrix_symm_mul, sigmaY_def]
  exact pauliYMat_mul_self

/-- Involution law for `sigmaZ`. -/
@[simp] theorem sigmaZ_mul_self : sigmaZ * sigmaZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaZ_def, CStarMatrix.mul_apply, Fin.sum_univ_two]

/-- Transpose of `sigmaI`. -/
@[simp] theorem sigmaI_transpose : sigmaI.transpose = sigmaI := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaI_def]

/-- Transpose of `sigmaX`. -/
@[simp] theorem sigmaX_transpose : sigmaX.transpose = sigmaX := by
  ext i j
  change (pauliXMat.map Complex.ofReal) j i = (pauliXMat.map Complex.ofReal) i j
  rw [Matrix.map_apply, Matrix.map_apply, ← Matrix.transpose_apply (M := pauliXMat),
    pauliXMat_transpose]

/-- Transpose of `sigmaY`. -/
@[simp] theorem sigmaY_transpose : sigmaY.transpose = -sigmaY := by
  ext i j
  change pauliYMat.transpose i j = (-pauliYMat) i j
  rw [pauliYMat_transpose]

/-- Transpose of `sigmaZ`. -/
@[simp] theorem sigmaZ_transpose : sigmaZ.transpose = sigmaZ := by
  ext i j
  change (pauliZMat.map Complex.ofReal) j i = (pauliZMat.map Complex.ofReal) i j
  rw [Matrix.map_apply, Matrix.map_apply, ← Matrix.transpose_apply (M := pauliZMat),
    pauliZMat_transpose]

/-- Trace of `sigmaI`. -/
@[simp] theorem trace_sigmaI : CStarMatrix.trace sigmaI = 2 := by
  rw [sigmaI_def, CStarMatrix.trace_one]; norm_num

/-- Trace of `sigmaX`. -/
@[simp] theorem trace_sigmaX : CStarMatrix.trace sigmaX = 0 := by
  rw [sigmaX_def, CStarMatrix.trace_ofMatrix]
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Trace of `sigmaY`. -/
@[simp] theorem trace_sigmaY : CStarMatrix.trace sigmaY = 0 := by
  rw [sigmaY_def, CStarMatrix.trace_ofMatrix, pauliYMat_trace]

/-- Trace of `sigmaZ`. -/
@[simp] theorem trace_sigmaZ : CStarMatrix.trace sigmaZ = 0 := by
  rw [sigmaZ_def, CStarMatrix.trace_ofMatrix]
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Pauli product `Z * X = i Y`. -/
theorem sigmaZ_mul_sigmaX : sigmaZ * sigmaX = Complex.I • sigmaY := by
  apply CStarMatrix.ofMatrix.symm.injective
  rw [CStarMatrix.ofMatrix_symm_mul]
  exact pauliZMat_map_mul_pauliXMat_map

/-- Pauli product `X * Z = -i Y`. -/
theorem sigmaX_mul_sigmaZ : sigmaX * sigmaZ = -(Complex.I • sigmaY) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaX_def, sigmaZ_def, sigmaY_def, CStarMatrix.mul_apply, Fin.sum_univ_two]

/-- Pauli product `X * Y = i Z`. -/
theorem sigmaX_mul_sigmaY : sigmaX * sigmaY = Complex.I • sigmaZ := by
  apply CStarMatrix.ofMatrix.symm.injective
  rw [CStarMatrix.ofMatrix_symm_mul]
  exact pauliXMat_map_mul_pauliYMat

/-- Pauli product `Y * X = -i Z`. -/
theorem sigmaY_mul_sigmaX : sigmaY * sigmaX = -(Complex.I • sigmaZ) := by
  apply CStarMatrix.ofMatrix.symm.injective
  rw [CStarMatrix.ofMatrix_symm_mul]
  have h := eq_neg_of_add_eq_zero_right
    pauliXMat_map_mul_pauliYMat_add_pauliYMat_mul_pauliXMat_map
  rw [pauliXMat_map_mul_pauliYMat] at h
  exact h

/-- Pauli product `Y * Z = i X`. -/
theorem sigmaY_mul_sigmaZ : sigmaY * sigmaZ = Complex.I • sigmaX := by
  apply CStarMatrix.ofMatrix.symm.injective
  rw [CStarMatrix.ofMatrix_symm_mul]
  exact pauliYMat_mul_pauliZMat_map

/-- Pauli product `Z * Y = -i X`. -/
theorem sigmaZ_mul_sigmaY : sigmaZ * sigmaY = -(Complex.I • sigmaX) := by
  apply CStarMatrix.ofMatrix.symm.injective
  rw [CStarMatrix.ofMatrix_symm_mul]
  have h := eq_neg_of_add_eq_zero_right
    pauliYMat_mul_pauliZMat_map_add_pauliZMat_map_mul_pauliYMat
  rw [pauliYMat_mul_pauliZMat_map] at h
  exact h

/-- Transpose distributes over the Kronecker product `kron`. -/
theorem kron_transpose {m₁ m₂ : Type*} (A : CStarMatrix m₁ m₁ ℂ)
    (B : CStarMatrix m₂ m₂ ℂ) : (kron A B).transpose = kron A.transpose B.transpose := by rfl

/-- Negation on the left tensor factor pulls out of `kron`. -/
theorem kron_neg_left {m₁ m₂ : Type*} (A : CStarMatrix m₁ m₁ ℂ)
    (B : CStarMatrix m₂ m₂ ℂ) : kron (-A) B = -kron A B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp

/-- Negation on the right tensor factor pulls out of `kron`. -/
theorem kron_neg_right {m₁ m₂ : Type*} (A : CStarMatrix m₁ m₁ ℂ)
    (B : CStarMatrix m₂ m₂ ℂ) : kron A (-B) = -kron A B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp

/-- Double negation across both tensor factors cancels in `kron`. -/
theorem kron_neg_neg {m₁ m₂ : Type*} (A : CStarMatrix m₁ m₁ ℂ)
    (B : CStarMatrix m₂ m₂ ℂ) : kron (-A) (-B) = kron A B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp

/-- Kronecker product with zero on the left vanishes. -/
theorem kron_zero_left {m₁ m₂ : Type*} (B : CStarMatrix m₂ m₂ ℂ) :
    kron (0 : CStarMatrix m₁ m₁ ℂ) B = 0 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp

/-- The 9 two-qubit observables of the Mermin–Peres Magic Square:
row 0 `(IZ, ZI, ZZ)`, row 1 `(XI, IX, XX)`, row 2 `(XZ, ZX, YY)`. -/
noncomputable def merminPeresGrid :
    Fin 9 → CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | 0 => kron sigmaI sigmaZ
  | 1 => kron sigmaZ sigmaI
  | 2 => kron sigmaZ sigmaZ
  | 3 => kron sigmaX sigmaI
  | 4 => kron sigmaI sigmaX
  | 5 => kron sigmaX sigmaX
  | 6 => kron sigmaX sigmaZ
  | 7 => kron sigmaZ sigmaX
  | 8 => kron sigmaY sigmaY

/-- Pattern-matching evaluation of `merminPeresGrid`. -/
theorem merminPeresGrid_apply (s : Fin 9) :
    merminPeresGrid s = match s with
      | 0 => kron sigmaI sigmaZ
      | 1 => kron sigmaZ sigmaI
      | 2 => kron sigmaZ sigmaZ
      | 3 => kron sigmaX sigmaI
      | 4 => kron sigmaI sigmaX
      | 5 => kron sigmaX sigmaX
      | 6 => kron sigmaX sigmaZ
      | 7 => kron sigmaZ sigmaX
      | 8 => kron sigmaY sigmaY := by
  fin_cases s <;> rfl

/-- Observable `0` of `merminPeresGrid` (`I ⊗ Z`). -/
@[simp] theorem merminPeresGrid_0 : merminPeresGrid 0 = kron sigmaI sigmaZ := by rfl

/-- Observable `1` of `merminPeresGrid` (`Z ⊗ I`). -/
@[simp] theorem merminPeresGrid_1 : merminPeresGrid 1 = kron sigmaZ sigmaI := by rfl

/-- Observable `2` of `merminPeresGrid` (`Z ⊗ Z`). -/
@[simp] theorem merminPeresGrid_2 : merminPeresGrid 2 = kron sigmaZ sigmaZ := by rfl

/-- Observable `3` of `merminPeresGrid` (`X ⊗ I`). -/
@[simp] theorem merminPeresGrid_3 : merminPeresGrid 3 = kron sigmaX sigmaI := by rfl

/-- Observable `4` of `merminPeresGrid` (`I ⊗ X`). -/
@[simp] theorem merminPeresGrid_4 : merminPeresGrid 4 = kron sigmaI sigmaX := by rfl

/-- Observable `5` of `merminPeresGrid` (`X ⊗ X`). -/
@[simp] theorem merminPeresGrid_5 : merminPeresGrid 5 = kron sigmaX sigmaX := by rfl

/-- Observable `6` of `merminPeresGrid` (`X ⊗ Z`). -/
@[simp] theorem merminPeresGrid_6 : merminPeresGrid 6 = kron sigmaX sigmaZ := by rfl

/-- Observable `7` of `merminPeresGrid` (`Z ⊗ X`). -/
@[simp] theorem merminPeresGrid_7 : merminPeresGrid 7 = kron sigmaZ sigmaX := by rfl

/-- Observable `8` of `merminPeresGrid` (`Y ⊗ Y`). -/
@[simp] theorem merminPeresGrid_8 : merminPeresGrid 8 = kron sigmaY sigmaY := by rfl

/-- Every observable in `merminPeresGrid` is Hermitian (`star O = O`). -/
@[simp] theorem star_merminPeresGrid (s : Fin 9) :
    star (merminPeresGrid s) = merminPeresGrid s := by
  fin_cases s <;> simp

/-- Every observable in `merminPeresGrid` is an involution (`O * O = 1`). -/
@[simp] theorem merminPeresGrid_mul_self (s : Fin 9) :
    merminPeresGrid s * merminPeresGrid s = 1 := by
  fin_cases s <;> simp

/-- Every observable in `merminPeresGrid` is symmetric under transpose (`Oᵀ = O`). -/
@[simp] theorem transpose_merminPeresGrid (s : Fin 9) :
    (merminPeresGrid s).transpose = merminPeresGrid s := by
  fin_cases s <;> simp [kron_transpose, kron_neg_neg]

/-- Observables along any line `x : Fin 6` of the Mermin–Peres grid mutually commute. -/
theorem merminPeresGrid_comm_line (x : Fin 6) (y₁ y₂ : Fin 3) :
    merminPeresGrid (msgLineCells x y₁) * merminPeresGrid (msgLineCells x y₂) =
      merminPeresGrid (msgLineCells x y₂) * merminPeresGrid (msgLineCells x y₁) := by
  fin_cases x
  · fin_cases y₁ <;> fin_cases y₂ <;> simp [msgLineCells, sigmaI_def]
  · fin_cases y₁ <;> fin_cases y₂ <;> simp [msgLineCells, sigmaI_def]
  · fin_cases y₁ <;> fin_cases y₂ <;>
      simp [msgLineCells, sigmaX_mul_sigmaZ, sigmaZ_mul_sigmaX,
        sigmaX_mul_sigmaY, sigmaY_mul_sigmaX, sigmaY_mul_sigmaZ, sigmaZ_mul_sigmaY,
        kron_neg_left, kron_neg_right, smul_neg]
  · fin_cases y₁ <;> fin_cases y₂ <;> simp [msgLineCells, sigmaI_def]
  · fin_cases y₁ <;> fin_cases y₂ <;> simp [msgLineCells, sigmaI_def]
  · fin_cases y₁ <;> fin_cases y₂ <;>
      simp [msgLineCells, sigmaX_mul_sigmaZ, sigmaZ_mul_sigmaX,
        sigmaX_mul_sigmaY, sigmaY_mul_sigmaX, sigmaY_mul_sigmaZ, sigmaZ_mul_sigmaY,
        kron_neg_left, kron_neg_right, smul_neg, neg_smul, smul_smul]

/-- Line product identity: along every line `x : Fin 6`, the product of the three observables
equals `(msgLineSign x : ℂ) • 1`. -/
theorem merminPeresGrid_line_prod (x : Fin 6) :
    merminPeresGrid (msgLineCells x 0) * merminPeresGrid (msgLineCells x 1) *
        merminPeresGrid (msgLineCells x 2) =
      (msgLineSign x : ℂ) • 1 := by
  fin_cases x
  · simp [msgLineCells, msgLineSign_def, sigmaI_def]
  · simp [msgLineCells, msgLineSign_def, sigmaI_def]
  · simp [msgLineCells, msgLineSign_def, sigmaX_mul_sigmaZ, sigmaZ_mul_sigmaX,
      kron_neg_left, smul_neg, neg_smul, smul_smul, Complex.I_mul_I]
  · simp [msgLineCells, msgLineSign_def, sigmaI_def]
  · simp [msgLineCells, msgLineSign_def, sigmaI_def]
  · simp [msgLineCells, msgLineSign_def, sigmaZ_mul_sigmaX, smul_smul, Complex.I_mul_I]

private lemma spinProj_star {n : Type*} [DecidableEq n]
    {O : CStarMatrix n n ℂ} (hO : star O = O) (b : Bool) :
    star ((1 / 2 : ℂ) • (1 + (bitSpin b : ℂ) • O)) =
      (1 / 2 : ℂ) • (1 + (bitSpin b : ℂ) • O) := by
  have h1 : star (1 : CStarMatrix n n ℂ) = 1 := by
    ext i j
    simp [CStarMatrix.star_apply, CStarMatrix.one_apply, eq_comm]
  have h12 : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
  have hbs : star (bitSpin b : ℂ) = (bitSpin b : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  simp only [star_smul, star_add, hO, h1, h12, hbs]

private lemma spinProj_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {O : CStarMatrix n n ℂ} (hO2 : O * O = 1) (b : Bool) :
    ((1 / 2 : ℂ) • (1 + (bitSpin b : ℂ) • O)) *
        ((1 / 2 : ℂ) • (1 + (bitSpin b : ℂ) • O)) =
      (1 / 2 : ℂ) • (1 + (bitSpin b : ℂ) • O) := by
  simp only [CStarMatrix.smul_mul, CStarMatrix.mul_smul, smul_smul, add_mul, mul_add, one_mul,
    mul_one, hO2]
  ext i j
  simp only [CStarMatrix.smul_apply, CStarMatrix.add_apply, CStarMatrix.one_apply, smul_eq_mul]
  cases b <;> simp only [bitSpin_false, bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg] <;>
    ring

private lemma spinProj_comm {n : Type*} [Fintype n] [DecidableEq n]
    {A B : CStarMatrix n n ℂ} (hAB : A * B = B * A) (a b : Bool) :
    ((1 / 2 : ℂ) • (1 + (bitSpin a : ℂ) • A)) *
        ((1 / 2 : ℂ) • (1 + (bitSpin b : ℂ) • B)) =
      ((1 / 2 : ℂ) • (1 + (bitSpin b : ℂ) • B)) *
        ((1 / 2 : ℂ) • (1 + (bitSpin a : ℂ) • A)) := by
  simp only [CStarMatrix.smul_mul, CStarMatrix.mul_smul, add_mul, mul_add, one_mul, mul_one,
    smul_smul, hAB]
  ext i j
  simp only [CStarMatrix.smul_apply, CStarMatrix.add_apply, smul_eq_mul]
  ring

private lemma spinProj_sum {n : Type*} [DecidableEq n]
    (O : CStarMatrix n n ℂ) :
    ∑ b : Bool, (1 / 2 : ℂ) • (1 + (bitSpin b : ℂ) • O) = 1 := by
  rw [Fintype.sum_bool]
  ext i j
  simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply, smul_eq_mul,
    bitSpin_false, bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg]
  ring

private def finThreeBoolEquiv : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun a := (a 0, a 1, a 2)
  invFun t
    | 0 => t.1
    | 1 => t.2.1
    | 2 => t.2.2
  left_inv a := by ext i; fin_cases i <;> rfl
  right_inv t := by rcases t with ⟨b0, b1, b2⟩; rfl

/-- Alice's commuting 3-observable projective measurement `msgAlicePOVM x` along line `x : Fin 6`,
returning `a : Fin 3 → Bool` with effect
`((1 + bitSpin (a 0) • O_{x,0})/2) * ((1 + bitSpin (a 1) • O_{x,1})/2) *
((1 + bitSpin (a 2) • O_{x,2})/2)`. -/
noncomputable def msgAlicePOVM (x : Fin 6) :
    QuantumObservable (Fin 2 × Fin 2) (Fin 3 → Bool) :=
  QuantumObservable.mk
    (fun a ↦
      ((1 / 2 : ℂ) • (1 + (bitSpin (a 0) : ℂ) • merminPeresGrid (msgLineCells x 0))) *
      ((1 / 2 : ℂ) • (1 + (bitSpin (a 1) : ℂ) • merminPeresGrid (msgLineCells x 1))) *
      ((1 / 2 : ℂ) • (1 + (bitSpin (a 2) : ℂ) • merminPeresGrid (msgLineCells x 2))))
    (fun a ↦ by
      let P0 := (1 / 2 : ℂ) • (1 + (bitSpin (a 0) : ℂ) • merminPeresGrid (msgLineCells x 0))
      let P1 := (1 / 2 : ℂ) • (1 + (bitSpin (a 1) : ℂ) • merminPeresGrid (msgLineCells x 1))
      let P2 := (1 / 2 : ℂ) • (1 + (bitSpin (a 2) : ℂ) • merminPeresGrid (msgLineCells x 2))
      have h01 : P0 * P1 = P1 * P0 :=
        spinProj_comm (merminPeresGrid_comm_line x 0 1) (a 0) (a 1)
      have h02 : P0 * P2 = P2 * P0 :=
        spinProj_comm (merminPeresGrid_comm_line x 0 2) (a 0) (a 2)
      have h12 : P1 * P2 = P2 * P1 :=
        spinProj_comm (merminPeresGrid_comm_line x 1 2) (a 1) (a 2)
      have hs0 : star P0 = P0 := spinProj_star (star_merminPeresGrid _) _
      have hs1 : star P1 = P1 := spinProj_star (star_merminPeresGrid _) _
      have hs2 : star P2 = P2 := spinProj_star (star_merminPeresGrid _) _
      have hi0 : P0 * P0 = P0 := spinProj_mul_self (merminPeresGrid_mul_self _) _
      have hi1 : P1 * P1 = P1 := spinProj_mul_self (merminPeresGrid_mul_self _) _
      have hi2 : P2 * P2 = P2 := spinProj_mul_self (merminPeresGrid_mul_self _) _
      have hstar : star (P0 * P1 * P2) = P0 * P1 * P2 := by
        calc star (P0 * P1 * P2) = P2 * (P1 * P0) := by rw [star_mul, star_mul, hs2, hs1, hs0]
          _ = P2 * P1 * P0 := by rw [mul_assoc]
          _ = P1 * P2 * P0 := by rw [h12]
          _ = P1 * (P2 * P0) := by rw [mul_assoc]
          _ = P1 * (P0 * P2) := by rw [h02]
          _ = P1 * P0 * P2 := by rw [← mul_assoc]
          _ = P0 * P1 * P2 := by rw [h01]
      have hidem : (P0 * P1 * P2) * (P0 * P1 * P2) = P0 * P1 * P2 := by
        calc (P0 * P1 * P2) * (P0 * P1 * P2)
            = P0 * P1 * (P2 * P0) * P1 * P2 := by simp only [mul_assoc]
          _ = P0 * P1 * (P0 * P2) * P1 * P2 := by rw [h02]
          _ = P0 * (P1 * P0) * (P2 * P1) * P2 := by simp only [mul_assoc]
          _ = P0 * (P0 * P1) * (P1 * P2) * P2 := by rw [h01, h12]
          _ = (P0 * P0) * (P1 * P1) * (P2 * P2) := by simp only [mul_assoc]
          _ = P0 * P1 * P2 := by rw [hi0, hi1, hi2]
      have hsq : star (P0 * P1 * P2) * (P0 * P1 * P2) = P0 * P1 * P2 := by
        rw [hstar, hidem]
      have hnn : 0 ≤ P0 * P1 * P2 := hsq ▸ star_mul_self_nonneg (P0 * P1 * P2)
      exact hnn)
    (by
      let f0 : Bool → CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
        fun b ↦ (1 / 2 : ℂ) • (1 + (bitSpin b : ℂ) • merminPeresGrid (msgLineCells x 0))
      let f1 : Bool → CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
        fun b ↦ (1 / 2 : ℂ) • (1 + (bitSpin b : ℂ) • merminPeresGrid (msgLineCells x 1))
      let f2 : Bool → CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
        fun b ↦ (1 / 2 : ℂ) • (1 + (bitSpin b : ℂ) • merminPeresGrid (msgLineCells x 2))
      have heq : (∑ a : Fin 3 → Bool, f0 (a 0) * f1 (a 1) * f2 (a 2)) =
          (∑ b0 : Bool, f0 b0) * (∑ b1 : Bool, f1 b1) * (∑ b2 : Bool, f2 b2) := by
        calc (∑ a : Fin 3 → Bool, f0 (a 0) * f1 (a 1) * f2 (a 2))
            = ∑ t : Bool × Bool × Bool, f0 t.1 * f1 t.2.1 * f2 t.2.2 :=
              Fintype.sum_equiv finThreeBoolEquiv _ _ fun a ↦ rfl
          _ = ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, f0 b0 * f1 b1 * f2 b2 := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun b0 _ ↦ Fintype.sum_prod_type _
          _ = ∑ b0 : Bool, ∑ b1 : Bool, (f0 b0 * f1 b1) * ∑ b2 : Bool, f2 b2 := by
              refine Finset.sum_congr rfl fun b0 _ ↦ Finset.sum_congr rfl fun b1 _ ↦ ?_
              rw [← Finset.mul_sum]
          _ = (∑ b0 : Bool, f0 b0) * (∑ b1 : Bool, f1 b1) * (∑ b2 : Bool, f2 b2) := by
              simp_rw [← Finset.sum_mul]
              congr 1
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      change (∑ a : Fin 3 → Bool, f0 (a 0) * f1 (a 1) * f2 (a 2)) = 1
      rw [heq, spinProj_sum, spinProj_sum, spinProj_sum, mul_one, mul_one])

/-- Effect evaluation for `msgAlicePOVM`. -/
@[simp, grind =] theorem msgAlicePOVM_apply (x : Fin 6) (a : Fin 3 → Bool) :
    msgAlicePOVM x a =
      ((1 / 2 : ℂ) • (1 + (bitSpin (a 0) : ℂ) • merminPeresGrid (msgLineCells x 0))) *
      ((1 / 2 : ℂ) • (1 + (bitSpin (a 1) : ℂ) • merminPeresGrid (msgLineCells x 1))) *
      ((1 / 2 : ℂ) • (1 + (bitSpin (a 2) : ℂ) • merminPeresGrid (msgLineCells x 2))) := by rfl

/-- Bob's single-cell projective measurement `msgBobPOVM z` for cell `z : Fin 9`, returning
`b : Bool` with effect `(1 + bitSpin b • O_z) / 2`. -/
noncomputable def msgBobPOVM (z : Fin 9) : QuantumObservable (Fin 2 × Fin 2) Bool :=
  QuantumObservable.mk
    (fun b ↦ (1 / 2 : ℂ) • (1 + (bitSpin b : ℂ) • merminPeresGrid z))
    (fun b ↦ by
      let P := (1 / 2 : ℂ) • (1 + (bitSpin b : ℂ) • merminPeresGrid z)
      have hsq : star P * P = P := by
        rw [spinProj_star (star_merminPeresGrid z) b,
          spinProj_mul_self (merminPeresGrid_mul_self z) b]
      have hnn : 0 ≤ P := hsq ▸ star_mul_self_nonneg P
      exact hnn)
    (by exact spinProj_sum (merminPeresGrid z))

/-- Effect evaluation for `msgBobPOVM`. -/
@[simp, grind =] theorem msgBobPOVM_apply (z : Fin 9) (b : Bool) :
    msgBobPOVM z b = (1 / 2 : ℂ) • (1 + (bitSpin b : ℂ) • merminPeresGrid z) := by rfl

end MerminPeresGrid

/-! ### Repaired Magic Square Game scoring operator -/

section ScoreOperator

/-- The Magic Square Game scoring operator summing strictly over parity-valid Alice triples
`a : Fin 3 → Bool` (`∏ j, bitSpin (a j) = msgLineSign x`) and matching Bob outcomes `b = a y`. -/
noncomputable def msgScoreOperator :
    CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ := by
  classical
  exact (1 / 18 : ℂ) • ∑ x : Fin 6, ∑ a : Fin 3 → Bool,
    if (∏ j : Fin 3, bitSpin (a j)) = msgLineSign x then
      kron (msgAlicePOVM x a) (∑ y : Fin 3, msgBobPOVM (msgLineCells x y) (a y))
    else 0

/-- Definitional unfolding of `msgScoreOperator`. -/
theorem msgScoreOperator_def
    [inst : ∀ x : Fin 6, ∀ a : Fin 3 → Bool,
      Decidable ((∏ j : Fin 3, bitSpin (a j)) = msgLineSign x)] :
    msgScoreOperator = (1 / 18 : ℂ) • ∑ x : Fin 6, ∑ a : Fin 3 → Bool,
      if (∏ j : Fin 3, bitSpin (a j)) = msgLineSign x then
        kron (msgAlicePOVM x a) (∑ y : Fin 3, msgBobPOVM (msgLineCells x y) (a y))
      else 0 := by
  have hdef : msgScoreOperator = (1 / 18 : ℂ) • ∑ x : Fin 6, ∑ a : Fin 3 → Bool,
      @ite _ ((∏ j : Fin 3, bitSpin (a j)) = msgLineSign x) (Classical.propDecidable _)
        (kron (msgAlicePOVM x a) (∑ y : Fin 3, msgBobPOVM (msgLineCells x y) (a y))) 0 := by rfl
  rw [hdef]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  exact congrArg
    (fun d ↦ @ite _ ((∏ j : Fin 3, bitSpin (a j)) = msgLineSign x) d
      (kron (msgAlicePOVM x a) (∑ y : Fin 3, msgBobPOVM (msgLineCells x y) (a y))) 0)
    (Subsingleton.elim (Classical.propDecidable _) (inst x a))

end ScoreOperator

end Papers.arxiv_2505_13537
