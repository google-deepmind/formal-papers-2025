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

public import Papers.arxiv_2505_13537.MsgGrid

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Magic Square Game: Score Operator Closed Form, Quantum Bound, and Depolarized Score

Formalization of the Magic Square Game (MSG) score-operator algebra, optimal quantum strategy,
quantum bound `1`, and 4-qubit depolarized score polynomial from `arXiv:2505.13537v1`
(Sections II.D.3 and V.A), built on `Papers.arxiv_2505_13537.MsgGrid` under standard Lean
axioms.

## Main declarations

1. **Score operator closed form (`msgScoreOperator_closed_form`)**: algebraic reduction of the
   repaired MSG score operator `msgScoreOperator` to `(1 / 36) • ∑ x y, (1 + O_{x,y} ⊗ O_{x,y})`.
2. **Bipartite reindexing and trace pairing** (`reindexObservableₐ`, `reindexObservableₐ_apply`,
   `isDensityMatrix_reindexₐ`, `bipartiteQuantumCorrelation`, `bipartiteQuantumCorrelation_prob`,
   `bipartiteQuantumCorrelation_eq_quantumCorrelation`,
   `isQuantumCorrelation_bipartiteQuantumCorrelation`, `msgAlicePOVM4`, `msgBobPOVM4`,
   `msgFlattenState`, `isDensityMatrix_msgFlattenState`, `gameScore_msgGame_bipartiteCorrelation`,
   `gameScore_msgGame_quantumCorrelation`): equivalence between `(Fin 2 × Fin 2)` and `Fin 4`
   local subsystems and exact score-operator trace pairing `Re Tr(ρ * msgScoreOperator)`.
3. **Optimal strategy, quantum bound, and depolarized score** (`msgQubitPerm`, `msgPermuteState`,
   `trace_eprState_mul_kron`, `msgOptState`, `isDensityMatrix_msgOptState`, `msgOptCorrelation`,
   `gameScore_msgOptCorrelation`, `msg_quantumBound`, `msgDepolarizedState`,
   `isDensityMatrix_msgDepolarizedState`, `msg_depolarized_score`,
   `msg_depolarized_score_expanded`, `msg_depolarized_score_quantumCorrelation`): two EPR pairs
   routed as `(1, 3)` vs. `(2, 4)` achieve `gameScore msgGame msgOptCorrelation = 1` and
   `quantumBound msgGame = 1`, and the 4-qubit depolarized score equals
   `η ^ 4 + (11 / 9) * η ^ 2 * (1 - η ^ 2) + (1 / 2) * (1 - η ^ 2) ^ 2`
   `= (5 / 18) * η ^ 4 + (2 / 9) * η ^ 2 + 1 / 2`.

## Source correspondence

- `main.tex` (`arXiv:2505.13537v1`, Secs. II.D.3 & V.A):
  - MSG scoring operator (Definition II.32, Eq. (12)) and optimal quantum score `1` on two EPR
    pairs (lines 465–491).
  - 4-qubit depolarized MSG score display (`main.tex:900`) and Tables 1 & 3 (lines 895–956, 1373).

## Formalization notes

- In Definition II.32, Eq. (12) (`main.tex:465–474`, `arXiv:2505.13537v1`), the displayed
  summation omits the parity and consistency constraints; here `msgScoreOperator` from
  `Papers.arxiv_2505_13537.MsgGrid` restricts strictly to winning pairs `(a, b)`.
-/

public section

namespace Papers.arxiv_2505_13537

open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder
open QuantumInformation

/-! ### Repaired score operator closed form, quantum bound, and depolarized score -/

section ScoreOperatorAndBounds

private def finThreeBoolEquiv : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun a := (a 0, a 1, a 2)
  invFun t
    | 0 => t.1
    | 1 => t.2.1
    | 2 => t.2.2
  left_inv a := by ext i; fin_cases i <;> rfl
  right_inv t := by rcases t with ⟨b0, b1, b2⟩; rfl

private lemma msgAlicePOVM_parity_expand (x : Fin 6) (a : Fin 3 → Bool)
    (ha : (∏ j : Fin 3, bitSpin (a j)) = msgLineSign x) :
    msgAlicePOVM x a =
      (1 / 4 : ℂ) • (1 + (bitSpin (a 0) : ℂ) • merminPeresGrid (msgLineCells x 0) +
        (bitSpin (a 1) : ℂ) • merminPeresGrid (msgLineCells x 1) +
        (bitSpin (a 2) : ℂ) • merminPeresGrid (msgLineCells x 2)) := by
  let O0 := merminPeresGrid (msgLineCells x 0)
  let O1 := merminPeresGrid (msgLineCells x 1)
  let O2 := merminPeresGrid (msgLineCells x 2)
  let c : ℂ := (msgLineSign x : ℂ)
  have hc2 : c * c = 1 := by
    have hr : msgLineSign x * msgLineSign x = 1 := by
      rcases msgLineSign_eq_one_or_neg_one x with h | h <;> rw [h] <;> norm_num
    dsimp only [c]
    exact_mod_cast hr
  have h00 : O0 * O0 = 1 := merminPeresGrid_mul_self _
  have h11 : O1 * O1 = 1 := merminPeresGrid_mul_self _
  have h22 : O2 * O2 = 1 := merminPeresGrid_mul_self _
  have h012 : O0 * O1 * O2 = c • 1 := merminPeresGrid_line_prod x
  have hc01 : O0 * O1 = O1 * O0 := merminPeresGrid_comm_line x 0 1
  have h12 : O1 * O2 = c • O0 := by
    calc O1 * O2 = (O0 * O0) * (O1 * O2) := by rw [h00, one_mul]
      _ = O0 * (O0 * O1 * O2) := by simp only [mul_assoc]
      _ = O0 * (c • 1) := by rw [h012]
      _ = c • O0 := by rw [CStarMatrix.mul_smul, mul_one]
  have h02 : O0 * O2 = c • O1 := by
    calc O0 * O2 = O0 * (O1 * O1) * O2 := by rw [h11, mul_one]
      _ = O1 * (O0 * O1 * O2) := by
        calc O0 * (O1 * O1) * O2 = (O0 * O1) * O1 * O2 := by simp only [mul_assoc]
          _ = (O1 * O0) * O1 * O2 := by rw [hc01]
          _ = O1 * (O0 * O1 * O2) := by simp only [mul_assoc]
      _ = O1 * (c • 1) := by rw [h012]
      _ = c • O1 := by rw [CStarMatrix.mul_smul, mul_one]
  have h01 : O0 * O1 = c • O2 := by
    calc O0 * O1 = (O0 * O1) * (O2 * O2) := by rw [h22, mul_one]
      _ = (O0 * O1 * O2) * O2 := by simp only [mul_assoc]
      _ = (c • 1) * O2 := by rw [h012]
      _ = c • O2 := by rw [CStarMatrix.smul_mul, one_mul]
  let s0 : ℂ := (bitSpin (a 0) : ℂ)
  let s1 : ℂ := (bitSpin (a 1) : ℂ)
  let s2 : ℂ := (bitSpin (a 2) : ℂ)
  have hs_prod : s0 * s1 * s2 = c := by
    have ha' : bitSpin (a 0) * bitSpin (a 1) * bitSpin (a 2) = msgLineSign x := by
      simpa [Fin.prod_univ_three] using ha
    dsimp only [s0, s1, s2, c]
    exact_mod_cast ha'
  have hsq : ∀ b : Bool, (bitSpin b : ℂ) * (bitSpin b : ℂ) = 1 :=
    fun b ↦ by cases b <;> simp [bitSpin_false, bitSpin_true]
  have hs0sq : s0 * s0 = 1 := hsq (a 0)
  have hs1sq : s1 * s1 = 1 := hsq (a 1)
  have hs2sq : s2 * s2 = 1 := hsq (a 2)
  have hs12 : s1 * s2 = c * s0 := by
    calc s1 * s2 = (s0 * s0) * (s1 * s2) := by rw [hs0sq, one_mul]
      _ = s0 * (s0 * s1 * s2) := by ring
      _ = c * s0 := by rw [hs_prod]; ring
  have hs02 : s0 * s2 = c * s1 := by
    calc s0 * s2 = (s1 * s1) * (s0 * s2) := by rw [hs1sq, one_mul]
      _ = s1 * (s0 * s1 * s2) := by ring
      _ = c * s1 := by rw [hs_prod]; ring
  have hs01 : s0 * s1 = c * s2 := by
    calc s0 * s1 = (s2 * s2) * (s0 * s1) := by rw [hs2sq, one_mul]
      _ = s2 * (s0 * s1 * s2) := by ring
      _ = c * s2 := by rw [hs_prod]; ring
  rw [msgAlicePOVM_apply]
  change ((1 / 2 : ℂ) • (1 + s0 • O0)) * ((1 / 2 : ℂ) • (1 + s1 • O1)) *
      ((1 / 2 : ℂ) • (1 + s2 • O2)) =
    (1 / 4 : ℂ) • (1 + s0 • O0 + s1 • O1 + s2 • O2)
  have hexpand : ((1 + s0 • O0) * (1 + s1 • O1) * (1 + s2 • O2)) =
      1 + s0 • O0 + s1 • O1 + s2 • O2 + (s0 * s1) • (O0 * O1) + (s0 * s2) • (O0 * O2) +
        (s1 * s2) • (O1 * O2) + (s0 * s1 * s2) • (O0 * O1 * O2) := by
    simp only [add_mul, mul_add, one_mul, mul_one, CStarMatrix.smul_mul,
      CStarMatrix.mul_smul, smul_smul, mul_assoc]
    ext i j
    simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul]
    ring
  calc ((1 / 2 : ℂ) • (1 + s0 • O0)) * ((1 / 2 : ℂ) • (1 + s1 • O1)) *
        ((1 / 2 : ℂ) • (1 + s2 • O2))
      = (1 / 8 : ℂ) • ((1 + s0 • O0) * (1 + s1 • O1) * (1 + s2 • O2)) := by
        simp only [CStarMatrix.smul_mul, CStarMatrix.mul_smul, smul_smul]
        norm_num
    _ = (1 / 8 : ℂ) • (1 + s0 • O0 + s1 • O1 + s2 • O2 +
          (s0 * s1) • (O0 * O1) + (s0 * s2) • (O0 * O2) +
          (s1 * s2) • (O1 * O2) + (s0 * s1 * s2) • (O0 * O1 * O2)) := by
        rw [hexpand]
    _ = (1 / 8 : ℂ) • (1 + s0 • O0 + s1 • O1 + s2 • O2 +
          (c * c) • (s2 • O2) + (c * c) • (s1 • O1) +
          (c * c) • (s0 • O0) + (c * c) • (1 : CStarMatrix _ _ ℂ)) := by
        rw [hs_prod, h012, hs01, h01, hs02, h02, hs12, h12]
        ext i j
        simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul]
        ring
    _ = (1 / 4 : ℂ) • (1 + s0 • O0 + s1 • O1 + s2 • O2) := by
        rw [hc2, one_smul]
        ext i j
        simp only [CStarMatrix.smul_apply, CStarMatrix.add_apply, smul_eq_mul]
        ring

private lemma sum_parity_proj_aux (c : ℝ) (hc : c = 1 ∨ c = -1) (y : Fin 3) (b : Bool)
    (O : Fin 3 → CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (∑ a : Fin 3 → Bool,
      if (∏ j : Fin 3, bitSpin (a j)) = c ∧ a y = b then
        (1 / 4 : ℂ) • (1 + (bitSpin (a 0) : ℂ) • O 0 + (bitSpin (a 1) : ℂ) • O 1 +
          (bitSpin (a 2) : ℂ) • O 2)
      else 0) =
      (1 / 2 : ℂ) • (1 + (bitSpin b : ℂ) • O y) := by
  have hcomp : ∀ f : (Fin 3 → Bool) → CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      (∑ a : Fin 3 → Bool, f a) = ∑ t : Bool × Bool × Bool, f (finThreeBoolEquiv.symm t) :=
    fun f ↦ Fintype.sum_equiv finThreeBoolEquiv _ _
      fun a ↦ congrArg f (finThreeBoolEquiv.symm_apply_apply a).symm
  rw [hcomp]
  have h1m1 : ¬ ((1 : ℝ) = -1) := by norm_num
  have hm11 : ¬ ((-1 : ℝ) = 1) := by norm_num
  have hy : y = 0 ∨ y = 1 ∨ y = 2 := by fin_cases y <;> simp
  rcases hc with rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> cases b <;>
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, finThreeBoolEquiv,
        Equiv.coe_fn_symm_mk, Fin.prod_univ_three, Fin.isValue, bitSpin_false, bitSpin_true,
        mul_one, mul_neg, neg_neg, h1m1, hm11, and_self, and_true, and_false, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false, add_zero, zero_add]
      ext ⟨i1, i2⟩ ⟨j1, j2⟩
      simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul, Complex.ofReal_one,
        Complex.ofReal_neg, one_smul, neg_smul, CStarMatrix.neg_apply]
      ring

private lemma sum_msgAlicePOVM_parity_cell (x : Fin 6) (y : Fin 3) (b : Bool) :
    (∑ a : Fin 3 → Bool,
      if (∏ j : Fin 3, bitSpin (a j)) = msgLineSign x ∧ a y = b then
        msgAlicePOVM x a
      else 0) =
      (1 / 2 : ℂ) • (1 + (bitSpin b : ℂ) • merminPeresGrid (msgLineCells x y)) := by
  have hterm : ∀ a : Fin 3 → Bool,
      (if (∏ j : Fin 3, bitSpin (a j)) = msgLineSign x ∧ a y = b then
        msgAlicePOVM x a
      else 0) =
      if (∏ j : Fin 3, bitSpin (a j)) = msgLineSign x ∧ a y = b then
        (1 / 4 : ℂ) • (1 + (bitSpin (a 0) : ℂ) • merminPeresGrid (msgLineCells x 0) +
          (bitSpin (a 1) : ℂ) • merminPeresGrid (msgLineCells x 1) +
          (bitSpin (a 2) : ℂ) • merminPeresGrid (msgLineCells x 2))
      else 0 := by
    intro a
    by_cases ha : (∏ j : Fin 3, bitSpin (a j)) = msgLineSign x ∧ a y = b
    · simp only [ha]
      exact msgAlicePOVM_parity_expand x a ha.1
    · simp only [ha, ↓reduceIte]
  simp_rw [hterm]
  exact sum_parity_proj_aux (msgLineSign x) (msgLineSign_eq_one_or_neg_one x) y b
    (fun j ↦ merminPeresGrid (msgLineCells x j))

/-- Closed-form algebraic identity for the repaired Magic Square Game score operator:
`msgScoreOperator = (1 / 36) • ∑ x, ∑ y, (1 + O_{x,y} ⊗ O_{x,y})`. -/
theorem msgScoreOperator_closed_form :
    msgScoreOperator =
      (1 / 36 : ℂ) • ∑ x : Fin 6, ∑ y : Fin 3,
        (1 + kron (merminPeresGrid (msgLineCells x y)) (merminPeresGrid (msgLineCells x y))) := by
  classical
  rw [msgScoreOperator_def]
  have hline : ∀ x : Fin 6,
      (∑ a : Fin 3 → Bool,
        if (∏ j : Fin 3, bitSpin (a j)) = msgLineSign x then
          kron (msgAlicePOVM x a) (∑ y : Fin 3, msgBobPOVM (msgLineCells x y) (a y))
        else 0) =
      ∑ y : Fin 3, (1 / 2 : ℂ) •
        (1 + kron (merminPeresGrid (msgLineCells x y)) (merminPeresGrid (msgLineCells x y))) := by
    intro x
    have hkron : ∀ a : Fin 3 → Bool,
        (if (∏ j : Fin 3, bitSpin (a j)) = msgLineSign x then
          kron (msgAlicePOVM x a) (∑ y : Fin 3, msgBobPOVM (msgLineCells x y) (a y))
        else 0) =
        ∑ y : Fin 3, if (∏ j : Fin 3, bitSpin (a j)) = msgLineSign x then
          kron (msgAlicePOVM x a) (msgBobPOVM (msgLineCells x y) (a y))
        else 0 := by
      intro a
      by_cases ha : (∏ j : Fin 3, bitSpin (a j)) = msgLineSign x
      · simp [ha, kron_sum_right]
      · simp [ha]
    simp_rw [hkron]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hsplit : (∑ a : Fin 3 → Bool,
        if (∏ j : Fin 3, bitSpin (a j)) = msgLineSign x then
          kron (msgAlicePOVM x a) (msgBobPOVM (msgLineCells x y) (a y))
        else 0) =
        ∑ b : Bool, kron
          (∑ a : Fin 3 → Bool,
            if (∏ j : Fin 3, bitSpin (a j)) = msgLineSign x ∧ a y = b then
              msgAlicePOVM x a
            else 0)
          (msgBobPOVM (msgLineCells x y) b) := by
      simp_rw [kron_sum_left]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Fintype.sum_bool]
      by_cases hp : (∏ j : Fin 3, bitSpin (a j)) = msgLineSign x
      · cases a y <;> simp [hp, kron_zero_left]
      · simp [hp, kron_zero_left]
    rw [hsplit]
    simp_rw [sum_msgAlicePOVM_parity_cell x y, msgBobPOVM_apply, Fintype.sum_bool, bitSpin_false,
      bitSpin_true]
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [kron_apply, CStarMatrix.smul_apply, CStarMatrix.add_apply, CStarMatrix.one_apply,
      smul_eq_mul]
    split_ifs <;> simp_all <;> ring
  simp_rw [hline, ← Finset.smul_sum, smul_smul]
  norm_num

/-- Reindex a `QuantumObservable` along an equivalence of Hilbert-space basis indices via
`CStarMatrix.reindexₐ`. -/
noncomputable def reindexObservableₐ {m n Ω : Type*} [Fintype m] [Fintype n] [Fintype Ω]
    [DecidableEq m] [DecidableEq n] (e : m ≃ n) (M : QuantumObservable m Ω) :
    QuantumObservable n Ω :=
  QuantumObservable.mk
    (fun ω ↦ CStarMatrix.reindexₐ ℂ ℂ e (M ω))
    (fun ω ↦ by
      obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (M.nonneg ω)
      have hmap : CStarMatrix.reindexₐ ℂ ℂ e (M ω) =
          star (CStarMatrix.reindexₐ ℂ ℂ e R) * (CStarMatrix.reindexₐ ℂ ℂ e R) := by
        rw [← map_star, ← map_mul, ← hR]
      exact hmap ▸ star_mul_self_nonneg _)
    (by
      rw [← map_sum, M.sum_eq_one, map_one])

/-- Pointwise effect evaluation for `reindexObservableₐ`. -/
@[simp] theorem reindexObservableₐ_apply {m n Ω : Type*} [Fintype m] [Fintype n] [Fintype Ω]
    [DecidableEq m] [DecidableEq n] (e : m ≃ n) (M : QuantumObservable m Ω) (ω : Ω) :
    reindexObservableₐ e M ω = CStarMatrix.reindexₐ ℂ ℂ e (M ω) := by rfl

private lemma trace_reindexₐ {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (X : CStarMatrix m m ℂ) : CStarMatrix.trace (CStarMatrix.reindexₐ ℂ ℂ e X) =
      CStarMatrix.trace X := by
  change ∑ i : n, X (e.symm i) (e.symm i) = ∑ j : m, X j j
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

/-- Index reindexing preserves `CStarMatrix.IsDensityMatrix`. -/
theorem isDensityMatrix_reindexₐ {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    {ρ : CStarMatrix m m ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    CStarMatrix.IsDensityMatrix (CStarMatrix.reindexₐ ℂ ℂ e ρ) := by
  rw [CStarMatrix.isDensityMatrix_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
    have hmap : CStarMatrix.reindexₐ ℂ ℂ e ρ =
        star (CStarMatrix.reindexₐ ℂ ℂ e R) * (CStarMatrix.reindexₐ ℂ ℂ e R) := by
      rw [← map_star, ← map_mul, ← hR]
    exact hmap ▸ star_mul_self_nonneg _
  · rw [trace_reindexₐ, hρ.trace_eq_one]

private lemma reindexₐ_prodCongr_kron {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype n₁] [Fintype n₂] (e₁ : m₁ ≃ n₁) (e₂ : m₂ ≃ n₂)
    (A : CStarMatrix m₁ m₁ ℂ) (B : CStarMatrix m₂ m₂ ℂ) :
    CStarMatrix.reindexₐ ℂ ℂ (Equiv.prodCongr e₁ e₂) (kron A B) =
      kron (CStarMatrix.reindexₐ ℂ ℂ e₁ A) (CStarMatrix.reindexₐ ℂ ℂ e₂ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rfl

/-- Born-rule correlation `P(a, b | x, y) = Tr(ρ (M_{a|x} ⊗ N_{b|y}))` on arbitrary finite
bipartite subsystem index types `nA, nB`. -/
noncomputable def bipartiteQuantumCorrelation {X Y A B nA nB : Type*} [Fintype A] [Fintype B]
    [Fintype nA] [Fintype nB] [DecidableEq nA] [DecidableEq nB]
    (ρ : CStarMatrix (nA × nB) (nA × nB) ℂ) (hρ : CStarMatrix.IsDensityMatrix ρ)
    (M : X → QuantumObservable nA A) (N : Y → QuantumObservable nB B) :
    Correlation X Y A B where
  prob x y a b := (CStarMatrix.trace (ρ * kron (M x a) (N y b))).re
  nonneg x y a b := by
    have hnn := CStarMatrix.trace_mul_nonneg hρ.nonneg
      (kron_nonneg ((M x).nonneg a) ((N y).nonneg b))
    exact (Complex.nonneg_iff.mp hnn).1
  sum_eq_one x y := by
    have hre : ∀ a b,
        ((CStarMatrix.trace (ρ * kron (M x a) (N y b))).re : ℂ) =
          CStarMatrix.trace (ρ * kron (M x a) (N y b)) := by
      intro a b
      have hnn := CStarMatrix.trace_mul_nonneg hρ.nonneg
        (kron_nonneg ((M x).nonneg a) ((N y).nonneg b))
      exact Complex.ext rfl (by simp [(Complex.nonneg_iff.mp hnn).2])
    have hsumC :
        ((∑ a : A, ∑ b : B, (CStarMatrix.trace (ρ * kron (M x a) (N y b))).re : ℝ) : ℂ) = 1 := by
      push_cast
      simp_rw [hre, ← CStarMatrix.trace_sum, ← Finset.mul_sum, ← kron_sum_right,
        (N y).sum_eq_one, ← kron_sum_left, (M x).sum_eq_one, kron_one_one, mul_one,
        hρ.trace_eq_one]
    exact Complex.ofReal_inj.mp hsumC

/-- Evaluation of `bipartiteQuantumCorrelation`. -/
@[simp, grind =] theorem bipartiteQuantumCorrelation_prob {X Y A B nA nB : Type*} [Fintype A]
    [Fintype B] [Fintype nA] [Fintype nB] [DecidableEq nA] [DecidableEq nB]
    (ρ : CStarMatrix (nA × nB) (nA × nB) ℂ) (hρ : CStarMatrix.IsDensityMatrix ρ)
    (M : X → QuantumObservable nA A) (N : Y → QuantumObservable nB B) (x : X) (y : Y)
    (a : A) (b : B) :
    (bipartiteQuantumCorrelation ρ hρ M N).prob x y a b =
      (CStarMatrix.trace (ρ * kron (M x a) (N y b))).re := by rfl

/-- Reindexing subsystems equates `bipartiteQuantumCorrelation` with `quantumCorrelation`. -/
theorem bipartiteQuantumCorrelation_eq_quantumCorrelation {X Y A B nA nB : Type*} [Fintype A]
    [Fintype B] [Fintype nA] [Fintype nB] [DecidableEq nA] [DecidableEq nB]
    {dA dB : ℕ} (eA : nA ≃ Fin dA) (eB : nB ≃ Fin dB)
    (ρ : CStarMatrix (nA × nB) (nA × nB) ℂ) (hρ : CStarMatrix.IsDensityMatrix ρ)
    (M : X → QuantumObservable nA A) (N : Y → QuantumObservable nB B) :
    bipartiteQuantumCorrelation ρ hρ M N =
      quantumCorrelation (CStarMatrix.reindexₐ ℂ ℂ (Equiv.prodCongr eA eB) ρ)
        (isDensityMatrix_reindexₐ _ hρ) (fun x ↦ reindexObservableₐ eA (M x))
        (fun y ↦ reindexObservableₐ eB (N y)) := by
  ext x y a b
  rw [bipartiteQuantumCorrelation_prob, quantumCorrelation_prob]
  simp only [reindexObservableₐ_apply, ← reindexₐ_prodCongr_kron, ← map_mul, trace_reindexₐ]

/-- Any `bipartiteQuantumCorrelation` is quantum-realizable (`IsQuantumCorrelation`). -/
theorem isQuantumCorrelation_bipartiteQuantumCorrelation {X Y A B nA nB : Type*} [Fintype A]
    [Fintype B] [Fintype nA] [Fintype nB] [DecidableEq nA] [DecidableEq nB]
    (ρ : CStarMatrix (nA × nB) (nA × nB) ℂ) (hρ : CStarMatrix.IsDensityMatrix ρ)
    (M : X → QuantumObservable nA A) (N : Y → QuantumObservable nB B) :
    IsQuantumCorrelation (bipartiteQuantumCorrelation ρ hρ M N) := by
  refine ⟨Fintype.card nA, Fintype.card nB,
    CStarMatrix.reindexₐ ℂ ℂ (Equiv.prodCongr (Fintype.equivFin nA) (Fintype.equivFin nB)) ρ,
    isDensityMatrix_reindexₐ _ hρ, fun x ↦ reindexObservableₐ (Fintype.equivFin nA) (M x),
    fun y ↦ reindexObservableₐ (Fintype.equivFin nB) (N y),
    bipartiteQuantumCorrelation_eq_quantumCorrelation _ _ ρ hρ M N⟩

/-- Alice's Magic Square Game POVM reindexed onto `Fin 4`. -/
@[expose] noncomputable def msgAlicePOVM4 : Fin 6 → QuantumObservable (Fin 4) (Fin 3 → Bool) :=
  fun x ↦ reindexObservableₐ finProdFinEquiv (msgAlicePOVM x)

/-- Bob's Magic Square Game POVM reindexed onto `Fin 4`. -/
@[expose] noncomputable def msgBobPOVM4 : Fin 9 → QuantumObservable (Fin 4) Bool :=
  fun z ↦ reindexObservableₐ finProdFinEquiv (msgBobPOVM z)

/-- Reindexing a two-qubit bipartite state on `(Fin 2 × Fin 2) × (Fin 2 × Fin 2)` to
`Fin 4 × Fin 4`. -/
@[expose] noncomputable def msgFlattenState :
    CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ ≃⋆ₐ[ℂ]
    CStarMatrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  CStarMatrix.reindexₐ ℂ ℂ
    (Equiv.prodCongr (finProdFinEquiv (m := 2) (n := 2)) (finProdFinEquiv (m := 2) (n := 2)))

/-- `msgFlattenState` preserves `CStarMatrix.IsDensityMatrix`. -/
theorem isDensityMatrix_msgFlattenState
    {ρ : CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ) :
    CStarMatrix.IsDensityMatrix (msgFlattenState ρ) :=
  isDensityMatrix_reindexₐ
    (Equiv.prodCongr (finProdFinEquiv (m := 2) (n := 2)) (finProdFinEquiv (m := 2) (n := 2))) hρ

/-- Exact score-operator formula for `msgGame` played with `msgAlicePOVM` and `msgBobPOVM` on any
4-qubit density matrix `ρ`. -/
theorem gameScore_msgGame_bipartiteCorrelation
    {ρ : CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ) :
    gameScore msgGame (bipartiteQuantumCorrelation ρ hρ msgAlicePOVM msgBobPOVM) =
      (CStarMatrix.trace (ρ * msgScoreOperator)).re := by
  classical
  rw [gameScore_def]
  have hpi : ∀ x : Fin 6, ∀ z : Fin 9,
      msgGame.pi x z * (∑ a : Fin 3 → Bool, ∑ b : Bool,
        if msgGame.win x z a b then
          (bipartiteQuantumCorrelation ρ hρ msgAlicePOVM msgBobPOVM).prob x z a b
        else 0) =
      if ∃ y : Fin 3, msgLineCells x y = z then
        (1 / 18 : ℝ) * ∑ a : Fin 3 → Bool, ∑ b : Bool,
          if msgGame.win x z a b then
            (bipartiteQuantumCorrelation ρ hρ msgAlicePOVM msgBobPOVM).prob x z a b
          else 0
      else 0 := by
    intro x z
    rw [msgGame_pi_apply]
    split_ifs <;> ring
  simp_rw [hpi]
  have hcells : ∀ x : Fin 6,
      (∑ z : Fin 9, if ∃ y : Fin 3, msgLineCells x y = z then
        (1 / 18 : ℝ) * ∑ a : Fin 3 → Bool, ∑ b : Bool,
          if msgGame.win x z a b then
            (bipartiteQuantumCorrelation ρ hρ msgAlicePOVM msgBobPOVM).prob x z a b
          else 0
      else 0) =
      ∑ y : Fin 3, (1 / 18 : ℝ) * ∑ a : Fin 3 → Bool, ∑ b : Bool,
        if msgGame.win x (msgLineCells x y) a b then
          (bipartiteQuantumCorrelation ρ hρ msgAlicePOVM msgBobPOVM).prob x
            (msgLineCells x y) a b
        else 0 := fun x ↦ sum_msgLineCells x _
  simp_rw [hcells]
  have hline : ∀ x : Fin 6,
      (∑ y : Fin 3, (1 / 18 : ℝ) * ∑ a : Fin 3 → Bool, ∑ b : Bool,
        if msgGame.win x (msgLineCells x y) a b then
          (bipartiteQuantumCorrelation ρ hρ msgAlicePOVM msgBobPOVM).prob x
            (msgLineCells x y) a b
        else 0) =
      (1 / 18 : ℝ) * ∑ a : Fin 3 → Bool,
        if (∏ j : Fin 3, bitSpin (a j)) = msgLineSign x then
          (CStarMatrix.trace (ρ * kron (msgAlicePOVM x a)
            (∑ y : Fin 3, msgBobPOVM (msgLineCells x y) (a y)))).re
        else 0 := by
    intro x
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    have hinner : ∀ a : Fin 3 → Bool,
        (∑ y : Fin 3, ∑ b : Bool,
          if msgGame.win x (msgLineCells x y) a b then
            (bipartiteQuantumCorrelation ρ hρ msgAlicePOVM msgBobPOVM).prob x
              (msgLineCells x y) a b
          else 0) =
        if (∏ j : Fin 3, bitSpin (a j)) = msgLineSign x then
          (CStarMatrix.trace (ρ * kron (msgAlicePOVM x a)
            (∑ y : Fin 3, msgBobPOVM (msgLineCells x y) (a y)))).re
        else 0 := by
      intro a
      have hb : ∀ y : Fin 3,
          (∑ b : Bool,
            if msgGame.win x (msgLineCells x y) a b then
              (bipartiteQuantumCorrelation ρ hρ msgAlicePOVM msgBobPOVM).prob x
                (msgLineCells x y) a b
            else 0) =
          if (∏ j : Fin 3, bitSpin (a j)) = msgLineSign x then
            (CStarMatrix.trace
              (ρ * kron (msgAlicePOVM x a) (msgBobPOVM (msgLineCells x y) (a y)))).re
          else 0 := by
        intro y
        rw [Fintype.sum_bool]
        have hcon : ∀ b : Bool,
            (msgGame.win x (msgLineCells x y) a b = true) ↔
              ((∏ j : Fin 3, bitSpin (a j)) = msgLineSign x ∧ a y = b) := by
          intro b
          rw [msgGame_win_iff]
          constructor
          · rintro ⟨hp, y', hy', hab⟩
            exact ⟨hp, (msgLineCells_injective x hy') ▸ hab⟩
          · rintro ⟨hp, hab⟩
            exact ⟨hp, y, rfl, hab⟩
        by_cases hp : (∏ j : Fin 3, bitSpin (a j)) = msgLineSign x
        · cases hay : a y
          · have hwf : msgGame.win x (msgLineCells x y) a false = true :=
              (hcon false).mpr ⟨hp, hay⟩
            have hwt : msgGame.win x (msgLineCells x y) a true ≠ true :=
              fun h ↦ Bool.false_ne_true (hay.symm.trans ((hcon true).mp h).2)
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hwt),
              ite_eq_left_iff.mpr (fun h ↦ absurd hwf h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
              zero_add, bipartiteQuantumCorrelation_prob]
          · have hwf : msgGame.win x (msgLineCells x y) a false ≠ true :=
              fun h ↦ Bool.false_ne_true (((hcon false).mp h).2.symm.trans hay)
            have hwt : msgGame.win x (msgLineCells x y) a true = true :=
              (hcon true).mpr ⟨hp, hay⟩
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hwt h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hwf),
              ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
              add_zero, bipartiteQuantumCorrelation_prob]
        · have hwf : msgGame.win x (msgLineCells x y) a false ≠ true :=
            fun h ↦ hp ((hcon false).mp h).1
          have hwt : msgGame.win x (msgLineCells x y) a true ≠ true :=
            fun h ↦ hp ((hcon true).mp h).1
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hwt),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hwf),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hp), add_zero]
      simp_rw [hb]
      by_cases hp : (∏ j : Fin 3, bitSpin (a j)) = msgLineSign x
      · simp only [hp, ↓reduceIte, kron_sum_right, Finset.mul_sum, CStarMatrix.trace_sum,
          Complex.re_sum]
      · simp [hp]
    exact Finset.sum_congr rfl fun a _ ↦ hinner a
  simp_rw [hline]
  have hre : (CStarMatrix.trace (ρ * msgScoreOperator)).re =
      (∑ x : Fin 6, (1 / 18 : ℝ) * ∑ a : Fin 3 → Bool,
        if (∏ j : Fin 3, bitSpin (a j)) = msgLineSign x then
          (CStarMatrix.trace (ρ * kron (msgAlicePOVM x a)
            (∑ y : Fin 3, msgBobPOVM (msgLineCells x y) (a y)))).re
        else 0) := by
    have hc18 : (1 / 18 : ℂ) = ((1 / 18 : ℝ) : ℂ) := by norm_num
    rw [msgScoreOperator_def, CStarMatrix.mul_smul, CStarMatrix.trace_smul, smul_eq_mul,
      Finset.mul_sum, CStarMatrix.trace_sum, hc18, Complex.re_ofReal_mul, Complex.re_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    rw [Finset.mul_sum, CStarMatrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : (∏ j : Fin 3, bitSpin (a j)) = msgLineSign x
    · simp [ha]
    · simp [ha]
  exact hre.symm

/-- Exact score-operator formula using `NonLocalGames.quantumCorrelation` on `Fin 4 × Fin 4`. -/
theorem gameScore_msgGame_quantumCorrelation
    {ρ : CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ) :
    gameScore msgGame (quantumCorrelation (msgFlattenState ρ) (isDensityMatrix_msgFlattenState hρ)
        msgAlicePOVM4 msgBobPOVM4) =
      (CStarMatrix.trace (ρ * msgScoreOperator)).re := by
  have heq := bipartiteQuantumCorrelation_eq_quantumCorrelation
    (finProdFinEquiv (m := 2) (n := 2)) (finProdFinEquiv (m := 2) (n := 2))
    ρ hρ msgAlicePOVM msgBobPOVM
  change bipartiteQuantumCorrelation ρ hρ msgAlicePOVM msgBobPOVM =
    quantumCorrelation (msgFlattenState ρ) (isDensityMatrix_msgFlattenState hρ)
      msgAlicePOVM4 msgBobPOVM4 at heq
  rw [← heq]
  exact gameScore_msgGame_bipartiteCorrelation hρ

/-- Qubit permutation swapping qubits 2 and 3: `((a₁, b₁), (a₂, b₂)) ↔ ((a₁, a₂), (b₁, b₂))`,
routing two EPR pairs `(1,2) ⊗ (3,4)` so Alice holds `(1,3)` and Bob holds `(2,4)`. -/
@[expose] def msgQubitPerm :
    (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) × (Fin 2 × Fin 2) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Star-algebra equivalence permuting qubits `(a₁, b₁, a₂, b₂) ↔ (a₁, a₂, b₁, b₂)`. -/
@[expose] noncomputable def msgPermuteState :
    CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ ≃⋆ₐ[ℂ]
    CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  CStarMatrix.reindexₐ ℂ ℂ msgQubitPerm

private lemma trace_msgPermuteState_mul_kron
    (ρ : CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ)
    (P1 P2 Q1 Q2 : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    CStarMatrix.trace (msgPermuteState ρ * kron (kron P1 P2) (kron Q1 Q2)) =
      CStarMatrix.trace (ρ * kron (kron P1 Q1) (kron P2 Q2)) := by
  have hperm : msgPermuteState (kron (kron P1 Q1) (kron P2 Q2)) =
      kron (kron P1 P2) (kron Q1 Q2) := by
    ext ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩
    change (kron (kron P1 Q1) (kron P2 Q2))
        ((msgQubitPerm.symm ((a1, a2), (b1, b2))))
        ((msgQubitPerm.symm ((c1, c2), (d1, d2)))) =
      (kron (kron P1 P2) (kron Q1 Q2)) ((a1, a2), (b1, b2)) ((c1, c2), (d1, d2))
    simp only [msgQubitPerm, Equiv.coe_fn_symm_mk, kron_apply]
    ring
  rw [← hperm, ← map_mul]
  exact trace_reindexₐ msgQubitPerm _

/-- Expectation identity for `eprState` on a tensor-product observable:
`Tr(eprState * (P ⊗ Q)) = (1 / 2) * Tr(P * Qᵀ)`. -/
theorem trace_eprState_mul_kron (P Q : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    CStarMatrix.trace (eprState * kron P Q) =
      (1 / 2 : ℂ) * CStarMatrix.trace (P * Q.transpose) := by
  simp only [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
    CStarMatrix.ofMatrix_symm_mul, Matrix.mul_apply, CStarMatrix.ofMatrix_symm_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, eprState_apply, kron_apply,
    CStarMatrix.transpose_apply]
  norm_num
  ring

private lemma trace_maximallyMixed_mul_kron (P Q : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    CStarMatrix.trace (maximallyMixed (Fin 2 × Fin 2) * kron P Q) =
      (1 / 4 : ℂ) * CStarMatrix.trace P * CStarMatrix.trace Q := by
  have hmix : maximallyMixed (Fin 2 × Fin 2) = (1 / 4 : ℂ) • 1 := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [maximallyMixed_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply, smul_eq_mul,
      Fintype.card_prod, Fintype.card_fin]
    split_ifs <;> norm_num
  rw [hmix, CStarMatrix.smul_mul, one_mul, CStarMatrix.trace_smul, trace_kron, smul_eq_mul]
  ring

private lemma trace_msgScoreOperator_of_kron
    (ρ1 ρ2 : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (h1 : CStarMatrix.trace ρ1 = 1) (h2 : CStarMatrix.trace ρ2 = 1) :
    CStarMatrix.trace (msgPermuteState (kron ρ1 ρ2) * msgScoreOperator) =
      (1 / 36 : ℂ) * (18 + 2 * ∑ z : Fin 9,
        CStarMatrix.trace (msgPermuteState (kron ρ1 ρ2) *
          kron (merminPeresGrid z) (merminPeresGrid z))) := by
  rw [msgScoreOperator_closed_form, CStarMatrix.mul_smul, CStarMatrix.trace_smul, smul_eq_mul]
  congr 1
  have htr : CStarMatrix.trace (msgPermuteState (kron ρ1 ρ2)) = 1 := by
    rw [msgPermuteState, trace_reindexₐ, trace_kron, h1, h2, mul_one]
  simp only [Finset.mul_sum, CStarMatrix.trace_sum, mul_add, CStarMatrix.trace_add, mul_one,
    htr, Finset.sum_add_distrib]
  have h18 : (∑ _x : Fin 6, ∑ _y : Fin 3, (1 : ℂ)) = 18 := by norm_num
  have hsum9 : (∑ x : Fin 6, ∑ y : Fin 3,
      CStarMatrix.trace (msgPermuteState (kron ρ1 ρ2) *
        kron (merminPeresGrid (msgLineCells x y))
          (merminPeresGrid (msgLineCells x y)))) =
      2 * ∑ z : Fin 9,
        CStarMatrix.trace (msgPermuteState (kron ρ1 ρ2) *
          kron (merminPeresGrid z) (merminPeresGrid z)) := by
    rw [sum_msgLineCells_prod (fun z ↦ CStarMatrix.trace (msgPermuteState (kron ρ1 ρ2) *
      kron (merminPeresGrid z) (merminPeresGrid z)))]
    ring
  rw [h18, hsum9, Finset.mul_sum]

private lemma sum_fin_nine {α : Type*} [AddCommMonoid α] (f : Fin 9 → α) :
    (∑ z : Fin 9, f z) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.sum_univ_zero, add_zero]
  abel

private lemma trace_msgPermuteState_kron_grid
    (ρ1 ρ2 : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (∑ z : Fin 9,
      CStarMatrix.trace (msgPermuteState (kron ρ1 ρ2) *
        kron (merminPeresGrid z) (merminPeresGrid z))) =
      CStarMatrix.trace (ρ1 * kron sigmaI sigmaI) * CStarMatrix.trace (ρ2 * kron sigmaZ sigmaZ) +
      CStarMatrix.trace (ρ1 * kron sigmaZ sigmaZ) * CStarMatrix.trace (ρ2 * kron sigmaI sigmaI) +
      CStarMatrix.trace (ρ1 * kron sigmaZ sigmaZ) * CStarMatrix.trace (ρ2 * kron sigmaZ sigmaZ) +
      CStarMatrix.trace (ρ1 * kron sigmaX sigmaX) * CStarMatrix.trace (ρ2 * kron sigmaI sigmaI) +
      CStarMatrix.trace (ρ1 * kron sigmaI sigmaI) * CStarMatrix.trace (ρ2 * kron sigmaX sigmaX) +
      CStarMatrix.trace (ρ1 * kron sigmaX sigmaX) * CStarMatrix.trace (ρ2 * kron sigmaX sigmaX) +
      CStarMatrix.trace (ρ1 * kron sigmaX sigmaX) * CStarMatrix.trace (ρ2 * kron sigmaZ sigmaZ) +
      CStarMatrix.trace (ρ1 * kron sigmaZ sigmaZ) * CStarMatrix.trace (ρ2 * kron sigmaX sigmaX) +
      CStarMatrix.trace (ρ1 * kron sigmaY sigmaY) *
        CStarMatrix.trace (ρ2 * kron sigmaY sigmaY) := by
  have hterm : ∀ P Q : CStarMatrix (Fin 2) (Fin 2) ℂ,
      CStarMatrix.trace (msgPermuteState (kron ρ1 ρ2) * kron (kron P Q) (kron P Q)) =
        CStarMatrix.trace (ρ1 * kron P P) * CStarMatrix.trace (ρ2 * kron Q Q) := by
    intro P Q
    rw [trace_msgPermuteState_mul_kron, kron_mul_kron, trace_kron]
  rw [sum_fin_nine]
  simp only [merminPeresGrid_0, merminPeresGrid_1, merminPeresGrid_2, merminPeresGrid_3,
    merminPeresGrid_4, merminPeresGrid_5, merminPeresGrid_6, merminPeresGrid_7, merminPeresGrid_8,
    hterm]

private lemma trace_msgScoreOperator_ideal :
    CStarMatrix.trace (msgPermuteState (kron eprState eprState) * msgScoreOperator) = 1 := by
  rw [trace_msgScoreOperator_of_kron eprState eprState
    isDensityMatrix_eprState.trace_eq_one isDensityMatrix_eprState.trace_eq_one,
    trace_msgPermuteState_kron_grid]
  simp only [trace_eprState_mul_kron, sigmaI_transpose, sigmaX_transpose, sigmaZ_transpose,
    sigmaY_transpose, sigmaI_mul_self, sigmaX_mul_self, sigmaZ_mul_self, mul_neg,
    sigmaY_mul_self, CStarMatrix.trace_one, CStarMatrix.trace_neg, Fintype.card_fin]
  norm_num

private lemma trace_msgScoreOperator_epr_mix :
    CStarMatrix.trace
      (msgPermuteState (kron eprState (maximallyMixed (Fin 2 × Fin 2))) * msgScoreOperator) =
      11 / 18 := by
  rw [trace_msgScoreOperator_of_kron eprState (maximallyMixed (Fin 2 × Fin 2))
    isDensityMatrix_eprState.trace_eq_one (isDensityMatrix_maximallyMixed _).trace_eq_one,
    trace_msgPermuteState_kron_grid]
  simp only [trace_eprState_mul_kron, trace_maximallyMixed_mul_kron, sigmaI_transpose,
    sigmaX_transpose, sigmaZ_transpose, sigmaY_transpose, sigmaI_mul_self, sigmaX_mul_self,
    sigmaZ_mul_self, mul_neg, sigmaY_mul_self, CStarMatrix.trace_one, CStarMatrix.trace_neg,
    trace_sigmaI, trace_sigmaX, trace_sigmaY, trace_sigmaZ, Fintype.card_fin]
  norm_num

private lemma trace_msgScoreOperator_mix_epr :
    CStarMatrix.trace
      (msgPermuteState (kron (maximallyMixed (Fin 2 × Fin 2)) eprState) * msgScoreOperator) =
      11 / 18 := by
  rw [trace_msgScoreOperator_of_kron (maximallyMixed (Fin 2 × Fin 2)) eprState
    (isDensityMatrix_maximallyMixed _).trace_eq_one isDensityMatrix_eprState.trace_eq_one,
    trace_msgPermuteState_kron_grid]
  simp only [trace_eprState_mul_kron, trace_maximallyMixed_mul_kron, sigmaI_transpose,
    sigmaX_transpose, sigmaZ_transpose, sigmaY_transpose, sigmaI_mul_self, sigmaX_mul_self,
    sigmaZ_mul_self, mul_neg, sigmaY_mul_self, CStarMatrix.trace_one, CStarMatrix.trace_neg,
    trace_sigmaI, trace_sigmaX, trace_sigmaY, trace_sigmaZ, Fintype.card_fin]
  norm_num

private lemma trace_msgScoreOperator_mix_mix :
    CStarMatrix.trace
      (msgPermuteState (kron (maximallyMixed (Fin 2 × Fin 2)) (maximallyMixed (Fin 2 × Fin 2))) *
        msgScoreOperator) = 1 / 2 := by
  rw [trace_msgScoreOperator_of_kron (maximallyMixed (Fin 2 × Fin 2))
    (maximallyMixed (Fin 2 × Fin 2)) (isDensityMatrix_maximallyMixed _).trace_eq_one
    (isDensityMatrix_maximallyMixed _).trace_eq_one, trace_msgPermuteState_kron_grid]
  simp only [trace_maximallyMixed_mul_kron, trace_sigmaI, trace_sigmaX, trace_sigmaY,
    trace_sigmaZ]
  norm_num

/-- Optimal 4-qubit state for the Magic Square Game: two EPR pairs permuted so Alice holds
qubits `(1, 3)` and Bob holds qubits `(2, 4)`. -/
noncomputable def msgOptState :
    CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  msgPermuteState (kron eprState eprState)

/-- Definitional unfolding of `msgOptState`. -/
theorem msgOptState_def : msgOptState = msgPermuteState (kron eprState eprState) := by rfl

/-- `msgOptState` is a valid density matrix. -/
theorem isDensityMatrix_msgOptState : CStarMatrix.IsDensityMatrix msgOptState :=
  isDensityMatrix_reindexₐ msgQubitPerm
    (isDensityMatrix_kron isDensityMatrix_eprState isDensityMatrix_eprState)

/-- Optimal quantum correlation for the Magic Square Game, generated by `msgOptState` and
`msgAlicePOVM, msgBobPOVM`. -/
noncomputable def msgOptCorrelation :
    Correlation (Fin 6) (Fin 9) (Fin 3 → Bool) Bool :=
  bipartiteQuantumCorrelation msgOptState isDensityMatrix_msgOptState msgAlicePOVM msgBobPOVM

/-- Definitional unfolding of `msgOptCorrelation`. -/
theorem msgOptCorrelation_def :
    msgOptCorrelation =
      bipartiteQuantumCorrelation msgOptState isDensityMatrix_msgOptState
        msgAlicePOVM msgBobPOVM := by rfl

/-- The optimal Magic Square Game correlation `msgOptCorrelation` attains winning probability
`1`. -/
theorem gameScore_msgOptCorrelation : gameScore msgGame msgOptCorrelation = 1 := by
  rw [msgOptCorrelation_def, gameScore_msgGame_bipartiteCorrelation isDensityMatrix_msgOptState,
    msgOptState_def, trace_msgScoreOperator_ideal]
  norm_num

/-- The qubit-permuted 4-qubit depolarized state
`msgPermuteState (depolarizing4Qubit η h0 h1 (kron eprState eprState))`. -/
noncomputable def msgDepolarizedState (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  msgPermuteState (depolarizing4Qubit η h0 h1 (kron eprState eprState))

/-- Definitional unfolding of `msgDepolarizedState`. -/
theorem msgDepolarizedState_def (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    msgDepolarizedState η h0 h1 =
      msgPermuteState (depolarizing4Qubit η h0 h1 (kron eprState eprState)) := by rfl

/-- `msgDepolarizedState η h0 h1` is a valid density matrix. -/
theorem isDensityMatrix_msgDepolarizedState {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    CStarMatrix.IsDensityMatrix (msgDepolarizedState η h0 h1) :=
  isDensityMatrix_reindexₐ msgQubitPerm
    ((depolarizing4Qubit η h0 h1).map_isDensityMatrix
      (isDensityMatrix_kron isDensityMatrix_eprState isDensityMatrix_eprState))

private lemma msg_depolarized_trace_eq {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (CStarMatrix.trace (msgDepolarizedState η h0 h1 * msgScoreOperator)).re =
      η ^ 4 + (11 / 9 : ℝ) * η ^ 2 * (1 - η ^ 2) + (1 / 2 : ℝ) * (1 - η ^ 2) ^ 2 := by
  have hexp : msgDepolarizedState η h0 h1 =
      (η ^ 4 : ℂ) • msgPermuteState (kron eprState eprState) +
        ((η ^ 2 * (1 - η ^ 2) : ℝ) : ℂ) •
          msgPermuteState (kron eprState (maximallyMixed (Fin 2 × Fin 2))) +
        ((η ^ 2 * (1 - η ^ 2) : ℝ) : ℂ) •
          msgPermuteState (kron (maximallyMixed (Fin 2 × Fin 2)) eprState) +
        (((1 - η ^ 2) ^ 2 : ℝ) : ℂ) •
          msgPermuteState
            (kron (maximallyMixed (Fin 2 × Fin 2)) (maximallyMixed (Fin 2 × Fin 2))) := by
    rw [msgDepolarizedState_def, depolarizing4Qubit_kron h0 h1
      isDensityMatrix_eprState.trace_eq_one isDensityMatrix_eprState.trace_eq_one,
      map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  rw [hexp, add_mul, add_mul, add_mul, CStarMatrix.trace_add, CStarMatrix.trace_add,
    CStarMatrix.trace_add, CStarMatrix.smul_mul, CStarMatrix.smul_mul, CStarMatrix.smul_mul,
    CStarMatrix.smul_mul, CStarMatrix.trace_smul, CStarMatrix.trace_smul, CStarMatrix.trace_smul,
    CStarMatrix.trace_smul, trace_msgScoreOperator_ideal, trace_msgScoreOperator_epr_mix,
    trace_msgScoreOperator_mix_epr, trace_msgScoreOperator_mix_mix, ← Complex.ofReal_pow]
  simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  norm_num
  ring

/-- **Depolarized MSG score**: for visibility `η ∈ [0, 1]`, the Magic Square Game score of
`msgAlicePOVM, msgBobPOVM` on `msgDepolarizedState η h0 h1` equals
`η ^ 4 + (11 / 9 : ℝ) * η ^ 2 * (1 - η ^ 2) + (1 / 2 : ℝ) * (1 - η ^ 2) ^ 2`. -/
theorem msg_depolarized_score {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    gameScore msgGame
      (bipartiteQuantumCorrelation (msgDepolarizedState η h0 h1)
        (isDensityMatrix_msgDepolarizedState h0 h1) msgAlicePOVM msgBobPOVM) =
      η ^ 4 + (11 / 9 : ℝ) * η ^ 2 * (1 - η ^ 2) + (1 / 2 : ℝ) * (1 - η ^ 2) ^ 2 := by
  rw [gameScore_msgGame_bipartiteCorrelation (isDensityMatrix_msgDepolarizedState h0 h1),
    msg_depolarized_trace_eq h0 h1]

/-- Expanded polynomial form of `msg_depolarized_score`:
`(5 / 18 : ℝ) * η ^ 4 + (2 / 9 : ℝ) * η ^ 2 + 1 / 2`. -/
theorem msg_depolarized_score_expanded {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    gameScore msgGame
      (bipartiteQuantumCorrelation (msgDepolarizedState η h0 h1)
        (isDensityMatrix_msgDepolarizedState h0 h1) msgAlicePOVM msgBobPOVM) =
      (5 / 18 : ℝ) * η ^ 4 + (2 / 9 : ℝ) * η ^ 2 + 1 / 2 := by
  rw [msg_depolarized_score h0 h1]
  ring

/-- Depolarized MSG score expressed via `NonLocalGames.quantumCorrelation` on `Fin 4 × Fin 4`. -/
theorem msg_depolarized_score_quantumCorrelation {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    gameScore msgGame
      (quantumCorrelation (msgFlattenState (msgDepolarizedState η h0 h1))
        (isDensityMatrix_msgFlattenState (isDensityMatrix_msgDepolarizedState h0 h1))
        msgAlicePOVM4 msgBobPOVM4) =
      η ^ 4 + (11 / 9 : ℝ) * η ^ 2 * (1 - η ^ 2) + (1 / 2 : ℝ) * (1 - η ^ 2) ^ 2 := by
  rw [gameScore_msgGame_quantumCorrelation (isDensityMatrix_msgDepolarizedState h0 h1),
    msg_depolarized_trace_eq h0 h1]

/-- The quantum bound of the Magic Square Game equals `1`, attained by `msgOptCorrelation`
using `msgOptState` with `msgAlicePOVM` and `msgBobPOVM`. -/
theorem msg_quantumBound : quantumBound msgGame = 1 := by
  refine le_antisymm ?_ ?_
  · rw [quantumBound_le_iff]
    intro P _
    exact gameScore_le_one msgGame P
  · rw [← gameScore_msgOptCorrelation]
    exact gameScore_le_quantumBound msgGame
      (isQuantumCorrelation_bipartiteQuantumCorrelation msgOptState
        isDensityMatrix_msgOptState msgAlicePOVM msgBobPOVM)

end ScoreOperatorAndBounds

end Papers.arxiv_2505_13537
