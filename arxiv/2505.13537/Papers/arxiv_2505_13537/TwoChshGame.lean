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

public import Papers.arxiv_2505_13537.ChshGame

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# 4-Qubit Permutation and the 2-CHSH Non-Local Game

Formalization of the 4-qubit Alice–Bob vs. EPR-pair qubit permutation, tensor-product observable
lifting, and the 2-CHSH parallel-repetition non-local game from `arXiv:2505.13537v1`
(Sections II.D.2, IV.A, and V.A, Table 1), verified under standard Lean axioms.

## Main declarations

1. **4-qubit permutation and tensor observables**: `eprToAliceBobEquiv`, `reindexCStar`,
   `permute4Qubit`, `fin2ProdEquivFin4`, `toFin4ProdEquiv`, `reindexObservable`, and
   `kronObservable`.
2. **2-CHSH game (`twoChshGame`)**: classical bound `10 / 16` (`twoChsh_classicalBound`), general
   POVM sum-of-squares proof of Tsirelson's bound `(1 / 2 + Real.sqrt 2 / 4) ^ 2`
   (`twoChsh_tsirelson_bound`) and its polynomial form `twoChsh_tsirelson_bound_eq`, product
   optimal strategy `twoChshOptAlice`/`twoChshOptBob` on `eprState ⊗ eprState`
   (`twoChsh_opt_score_epr`, `twoChsh_quantumBound`), and 4-qubit depolarized score polynomial
   `(1 / 8) * η ^ 4 + (Real.sqrt 2 / 4) * η ^ 2 + 1 / 4` (`twoChsh_depolarized_score`,
   `twoChsh_depolarized_score_poly`) on `twoChshDepolarizedState`.

## Source correspondence

- `main.tex` (`arXiv:2505.13537v1`, Secs. II.D.2, IV.A, V.A):
  - 2-CHSH Game definition (Definition II.28), General 2-CHSH Strategy & Score (Definition II.29),
    and 2-CHSH Optimal Strategy & Bounds (Definition II.30, lines 405–432).
  - 4-qubit depolarized 2-CHSH score polynomial (Sec. V.A, Table 1).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_13537

open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder
open QuantumInformation

/-! ### 4-qubit permutation and tensor-product observables -/

section Permute4Qubit

/-- Involution swapping Alice–Bob qubit grouping `((a₁, a₂), (b₁, b₂))` with EPR-pair qubit
grouping `((a₁, b₁), (a₂, b₂))`. -/
@[expose] def eprToAliceBobEquiv :
    (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) × (Fin 2 × Fin 2) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  left_inv p := by rcases p with ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩; rfl
  right_inv p := by rcases p with ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩; rfl

/-- Pointwise evaluation of `eprToAliceBobEquiv`. -/
@[simp] theorem eprToAliceBobEquiv_apply (a₁ a₂ b₁ b₂ : Fin 2) :
    eprToAliceBobEquiv ((a₁, b₁), (a₂, b₂)) = ((a₁, a₂), (b₁, b₂)) := by rfl

/-- `eprToAliceBobEquiv` is an involution (`eprToAliceBobEquiv.symm = eprToAliceBobEquiv`). -/
@[simp] theorem eprToAliceBobEquiv_symm :
    eprToAliceBobEquiv.symm = eprToAliceBobEquiv := by rfl

/-- Reindex a square `CStarMatrix` along a bijection `e : m ≃ n`. -/
@[expose] def reindexCStar {m n : Type*} (e : m ≃ n) (A : CStarMatrix m m ℂ) :
    CStarMatrix n n ℂ :=
  CStarMatrix.ofMatrix (Matrix.reindex e e (CStarMatrix.ofMatrix.symm A))

/-- Entrywise evaluation of `reindexCStar`. -/
@[simp] theorem reindexCStar_apply {m n : Type*} (e : m ≃ n) (A : CStarMatrix m m ℂ) (i j : n) :
    reindexCStar e A i j = A (e.symm i) (e.symm j) := by rfl

/-- `reindexCStar e` preserves matrix multiplication. -/
@[simp] theorem reindexCStar_mul {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (A B : CStarMatrix m m ℂ) :
    reindexCStar e (A * B) = reindexCStar e A * reindexCStar e B := by
  ext i j
  simp only [reindexCStar_apply, CStarMatrix.mul_apply]
  exact (Equiv.sum_comp e.symm (fun k ↦ A (e.symm i) k * B k (e.symm j))).symm

/-- `reindexCStar e` preserves `CStarMatrix.trace`. -/
@[simp] theorem trace_reindexCStar {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (A : CStarMatrix m m ℂ) :
    CStarMatrix.trace (reindexCStar e A) = CStarMatrix.trace A :=
  Equiv.sum_comp e.symm (fun i ↦ A i i)

/-- Reindexing along a bijection preserves the density-matrix property. -/
theorem isDensityMatrix_reindexCStar {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    {ρ : CStarMatrix m m ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    CStarMatrix.IsDensityMatrix (reindexCStar e ρ) := by
  rw [CStarMatrix.isDensityMatrix_iff]
  refine ⟨?_, by rw [trace_reindexCStar, hρ.trace_eq_one]⟩
  rw [CStarMatrix.nonneg_iff_posSemidef]
  exact (CStarMatrix.nonneg_iff_posSemidef.mp hρ.nonneg).submatrix e.symm

/-- Reorder a 4-qubit matrix between EPR-pair order and Alice–Bob order. -/
@[expose] def permute4Qubit (A : CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
    ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ) :
    CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  reindexCStar eprToAliceBobEquiv A

/-- Definitional unfolding of `permute4Qubit`. -/
theorem permute4Qubit_def
    (A : CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ) :
    permute4Qubit A = reindexCStar eprToAliceBobEquiv A := by rfl

/-- `permute4Qubit` preserves the density-matrix property. -/
theorem isDensityMatrix_permute4Qubit
    {ρ : CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ) :
    CStarMatrix.IsDensityMatrix (permute4Qubit ρ) :=
  isDensityMatrix_reindexCStar eprToAliceBobEquiv hρ

/-- `permute4Qubit` swaps the middle two tensor factors of a 4-qubit Kronecker product. -/
@[simp] theorem permute4Qubit_kron
    (M₁ N₁ M₂ N₂ : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    permute4Qubit (kron (kron M₁ N₁) (kron M₂ N₂)) = kron (kron M₁ M₂) (kron N₁ N₂) := by
  ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a'₁, a'₂⟩, ⟨b'₁, b'₂⟩⟩
  simp only [permute4Qubit, reindexCStar_apply, eprToAliceBobEquiv_symm,
    eprToAliceBobEquiv_apply, kron_apply]
  ring

/-- Trace factorization of a permuted 4-qubit state against tensor-product Alice–Bob operators. -/
theorem trace_permute4Qubit_kron_mul_kron
    (ρ₁ ρ₂ : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (M₁ M₂ N₁ N₂ : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    CStarMatrix.trace (permute4Qubit (kron ρ₁ ρ₂) * kron (kron M₁ M₂) (kron N₁ N₂)) =
      CStarMatrix.trace (ρ₁ * kron M₁ N₁) * CStarMatrix.trace (ρ₂ * kron M₂ N₂) := by
  rw [← permute4Qubit_kron M₁ N₁ M₂ N₂, permute4Qubit_def, permute4Qubit_def,
    ← reindexCStar_mul, trace_reindexCStar, kron_mul_kron, trace_kron]

/-- Equivalence `Fin 2 × Fin 2 ≃ Fin 4`. -/
@[expose] def fin2ProdEquivFin4 : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun k := (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩)
  left_inv p := by rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; ext <;> simp <;> omega
  right_inv k := by rcases k with ⟨k, hk⟩; ext; simp; omega

/-- Equivalence `((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ≃ (Fin 4 × Fin 4)`. -/
@[expose] def toFin4ProdEquiv : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ≃ Fin 4 × Fin 4 :=
  Equiv.prodCongr fin2ProdEquivFin4 fin2ProdEquivFin4

/-- Reindex a `QuantumObservable m Ω` along `e : m ≃ n`. -/
def reindexObservable {m n Ω : Type*} [Fintype m] [Fintype n] [Fintype Ω]
    [DecidableEq m] [DecidableEq n] (e : m ≃ n) (M : QuantumObservable m Ω) :
    QuantumObservable n Ω :=
  QuantumObservable.mk (fun x ↦ reindexCStar e (M x))
    (fun x ↦ by
      rw [CStarMatrix.nonneg_iff_posSemidef]
      exact (CStarMatrix.nonneg_iff_posSemidef.mp (M.nonneg x)).submatrix e.symm)
    (by
      ext i j
      simp only [CStarMatrix.sum_apply, reindexCStar_apply]
      rw [← CStarMatrix.sum_apply, M.sum_eq_one]
      change (if e.symm i = e.symm j then (1 : ℂ) else 0) = if i = j then 1 else 0
      simp [e.symm.apply_eq_iff_eq])

/-- Tensor product of two `QuantumObservable`s. -/
def kronObservable {d₁ d₂ Ω₁ Ω₂ : Type*} [Fintype d₁] [Fintype d₂] [Fintype Ω₁] [Fintype Ω₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (M₁ : QuantumObservable d₁ Ω₁) (M₂ : QuantumObservable d₂ Ω₂) :
    QuantumObservable (d₁ × d₂) (Ω₁ × Ω₂) :=
  QuantumObservable.mk (fun a ↦ kron (M₁ a.1) (M₂ a.2))
    (fun a ↦ kron_nonneg (M₁.nonneg a.1) (M₂.nonneg a.2))
    (by
      rw [Fintype.sum_prod_type]
      have h1 : ∀ x, (∑ y : Ω₂, kron (M₁ x) (M₂ y)) = kron (M₁ x) 1 := fun x ↦ by
        rw [← kron_sum_right, M₂.sum_eq_one]
      simp_rw [h1, ← kron_sum_left, M₁.sum_eq_one, kron_one_one])

/-- Pointwise evaluation of `reindexObservable`. -/
@[simp] theorem reindexObservable_apply {m n Ω : Type*} [Fintype m] [Fintype n] [Fintype Ω]
    [DecidableEq m] [DecidableEq n] (e : m ≃ n) (M : QuantumObservable m Ω) (x : Ω) :
    reindexObservable e M x = reindexCStar e (M x) := by rfl

/-- Pointwise evaluation of `kronObservable`. -/
@[simp] theorem kronObservable_apply {d₁ d₂ Ω₁ Ω₂ : Type*} [Fintype d₁] [Fintype d₂]
    [Fintype Ω₁] [Fintype Ω₂] [DecidableEq d₁] [DecidableEq d₂]
    (M₁ : QuantumObservable d₁ Ω₁) (M₂ : QuantumObservable d₂ Ω₂) (a : Ω₁ × Ω₂) :
    kronObservable M₁ M₂ a = kron (M₁ a.1) (M₂ a.2) := by rfl

private lemma trace_reindex_toFin4Prod_kron (ρ : CStarMatrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
    ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ)
    (M N : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    CStarMatrix.trace (reindexCStar toFin4ProdEquiv ρ *
      kron (reindexCStar fin2ProdEquivFin4 M) (reindexCStar fin2ProdEquivFin4 N)) =
      CStarMatrix.trace (ρ * kron M N) := by
  have hk : kron (reindexCStar fin2ProdEquivFin4 M) (reindexCStar fin2ProdEquivFin4 N) =
      reindexCStar toFin4ProdEquiv (kron M N) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [toFin4ProdEquiv]
  rw [hk, ← reindexCStar_mul, trace_reindexCStar]

end Permute4Qubit

/-! ### The 2-CHSH game (`twoChshGame`) -/

section TwoCHSH

/-- The 2-CHSH game: parallel play of two CHSH games with uniform `π = 1 / 16` where the players
win iff both constituent CHSH games are won simultaneously. -/
noncomputable def twoChshGame :
    NonLocalGame (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2 × Fin 2) where
  pi _ _ := 1 / 16
  pi_nonneg _ _ := by norm_num
  pi_sum := by simp; norm_num
  win x y a b := chshGame.win x.1 y.1 a.1 b.1 && chshGame.win x.2 y.2 a.2 b.2

/-- Question probability of `twoChshGame` is uniform `1 / 16`. -/
@[simp, grind =] theorem twoChshGame_pi (x y : Fin 2 × Fin 2) :
    twoChshGame.pi x y = 1 / 16 := by rfl

/-- Winning predicate of `twoChshGame` is the conjunction of the two constituent CHSH wins. -/
@[simp, grind =] theorem twoChshGame_win (x y a b : Fin 2 × Fin 2) :
    twoChshGame.win x y a b =
      (chshGame.win x.1 y.1 a.1 b.1 && chshGame.win x.2 y.2 a.2 b.2) := by rfl

private lemma chsh_sign_sum_le_two (f g : Fin 2 → Fin 2) (c : Fin 2) :
    (∑ x : Fin 2, ∑ y : Fin 2, if f x + g y == x * y + c then (1 : ℝ) else -1) ≤ 2 := by
  simp only [Fin.sum_univ_two, Fin.isValue, mul_zero, mul_one, zero_add]
  have hr : (((if f 0 + g 0 == c then (1 : ℕ) else 0) + (if f 0 + g 1 == c then 1 else 0) +
      (if f 1 + g 0 == c then 1 else 0) +
      (if f 1 + g 1 == 1 + c then 1 else 0) : ℕ) : ℝ) ≤ 3 :=
    by exact_mod_cast chsh_det_count_le (f 0) (f 1) (g 0) (g 1) c
  simp only [Nat.cast_add, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero] at hr
  have h1 : ∀ (p : Bool), (if p then (1 : ℝ) else -1) =
      2 * (if p then (1 : ℝ) else 0) - 1 := fun p ↦ by cases p <;> norm_num
  simp only [h1]
  linarith

private lemma bool_xor_iff (p q r s : Fin 2) :
    ((p == q) == (r == s)) = (p + r == q + s) := by
  revert p q r s; decide

private lemma ite_twoChsh_win {α : Type*} (x y a b : Fin 2 × Fin 2) (t e : α) :
    (if twoChshGame.win x y a b then t else e) =
      if (a.1 + b.1 == x.1 * y.1) && (a.2 + b.2 == x.2 * y.2) then t else e := by
  have hw : twoChshGame.win x y a b =
      ((a.1 + b.1 == x.1 * y.1) && (a.2 + b.2 == x.2 * y.2)) := by
    rw [twoChshGame_win, chshGame_win, chshGame_win]
  cases h1 : twoChshGame.win x y a b <;> rw [h1] at hw <;> simp [← hw]

private lemma sum_prod_swap_snd {α : Type*} [AddCommMonoid α]
    (F : Fin 2 × Fin 2 → Fin 2 × Fin 2 → α) :
    (∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2, F x y) =
      ∑ x₂ : Fin 2, ∑ y₂ : Fin 2, ∑ x₁ : Fin 2, ∑ y₁ : Fin 2, F (x₁, x₂) (y₁, y₂) := by
  simp only [Fintype.sum_prod_type]
  calc ∑ x₁ : Fin 2, ∑ x₂ : Fin 2, ∑ y₁ : Fin 2, ∑ y₂ : Fin 2, F (x₁, x₂) (y₁, y₂)
      = ∑ x₂ : Fin 2, ∑ x₁ : Fin 2, ∑ y₁ : Fin 2, ∑ y₂ : Fin 2, F (x₁, x₂) (y₁, y₂) :=
        Finset.sum_comm
    _ = ∑ x₂ : Fin 2, ∑ x₁ : Fin 2, ∑ y₂ : Fin 2, ∑ y₁ : Fin 2, F (x₁, x₂) (y₁, y₂) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ x₂ : Fin 2, ∑ y₂ : Fin 2, ∑ x₁ : Fin 2, ∑ y₁ : Fin 2, F (x₁, x₂) (y₁, y₂) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- The classical (LHV) bound of the 2-CHSH game is `10 / 16` (`5 / 8`). -/
theorem twoChsh_classicalBound : classicalBound twoChshGame = 10 / 16 := by
  refine le_antisymm ?_ ?_
  · rw [classicalBound_le_iff]
    intro f g
    rw [detScore_def]
    simp only [twoChshGame_pi]
    simp_rw [ite_twoChsh_win]
    let s₁ : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ := fun x y ↦
      if (f x).1 + (g y).1 == x.1 * y.1 then 1 else -1
    let s₂ : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ := fun x y ↦
      if (f x).2 + (g y).2 == x.2 * y.2 then 1 else -1
    have hsplit (x y : Fin 2 × Fin 2) :
        (if ((f x).1 + (g y).1 == x.1 * y.1) && ((f x).2 + (g y).2 == x.2 * y.2)
          then (1 / 16 : ℝ) else 0) =
          (1 + s₁ x y + s₂ x y + s₁ x y * s₂ x y) / 64 := by
      dsimp only [s₁, s₂]
      cases ((f x).1 + (g y).1 == x.1 * y.1) <;>
        cases ((f x).2 + (g y).2 == x.2 * y.2) <;> norm_num
    simp_rw [hsplit, ← Finset.sum_div]
    have hS1 : (∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2, s₁ x y) ≤ 8 := by
      calc ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2, s₁ x y
          = ∑ x₂ : Fin 2, ∑ y₂ : Fin 2, ∑ x₁ : Fin 2, ∑ y₁ : Fin 2,
              s₁ (x₁, x₂) (y₁, y₂) := sum_prod_swap_snd s₁
        _ ≤ ∑ _ : Fin 2, ∑ _ : Fin 2, (2 : ℝ) :=
            Finset.sum_le_sum fun x₂ _ ↦ Finset.sum_le_sum fun y₂ _ ↦
              chsh_sign_sum_le_two (fun x₁ ↦ (f (x₁, x₂)).1) (fun y₁ ↦ (g (y₁, y₂)).1) 0
        _ = 8 := by simp; norm_num
    have hS2 : (∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2, s₂ x y) ≤ 8 := by
      calc ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2, s₂ x y
          = ∑ x₁ : Fin 2, ∑ y₁ : Fin 2, ∑ x₂ : Fin 2, ∑ y₂ : Fin 2, s₂ (x₁, x₂) (y₁, y₂) := by
            simp only [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ ≤ ∑ _ : Fin 2, ∑ _ : Fin 2, (2 : ℝ) :=
            Finset.sum_le_sum fun x₁ _ ↦ Finset.sum_le_sum fun y₁ _ ↦
              chsh_sign_sum_le_two (fun x₂ ↦ (f (x₁, x₂)).2) (fun y₂ ↦ (g (y₁, y₂)).2) 0
        _ = 8 := by simp; norm_num
    have hS12 : (∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2, s₁ x y * s₂ x y) ≤ 8 := by
      have hterm (x y : Fin 2 × Fin 2) :
          s₁ x y * s₂ x y =
            if ((f x).1 + (f x).2) + ((g y).1 + (g y).2) == x.1 * y.1 + x.2 * y.2
            then (1 : ℝ) else -1 := by
        have hb := bool_xor_iff ((f x).1 + (g y).1) (x.1 * y.1) ((f x).2 + (g y).2) (x.2 * y.2)
        have ha : (f x).1 + (g y).1 + ((f x).2 + (g y).2) =
            (f x).1 + (f x).2 + ((g y).1 + (g y).2) := add_add_add_comm _ _ _ _
        rw [ha] at hb
        dsimp only [s₁, s₂]
        cases hp : ((f x).1 + (g y).1 == x.1 * y.1) <;>
          cases hq : ((f x).2 + (g y).2 == x.2 * y.2) <;> simp_all
      simp_rw [hterm]
      calc (∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
              if (f x).1 + (f x).2 + ((g y).1 + (g y).2) == x.1 * y.1 + x.2 * y.2
              then (1 : ℝ) else -1)
          = ∑ x₂ : Fin 2, ∑ y₂ : Fin 2, ∑ x₁ : Fin 2, ∑ y₁ : Fin 2,
              if (f (x₁, x₂)).1 + (f (x₁, x₂)).2 + ((g (y₁, y₂)).1 + (g (y₁, y₂)).2) ==
                x₁ * y₁ + x₂ * y₂ then (1 : ℝ) else -1 := sum_prod_swap_snd _
        _ ≤ ∑ _ : Fin 2, ∑ _ : Fin 2, (2 : ℝ) :=
            Finset.sum_le_sum fun x₂ _ ↦ Finset.sum_le_sum fun y₂ _ ↦
              chsh_sign_sum_le_two (fun x₁ ↦ (f (x₁, x₂)).1 + (f (x₁, x₂)).2)
                (fun y₁ ↦ (g (y₁, y₂)).1 + (g (y₁, y₂)).2) (x₂ * y₂)
        _ = 8 := by simp; norm_num
    have h16 : (∑ _ : Fin 2 × Fin 2, ∑ _ : Fin 2 × Fin 2, (1 : ℝ)) = 16 := by simp; norm_num
    simp only [Finset.sum_add_distrib, h16]
    linarith
  · let f : Fin 2 × Fin 2 → Fin 2 × Fin 2 := fun x ↦ if x = (1, 1) then (0, 1) else (0, 0)
    let g : Fin 2 × Fin 2 → Fin 2 × Fin 2 := fun y ↦ if y = (1, 1) then (1, 0) else (0, 0)
    have hc : (∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
        if ((f x).1 + (g y).1 == x.1 * y.1) && ((f x).2 + (g y).2 == x.2 * y.2)
        then (1 : ℕ) else 0) = 10 := by
      decide
    have hw : detScore twoChshGame f g = 10 / 16 := by
      rw [detScore_def]
      simp only [twoChshGame_pi]
      simp_rw [ite_twoChsh_win]
      have hsplit : ∀ (p : Bool), (if p then (1 / 16 : ℝ) else 0) =
          (if p then (1 : ℝ) else 0) * (1 / 16) := fun p ↦ by cases p <;> simp
      simp_rw [hsplit, ← Finset.sum_mul]
      have hr : (∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
          if ((f x).1 + (g y).1 == x.1 * y.1) && ((f x).2 + (g y).2 == x.2 * y.2)
          then (1 : ℝ) else 0) = 10 := by exact_mod_cast hc
      rw [hr]; norm_num
    exact hw ▸ detScore_le_classicalBound twoChshGame f g

private noncomputable def hadamard4Sign (x y : Fin 2 × Fin 2) : ℂ :=
  if x.1 * y.1 + x.2 * y.2 = 0 then 1 else -1

private lemma hadamard4_orth (y₁ y₂ : Fin 2 × Fin 2) :
    (∑ x : Fin 2 × Fin 2, hadamard4Sign x y₁ * hadamard4Sign x y₂) =
      if y₁ = y₂ then 4 else 0 := by
  rcases y₁ with ⟨a₁, a₂⟩
  rcases y₂ with ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [hadamard4Sign, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num

private lemma hadamard4_sos_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    {X Y : (Fin 2 × Fin 2) → CStarMatrix m m ℂ}
    (hX : ∀ x, star (X x) = X x) (hY : ∀ y, star (Y y) = Y y)
    (hcomm : ∀ x y, X x * Y y = Y y * X x)
    (hbX : ∀ x, 0 ≤ 1 - X x * X x) (hbY : ∀ y, 0 ≤ 1 - Y y * Y y) :
    0 ≤ (8 : ℂ) • (1 : CStarMatrix m m ℂ) -
      ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2, hadamard4Sign x y • (X x * Y y) := by
  let S_Y : (Fin 2 × Fin 2) → CStarMatrix m m ℂ :=
    fun x ↦ ∑ y : Fin 2 × Fin 2, hadamard4Sign x y • Y y
  let Z : (Fin 2 × Fin 2) → CStarMatrix m m ℂ :=
    fun x ↦ X x - (1 / 2 : ℂ) • S_Y x
  have hH_star : ∀ x y, star (hadamard4Sign x y) = hadamard4Sign x y := fun x y ↦ by
    dsimp only [hadamard4Sign]; split_ifs <;> simp
  have hZ_star : ∀ x, star (Z x) = Z x := fun x ↦ by
    dsimp only [Z, S_Y]
    rw [star_sub, star_smul, hX x, star_sum]
    have hc : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [hc]
    congr 2
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [star_smul, hH_star, hY y]
  have hSY_sq : (∑ x : Fin 2 × Fin 2, S_Y x * S_Y x) =
      (4 : ℂ) • ∑ y : Fin 2 × Fin 2, Y y * Y y := by
    dsimp only [S_Y]
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    calc (∑ x, ∑ y₁, ∑ y₂, (hadamard4Sign x y₁ * hadamard4Sign x y₂) • (Y y₁ * Y y₂))
        = ∑ y₁, ∑ x, ∑ y₂, (hadamard4Sign x y₁ * hadamard4Sign x y₂) • (Y y₁ * Y y₂) :=
          Finset.sum_comm
      _ = ∑ y₁, ∑ y₂, ∑ x, (hadamard4Sign x y₁ * hadamard4Sign x y₂) • (Y y₁ * Y y₂) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ y₁, ∑ y₂, (if y₁ = y₂ then (4 : ℂ) else 0) • (Y y₁ * Y y₂) := by
          refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
          rw [← Finset.sum_smul, hadamard4_orth]
      _ = ∑ y₁, (4 : ℂ) • (Y y₁ * Y y₁) := by
          refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
          rw [Finset.sum_eq_single y₁]
          · simp
          · intro y₂ _ hy; simp [hy.symm]
          · intro hy; exact absurd (Finset.mem_univ y₁) hy
      _ = (4 : ℂ) • ∑ y : Fin 2 × Fin 2, Y y * Y y := (Finset.smul_sum).symm
  have hsumZ : (∑ x : Fin 2 × Fin 2, Z x * Z x) =
      (∑ x, X x * X x) -
      (∑ x, ∑ y, hadamard4Sign x y • (X x * Y y)) +
      (∑ y, Y y * Y y) := by
    have hstep (x : Fin 2 × Fin 2) :
        Z x * Z x = X x * X x - (∑ y, hadamard4Sign x y • (X x * Y y)) +
          (1 / 4 : ℂ) • (S_Y x * S_Y x) := by
      dsimp only [Z]
      rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        smul_smul]
      have h14 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
      have hXS : X x * S_Y x = S_Y x * X x := by
        dsimp only [S_Y]; rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [mul_smul_comm, smul_mul_assoc, hcomm x y]
      have h2XS : (1 / 2 : ℂ) • (X x * S_Y x) + (1 / 2 : ℂ) • (S_Y x * X x) =
          ∑ y, hadamard4Sign x y • (X x * Y y) := by
        rw [← hXS, ← add_smul, add_halves, one_smul]
        dsimp only [S_Y]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [mul_smul_comm]
      rw [h14, ← h2XS]; abel
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, hSY_sq,
      smul_smul]
    norm_num
  have h4_one : (4 : ℂ) • (1 : CStarMatrix m m ℂ) = ∑ _ : Fin 2 × Fin 2, 1 := by
    simp [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  have hid : (8 : ℂ) • (1 : CStarMatrix m m ℂ) -
      (∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2, hadamard4Sign x y • (X x * Y y)) =
      (∑ x, Z x * Z x) + (∑ x, (1 - X x * X x)) + (∑ y, (1 - Y y * Y y)) := by
    rw [hsumZ, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← h4_one]
    have h8 : (8 : ℂ) • (1 : CStarMatrix m m ℂ) = (4 : ℂ) • 1 + (4 : ℂ) • 1 := by
      rw [← add_smul]; norm_num
    rw [h8]; abel
  rw [hid]
  exact add_nonneg (add_nonneg (Finset.sum_nonneg fun x _ ↦ by
      nth_rw 1 [← hZ_star x]; exact star_mul_self_nonneg (Z x))
    (Finset.sum_nonneg fun x _ ↦ hbX x)) (Finset.sum_nonneg fun y _ ↦ hbY y)

private def fstBitObs {d : ℕ} (M : QuantumObservable (Fin d) (Fin 2 × Fin 2)) :
    QuantumObservable (Fin d) (Fin 2) :=
  QuantumObservable.mk (fun a₁ ↦ M (a₁, 0) + M (a₁, 1))
    (fun _ ↦ add_nonneg (M.nonneg _) (M.nonneg _))
    (by
      rw [Fin.sum_univ_two]; have h := M.sum_eq_one
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at h
      rw [← h])

private def sndBitObs {d : ℕ} (M : QuantumObservable (Fin d) (Fin 2 × Fin 2)) :
    QuantumObservable (Fin d) (Fin 2) :=
  QuantumObservable.mk (fun a₂ ↦ M (0, a₂) + M (1, a₂))
    (fun _ ↦ add_nonneg (M.nonneg _) (M.nonneg _))
    (by
      rw [Fin.sum_univ_two]; have h := M.sum_eq_one
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at h
      rw [← h]; abel)

private def xorBitObs {d : ℕ} (M : QuantumObservable (Fin d) (Fin 2 × Fin 2)) :
    QuantumObservable (Fin d) (Fin 2) :=
  QuantumObservable.mk (fun s ↦ if s = 0 then M (0, 0) + M (1, 1) else M (0, 1) + M (1, 0))
    (fun s ↦ by fin_cases s <;> exact add_nonneg (M.nonneg _) (M.nonneg _))
    (by
      rw [Fin.sum_univ_two]; have h := M.sum_eq_one
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at h
      rw [← h]; abel)

private lemma twoChsh_spin_decomp {dA dB : ℕ}
    (M : (Fin 2 × Fin 2) → QuantumObservable (Fin dA) (Fin 2 × Fin 2))
    (N : (Fin 2 × Fin 2) → QuantumObservable (Fin dB) (Fin 2 × Fin 2))
    (x y : Fin 2 × Fin 2) :
    (4 : ℂ) • (∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2,
      if twoChshGame.win x y a b then kron (M x a) (N y b) else 0) =
    1 +
    (if x.1 * y.1 = 0 then (1 : ℂ) else -1) •
      kron (signedObservable (fstBitObs (M x))) (signedObservable (fstBitObs (N y))) +
    (if x.2 * y.2 = 0 then (1 : ℂ) else -1) •
      kron (signedObservable (sndBitObs (M x))) (signedObservable (sndBitObs (N y))) +
    hadamard4Sign x y •
      kron (signedObservable (xorBitObs (M x))) (signedObservable (xorBitObs (N y))) := by
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  have h1 : (1 : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) =
      kron (∑ a : Fin 2 × Fin 2, M (x₁, x₂) a) (∑ b : Fin 2 × Fin 2, N (y₁, y₂) b) := by
    rw [(M (x₁, x₂)).sum_eq_one, (N (y₁, y₂)).sum_eq_one, kron_one_one]
  have hite (p : Bool) (A : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (u v : Fin dA × Fin dB) :
      (if p then A else 0) u v = if p then A u v else 0 := by
    cases p <;> simp
  rw [h1]
  simp_rw [ite_twoChsh_win]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [CStarMatrix.smul_apply, CStarMatrix.add_apply, smul_eq_mul, signedObservable_def,
    fstBitObs, sndBitObs, xorBitObs, QuantumObservable.mk_apply, hadamard4Sign,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  simp_rw [hite, kron_apply]
  simp only [CStarMatrix.add_apply, CStarMatrix.sub_apply]
  have hfin2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun z ↦ by omega
  have hadd11 : (1 + 1 : Fin 2) = 0 := rfl
  have hbeq00 : ((0 : Fin 2) == 0) = true := rfl
  have hbeq01 : ((0 : Fin 2) == 1) = false := rfl
  have hbeq10 : ((1 : Fin 2) == 0) = false := rfl
  have hbeq11 : ((1 : Fin 2) == 1) = true := rfl
  rcases hfin2 x₁ with rfl | rfl <;>
    rcases hfin2 x₂ with rfl | rfl <;>
    rcases hfin2 y₁ with rfl | rfl <;>
    rcases hfin2 y₂ with rfl | rfl <;>
    simp only [mul_zero, mul_one, zero_add, add_zero, hadd11, hbeq00, hbeq01, hbeq10,
      hbeq11, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_ne_zero] <;>
    ring

private lemma re_trace_chsh_kron_sum_le {dA dB : ℕ}
    {ρ : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ)
    (A : Fin 2 → Fin 2 → QuantumObservable (Fin dA) (Fin 2))
    (B : Fin 2 → Fin 2 → QuantumObservable (Fin dB) (Fin 2)) :
    (CStarMatrix.trace (ρ * ∑ i : Fin 2, ∑ j : Fin 2,
      (kron (signedObservable (A 0 i)) (signedObservable (B 0 j)) +
       kron (signedObservable (A 0 i)) (signedObservable (B 1 j)) +
       kron (signedObservable (A 1 i)) (signedObservable (B 0 j)) -
       kron (signedObservable (A 1 i)) (signedObservable (B 1 j))))).re ≤
      8 * Real.sqrt 2 := by
  simp_rw [Finset.mul_sum, CStarMatrix.trace_sum, Complex.re_sum]
  calc ∑ i : Fin 2, ∑ j : Fin 2,
        (CStarMatrix.trace (ρ *
          (kron (signedObservable (A 0 i)) (signedObservable (B 0 j)) +
           kron (signedObservable (A 0 i)) (signedObservable (B 1 j)) +
           kron (signedObservable (A 1 i)) (signedObservable (B 0 j)) -
           kron (signedObservable (A 1 i)) (signedObservable (B 1 j))))).re
      ≤ ∑ _ : Fin 2, ∑ _ : Fin 2, (2 * Real.sqrt 2) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hrew :
            kron (signedObservable (A 0 i)) (signedObservable (B 0 j)) +
              kron (signedObservable (A 0 i)) (signedObservable (B 1 j)) +
              kron (signedObservable (A 1 i)) (signedObservable (B 0 j)) -
              kron (signedObservable (A 1 i)) (signedObservable (B 1 j)) =
            kron (signedObservable (A 0 i)) 1 * kron 1 (signedObservable (B 0 j)) +
              kron (signedObservable (A 0 i)) 1 * kron 1 (signedObservable (B 1 j)) +
              kron (signedObservable (A 1 i)) 1 * kron 1 (signedObservable (B 0 j)) -
              kron (signedObservable (A 1 i)) 1 * kron 1 (signedObservable (B 1 j)) := by
          simp only [kron_mul_kron, mul_one, one_mul]
        rw [hrew]
        exact re_trace_chsh_op_le hρ
          (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp)
          (one_sub_kron_left_sq_nonneg (one_sub_signedObservable_sq_nonneg _))
          (one_sub_kron_left_sq_nonneg (one_sub_signedObservable_sq_nonneg _))
          (one_sub_kron_right_sq_nonneg (one_sub_signedObservable_sq_nonneg _))
          (one_sub_kron_right_sq_nonneg (one_sub_signedObservable_sq_nonneg _))
    _ = 8 * Real.sqrt 2 := by simp; ring

/-- **Tsirelson's bound for 2-CHSH**: every quantum correlation scores at most
`(1 / 2 + Real.sqrt 2 / 4) ^ 2` (`= 3 / 8 + Real.sqrt 2 / 4`), proved for arbitrary POVMs. -/
theorem twoChsh_tsirelson_bound
    {P : Correlation (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2 × Fin 2)}
    (hP : IsQuantumCorrelation P) :
    gameScore twoChshGame P ≤ (1 / 2 + Real.sqrt 2 / 4) ^ 2 := by
  rcases hP with ⟨dA, dB, ρ, hρ, M, N, rfl⟩
  let A₁ := fun x ↦ fstBitObs (M x)
  let A₂ := fun x ↦ sndBitObs (M x)
  let A₁₂ := fun x ↦ xorBitObs (M x)
  let B₁ := fun y ↦ fstBitObs (N y)
  let B₂ := fun y ↦ sndBitObs (N y)
  let B₁₂ := fun y ↦ xorBitObs (N y)
  let T₁ := ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
    (if x.1 * y.1 = 0 then (1 : ℂ) else -1) •
      kron (signedObservable (A₁ x)) (signedObservable (B₁ y))
  let T₂ := ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
    (if x.2 * y.2 = 0 then (1 : ℂ) else -1) •
      kron (signedObservable (A₂ x)) (signedObservable (B₂ y))
  let T₃ := ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
    hadamard4Sign x y • kron (signedObservable (A₁₂ x)) (signedObservable (B₁₂ y))
  have hscore_eq : 64 * gameScore twoChshGame (quantumCorrelation ρ hρ M N) =
      16 + (CStarMatrix.trace (ρ * T₁)).re + (CStarMatrix.trace (ρ * T₂)).re +
        (CStarMatrix.trace (ρ * T₃)).re := by
    rw [gameScore_def]
    simp only [twoChshGame_pi, quantumCorrelation_prob, ← Finset.mul_sum]
    have h4 : ∀ x y : Fin 2 × Fin 2,
        (4 : ℝ) * (∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2,
          if twoChshGame.win x y a b then
            (CStarMatrix.trace (ρ * kron (M x a) (N y b))).re else 0) =
        1 + (CStarMatrix.trace (ρ * ((if x.1 * y.1 = 0 then (1 : ℂ) else -1) •
              kron (signedObservable (A₁ x)) (signedObservable (B₁ y))))).re +
            (CStarMatrix.trace (ρ * ((if x.2 * y.2 = 0 then (1 : ℂ) else -1) •
              kron (signedObservable (A₂ x)) (signedObservable (B₂ y))))).re +
            (CStarMatrix.trace (ρ * (hadamard4Sign x y •
              kron (signedObservable (A₁₂ x)) (signedObservable (B₁₂ y))))).re := by
      intro x y
      have hc := congrArg (fun Z ↦ (CStarMatrix.trace (ρ * Z)).re) (twoChsh_spin_decomp M N x y)
      rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, mul_smul_comm, ofReal_trace_mul_re] at hc
      have hL : (CStarMatrix.trace (ρ * ∑ a, ∑ b, if twoChshGame.win x y a b then
          kron (M x a) (N y b) else 0)).re =
          ∑ a, ∑ b, if twoChshGame.win x y a b then
            (CStarMatrix.trace (ρ * kron (M x a) (N y b))).re else 0 := by
        simp_rw [Finset.mul_sum, CStarMatrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        split_ifs <;> simp
      rw [hL] at hc
      simp only [CStarMatrix.mul_add, CStarMatrix.trace_add, Complex.add_re, mul_one,
        hρ.trace_eq_one, Complex.one_re] at hc
      exact hc
    calc 64 * ((1 / 16 : ℝ) * ∑ x, ∑ y, ∑ a, ∑ b, if twoChshGame.win x y a b then
            (CStarMatrix.trace (ρ * kron (M x a) (N y b))).re else 0)
        = ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
            (4 : ℝ) * (∑ a, ∑ b, if twoChshGame.win x y a b then
              (CStarMatrix.trace (ρ * kron (M x a) (N y b))).re else 0) := by
          rw [← mul_assoc]; norm_num; rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
      _ = ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
            (1 + (CStarMatrix.trace (ρ * ((if x.1 * y.1 = 0 then (1 : ℂ) else -1) •
                  kron (signedObservable (A₁ x)) (signedObservable (B₁ y))))).re +
                (CStarMatrix.trace (ρ * ((if x.2 * y.2 = 0 then (1 : ℂ) else -1) •
                  kron (signedObservable (A₂ x)) (signedObservable (B₂ y))))).re +
                (CStarMatrix.trace (ρ * (hadamard4Sign x y •
                  kron (signedObservable (A₁₂ x)) (signedObservable (B₁₂ y))))).re) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ h4 x y
      _ = 16 + (CStarMatrix.trace (ρ * T₁)).re + (CStarMatrix.trace (ρ * T₂)).re +
            (CStarMatrix.trace (ρ * T₃)).re := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp only [T₁, T₂, T₃]
          simp only [Finset.mul_sum, CStarMatrix.trace_sum, Complex.re_sum]
          norm_num
  have hT₁_le : (CStarMatrix.trace (ρ * T₁)).re ≤ 8 * Real.sqrt 2 := by
    have hsplit : T₁ = ∑ x₂ : Fin 2, ∑ y₂ : Fin 2,
        (kron (signedObservable (A₁ (0, x₂))) (signedObservable (B₁ (0, y₂))) +
         kron (signedObservable (A₁ (0, x₂))) (signedObservable (B₁ (1, y₂))) +
         kron (signedObservable (A₁ (1, x₂))) (signedObservable (B₁ (0, y₂))) -
         kron (signedObservable (A₁ (1, x₂))) (signedObservable (B₁ (1, y₂)))) := by
      dsimp only [T₁]
      rw [sum_prod_swap_snd]
      refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
      simp only [Fin.sum_univ_two, Fin.isValue, mul_zero, mul_one, ↓reduceIte,
        one_ne_zero, one_smul, neg_one_smul]
      abel
    rw [hsplit]
    exact re_trace_chsh_kron_sum_le hρ (fun i j ↦ A₁ (i, j)) (fun i j ↦ B₁ (i, j))
  have hT₂_le : (CStarMatrix.trace (ρ * T₂)).re ≤ 8 * Real.sqrt 2 := by
    have hsplit : T₂ = ∑ x₁ : Fin 2, ∑ y₁ : Fin 2,
        (kron (signedObservable (A₂ (x₁, 0))) (signedObservable (B₂ (y₁, 0))) +
         kron (signedObservable (A₂ (x₁, 0))) (signedObservable (B₂ (y₁, 1))) +
         kron (signedObservable (A₂ (x₁, 1))) (signedObservable (B₂ (y₁, 0))) -
         kron (signedObservable (A₂ (x₁, 1))) (signedObservable (B₂ (y₁, 1)))) := by
      dsimp only [T₂]
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      simp only [Fin.sum_univ_two, Fin.isValue, mul_zero, mul_one, ↓reduceIte,
        one_ne_zero, one_smul, neg_one_smul]
      abel
    rw [hsplit]
    exact re_trace_chsh_kron_sum_le hρ (fun i j ↦ A₂ (j, i)) (fun i j ↦ B₂ (j, i))
  have hT₃_le : (CStarMatrix.trace (ρ * T₃)).re ≤ 8 := by
    have hT₃_eq : T₃ = ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2, hadamard4Sign x y •
        (kron (signedObservable (A₁₂ x)) 1 * kron 1 (signedObservable (B₁₂ y))) := by
      dsimp only [T₃]; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [kron_mul_kron, mul_one, one_mul]
    rw [hT₃_eq]
    exact re_trace_mul_le_ofReal hρ (hadamard4_sos_nonneg
      (fun x ↦ by simp) (fun y ↦ by simp) (fun x y ↦ by simp)
      (fun x ↦ one_sub_kron_left_sq_nonneg (one_sub_signedObservable_sq_nonneg _))
      (fun y ↦ one_sub_kron_right_sq_nonneg (one_sub_signedObservable_sq_nonneg _)))
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Closed-form polynomial value of the 2-CHSH Tsirelson bound. -/
theorem twoChsh_tsirelson_bound_eq :
    (1 / 2 + Real.sqrt 2 / 4) ^ 2 = 3 / 8 + Real.sqrt 2 / 4 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Alice's optimal product strategy for 2-CHSH on `Fin 4`. -/
noncomputable def twoChshOptAlice : (Fin 2 × Fin 2) → QuantumObservable (Fin 4) (Fin 2 × Fin 2) :=
  fun x ↦ reindexObservable fin2ProdEquivFin4
    (kronObservable (chshOptAlice x.1) (chshOptAlice x.2))

/-- Pointwise evaluation of `twoChshOptAlice`. -/
@[simp] theorem twoChshOptAlice_apply (x a : Fin 2 × Fin 2) :
    twoChshOptAlice x a =
      reindexCStar fin2ProdEquivFin4 (kron (chshOptAlice x.1 a.1) (chshOptAlice x.2 a.2)) := by rfl

/-- Bob's optimal product strategy for 2-CHSH on `Fin 4`. -/
noncomputable def twoChshOptBob : (Fin 2 × Fin 2) → QuantumObservable (Fin 4) (Fin 2 × Fin 2) :=
  fun y ↦ reindexObservable fin2ProdEquivFin4
    (kronObservable (chshOptBob y.1) (chshOptBob y.2))

/-- Pointwise evaluation of `twoChshOptBob`. -/
@[simp] theorem twoChshOptBob_apply (y b : Fin 2 × Fin 2) :
    twoChshOptBob y b =
      reindexCStar fin2ProdEquivFin4 (kron (chshOptBob y.1 b.1) (chshOptBob y.2 b.2)) := by rfl

private lemma gameScore_twoChsh_prod_state
    {ρ₁ ρ₂ : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (h₁ : CStarMatrix.IsDensityMatrix ρ₁) (h₂ : CStarMatrix.IsDensityMatrix ρ₂) :
    let ρ := reindexCStar toFin4ProdEquiv (permute4Qubit (kron ρ₁ ρ₂))
    let hρ : CStarMatrix.IsDensityMatrix ρ := isDensityMatrix_reindexCStar toFin4ProdEquiv
      (isDensityMatrix_permute4Qubit (isDensityMatrix_kron h₁ h₂))
    gameScore twoChshGame (quantumCorrelation ρ hρ twoChshOptAlice twoChshOptBob) =
      gameScore chshGame (quantumCorrelation ρ₁ h₁ chshOptAlice chshOptBob) *
        gameScore chshGame (quantumCorrelation ρ₂ h₂ chshOptAlice chshOptBob) := by
  intro ρ hρ
  have hprob (x y a b : Fin 2 × Fin 2) :
      (quantumCorrelation ρ hρ twoChshOptAlice twoChshOptBob).prob x y a b =
        (quantumCorrelation ρ₁ h₁ chshOptAlice chshOptBob).prob x.1 y.1 a.1 b.1 *
          (quantumCorrelation ρ₂ h₂ chshOptAlice chshOptBob).prob x.2 y.2 a.2 b.2 := by
    rw [quantumCorrelation_prob, quantumCorrelation_prob, quantumCorrelation_prob,
      twoChshOptAlice_apply, twoChshOptBob_apply]
    dsimp only [ρ]
    rw [trace_reindex_toFin4Prod_kron, trace_permute4Qubit_kron_mul_kron]
    have hnn₁ := CStarMatrix.trace_mul_nonneg h₁.nonneg
      (kron_nonneg ((chshOptAlice x.1).nonneg a.1) ((chshOptBob y.1).nonneg b.1))
    have him₁ : (CStarMatrix.trace (ρ₁ * kron (chshOptAlice x.1 a.1) (chshOptBob y.1 b.1))).im =
        0 := by
      linarith [(Complex.nonneg_iff.mp hnn₁).2]
    rw [Complex.mul_re, him₁, zero_mul, sub_zero]
  rw [gameScore_def, gameScore_def, gameScore_def]
  simp only [twoChshGame_pi, chshGame_pi]
  simp_rw [twoChshGame_win, hprob]
  have hsum_pair (x y : Fin 2 × Fin 2) :
      (∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2,
        if chshGame.win x.1 y.1 a.1 b.1 && chshGame.win x.2 y.2 a.2 b.2 then
          (quantumCorrelation ρ₁ h₁ chshOptAlice chshOptBob).prob x.1 y.1 a.1 b.1 *
            (quantumCorrelation ρ₂ h₂ chshOptAlice chshOptBob).prob x.2 y.2 a.2 b.2
        else 0) =
      (∑ a₁ : Fin 2, ∑ b₁ : Fin 2, if chshGame.win x.1 y.1 a₁ b₁ then
        (quantumCorrelation ρ₁ h₁ chshOptAlice chshOptBob).prob x.1 y.1 a₁ b₁ else 0) *
      (∑ a₂ : Fin 2, ∑ b₂ : Fin 2, if chshGame.win x.2 y.2 a₂ b₂ then
        (quantumCorrelation ρ₂ h₂ chshOptAlice chshOptBob).prob x.2 y.2 a₂ b₂ else 0) := by
    have hterm (a₁ a₂ b₁ b₂ : Fin 2) :
        (if chshGame.win x.1 y.1 a₁ b₁ && chshGame.win x.2 y.2 a₂ b₂ then
          (quantumCorrelation ρ₁ h₁ chshOptAlice chshOptBob).prob x.1 y.1 a₁ b₁ *
            (quantumCorrelation ρ₂ h₂ chshOptAlice chshOptBob).prob x.2 y.2 a₂ b₂ else 0) =
        (if chshGame.win x.1 y.1 a₁ b₁ then
          (quantumCorrelation ρ₁ h₁ chshOptAlice chshOptBob).prob x.1 y.1 a₁ b₁ else 0) *
        (if chshGame.win x.2 y.2 a₂ b₂ then
          (quantumCorrelation ρ₂ h₂ chshOptAlice chshOptBob).prob x.2 y.2 a₂ b₂ else 0) := by
      simp only [chshGame_win, Bool.and_eq_true, beq_iff_eq]
      by_cases h1w : a₁ + b₁ = x.1 * y.1 <;>
        by_cases h2w : a₂ + b₂ = x.2 * y.2 <;> simp [h1w, h2w]
    simp_rw [Fintype.sum_prod_type, hterm]
    symm
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.mul_sum _ _ _
  simp_rw [hsum_pair, Fintype.sum_prod_type]
  calc ∑ x₁ : Fin 2, ∑ x₂ : Fin 2, ∑ y₁ : Fin 2, ∑ y₂ : Fin 2,
        (1 / 16 : ℝ) *
          ((∑ a₁ : Fin 2, ∑ b₁ : Fin 2, if chshGame.win x₁ y₁ a₁ b₁ then
            (quantumCorrelation ρ₁ h₁ chshOptAlice chshOptBob).prob x₁ y₁ a₁ b₁ else 0) *
          (∑ a₂ : Fin 2, ∑ b₂ : Fin 2, if chshGame.win x₂ y₂ a₂ b₂ then
            (quantumCorrelation ρ₂ h₂ chshOptAlice chshOptBob).prob x₂ y₂ a₂ b₂ else 0))
      = ∑ x₁ : Fin 2, ∑ y₁ : Fin 2, ∑ x₂ : Fin 2, ∑ y₂ : Fin 2,
          ((1 / 4 : ℝ) * (∑ a₁ : Fin 2, ∑ b₁ : Fin 2, if chshGame.win x₁ y₁ a₁ b₁ then
            (quantumCorrelation ρ₁ h₁ chshOptAlice chshOptBob).prob x₁ y₁ a₁ b₁ else 0)) *
          ((1 / 4 : ℝ) * (∑ a₂ : Fin 2, ∑ b₂ : Fin 2, if chshGame.win x₂ y₂ a₂ b₂ then
            (quantumCorrelation ρ₂ h₂ chshOptAlice chshOptBob).prob x₂ y₂ a₂ b₂ else 0)) := by
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ ?_
        ring
    _ = (∑ x₁ : Fin 2, ∑ y₁ : Fin 2, (1 / 4 : ℝ) *
          ∑ a₁ : Fin 2, ∑ b₁ : Fin 2, if chshGame.win x₁ y₁ a₁ b₁ then
            (quantumCorrelation ρ₁ h₁ chshOptAlice chshOptBob).prob x₁ y₁ a₁ b₁ else 0) *
        (∑ x₂ : Fin 2, ∑ y₂ : Fin 2, (1 / 4 : ℝ) *
          ∑ a₂ : Fin 2, ∑ b₂ : Fin 2, if chshGame.win x₂ y₂ a₂ b₂ then
            (quantumCorrelation ρ₂ h₂ chshOptAlice chshOptBob).prob x₂ y₂ a₂ b₂ else 0) := by
        have hfac (u v : Fin 2 → Fin 2 → ℝ) :
            (∑ x₁ : Fin 2, ∑ y₁ : Fin 2, ∑ x₂ : Fin 2, ∑ y₂ : Fin 2, u x₁ y₁ * v x₂ y₂) =
              (∑ x₁ : Fin 2, ∑ y₁ : Fin 2, u x₁ y₁) * (∑ x₂ : Fin 2, ∑ y₂ : Fin 2, v x₂ y₂) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        exact hfac _ _

/-- The product optimal strategy on `kron eprState eprState` attains Tsirelson's bound
`(1 / 2 + Real.sqrt 2 / 4) ^ 2` for 2-CHSH. -/
theorem twoChsh_opt_score_epr :
    let ρ := reindexCStar toFin4ProdEquiv (permute4Qubit (kron eprState eprState))
    let hρ : CStarMatrix.IsDensityMatrix ρ := isDensityMatrix_reindexCStar toFin4ProdEquiv
      (isDensityMatrix_permute4Qubit (isDensityMatrix_kron isDensityMatrix_eprState
        isDensityMatrix_eprState))
    gameScore twoChshGame (quantumCorrelation ρ hρ twoChshOptAlice twoChshOptBob) =
      (1 / 2 + Real.sqrt 2 / 4) ^ 2 := by
  intro ρ hρ
  rw [gameScore_twoChsh_prod_state isDensityMatrix_eprState isDensityMatrix_eprState,
    chsh_opt_score_epr, sq]

/-- The quantum bound of the 2-CHSH game is `(1 / 2 + Real.sqrt 2 / 4) ^ 2`. -/
theorem twoChsh_quantumBound : quantumBound twoChshGame = (1 / 2 + Real.sqrt 2 / 4) ^ 2 := by
  refine le_antisymm ?_ ?_
  · exact (quantumBound_le_iff twoChshGame).mpr fun _ hP ↦ twoChsh_tsirelson_bound hP
  · rw [← twoChsh_opt_score_epr]
    exact gameScore_le_quantumBound twoChshGame
      ⟨4, 4, _, isDensityMatrix_reindexCStar toFin4ProdEquiv (isDensityMatrix_permute4Qubit
        (isDensityMatrix_kron isDensityMatrix_eprState isDensityMatrix_eprState)),
        twoChshOptAlice, twoChshOptBob, rfl⟩

/-- 4-qubit depolarized EPR state `ε_η^{4-qubit}(eprState ⊗ eprState)` reindexed into Alice–Bob
`Fin 4 × Fin 4` coordinates. -/
@[expose] noncomputable def twoChshDepolarizedState (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    CStarMatrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  reindexCStar toFin4ProdEquiv
    (permute4Qubit (depolarizing4Qubit η hη0 hη1 (kron eprState eprState)))

/-- Definitional unfolding of `twoChshDepolarizedState`. -/
theorem twoChshDepolarizedState_def (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    twoChshDepolarizedState η hη0 hη1 =
      reindexCStar toFin4ProdEquiv
        (permute4Qubit (depolarizing4Qubit η hη0 hη1 (kron eprState eprState))) := by rfl

/-- `twoChshDepolarizedState` is a valid density matrix for every `η ∈ [0, 1]`. -/
theorem isDensityMatrix_twoChshDepolarizedState {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    CStarMatrix.IsDensityMatrix (twoChshDepolarizedState η hη0 hη1) :=
  isDensityMatrix_reindexCStar toFin4ProdEquiv
    (isDensityMatrix_permute4Qubit ((depolarizing4Qubit η hη0 hη1).map_isDensityMatrix
      (isDensityMatrix_kron isDensityMatrix_eprState isDensityMatrix_eprState)))

/-- 2-CHSH score under the 4-qubit depolarizing channel with visibility `η ∈ [0, 1]`:
`(1 / 2 + Real.sqrt 2 / 4) ^ 2 * η ^ 4 + (1 / 2 + Real.sqrt 2 / 4) * η ^ 2 * (1 - η ^ 2) +
(1 / 4) * (1 - η ^ 2) ^ 2`. -/
theorem twoChsh_depolarized_score {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    gameScore twoChshGame
      (quantumCorrelation (twoChshDepolarizedState η hη0 hη1)
        (isDensityMatrix_twoChshDepolarizedState hη0 hη1) twoChshOptAlice twoChshOptBob) =
      (1 / 2 + Real.sqrt 2 / 4) ^ 2 * η ^ 4 +
        (1 / 2 + Real.sqrt 2 / 4) * η ^ 2 * (1 - η ^ 2) +
        (1 / 4) * (1 - η ^ 2) ^ 2 := by
  let ρ₁₁ := reindexCStar toFin4ProdEquiv (permute4Qubit (kron eprState eprState))
  let ρ₁₀ := reindexCStar toFin4ProdEquiv
    (permute4Qubit (kron eprState (maximallyMixed (Fin 2 × Fin 2))))
  let ρ₀₁ := reindexCStar toFin4ProdEquiv
    (permute4Qubit (kron (maximallyMixed (Fin 2 × Fin 2)) eprState))
  let ρ₀₀ := reindexCStar toFin4ProdEquiv
    (permute4Qubit (kron (maximallyMixed (Fin 2 × Fin 2)) (maximallyMixed (Fin 2 × Fin 2))))
  have h₁₁ : CStarMatrix.IsDensityMatrix ρ₁₁ := isDensityMatrix_reindexCStar _
    (isDensityMatrix_permute4Qubit (isDensityMatrix_kron isDensityMatrix_eprState
      isDensityMatrix_eprState))
  have h₁₀ : CStarMatrix.IsDensityMatrix ρ₁₀ := isDensityMatrix_reindexCStar _
    (isDensityMatrix_permute4Qubit (isDensityMatrix_kron isDensityMatrix_eprState
      (isDensityMatrix_maximallyMixed _)))
  have h₀₁ : CStarMatrix.IsDensityMatrix ρ₀₁ := isDensityMatrix_reindexCStar _
    (isDensityMatrix_permute4Qubit (isDensityMatrix_kron (isDensityMatrix_maximallyMixed _)
      isDensityMatrix_eprState))
  have h₀₀ : CStarMatrix.IsDensityMatrix ρ₀₀ := isDensityMatrix_reindexCStar _
    (isDensityMatrix_permute4Qubit (isDensityMatrix_kron (isDensityMatrix_maximallyMixed _)
      (isDensityMatrix_maximallyMixed _)))
  have hρ_exp : twoChshDepolarizedState η hη0 hη1 =
      (η ^ 4 : ℂ) • ρ₁₁ + ((η ^ 2 * (1 - η ^ 2) : ℝ) : ℂ) • ρ₁₀ +
        ((η ^ 2 * (1 - η ^ 2) : ℝ) : ℂ) • ρ₀₁ + (((1 - η ^ 2) ^ 2 : ℝ) : ℂ) • ρ₀₀ := by
    have h4 := depolarizing4Qubit_kron hη0 hη1
      isDensityMatrix_eprState.trace_eq_one isDensityMatrix_eprState.trace_eq_one
    ext i j
    have hij := congrArg (fun M : CStarMatrix _ _ ℂ ↦
      M (eprToAliceBobEquiv.symm (toFin4ProdEquiv.symm i))
        (eprToAliceBobEquiv.symm (toFin4ProdEquiv.symm j))) h4
    simpa only [twoChshDepolarizedState, ρ₁₁, ρ₁₀, ρ₀₁, ρ₀₀, permute4Qubit, reindexCStar_apply,
      CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul] using hij
  have hlin :
      gameScore twoChshGame
        (quantumCorrelation (twoChshDepolarizedState η hη0 hη1)
          (isDensityMatrix_twoChshDepolarizedState hη0 hη1) twoChshOptAlice twoChshOptBob) =
        η ^ 4 * gameScore twoChshGame (quantumCorrelation ρ₁₁ h₁₁ twoChshOptAlice twoChshOptBob) +
        η ^ 2 * (1 - η ^ 2) *
          gameScore twoChshGame (quantumCorrelation ρ₁₀ h₁₀ twoChshOptAlice twoChshOptBob) +
        η ^ 2 * (1 - η ^ 2) *
          gameScore twoChshGame (quantumCorrelation ρ₀₁ h₀₁ twoChshOptAlice twoChshOptBob) +
        (1 - η ^ 2) ^ 2 *
          gameScore twoChshGame (quantumCorrelation ρ₀₀ h₀₀ twoChshOptAlice twoChshOptBob) := by
    let scoreOf : CStarMatrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ → ℝ := fun X ↦
      (1 / 16 : ℝ) * ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
        ∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2,
          if twoChshGame.win x y a b then
            (CStarMatrix.trace (X * kron (twoChshOptAlice x a) (twoChshOptBob y b))).re
          else 0
    have hscore_eq (X : CStarMatrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ)
        (hX : CStarMatrix.IsDensityMatrix X) :
        gameScore twoChshGame (quantumCorrelation X hX twoChshOptAlice twoChshOptBob) =
          scoreOf X := by
      rw [gameScore_def]; simp only [twoChshGame_pi, quantumCorrelation_prob, ← Finset.mul_sum]
      rfl
    have hadd (X Y : CStarMatrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) :
        scoreOf (X + Y) = scoreOf X + scoreOf Y := by
      dsimp only [scoreOf]
      simp only [CStarMatrix.add_mul, CStarMatrix.trace_add, Complex.add_re]
      have hite (p : Bool) (u v : ℝ) :
          (if p then u + v else 0) = (if p then u else 0) + (if p then v else 0) := by
        cases p <;> simp
      simp_rw [hite, Finset.sum_add_distrib, mul_add]
    have hsmul (r : ℝ) (X : CStarMatrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) :
        scoreOf ((r : ℂ) • X) = r * scoreOf X := by
      dsimp only [scoreOf]
      simp only [CStarMatrix.smul_mul, ofReal_trace_mul_re]
      have hite (p : Bool) (z : ℝ) : (if p then r * z else 0) = r * (if p then z else 0) := by
        cases p <;> simp
      simp_rw [hite, ← Finset.mul_sum]; ring
    have hη4 : ((η ^ 4 : ℝ) : ℂ) = (η ^ 4 : ℂ) := by push_cast; rfl
    rw [hscore_eq _ (isDensityMatrix_twoChshDepolarizedState hη0 hη1), hρ_exp, ← hη4,
      hadd, hadd, hadd, hsmul, hsmul, hsmul, hsmul,
      hscore_eq _ h₁₁, hscore_eq _ h₁₀, hscore_eq _ h₀₁, hscore_eq _ h₀₀]
  rw [hlin,
    gameScore_twoChsh_prod_state isDensityMatrix_eprState isDensityMatrix_eprState,
    gameScore_twoChsh_prod_state isDensityMatrix_eprState (isDensityMatrix_maximallyMixed _),
    gameScore_twoChsh_prod_state (isDensityMatrix_maximallyMixed _) isDensityMatrix_eprState,
    gameScore_twoChsh_prod_state (isDensityMatrix_maximallyMixed _)
      (isDensityMatrix_maximallyMixed _),
    chsh_opt_score_epr, chsh_opt_score_maximallyMixed]
  ring

/-- Expanded polynomial form of the 2-CHSH depolarized score:
`(1 / 8) * η ^ 4 + (Real.sqrt 2 / 4) * η ^ 2 + 1 / 4`. -/
theorem twoChsh_depolarized_score_poly {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    gameScore twoChshGame
      (quantumCorrelation (twoChshDepolarizedState η hη0 hη1)
        (isDensityMatrix_twoChshDepolarizedState hη0 hη1) twoChshOptAlice twoChshOptBob) =
      (1 / 8) * η ^ 4 + (Real.sqrt 2 / 4) * η ^ 2 + 1 / 4 := by
  rw [twoChsh_depolarized_score hη0 hη1]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

end TwoCHSH

end Papers.arxiv_2505_13537
