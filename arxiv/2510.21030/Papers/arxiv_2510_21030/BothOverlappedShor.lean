module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: En-Jui Chang, "Overlapped-repetition Shor
   codes achieving fourfold asymptotic rate", arXiv:2510.21030 (v2),
   https://arxiv.org/abs/2510.21030v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21030.CSSPrelims
public import Papers.arxiv_2510_21030.OverlappedRepetition

import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Dual Outer-and-Inner Overlapped-Repetition Shor Quantum CSS Codes

This module formalizes the dual outer-and-inner overlapped-repetition Shor quantum CSS code from
En-Jui Chang, *"Overlapped-repetition Shor codes achieving fourfold asymptotic rate"*
(`arXiv:2510.21030v2`), Section I (p. 2, lines 185–191, Eq. (1)) and Section III.C
(, p. 4, lines 377–416, Eqs. (8)–(10)), under standard Lean axioms.

Applying the overlapped-repetition strategy simultaneously to both the outer and inner layers
combines an outer $[k(d - \ell) + \ell, k, d]_2$ overlapped repetition code together with an
additional $[d, 1, d]_2$ repetition code over an inner $[k_i(d - \ell) + \ell, k_i, d]_2$
overlapped repetition code with $k_i = k(d - \ell) + \ell + (d - 1)$ unshared blocks and one
shared block. This yields the canonical `QuantumCoding.CSSCode` `bothOverlappedShorCSS k d ℓ` with
parameters $[[k(d - \ell)^2 + \ell(d - \ell) + (d - 1)(d - \ell) + \ell, k, d]]$, asymptotic code
rate $1 / (d - \ell)^2$ ($4 / d^2$ at maximal overlap $\ell = d / 2$ for even $d$, four times the
Shor rate), and asymptotic average stabilizer weight converging to $4$.

## Main declarations

* `Papers.arxiv_2510_21030.bothKi`, `Papers.arxiv_2510_21030.BothShorCoord`,
  `Papers.arxiv_2510_21030.card_bothShorCoord`,
  `Papers.arxiv_2510_21030.card_bothShorCoord_half`,
  `Papers.arxiv_2510_21030.outerCoordToInnerIdx`, `Papers.arxiv_2510_21030.extraInnerIdx`,
  `Papers.arxiv_2510_21030.innerBlockEquiv`.
* `Papers.arxiv_2510_21030.bothShorZMatrix`, `Papers.arxiv_2510_21030.BothShorXIdx`,
  `Papers.arxiv_2510_21030.bothShorXMatrix`, `Papers.arxiv_2510_21030.bothOverlappedShorCSS`,
  `Papers.arxiv_2510_21030.bothShorZMatrix_mul_transpose_bothShorXMatrix`,
  `Papers.arxiv_2510_21030.bothOverlappedShorCSS_commutes`.
* `Papers.arxiv_2510_21030.bothOuterCrossingWeight`,
  `Papers.arxiv_2510_21030.bothOverlappedShorCSS_zCheckWeight_inl`,
  `Papers.arxiv_2510_21030.bothOverlappedShorCSS_zCheckWeight_inr_inl`,
  `Papers.arxiv_2510_21030.bothOverlappedShorCSS_zCheckWeight_inr_inr`,
  `Papers.arxiv_2510_21030.card_bothShorZChecks_weight_two`,
  `Papers.arxiv_2510_21030.bothOverlappedShorCSS_xCheckWeight_inl_inl`,
  `Papers.arxiv_2510_21030.bothOverlappedShorCSS_xCheckWeight_inl_inr_inl`,
  `Papers.arxiv_2510_21030.bothOverlappedShorCSS_xCheckWeight_inl_inr_inr`,
  `Papers.arxiv_2510_21030.bothOverlappedShorCSS_xCheckWeight_inr_of_lt`,
  `Papers.arxiv_2510_21030.bothOverlappedShorCSS_xCheckWeight_inr_last`,
  `Papers.arxiv_2510_21030.card_bothShorXChecks_inl_weight_two_mul`,
  `Papers.arxiv_2510_21030.card_bothShorXChecks_inr_weight_two_mul`.
* `Papers.arxiv_2510_21030.linearIndependent_row_bothShorZMatrix`,
  `Papers.arxiv_2510_21030.linearIndependent_row_bothShorXMatrix`,
  `Papers.arxiv_2510_21030.bothOverlappedShorCSS_numStabilizers`,
  `Papers.arxiv_2510_21030.bothOverlappedShorCSS_logicalDim`,
  `Papers.arxiv_2510_21030.bothOverlappedShorCSS_xDist`,
  `Papers.arxiv_2510_21030.bothOverlappedShorCSS_zDist`,
  `Papers.arxiv_2510_21030.bothOverlappedShorCSS_dist`,
  `Papers.arxiv_2510_21030.bothOverlappedShorCSS_pauliDistance`.
* `Papers.arxiv_2510_21030.tendsto_bothOverlappedShorCSS_codeRate`,
  `Papers.arxiv_2510_21030.bothAsymptoticRate_half_eq_four_mul_of_even`,
  `Papers.arxiv_2510_21030.tendsto_bothOverlappedShorCSS_codeRate_half_of_even`,
  `Papers.arxiv_2510_21030.tendsto_bothOverlappedShorCSS_codeRate_half_of_odd`,
  `Papers.arxiv_2510_21030.bothTotalStabilizerWeight_eq`,
  `Papers.arxiv_2510_21030.tendsto_bothAvgStabilizerWeight`,
  `Papers.arxiv_2510_21030.tendsto_bothAvgStabilizerWeightLimit_atTop`,
  `Papers.arxiv_2510_21030.tendsto_bothAvgStabilizerWeightLimit_half`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_21030

open Finset Matrix QuantumCoding TauCeti

/-! ### 1. Inner Block Count, Coordinate Carrier, and Partition Equivalence -/

/-- Number of unshared inner repetition blocks $k_i = k(d - \ell) + \ell + (d - 1)$ required by
the dual outer-and-inner overlapped-repetition Shor code. -/
def bothKi (k d ℓ : ℕ) : ℕ := k * (d - ℓ) + ℓ + (d - 1)

/-- Definitional expansion of `bothKi`. -/
theorem bothKi_def (k d ℓ : ℕ) : bothKi k d ℓ = k * (d - ℓ) + ℓ + (d - 1) := by rfl

/-- Physical qubit coordinate carrier for the dual outer-and-inner overlapped-repetition Shor
code, consisting of $k_i$ unshared inner blocks of length $d - \ell$ and one shared inner block
of length $\ell$. -/
abbrev BothShorCoord (k d ℓ : ℕ) : Type := OverlapCoord (bothKi k d ℓ) d ℓ

/-- The dual outer-and-inner overlapped-repetition Shor coordinate carrier has
$k(d - \ell)^2 + \ell(d - \ell) + (d - 1)(d - \ell) + \ell$ physical qubits. -/
theorem card_bothShorCoord (k d ℓ : ℕ) :
    Fintype.card (BothShorCoord k d ℓ) =
      k * (d - ℓ) ^ 2 + ℓ * (d - ℓ) + (d - 1) * (d - ℓ) + ℓ := by
  rw [card_overlapCoord, bothKi_def]; ring

/-- At maximal overlap $\ell = \lfloor d / 2 \rfloor$ (with $\lceil d / 2 \rceil = d - d / 2$),
the dual outer-and-inner overlapped-repetition Shor coordinate carrier has
$k(d - d / 2)^2 + (d / 2)((d - d / 2) + 1) + (d - 1)(d - d / 2)$ physical qubits. -/
theorem card_bothShorCoord_half (k d : ℕ) :
    Fintype.card (BothShorCoord k d (d / 2)) =
      k * (d - d / 2) ^ 2 + (d / 2) * ((d - d / 2) + 1) + (d - 1) * (d - d / 2) := by
  rw [card_bothShorCoord]; ring

/-- Canonical embedding of an outer overlapped-repetition coordinate `c : OverlapCoord k d ℓ`
into the first $k(d - \ell) + \ell$ unshared inner block indices `Fin (bothKi k d ℓ)`. -/
def outerCoordToInnerIdx {k d ℓ : ℕ} (c : OverlapCoord k d ℓ) : Fin (bothKi k d ℓ) :=
  match c with
  | .inl (i, j) =>
    ⟨i.val * (d - ℓ) + j.val, by
      have h1 : i.val * (d - ℓ) + j.val < (i.val + 1) * (d - ℓ) := by rw [Nat.add_one_mul]; omega
      have h2 : (i.val + 1) * (d - ℓ) ≤ k * (d - ℓ) := Nat.mul_le_mul_right (d - ℓ) i.isLt
      rw [bothKi_def]; omega⟩
  | .inr s => ⟨k * (d - ℓ) + s.val, by rw [bothKi_def]; omega⟩

/-- Underlying index of `outerCoordToInnerIdx` on an unshared outer coordinate. -/
@[simp]
theorem outerCoordToInnerIdx_inl_val {k d ℓ : ℕ} (i : Fin k) (j : Fin (d - ℓ)) :
    (outerCoordToInnerIdx (.inl (i, j) : OverlapCoord k d ℓ)).val = i.val * (d - ℓ) + j.val := by
  rfl

/-- Underlying index of `outerCoordToInnerIdx` on a shared outer coordinate. -/
@[simp]
theorem outerCoordToInnerIdx_inr_val {k d ℓ : ℕ} (s : Fin ℓ) :
    (outerCoordToInnerIdx (.inr s : OverlapCoord k d ℓ)).val = k * (d - ℓ) + s.val := by rfl

/-- Canonical embedding of the $d - 1$ additional outer repetition block indices
`t : Fin (d - 1)` into the last $d - 1$ unshared inner block indices `Fin (bothKi k d ℓ)`. -/
def extraInnerIdx {k d ℓ : ℕ} (t : Fin (d - 1)) : Fin (bothKi k d ℓ) :=
  ⟨k * (d - ℓ) + ℓ + t.val, by rw [bothKi_def]; omega⟩

/-- Underlying index of `extraInnerIdx`. -/
@[simp]
theorem extraInnerIdx_val {k d ℓ : ℕ} (t : Fin (d - 1)) :
    (extraInnerIdx (k := k) (d := d) (ℓ := ℓ) t).val = k * (d - ℓ) + ℓ + t.val := by rfl

/-- Explicit equivalence between `OverlapCoord k d ℓ ⊕ Fin (d - 1)` and `Fin (bothKi k d ℓ)`
partitioning the $k_i$ unshared inner blocks into the $k(d - \ell) + \ell$ outer
overlapped-repetition blocks and the $d - 1$ extra outer repetition blocks. -/
def innerBlockEquiv (k d ℓ : ℕ) :
    OverlapCoord k d ℓ ⊕ Fin (d - 1) ≃ Fin (bothKi k d ℓ) where
  toFun := Sum.elim outerCoordToInnerIdx extraInnerIdx
  invFun B :=
    if h1 : B.val < k * (d - ℓ) then
      have hdℓ : 0 < d - ℓ := by
        by_contra h; have h0 : d - ℓ = 0 := by omega
        rw [h0, mul_zero] at h1; omega
      .inl (.inl (⟨B.val / (d - ℓ), Nat.div_lt_of_lt_mul (by linarith)⟩,
        ⟨B.val % (d - ℓ), Nat.mod_lt B.val hdℓ⟩))
    else if h2 : B.val < k * (d - ℓ) + ℓ then
      .inl (.inr ⟨B.val - k * (d - ℓ), by omega⟩)
    else
      .inr ⟨B.val - (k * (d - ℓ) + ℓ), by
        have hlt := lt_of_lt_of_eq B.isLt (bothKi_def k d ℓ); omega⟩
  left_inv x := by
    rcases x with (⟨i, j⟩ | s) | t
    · dsimp [outerCoordToInnerIdx]
      have h1 : i.val * (d - ℓ) + j.val < k * (d - ℓ) := by
        have ha : i.val * (d - ℓ) + j.val < (i.val + 1) * (d - ℓ) := by
          rw [Nat.add_one_mul]; omega
        have hb : (i.val + 1) * (d - ℓ) ≤ k * (d - ℓ) := Nat.mul_le_mul_right (d - ℓ) i.isLt
        omega
      have hdℓ : 0 < d - ℓ := by omega
      have hdiv : (i.val * (d - ℓ) + j.val) / (d - ℓ) = i.val := by
        rw [mul_comm i.val (d - ℓ), Nat.mul_add_div hdℓ, Nat.div_eq_of_lt j.isLt, add_zero]
      have hmod : (i.val * (d - ℓ) + j.val) % (d - ℓ) = j.val := by
        rw [mul_comm i.val (d - ℓ), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      split_ifs; congr 2; exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
    · dsimp [outerCoordToInnerIdx]
      have h1 : ¬ (k * (d - ℓ) + s.val < k * (d - ℓ)) := by omega
      have h2 : k * (d - ℓ) + s.val < k * (d - ℓ) + ℓ := by omega
      split_ifs; congr 2; exact Fin.ext (by simp)
    · dsimp [extraInnerIdx]
      have h1 : ¬ (k * (d - ℓ) + ℓ + t.val < k * (d - ℓ)) := by omega
      have h2 : ¬ (k * (d - ℓ) + ℓ + t.val < k * (d - ℓ) + ℓ) := by omega
      split_ifs; congr 1; exact Fin.ext (by simp)
  right_inv B := by
    dsimp only; split_ifs with h1 h2
    · ext; simp only [Sum.elim_inl, outerCoordToInnerIdx_inl_val]
      have hdiv := Nat.div_add_mod B.val (d - ℓ); linarith
    · ext; simp only [Sum.elim_inl, outerCoordToInnerIdx_inr_val]; omega
    · ext; simp only [Sum.elim_inr, extraInnerIdx_val]; omega

/-- `innerBlockEquiv` maps `Sum.inl c` to `outerCoordToInnerIdx c`. -/
@[simp]
theorem innerBlockEquiv_apply_inl (k d ℓ : ℕ) (c : OverlapCoord k d ℓ) :
    innerBlockEquiv k d ℓ (.inl c) = outerCoordToInnerIdx c := by rfl

/-- `innerBlockEquiv` maps `Sum.inr t` to `extraInnerIdx t`. -/
@[simp]
theorem innerBlockEquiv_apply_inr (k d ℓ : ℕ) (t : Fin (d - 1)) :
    innerBlockEquiv k d ℓ (.inr t) = extraInnerIdx t := by rfl

/-- `(innerBlockEquiv k d ℓ).symm` maps `outerCoordToInnerIdx c` to `Sum.inl c`. -/
@[simp]
theorem innerBlockEquiv_symm_outerCoordToInnerIdx {k d ℓ : ℕ} (c : OverlapCoord k d ℓ) :
    (innerBlockEquiv k d ℓ).symm (outerCoordToInnerIdx c) = .inl c :=
  (innerBlockEquiv k d ℓ).symm_apply_apply (.inl c)

/-- `(innerBlockEquiv k d ℓ).symm` maps `extraInnerIdx t` to `Sum.inr t`. -/
@[simp]
theorem innerBlockEquiv_symm_extraInnerIdx {k d ℓ : ℕ} (t : Fin (d - 1)) :
    (innerBlockEquiv k d ℓ).symm (extraInnerIdx t) = .inr t :=
  (innerBlockEquiv k d ℓ).symm_apply_apply (.inr t)

/-- `outerCoordToInnerIdx` is injective. -/
theorem outerCoordToInnerIdx_injective (k d ℓ : ℕ) :
    Function.Injective (@outerCoordToInnerIdx k d ℓ) := fun _ _ h ↦
  Sum.inl.inj ((innerBlockEquiv k d ℓ).injective h)

/-- `extraInnerIdx` is injective. -/
theorem extraInnerIdx_injective (k d ℓ : ℕ) :
    Function.Injective (@extraInnerIdx k d ℓ) := fun _ _ h ↦
  Sum.inr.inj ((innerBlockEquiv k d ℓ).injective h)

/-- Reindexing a sum over `Fin (bothKi k d ℓ)` into sums over `OverlapCoord k d ℓ` and
`Fin (d - 1)`. -/
theorem sum_bothKi_eq_add {k d ℓ : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin (bothKi k d ℓ) → M) :
    (∑ B : Fin (bothKi k d ℓ), f B) =
      (∑ c : OverlapCoord k d ℓ, f (outerCoordToInnerIdx c)) +
        (∑ t : Fin (d - 1), f (extraInnerIdx t)) := by
  rw [← (innerBlockEquiv k d ℓ).sum_comp, Fintype.sum_sum_type]; rfl

/-! ### 2. Stabilizer Matrices, Canonical `QuantumCoding.CSSCode`, and Commutativity -/

/-- Inner $Z$-stabilizer parity-check matrix of the dual overlapped-repetition Shor code, given
by the parity-check matrix of the $[k_i(d - \ell) + \ell, k_i, d]_2$ inner overlapped repetition
code. -/
def bothShorZMatrix (k d ℓ : ℕ) :
    Matrix (OverlapCheckIdx (bothKi k d ℓ) d ℓ) (BothShorCoord k d ℓ) (ZMod 2) :=
  overlapParityCheckMatrix (bothKi k d ℓ) d ℓ

/-- Definitional expansion of `bothShorZMatrix`. -/
theorem bothShorZMatrix_def (k d ℓ : ℕ) :
    bothShorZMatrix k d ℓ = overlapParityCheckMatrix (bothKi k d ℓ) d ℓ := by rfl

/-- Entrywise evaluation of `bothShorZMatrix`. -/
@[simp]
theorem bothShorZMatrix_apply (k d ℓ : ℕ) (r : OverlapCheckIdx (bothKi k d ℓ) d ℓ)
    (c : BothShorCoord k d ℓ) :
    bothShorZMatrix k d ℓ r c = overlapParityCheckMatrix (bothKi k d ℓ) d ℓ r c := by rfl

/-- Row index type for the outer $X$-stabilizer parity-check matrix of the dual
overlapped-repetition Shor code, combining `OverlapCheckIdx k d ℓ` with `Fin (d - 1)`. -/
abbrev BothShorXIdx (k d ℓ : ℕ) : Type := OverlapCheckIdx k d ℓ ⊕ Fin (d - 1)

/-- When $1 \le \ell$, `BothShorXIdx k d ℓ` has $k(d - \ell - 1) + \ell + (d - 1)$ outer
$X$-stabilizer checks. -/
theorem card_bothShorXIdx {k d ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Fintype.card (BothShorXIdx k d ℓ) = k * (d - ℓ - 1) + ℓ + (d - 1) := by
  rw [Fintype.card_sum, card_overlapCheckIdx hℓ, Fintype.card_fin]

/-- Outer $X$-stabilizer parity-check matrix of the dual overlapped-repetition Shor code:
outer overlapped-repetition checks `Sum.inl r` repeat `overlapParityCheckMatrix k d ℓ r c` on the
first $k(d - \ell) + \ell$ unshared inner blocks, vanish on the last $d - 1$ unshared inner
blocks, and act by $1$ on the inner shared block when $r$ is the outer crossing check and $k$ is
even; additional outer $[d, 1, d]_2$ checks `Sum.inr t` pair consecutive extra blocks $t, t + 1$
for $t + 1 < d - 1$ and pair block $d - 2$ with the inner shared block when $t + 1 = d - 1$. -/
def bothShorXMatrix (k d ℓ : ℕ) :
    Matrix (BothShorXIdx k d ℓ) (BothShorCoord k d ℓ) (ZMod 2) :=
  Matrix.of fun row col ↦
    match row, col with
    | .inl r, .inl (B, _) =>
      match (innerBlockEquiv k d ℓ).symm B with
      | .inl c =>
        if r = .inr (.inr ()) then if 1 ≤ ℓ then overlapParityCheckMatrix k d ℓ r c else 0
        else overlapParityCheckMatrix k d ℓ r c
      | .inr _ => 0
    | .inl r, .inr _ => if r = .inr (.inr ()) ∧ Even k ∧ 1 ≤ d - ℓ then 1 else 0
    | .inr t, .inl (B, _) =>
      match (innerBlockEquiv k d ℓ).symm B with
      | .inl _ => 0
      | .inr t' =>
        if t.val + 1 < d - 1 then if t'.val = t.val ∨ t'.val = t.val + 1 then 1 else 0
        else if 1 ≤ ℓ ∧ t'.val = t.val then 1 else 0
    | .inr t, .inr _ => if t.val + 1 = d - 1 ∧ 1 ≤ d - ℓ then 1 else 0

/-- Definitional expansion of `bothShorXMatrix`. -/
theorem bothShorXMatrix_def (k d ℓ : ℕ) :
    bothShorXMatrix k d ℓ =
      Matrix.of fun (row : BothShorXIdx k d ℓ) (col : BothShorCoord k d ℓ) ↦
        match row, col with
        | .inl r, .inl (B, _) =>
          match (innerBlockEquiv k d ℓ).symm B with
          | .inl c =>
            if r = .inr (.inr ()) then if 1 ≤ ℓ then overlapParityCheckMatrix k d ℓ r c else 0
            else overlapParityCheckMatrix k d ℓ r c
          | .inr _ => 0
        | .inl r, .inr _ => if r = .inr (.inr ()) ∧ Even k ∧ 1 ≤ d - ℓ then 1 else 0
        | .inr t, .inl (B, _) =>
          match (innerBlockEquiv k d ℓ).symm B with
          | .inl _ => 0
          | .inr t' =>
            if t.val + 1 < d - 1 then if t'.val = t.val ∨ t'.val = t.val + 1 then 1 else 0
            else if 1 ≤ ℓ ∧ t'.val = t.val then 1 else 0
        | .inr t, .inr _ => if t.val + 1 = d - 1 ∧ 1 ≤ d - ℓ then 1 else 0 := by rfl

/-- Evaluation of `bothShorXMatrix` at `Sum.inl r` and `outerCoordToInnerIdx c` ($1 \le \ell$).
-/
@[simp]
theorem bothShorXMatrix_inl_outerCoordToInnerIdx {k d ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (r : OverlapCheckIdx k d ℓ) (c : OverlapCoord k d ℓ) (j_in : Fin (d - ℓ)) :
    bothShorXMatrix k d ℓ (.inl r) (.inl (outerCoordToInnerIdx c, j_in)) =
      overlapParityCheckMatrix k d ℓ r c := by simp [bothShorXMatrix, hℓ]

/-- Evaluation of `bothShorXMatrix` at `Sum.inl r` and `extraInnerIdx t'`. -/
@[simp]
theorem bothShorXMatrix_inl_extraInnerIdx (k d ℓ : ℕ)
    (r : OverlapCheckIdx k d ℓ) (t' : Fin (d - 1)) (j_in : Fin (d - ℓ)) :
    bothShorXMatrix k d ℓ (.inl r) (.inl (extraInnerIdx t', j_in)) = 0 := by
  simp [bothShorXMatrix]

/-- Evaluation of `bothShorXMatrix` at `Sum.inl r` and an inner shared qubit `Sum.inr s_in`. -/
@[simp]
theorem bothShorXMatrix_inl_inr (k d ℓ : ℕ) (r : OverlapCheckIdx k d ℓ) (s_in : Fin ℓ) :
    bothShorXMatrix k d ℓ (.inl r) (.inr s_in) =
      if r = .inr (.inr ()) ∧ Even k ∧ 1 ≤ d - ℓ then 1 else 0 := by rfl

/-- Evaluation of `bothShorXMatrix` at `Sum.inr t` and `outerCoordToInnerIdx c`. -/
@[simp]
theorem bothShorXMatrix_inr_outerCoordToInnerIdx (k d ℓ : ℕ)
    (t : Fin (d - 1)) (c : OverlapCoord k d ℓ) (j_in : Fin (d - ℓ)) :
    bothShorXMatrix k d ℓ (.inr t) (.inl (outerCoordToInnerIdx c, j_in)) = 0 := by
  simp [bothShorXMatrix]

/-- Evaluation of `bothShorXMatrix` at `Sum.inr t` and `extraInnerIdx t'`. -/
@[simp]
theorem bothShorXMatrix_inr_extraInnerIdx (k d ℓ : ℕ) (t t' : Fin (d - 1)) (j_in : Fin (d - ℓ)) :
    bothShorXMatrix k d ℓ (.inr t) (.inl (extraInnerIdx t', j_in)) =
      if t.val + 1 < d - 1 then if t'.val = t.val ∨ t'.val = t.val + 1 then 1 else 0
      else if 1 ≤ ℓ ∧ t'.val = t.val then 1 else 0 := by simp [bothShorXMatrix]

/-- Evaluation of `bothShorXMatrix` at `Sum.inr t` and an inner shared qubit `Sum.inr s_in`. -/
@[simp]
theorem bothShorXMatrix_inr_inr (k d ℓ : ℕ) (t : Fin (d - 1)) (s_in : Fin ℓ) :
    bothShorXMatrix k d ℓ (.inr t) (.inr s_in) =
      if t.val + 1 = d - 1 ∧ 1 ≤ d - ℓ then 1 else 0 := by rfl

/-- Every row of `bothShorXMatrix` is constant across the $d - \ell$ qubits of block `B`. -/
theorem bothShorXMatrix_inl_const (k d ℓ : ℕ) (row : BothShorXIdx k d ℓ)
    (B : Fin (bothKi k d ℓ)) (j₁ j₂ : Fin (d - ℓ)) :
    bothShorXMatrix k d ℓ row (.inl (B, j₁)) = bothShorXMatrix k d ℓ row (.inl (B, j₂)) := by
  rcases row with r | t <;> rfl

/-- Every row of `bothShorXMatrix` is constant across the $\ell$ inner shared qubits. -/
theorem bothShorXMatrix_inr_const (k d ℓ : ℕ) (row : BothShorXIdx k d ℓ) (s₁ s₂ : Fin ℓ) :
    bothShorXMatrix k d ℓ row (.inr s₁) = bothShorXMatrix k d ℓ row (.inr s₂) := by
  rcases row with r | t <;> rfl

/-- The dual outer-and-inner overlapped-repetition Shor CSS code with parameters
$[[k(d - \ell)^2 + \ell(d - \ell) + (d - 1)(d - \ell) + \ell, k, d]]$, constructed directly as a
canonical `QuantumCoding.CSSCode` from `bothShorXMatrix` and `bothShorZMatrix`. -/
def bothOverlappedShorCSS (k d ℓ : ℕ) :
    QuantumCoding.CSSCode (BothShorCoord k d ℓ) (BothShorXIdx k d ℓ)
      (OverlapCheckIdx (bothKi k d ℓ) d ℓ) :=
  ⟨bothShorXMatrix k d ℓ, bothShorZMatrix k d ℓ⟩

/-- Definitional expansion of `bothOverlappedShorCSS`. -/
theorem bothOverlappedShorCSS_def (k d ℓ : ℕ) :
    bothOverlappedShorCSS k d ℓ = ⟨bothShorXMatrix k d ℓ, bothShorZMatrix k d ℓ⟩ := by rfl

/-- The $X$-check matrix of `bothOverlappedShorCSS k d ℓ` is `bothShorXMatrix k d ℓ`. -/
@[simp]
theorem bothOverlappedShorCSS_hX (k d ℓ : ℕ) :
    (bothOverlappedShorCSS k d ℓ).hX = bothShorXMatrix k d ℓ := by rfl

/-- The $Z$-check matrix of `bothOverlappedShorCSS k d ℓ` is `bothShorZMatrix k d ℓ`. -/
@[simp]
theorem bothOverlappedShorCSS_hZ (k d ℓ : ℕ) :
    (bothOverlappedShorCSS k d ℓ).hZ = bothShorZMatrix k d ℓ := by rfl

private theorem sum_fin_pair_one_zmod2 {n a : ℕ} (ha : a + 1 < n) :
    (∑ j' : Fin n, if j'.val = a ∨ j'.val = a + 1 then (1 : ZMod 2) else 0) = 0 := by
  let j₀ : Fin n := ⟨a, by omega⟩; let j₁ : Fin n := ⟨a + 1, ha⟩
  have hne : j₀ ≠ j₁ := fun h ↦ by have hval := congrArg Fin.val h; dsimp [j₀, j₁] at hval; omega
  have hrew : (fun j' : Fin n ↦ if j'.val = a ∨ j'.val = a + 1 then (1 : ZMod 2) else 0) =
      fun j' : Fin n ↦ if j' ∈ ({j₀, j₁} : Finset (Fin n)) then (1 : ZMod 2) else 0 := by
    ext j'; simp only [Finset.mem_insert, Finset.mem_singleton, j₀, j₁, Fin.ext_iff]
  rw [hrew, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_pair hne]; decide

private theorem sum_fin_single_one_zmod2 {n a : ℕ} (ha : a < n) :
    (∑ j' : Fin n, if j'.val = a then (1 : ZMod 2) else 0) = 1 := by
  let j₀ : Fin n := ⟨a, ha⟩
  have hrew : (fun j' : Fin n ↦ if j'.val = a then (1 : ZMod 2) else 0) =
      fun j' : Fin n ↦ if j' = j₀ then (1 : ZMod 2) else 0 := by ext j'; simp [j₀, Fin.ext_iff]
  rw [hrew]; simp

private theorem sum_fin_zero_mul_zmod2 {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ZMod 2) :
    (∑ j' : Fin n, (if j'.val = 0 then (1 : ZMod 2) else 0) * y j') = y ⟨0, hn⟩ := by
  let j₀ : Fin n := ⟨0, hn⟩
  have hrew : (fun j' : Fin n ↦ (if j'.val = 0 then (1 : ZMod 2) else 0) * y j') =
      fun j' : Fin n ↦ if j' = j₀ then y j' else 0 := by
    ext j'; simp only [j₀, Fin.ext_iff]; split_ifs <;> simp
  rw [hrew]; simp [j₀]

private theorem sum_overlapParityCheckMatrix_row_inl (k d ℓ : ℕ) (p : Fin k × Fin (d - ℓ - 1)) :
    (∑ c : OverlapCoord k d ℓ, overlapParityCheckMatrix k d ℓ (.inl p) c) = 0 := by
  rcases p with ⟨i, j⟩; rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hinr : (∑ s : Fin ℓ, overlapParityCheckMatrix k d ℓ (.inl (i, j)) (.inr s)) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ overlapParityCheckMatrix_apply_inl_inr k d ℓ (i, j) s
  have hinl : (∑ i' : Fin k, ∑ j' : Fin (d - ℓ),
      overlapParityCheckMatrix k d ℓ (.inl (i, j)) (.inl (i', j'))) =
      ∑ i' : Fin k, if i' = i then
        (∑ j' : Fin (d - ℓ), if j'.val = j.val ∨ j'.val = j.val + 1 then (1 : ZMod 2) else 0)
      else 0 := Finset.sum_congr rfl fun i' _ ↦ by
    simp only [overlapParityCheckMatrix_apply_inl_inl]
    by_cases hi : i' = i <;> simp [hi]
  rw [hinr, add_zero, hinl, Finset.sum_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte]; exact sum_fin_pair_one_zmod2 (by omega)

private theorem sum_overlapParityCheckMatrix_row_inr_inl (k d ℓ : ℕ) (s : Fin (ℓ - 1)) :
    (∑ c : OverlapCoord k d ℓ, overlapParityCheckMatrix k d ℓ (.inr (.inl s)) c) = 0 := by
  rw [Fintype.sum_sum_type]
  have hinl : (∑ p : Fin k × Fin (d - ℓ),
      overlapParityCheckMatrix k d ℓ (.inr (.inl s)) (.inl p)) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ overlapParityCheckMatrix_apply_inr_inl_inl k d ℓ s p
  rw [hinl, zero_add]; simp only [overlapParityCheckMatrix_apply_inr_inl_inr]
  exact sum_fin_pair_one_zmod2 (by omega)

private theorem sum_overlapParityCheckMatrix_row_inr_inr {k d ℓ : ℕ}
    (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (∑ c : OverlapCoord k d ℓ, overlapParityCheckMatrix k d ℓ (.inr (.inr ())) c) =
      (k : ZMod 2) + 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]; congr 1
  · have hinner : ∀ i' : Fin k,
        (∑ j' : Fin (d - ℓ),
          overlapParityCheckMatrix k d ℓ (.inr (.inr ())) (.inl (i', j'))) = 1 := fun _ ↦ by
      simp only [overlapParityCheckMatrix_apply_inr_inr_inl]; exact sum_fin_single_one_zmod2 hdℓ
    simp_rw [hinner]; simp
  · simp only [overlapParityCheckMatrix_apply_inr_inr_inr]; exact sum_fin_single_one_zmod2 hℓ

/-- All inner $Z$-stabilizer rows and outer $X$-stabilizer rows of the dual overlapped-repetition
Shor code are mutually orthogonal over $\mathbb{F}_2$:
`bothShorZMatrix k d ℓ * (bothShorXMatrix k d ℓ)ᵀ = 0`. -/
@[simp]
theorem bothShorZMatrix_mul_transpose_bothShorXMatrix (k d ℓ : ℕ) :
    bothShorZMatrix k d ℓ * (bothShorXMatrix k d ℓ).transpose = 0 := by
  ext rZ rX; rw [Matrix.zero_apply]
  change (bothShorZMatrix k d ℓ *ᵥ (bothShorXMatrix k d ℓ).row rX) rZ = 0
  rw [bothShorZMatrix_def]
  rcases rZ with ⟨B, j⟩ | (s | ⟨⟩)
  · rw [mulVec_overlapParityCheckMatrix_inl]; dsimp [Matrix.row_apply]
    rw [bothShorXMatrix_inl_const k d ℓ rX B ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩]
    exact CharTwo.add_self_eq_zero _
  · rw [mulVec_overlapParityCheckMatrix_inr_inl]; dsimp [Matrix.row_apply]
    rw [bothShorXMatrix_inr_const k d ℓ rX ⟨s.val, by omega⟩ ⟨s.val + 1, by omega⟩]
    exact CharTwo.add_self_eq_zero _
  · by_cases hdℓ : 1 ≤ d - ℓ
    · by_cases hℓ : 1 ≤ ℓ
      · rw [mulVec_overlapParityCheckMatrix_inr_inr hdℓ hℓ]; dsimp [Matrix.row_apply]
        rw [sum_bothKi_eq_add]
        rcases rX with (p | (s | ⟨⟩)) | t
        · simp only [bothShorXMatrix_inl_outerCoordToInnerIdx hℓ,
            bothShorXMatrix_inl_extraInnerIdx, Finset.sum_const_zero, add_zero,
            sum_overlapParityCheckMatrix_row_inl, bothShorXMatrix_inl_inr, reduceCtorEq,
            false_and, ↓reduceIte]
        · simp only [bothShorXMatrix_inl_outerCoordToInnerIdx hℓ,
            bothShorXMatrix_inl_extraInnerIdx, Finset.sum_const_zero, add_zero,
            sum_overlapParityCheckMatrix_row_inr_inl, bothShorXMatrix_inl_inr, Sum.inr.injEq,
            reduceCtorEq, false_and, ↓reduceIte]
        · simp only [bothShorXMatrix_inl_outerCoordToInnerIdx hℓ,
            bothShorXMatrix_inl_extraInnerIdx, Finset.sum_const_zero, add_zero,
            sum_overlapParityCheckMatrix_row_inr_inr hdℓ hℓ,
            bothShorXMatrix_inl_inr, true_and, hdℓ, and_true]
          by_cases hk : Even k
          · simp only [(ZMod.natCast_eq_zero_iff_even).mpr hk, zero_add, hk, ↓reduceIte]; decide
          · have hk1 : (k : ZMod 2) = 1 := by
              rcases Nat.even_or_odd k with he | ⟨m, rfl⟩
              · exact (hk he).elim
              · push_cast; have h2 : (2 : ZMod 2) = 0 := rfl; rw [h2, zero_mul, zero_add]
            simp [hk, hk1, CharTwo.add_self_eq_zero]
        · simp only [bothShorXMatrix_inr_outerCoordToInnerIdx, Finset.sum_const_zero, zero_add,
            bothShorXMatrix_inr_extraInnerIdx, bothShorXMatrix_inr_inr, hdℓ, and_true, hℓ,
            true_and]
          by_cases ht : t.val + 1 < d - 1
          · simp only [ht, ↓reduceIte, show t.val + 1 ≠ d - 1 by omega, add_zero]
            exact sum_fin_pair_one_zmod2 ht
          · simp only [↓reduceIte, show t.val + 1 = d - 1 by omega, lt_self_iff_false,
              sum_fin_single_one_zmod2 t.isLt]; decide
      · have hℓ0 : ℓ = 0 := by omega
        subst hℓ0; simp only [mulVec, dotProduct]
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
        have hinr : (∑ x : Fin 0, overlapParityCheckMatrix (bothKi k d 0) d 0 (.inr (.inr ()))
            (.inr x) * (bothShorXMatrix k d 0).row rX (.inr x)) = 0 := by simp
        rw [hinr, add_zero]
        have hinner : ∀ B : Fin (bothKi k d 0),
            (∑ j' : Fin (d - 0), overlapParityCheckMatrix (bothKi k d 0) d 0 (.inr (.inr ()))
              (.inl (B, j')) * (bothShorXMatrix k d 0).row rX (.inl (B, j'))) =
            bothShorXMatrix k d 0 rX (.inl (B, ⟨0, hdℓ⟩)) := fun B ↦ by
          simp only [overlapParityCheckMatrix_apply_inr_inr_inl, Matrix.row_apply]
          exact sum_fin_zero_mul_zmod2 hdℓ (fun j' ↦ bothShorXMatrix k d 0 rX (.inl (B, j')))
        simp_rw [hinner]; rw [sum_bothKi_eq_add]
        rcases rX with (p | (s | ⟨⟩)) | t
        · have hrew : ∀ c : OverlapCoord k d 0,
              bothShorXMatrix k d 0 (.inl (.inl p)) (.inl (outerCoordToInnerIdx c, ⟨0, hdℓ⟩)) =
                overlapParityCheckMatrix k d 0 (.inl p) c := fun _ ↦ by simp [bothShorXMatrix]
          simp_rw [hrew, bothShorXMatrix_inl_extraInnerIdx]
          rw [Finset.sum_const_zero, add_zero, sum_overlapParityCheckMatrix_row_inl]
        · exact Fin.elim0 s
        · have hrew : ∀ c : OverlapCoord k d 0,
              bothShorXMatrix k d 0 (.inl (.inr (.inr ())))
                (.inl (outerCoordToInnerIdx c, ⟨0, hdℓ⟩)) = 0 := fun _ ↦ by
            simp [bothShorXMatrix]
          simp_rw [hrew, bothShorXMatrix_inl_extraInnerIdx]; simp
        · simp only [bothShorXMatrix_inr_outerCoordToInnerIdx, Finset.sum_const_zero, zero_add,
            bothShorXMatrix_inr_extraInnerIdx]
          by_cases ht : t.val + 1 < d - 1
          · simp only [ht, ↓reduceIte]; exact sum_fin_pair_one_zmod2 ht
          · simp [ht]
    · simp only [mulVec, dotProduct]; rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      have hinl : (∑ B : Fin (bothKi k d ℓ), ∑ j' : Fin (d - ℓ),
          overlapParityCheckMatrix (bothKi k d ℓ) d ℓ (.inr (.inr ())) (.inl (B, j')) *
            (bothShorXMatrix k d ℓ).row rX (.inl (B, j'))) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun j' _ ↦ by
          exfalso; have := j'.isLt; omega
      have hinr : (∑ s' : Fin ℓ,
          overlapParityCheckMatrix (bothKi k d ℓ) d ℓ (.inr (.inr ())) (.inr s') *
            (bothShorXMatrix k d ℓ).row rX (.inr s')) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by rcases rX with r | t <;> simp [Matrix.row_apply, hdℓ]
      rw [hinl, hinr, add_zero]

/-- The dual outer-and-inner overlapped-repetition Shor CSS code satisfies the CSS commutativity
condition $H_X H_Z^{\mathsf{T}} = 0$ for all $k, d, \ell$. -/
theorem bothOverlappedShorCSS_commutes (k d ℓ : ℕ) : (bothOverlappedShorCSS k d ℓ).Commutes := by
  rw [CSSCode.commutes_iff_hZ_mul_hX_transpose, bothOverlappedShorCSS_hZ,
    bothOverlappedShorCSS_hX]
  exact bothShorZMatrix_mul_transpose_bothShorXMatrix k d ℓ

/-! ### 3. Exact Stabilizer Check Weights and Check Counts -/

/-- Weight of the outer overlapped-repetition crossing $X$-stabilizer check:
$(k + 1)(d - \ell)$ when $k$ is odd, and $(k + 1)(d - \ell) + \ell$ when $k$ is even. -/
def bothOuterCrossingWeight (k d ℓ : ℕ) : ℕ :=
  if Odd k then (k + 1) * (d - ℓ) else (k + 1) * (d - ℓ) + ℓ

/-- Definitional expansion of `bothOuterCrossingWeight`. -/
theorem bothOuterCrossingWeight_def (k d ℓ : ℕ) :
    bothOuterCrossingWeight k d ℓ =
      if Odd k then (k + 1) * (d - ℓ) else (k + 1) * (d - ℓ) + ℓ := by rfl

/-- For odd $k$, `bothOuterCrossingWeight k d ℓ = (k + 1) * (d - ℓ)`. -/
theorem bothOuterCrossingWeight_of_odd {k : ℕ} (hk : Odd k) (d ℓ : ℕ) :
    bothOuterCrossingWeight k d ℓ = (k + 1) * (d - ℓ) := by simp [bothOuterCrossingWeight, hk]

/-- For even $k$, `bothOuterCrossingWeight k d ℓ = (k + 1) * (d - ℓ) + ℓ`. -/
theorem bothOuterCrossingWeight_of_even {k : ℕ} (hk : Even k) (d ℓ : ℕ) :
    bothOuterCrossingWeight k d ℓ = (k + 1) * (d - ℓ) + ℓ := by
  simp [bothOuterCrossingWeight, Nat.not_odd_iff_even.mpr hk]

/-- Every unshared inner $Z$-stabilizer check `Sum.inl p` of `bothOverlappedShorCSS k d ℓ` has
weight $2$. -/
theorem bothOverlappedShorCSS_zCheckWeight_inl (k d ℓ : ℕ)
    (p : Fin (bothKi k d ℓ) × Fin (d - ℓ - 1)) :
    (bothOverlappedShorCSS k d ℓ).zCheckWeight (.inl p) = 2 := by
  rw [CSSCode.zCheckWeight_eq_hammingNorm, bothOverlappedShorCSS_hZ, bothShorZMatrix_def]
  exact hammingNorm_row_overlapParityCheckMatrix_inl (bothKi k d ℓ) d ℓ p

/-- Every shared inner $Z$-stabilizer check `Sum.inr (Sum.inl s)` of `bothOverlappedShorCSS k d ℓ`
has weight $2$. -/
theorem bothOverlappedShorCSS_zCheckWeight_inr_inl (k d ℓ : ℕ) (s : Fin (ℓ - 1)) :
    (bothOverlappedShorCSS k d ℓ).zCheckWeight (.inr (.inl s)) = 2 := by
  rw [CSSCode.zCheckWeight_eq_hammingNorm, bothOverlappedShorCSS_hZ, bothShorZMatrix_def]
  exact hammingNorm_row_overlapParityCheckMatrix_inr_inl (bothKi k d ℓ) d ℓ s

/-- When $1 \le d - \ell$ and $1 \le \ell$, the single inner crossing $Z$-stabilizer check
`Sum.inr (Sum.inr ())` of `bothOverlappedShorCSS k d ℓ` has weight `bothKi k d ℓ + 1`. -/
theorem bothOverlappedShorCSS_zCheckWeight_inr_inr {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (bothOverlappedShorCSS k d ℓ).zCheckWeight (.inr (.inr ())) = bothKi k d ℓ + 1 := by
  rw [CSSCode.zCheckWeight_eq_hammingNorm, bothOverlappedShorCSS_hZ, bothShorZMatrix_def]
  exact hammingNorm_row_overlapParityCheckMatrix_inr_inr hdℓ hℓ

/-- Number of inner $Z$-stabilizer checks of `bothOverlappedShorCSS k d ℓ` when $1 \le \ell$. -/
theorem card_bothShorZChecks {k d ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Fintype.card (OverlapCheckIdx (bothKi k d ℓ) d ℓ) = bothKi k d ℓ * (d - ℓ - 1) + ℓ :=
  card_overlapCheckIdx hℓ

/-- Count of weight-$2$ inner $Z$-stabilizer checks of `bothOverlappedShorCSS k d ℓ` when
$2 \le d$, $1 \le d - \ell$, and $1 \le \ell$: all `bothKi k d ℓ * (d - ℓ - 1) + (ℓ - 1)`
non-crossing inner checks have weight $2$, while the single inner crossing check has weight
`bothKi k d ℓ + 1` ($\ge 3 > 2$). -/
theorem card_bothShorZChecks_weight_two {k d ℓ : ℕ}
    (hd : 2 ≤ d) (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (Finset.univ.filter fun r : OverlapCheckIdx (bothKi k d ℓ) d ℓ ↦
        (bothOverlappedShorCSS k d ℓ).zCheckWeight r = 2).card =
      bothKi k d ℓ * (d - ℓ - 1) + (ℓ - 1) := by
  have hcross_ne : bothKi k d ℓ + 1 ≠ 2 := by rw [bothKi_def]; omega
  have hfilt : (Finset.univ.filter fun r : OverlapCheckIdx (bothKi k d ℓ) d ℓ ↦
      (bothOverlappedShorCSS k d ℓ).zCheckWeight r = 2) =
      Finset.univ.erase (.inr (.inr ())) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
    rcases r with p | (s | ⟨⟩)
    · simp [bothOverlappedShorCSS_zCheckWeight_inl]
    · simp [bothOverlappedShorCSS_zCheckWeight_inr_inl]
    · simp [bothOverlappedShorCSS_zCheckWeight_inr_inr hdℓ hℓ, hcross_ne]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    card_bothShorZChecks hℓ]
  omega

/-- Sum of all inner $Z$-stabilizer check weights of `bothOverlappedShorCSS k d ℓ` when
$1 \le d - \ell$ and $1 \le \ell$. -/
theorem sum_bothOverlappedShorCSS_zCheckWeight {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (∑ r : OverlapCheckIdx (bothKi k d ℓ) d ℓ, (bothOverlappedShorCSS k d ℓ).zCheckWeight r) =
      2 * (bothKi k d ℓ * (d - ℓ - 1) + (ℓ - 1)) + (bothKi k d ℓ + 1) := by
  have hrew : (∑ r : OverlapCheckIdx (bothKi k d ℓ) d ℓ,
      (bothOverlappedShorCSS k d ℓ).zCheckWeight r) =
      ∑ r : OverlapCheckIdx (bothKi k d ℓ) d ℓ,
        hammingNorm ((overlapParityCheckMatrix (bothKi k d ℓ) d ℓ).row r) :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [CSSCode.zCheckWeight_eq_hammingNorm, bothOverlappedShorCSS_hZ, bothShorZMatrix_def]
  rw [hrew, sum_hammingNorm_row_overlapParityCheckMatrix hdℓ hℓ]

private theorem xCheckWeight_bothOverlappedShorCSS_eq {k d ℓ : ℕ} (row : BothShorXIdx k d ℓ) :
    (bothOverlappedShorCSS k d ℓ).xCheckWeight row =
      ((∑ c : OverlapCoord k d ℓ, ∑ j_in : Fin (d - ℓ),
            if bothShorXMatrix k d ℓ row (.inl (outerCoordToInnerIdx c, j_in)) ≠ 0
              then (1 : ℕ) else 0) +
        (∑ t' : Fin (d - 1), ∑ j_in : Fin (d - ℓ),
            if bothShorXMatrix k d ℓ row (.inl (extraInnerIdx t', j_in)) ≠ 0
              then (1 : ℕ) else 0)) +
        (∑ s_in : Fin ℓ, if bothShorXMatrix k d ℓ row (.inr s_in) ≠ 0 then (1 : ℕ) else 0) := by
  rw [CSSCode.xCheckWeight_eq_hammingNorm, bothOverlappedShorCSS_hX]
  simp only [hammingNorm, Finset.card_filter]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, sum_bothKi_eq_add]; rfl

private theorem sum_outer_blocks_row_bothShorXMatrix_inl {k d ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (r : OverlapCheckIdx k d ℓ) :
    (∑ c : OverlapCoord k d ℓ, ∑ j_in : Fin (d - ℓ),
        if bothShorXMatrix k d ℓ (.inl r) (.inl (outerCoordToInnerIdx c, j_in)) ≠ 0
          then (1 : ℕ) else 0) =
      hammingNorm ((overlapParityCheckMatrix k d ℓ).row r) * (d - ℓ) := by
  rw [hammingNorm, Finset.card_filter]
  simp only [bothShorXMatrix_inl_outerCoordToInnerIdx hℓ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Matrix.row_apply]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Every outer unshared $X$-stabilizer check `Sum.inl (Sum.inl p)` of
`bothOverlappedShorCSS k d ℓ` ($1 \le \ell$) has weight $2(d - \ell)$. -/
theorem bothOverlappedShorCSS_xCheckWeight_inl_inl {k d ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (p : Fin k × Fin (d - ℓ - 1)) :
    (bothOverlappedShorCSS k d ℓ).xCheckWeight (.inl (.inl p)) = 2 * (d - ℓ) := by
  rw [xCheckWeight_bothOverlappedShorCSS_eq, sum_outer_blocks_row_bothShorXMatrix_inl hℓ,
    hammingNorm_row_overlapParityCheckMatrix_inl]; simp

/-- Every outer shared $X$-stabilizer check `Sum.inl (Sum.inr (Sum.inl s))` of
`bothOverlappedShorCSS k d ℓ` ($1 \le \ell$) has weight $2(d - \ell)$. -/
theorem bothOverlappedShorCSS_xCheckWeight_inl_inr_inl {k d ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (s : Fin (ℓ - 1)) :
    (bothOverlappedShorCSS k d ℓ).xCheckWeight (.inl (.inr (.inl s))) = 2 * (d - ℓ) := by
  rw [xCheckWeight_bothOverlappedShorCSS_eq, sum_outer_blocks_row_bothShorXMatrix_inl hℓ,
    hammingNorm_row_overlapParityCheckMatrix_inr_inl]; simp

/-- When $1 \le d - \ell$ and $1 \le \ell$, the outer crossing $X$-stabilizer check
`Sum.inl (Sum.inr (Sum.inr ()))` of `bothOverlappedShorCSS k d ℓ` has weight
`bothOuterCrossingWeight k d ℓ`. -/
theorem bothOverlappedShorCSS_xCheckWeight_inl_inr_inr {k d ℓ : ℕ}
    (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (bothOverlappedShorCSS k d ℓ).xCheckWeight (.inl (.inr (.inr ()))) =
      bothOuterCrossingWeight k d ℓ := by
  rw [xCheckWeight_bothOverlappedShorCSS_eq, sum_outer_blocks_row_bothShorXMatrix_inl hℓ,
    hammingNorm_row_overlapParityCheckMatrix_inr_inr hdℓ hℓ]
  simp only [bothShorXMatrix_inl_extraInnerIdx, ne_eq, not_true_eq_false, ↓reduceIte,
    Finset.sum_const_zero, add_zero, bothShorXMatrix_inl_inr, true_and, hdℓ, and_true,
    bothOuterCrossingWeight]
  rcases Nat.even_or_odd k with hk | hk
  · simp [hk, Nat.not_odd_iff_even.mpr hk]
  · simp [hk, Nat.not_even_iff_odd.mpr hk]

/-- In the overlapped-repetition portion of the outer layer (when $2 \le k$, $1 \le d - \ell$, and
$1 \le \ell$), the single crossing check has weight `bothOuterCrossingWeight k d ℓ`
($> 2(d - \ell)$) and the remaining $k(d - \ell - 1) + (\ell - 1)$ checks each have weight
$2(d - \ell)$. -/
theorem card_bothShorXChecks_inl_weight_two_mul {k d ℓ : ℕ}
    (hk : 2 ≤ k) (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (Finset.univ.filter fun r : OverlapCheckIdx k d ℓ ↦
        (bothOverlappedShorCSS k d ℓ).xCheckWeight (.inl r) = 2 * (d - ℓ)).card =
      k * (d - ℓ - 1) + (ℓ - 1) := by
  have hcross_ne : bothOuterCrossingWeight k d ℓ ≠ 2 * (d - ℓ) := by
    rw [bothOuterCrossingWeight_def]
    split_ifs <;> nlinarith
  have hfilt : (Finset.univ.filter fun r : OverlapCheckIdx k d ℓ ↦
      (bothOverlappedShorCSS k d ℓ).xCheckWeight (.inl r) = 2 * (d - ℓ)) =
      Finset.univ.erase (.inr (.inr ())) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
    rcases r with p | (s | ⟨⟩)
    · simp [bothOverlappedShorCSS_xCheckWeight_inl_inl hℓ]
    · simp [bothOverlappedShorCSS_xCheckWeight_inl_inr_inl hℓ]
    · simp [bothOverlappedShorCSS_xCheckWeight_inl_inr_inr hdℓ hℓ, hcross_ne]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    card_overlapCheckIdx hℓ]
  omega

/-- For $t \in \mathrm{Fin}(d - 1)$ with $t + 1 < d - 1$ (i.e. $t < d - 2$), the additional outer
repetition $X$-stabilizer check `Sum.inr t` of `bothOverlappedShorCSS k d ℓ` has weight
$2(d - \ell)$. -/
theorem bothOverlappedShorCSS_xCheckWeight_inr_of_lt {k d ℓ : ℕ}
    {t : Fin (d - 1)} (ht : t.val + 1 < d - 1) :
    (bothOverlappedShorCSS k d ℓ).xCheckWeight (.inr t) = 2 * (d - ℓ) := by
  rw [xCheckWeight_bothOverlappedShorCSS_eq]
  have hne : t.val + 1 ≠ d - 1 := by omega
  simp only [bothShorXMatrix_inr_outerCoordToInnerIdx, ne_eq, not_true_eq_false, ↓reduceIte,
    Finset.sum_const_zero, zero_add, bothShorXMatrix_inr_extraInnerIdx, ht,
    bothShorXMatrix_inr_inr, hne, false_and, add_zero]
  let t₀ : Fin (d - 1) := ⟨t.val, by omega⟩; let t₁ : Fin (d - 1) := ⟨t.val + 1, ht⟩
  have hne' : t₀ ≠ t₁ := fun h ↦ by
    have hval := congrArg Fin.val h; dsimp [t₀, t₁] at hval; omega
  have hrew : (fun t' : Fin (d - 1) ↦ ∑ _j_in : Fin (d - ℓ),
        if (if t'.val = t.val ∨ t'.val = t.val + 1 then (1 : ZMod 2) else 0) ≠ 0
          then (1 : ℕ) else 0) =
      fun t' : Fin (d - 1) ↦ if t' ∈ ({t₀, t₁} : Finset (Fin (d - 1))) then d - ℓ else 0 := by
    ext t'; simp only [Finset.mem_insert, Finset.mem_singleton, t₀, t₁, Fin.ext_iff]
    by_cases h : t'.val = t.val ∨ t'.val = t.val + 1 <;> simp [h]
  rw [hrew, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_pair hne', two_mul]

/-- When $1 \le d - \ell$ and $1 \le \ell$, the last additional outer repetition $X$-stabilizer
check `Sum.inr t` with $t + 1 = d - 1$ (i.e. $t = d - 2$) has weight $d$. -/
theorem bothOverlappedShorCSS_xCheckWeight_inr_last {k d ℓ : ℕ}
    (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) {t : Fin (d - 1)} (ht : t.val + 1 = d - 1) :
    (bothOverlappedShorCSS k d ℓ).xCheckWeight (.inr t) = d := by
  rw [xCheckWeight_bothOverlappedShorCSS_eq]
  have hnot : ¬ (t.val + 1 < d - 1) := by omega
  have hrew : (fun t' : Fin (d - 1) ↦ ∑ j_in : Fin (d - ℓ),
        if bothShorXMatrix k d ℓ (.inr t) (.inl (extraInnerIdx t', j_in)) ≠ 0
          then (1 : ℕ) else 0) =
      fun t' : Fin (d - 1) ↦ if t' = t then d - ℓ else 0 := by
    ext t'; simp only [bothShorXMatrix_inr_extraInnerIdx, hnot, ↓reduceIte, hℓ, true_and,
      Fin.ext_iff]
    by_cases h : t'.val = t.val <;> simp [h]
  rw [hrew, Finset.sum_ite_eq' Finset.univ t]
  simp only [bothShorXMatrix_inr_outerCoordToInnerIdx, ne_eq, not_true_eq_false, ↓reduceIte,
    Finset.sum_const_zero, zero_add, Finset.mem_univ, bothShorXMatrix_inr_inr, ht, hdℓ, and_self,
    one_ne_zero, not_false_eq_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]; omega

/-- In the additional repetition component of the outer layer (when $2 \le d$, $1 \le d - \ell$,
$1 \le \ell$, and $2(d - \ell) \ne d$, e.g. $2\ell \ne d$), one check has weight $d$ and the
remaining $d - 2$ checks each have weight $2(d - \ell)$. -/
theorem card_bothShorXChecks_inr_weight_two_mul {k d ℓ : ℕ}
    (hd : 2 ≤ d) (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) (hne : 2 * (d - ℓ) ≠ d) :
    (Finset.univ.filter fun t : Fin (d - 1) ↦
        (bothOverlappedShorCSS k d ℓ).xCheckWeight (.inr t) = 2 * (d - ℓ)).card = d - 2 := by
  let t_last : Fin (d - 1) := ⟨d - 2, by omega⟩
  have hfilt : (Finset.univ.filter fun t : Fin (d - 1) ↦
      (bothOverlappedShorCSS k d ℓ).xCheckWeight (.inr t) = 2 * (d - ℓ)) =
      Finset.univ.erase t_last := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
    by_cases ht : t = t_last
    · subst ht
      rw [bothOverlappedShorCSS_xCheckWeight_inr_last hdℓ hℓ (by dsimp [t_last]; omega)]
      simp [Ne.symm hne]
    · have hlt : t.val + 1 < d - 1 := by
        have hne_val : t.val ≠ d - 2 := fun h ↦ ht (Fin.ext h)
        omega
      simp [ht, bothOverlappedShorCSS_xCheckWeight_inr_of_lt hlt]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

private theorem sum_xCheckWeight_bothOverlappedShorCSS_inr {k d ℓ : ℕ}
    (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (∑ t : Fin (d - 1), (bothOverlappedShorCSS k d ℓ).xCheckWeight (.inr t)) =
      (d - 2) * (2 * (d - ℓ)) + d := by
  have hd2 : 2 ≤ d := by omega
  let t_last : Fin (d - 1) := ⟨d - 2, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t_last)]
  rw [bothOverlappedShorCSS_xCheckWeight_inr_last hdℓ hℓ (by dsimp [t_last]; omega)]
  have herase : (∑ t ∈ Finset.univ.erase t_last, (bothOverlappedShorCSS k d ℓ).xCheckWeight
      (.inr t)) = (Finset.univ.erase t_last).card * (2 * (d - ℓ)) := by
    rw [Finset.sum_congr rfl fun t ht ↦ bothOverlappedShorCSS_xCheckWeight_inr_of_lt (by
      have hne : t.val ≠ d - 2 := fun h ↦ Finset.ne_of_mem_erase ht (Fin.ext h); omega),
      Finset.sum_const, smul_eq_mul]
  rw [herase, Finset.card_erase_of_mem (Finset.mem_univ t_last), Finset.card_univ,
    Fintype.card_fin, show d - 1 - 1 = d - 2 by omega, add_comm]

/-- Sum of all outer $X$-stabilizer check weights of `bothOverlappedShorCSS k d ℓ` when
$1 \le d - \ell$ and $1 \le \ell$. -/
theorem sum_bothOverlappedShorCSS_xCheckWeight {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (∑ r : BothShorXIdx k d ℓ, (bothOverlappedShorCSS k d ℓ).xCheckWeight r) =
      (k * (d - ℓ - 1) + (ℓ - 1)) * (2 * (d - ℓ)) + bothOuterCrossingWeight k d ℓ +
        ((d - 2) * (2 * (d - ℓ)) + d) := by
  rw [Fintype.sum_sum_type, sum_xCheckWeight_bothOverlappedShorCSS_inr hdℓ hℓ]
  congr 1; rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [bothOverlappedShorCSS_xCheckWeight_inl_inl hℓ,
    bothOverlappedShorCSS_xCheckWeight_inl_inr_inl hℓ,
    bothOverlappedShorCSS_xCheckWeight_inl_inr_inr hdℓ hℓ,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
    smul_eq_mul]; ring

/-! ### 4. Row Linear Independence, Stabilizer Counts, and Logical Dimension -/

/-- When $1 \le d - \ell$ and $1 \le \ell$, the rows of `bothShorZMatrix k d ℓ` are linearly
independent over $\mathbb{F}_2$. -/
theorem linearIndependent_row_bothShorZMatrix {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    LinearIndependent (ZMod 2) (bothShorZMatrix k d ℓ).row := by
  rw [bothShorZMatrix_def]; exact linearIndependent_row_overlapParityCheckMatrix hdℓ hℓ

/-- When $1 \le d - \ell$ and $1 \le \ell$, the rows of `bothShorXMatrix k d ℓ` are linearly
independent over $\mathbb{F}_2$. -/
theorem linearIndependent_row_bothShorXMatrix {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    LinearIndependent (ZMod 2) (bothShorXMatrix k d ℓ).row := by
  rw [Fintype.linearIndependent_iff]; intro u hu
  have hcol : ∀ col : BothShorCoord k d ℓ,
      (∑ row : BothShorXIdx k d ℓ, u row * bothShorXMatrix k d ℓ row col) = 0 :=
    fun col ↦ by simpa [Matrix.row_apply] using congrFun hu col
  have hu_inl : ∀ r : OverlapCheckIdx k d ℓ, u (.inl r) = 0 := by
    refine Fintype.linearIndependent_iff.mp
      (linearIndependent_row_overlapParityCheckMatrix (k := k) hdℓ hℓ) (fun r ↦ u (.inl r)) ?_
    ext c
    have hc := hcol (.inl (outerCoordToInnerIdx c, ⟨0, hdℓ⟩))
    rw [Fintype.sum_sum_type] at hc
    simp only [bothShorXMatrix_inl_outerCoordToInnerIdx hℓ,
      bothShorXMatrix_inr_outerCoordToInnerIdx, mul_zero, Finset.sum_const_zero, add_zero] at hc
    simpa [Matrix.row_apply] using hc
  have hu_inr_nat : ∀ m : ℕ, (hm : m < d - 1) → u (.inr ⟨m, hm⟩) = 0 := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; let tm : Fin (d - 1) := ⟨m, hm⟩
      have h0 := hcol (.inl (extraInnerIdx tm, ⟨0, hdℓ⟩))
      rw [Fintype.sum_sum_type] at h0
      simp only [hu_inl, zero_mul, Finset.sum_const_zero, zero_add,
        bothShorXMatrix_inr_extraInnerIdx] at h0
      have hrew : (fun t : Fin (d - 1) ↦ u (.inr t) *
            if t.val + 1 < d - 1 then if tm.val = t.val ∨ tm.val = t.val + 1 then 1 else 0
            else if 1 ≤ ℓ ∧ tm.val = t.val then 1 else 0) =
          fun t : Fin (d - 1) ↦ if t = tm then u (.inr t) else 0 := by
        ext t; by_cases ht : t = tm
        · subst ht; by_cases hlt : tm.val + 1 < d - 1 <;> simp [hlt, hℓ]
        · by_cases hprev : t.val + 1 = m
          · have hzero : u (.inr t) = 0 := ih t.val (by omega) t.isLt
            simp [ht, hzero]
          · have hne : m ≠ t.val := fun h ↦ ht (Fin.ext h.symm)
            have hne1 : m ≠ t.val + 1 := fun h ↦ hprev h.symm
            by_cases hlt : t.val + 1 < d - 1 <;> simp [tm, ht, hlt, hne, hne1]
      rw [hrew, Finset.sum_ite_eq' Finset.univ tm] at h0; simpa [tm] using h0
  rintro (r | ⟨m, hm⟩)
  · exact hu_inl r
  · exact hu_inr_nat m hm

/-- When $1 \le d - \ell$ and $1 \le \ell$, the total number of stabilizer generators of
`bothOverlappedShorCSS k d ℓ` equals `Fintype.card (BothShorCoord k d ℓ) - k`. -/
theorem bothOverlappedShorCSS_numStabilizers {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    Fintype.card (BothShorXIdx k d ℓ) +
        Fintype.card (OverlapCheckIdx (bothKi k d ℓ) d ℓ) =
      Fintype.card (BothShorCoord k d ℓ) - k := by
  rw [card_bothShorXIdx hℓ, card_bothShorZChecks hℓ, card_bothShorCoord]
  have hZ : bothKi k d ℓ * (d - ℓ - 1) = bothKi k d ℓ * (d - ℓ) - bothKi k d ℓ := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  have hX : k * (d - ℓ - 1) = k * (d - ℓ) - k := by rw [Nat.mul_sub_left_distrib, mul_one]
  have hle1 : k ≤ k * (d - ℓ) := Nat.le_mul_of_pos_right k hdℓ
  have hle2 : bothKi k d ℓ ≤ bothKi k d ℓ * (d - ℓ) :=
    Nat.le_mul_of_pos_right (bothKi k d ℓ) hdℓ
  have hki : bothKi k d ℓ * (d - ℓ) =
      k * (d - ℓ) ^ 2 + ℓ * (d - ℓ) + (d - 1) * (d - ℓ) := by rw [bothKi_def]; ring
  rw [hZ, hX, ← hki]; rw [bothKi_def] at hle2 ⊢; omega

/-- When $1 \le d - \ell$ and $1 \le \ell$, `bothOverlappedShorCSS k d ℓ` encodes exactly $k$
logical qubits. -/
theorem bothOverlappedShorCSS_logicalDim {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (bothOverlappedShorCSS k d ℓ).logicalDim = k := by
  have hX : LinearIndependent (ZMod 2) (bothOverlappedShorCSS k d ℓ).hX.row := by
    rw [bothOverlappedShorCSS_hX]; exact linearIndependent_row_bothShorXMatrix hdℓ hℓ
  have hZ : LinearIndependent (ZMod 2) (bothOverlappedShorCSS k d ℓ).hZ.row := by
    rw [bothOverlappedShorCSS_hZ]; exact linearIndependent_row_bothShorZMatrix hdℓ hℓ
  rw [logicalDim_eq_of_linearIndependent hX hZ, Nat.sub_sub,
    bothOverlappedShorCSS_numStabilizers hdℓ hℓ]
  have hle : k ≤ Fintype.card (BothShorCoord k d ℓ) := by
    rw [card_bothShorCoord]
    have h1 : k ≤ k * (d - ℓ) ^ 2 := Nat.le_mul_of_pos_right k (Nat.pow_pos hdℓ); omega
  omega

/-! ### 5. Exact CSS Distances and Operational Pauli Distance -/

/-- When $1 \le d - \ell$ and $1 \le \ell$, the $X$-normalizer code of
`bothOverlappedShorCSS k d ℓ` is the $[k_i(d - \ell) + \ell, k_i, d]_2$ inner overlapped
repetition code. -/
theorem bothOverlappedShorCSS_xNormalizerCode {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (bothOverlappedShorCSS k d ℓ).xNormalizerCode =
      overlappedRepetitionCode (bothKi k d ℓ) d ℓ := by
  rw [CSSCode.xNormalizerCode_def, bothOverlappedShorCSS_hZ, bothShorZMatrix_def,
    checkedBy_overlapParityCheckMatrix hdℓ hℓ]

private def unsharedBlockParity {k d ℓ : ℕ} (v : BothShorCoord k d ℓ → ZMod 2)
    (B : Fin (bothKi k d ℓ)) : ZMod 2 := ∑ j_in : Fin (d - ℓ), v (.inl (B, j_in))

private def sharedBlockParity {k d ℓ : ℕ} (v : BothShorCoord k d ℓ → ZMod 2) : ZMod 2 :=
  ∑ s_in : Fin ℓ, v (.inr s_in)

private def outerEffectiveZWord {k d ℓ : ℕ} (v : BothShorCoord k d ℓ → ZMod 2) :
    OverlapCoord k d ℓ → ZMod 2 := fun c ↦ unsharedBlockParity v (outerCoordToInnerIdx c)

private def extraEffectiveZWord {k d ℓ : ℕ} (v : BothShorCoord k d ℓ → ZMod 2) :
    Fin (d - 1) → ZMod 2 := fun t ↦ unsharedBlockParity v (extraInnerIdx t)

private theorem mem_zStabilizerCode_of_blockParities_eq_zero {k d ℓ : ℕ}
    (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) {v : BothShorCoord k d ℓ → ZMod 2}
    (hunshared : ∀ B : Fin (bothKi k d ℓ), unsharedBlockParity v B = 0)
    (hshared : sharedBlockParity v = 0) :
    v ∈ (bothOverlappedShorCSS k d ℓ).zStabilizerCode := by
  rw [CSSCode.zStabilizerCode_def, bothOverlappedShorCSS_hZ, bothShorZMatrix_def,
    generatedBy_overlapParityCheckMatrix hdℓ hℓ, Submodule.mem_euclideanDual]
  intro x hx; obtain ⟨m, rfl⟩ := mem_overlappedRepetitionCode_iff.mp hx
  simp only [dotProduct]; rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 : (∑ B : Fin (bothKi k d ℓ), ∑ j_in : Fin (d - ℓ),
      overlapEncodeLinearMap (bothKi k d ℓ) d ℓ m (.inl (B, j_in)) * v (.inl (B, j_in))) =
      ∑ B : Fin (bothKi k d ℓ), m B * unsharedBlockParity v B :=
    Finset.sum_congr rfl fun _ _ ↦ by
      simp [overlapEncodeLinearMap_apply_inl, unsharedBlockParity, Finset.mul_sum]
  have h2 : (∑ s_in : Fin ℓ,
      overlapEncodeLinearMap (bothKi k d ℓ) d ℓ m (.inr s_in) * v (.inr s_in)) =
      (∑ B : Fin (bothKi k d ℓ), m B) * sharedBlockParity v := by
    simp [overlapEncodeLinearMap_apply_inr, sharedBlockParity, Finset.mul_sum]
  rw [h1, h2, hshared, mul_zero, add_zero]; simp [hunshared]

private theorem one_le_hammingNorm_of_sum_ne_zero {ι : Type*} [Fintype ι]
    {w : ι → ZMod 2} (h : (∑ i : ι, w i) ≠ 0) : 1 ≤ hammingNorm w :=
  hammingNorm_pos_iff.mpr (by rintro rfl; exact h (by simp))

private theorem hammingNorm_effective_le_hammingNorm {k d ℓ : ℕ}
    (v : BothShorCoord k d ℓ → ZMod 2) :
    hammingNorm (outerEffectiveZWord v) + hammingNorm (extraEffectiveZWord v) +
        (if sharedBlockParity v ≠ 0 then 1 else 0) ≤ hammingNorm v := by
  have hdecomp : hammingNorm v =
      ((∑ c : OverlapCoord k d ℓ,
          hammingNorm (fun j_in : Fin (d - ℓ) ↦ v (.inl (outerCoordToInnerIdx c, j_in)))) +
        (∑ t : Fin (d - 1),
          hammingNorm (fun j_in : Fin (d - ℓ) ↦ v (.inl (extraInnerIdx t, j_in))))) +
        hammingNorm (fun s_in : Fin ℓ ↦ v (.inr s_in)) := by
    simp only [hammingNorm, Finset.card_filter]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, sum_bothKi_eq_add]
  rw [hdecomp]; refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · rw [hammingNorm, Finset.card_filter]; refine Finset.sum_le_sum fun _ _ ↦ ?_
    split_ifs with h
    · exact one_le_hammingNorm_of_sum_ne_zero h
    · exact Nat.zero_le _
  · rw [hammingNorm, Finset.card_filter]; refine Finset.sum_le_sum fun _ _ ↦ ?_
    split_ifs with h
    · exact one_le_hammingNorm_of_sum_ne_zero h
    · exact Nat.zero_le _
  · split_ifs with h
    · exact one_le_hammingNorm_of_sum_ne_zero h
    · exact Nat.zero_le _

private theorem extraEffectiveZWord_eq_sharedBlockParity {k d ℓ : ℕ}
    (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) {v : BothShorCoord k d ℓ → ZMod 2}
    (hv : v ∈ (bothOverlappedShorCSS k d ℓ).zNormalizerCode) (t : Fin (d - 1)) :
    extraEffectiveZWord v t = sharedBlockParity v := by
  have hmul : bothShorXMatrix k d ℓ *ᵥ v = 0 :=
    (CSSCode.mem_zNormalizerCode_iff (bothOverlappedShorCSS k d ℓ) v).mp hv
  have hrow : ∀ t' : Fin (d - 1), (bothShorXMatrix k d ℓ *ᵥ v) (.inr t') = 0 :=
    fun t' ↦ congrFun hmul (.inr t')
  have hadj : ∀ m : ℕ, (hm : m + 1 < d - 1) →
      extraEffectiveZWord v ⟨m, by omega⟩ = extraEffectiveZWord v ⟨m + 1, hm⟩ := by
    intro m hm; let tm : Fin (d - 1) := ⟨m, by omega⟩
    have hm_lt : tm.val + 1 < d - 1 := hm
    have hr := hrow tm; simp only [mulVec, dotProduct] at hr
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, sum_bothKi_eq_add] at hr
    have hne : tm.val + 1 ≠ d - 1 := by omega
    simp only [bothShorXMatrix_inr_outerCoordToInnerIdx, zero_mul, Finset.sum_const_zero,
      zero_add, bothShorXMatrix_inr_extraInnerIdx, hm_lt, ↓reduceIte, bothShorXMatrix_inr_inr,
      hne, false_and, add_zero] at hr
    let t₀ : Fin (d - 1) := ⟨m, by omega⟩; let t₁ : Fin (d - 1) := ⟨m + 1, hm⟩
    have hne' : t₀ ≠ t₁ := fun h ↦ by
      have hval := congrArg Fin.val h; dsimp [t₀, t₁] at hval; omega
    have hrew : (fun t' : Fin (d - 1) ↦ ∑ x : Fin (d - ℓ),
          (if t'.val = tm.val ∨ t'.val = tm.val + 1 then (1 : ZMod 2) else 0) *
            v (.inl (extraInnerIdx t', x))) =
        fun t' : Fin (d - 1) ↦
          if t' ∈ ({t₀, t₁} : Finset (Fin (d - 1))) then extraEffectiveZWord v t' else 0 := by
      ext t'; simp only [Finset.mem_insert, Finset.mem_singleton, t₀, t₁, tm, Fin.ext_iff,
        extraEffectiveZWord, unsharedBlockParity]
      by_cases h : t'.val = m ∨ t'.val = m + 1 <;> simp [h]
    rw [hrew, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_pair hne'] at hr
    exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ hr
  have hlast : ∀ (tlast : Fin (d - 1)), tlast.val + 1 = d - 1 →
      extraEffectiveZWord v tlast = sharedBlockParity v := by
    intro tlast htl; have hr := hrow tlast; simp only [mulVec, dotProduct] at hr
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, sum_bothKi_eq_add] at hr
    simp only [bothShorXMatrix_inr_outerCoordToInnerIdx, zero_mul, Finset.sum_const_zero,
      zero_add, bothShorXMatrix_inr_extraInnerIdx, ↓reduceIte, hℓ, true_and,
      bothShorXMatrix_inr_inr, htl, hdℓ, and_self, one_mul, lt_self_iff_false] at hr
    have hrew : (fun t' : Fin (d - 1) ↦ ∑ x : Fin (d - ℓ),
          (if t'.val = tlast.val then (1 : ZMod 2) else 0) * v (.inl (extraInnerIdx t', x))) =
        fun t' : Fin (d - 1) ↦ if t' = tlast then extraEffectiveZWord v t' else 0 := by
      ext t'; simp only [Fin.ext_iff, extraEffectiveZWord, unsharedBlockParity]
      by_cases h : t'.val = tlast.val <;> simp [h]
    rw [hrew, Finset.sum_ite_eq' Finset.univ tlast] at hr
    simp only [Finset.mem_univ, ↓reduceIte] at hr
    exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ hr
  have hstep : ∀ n : ℕ, ∀ (t' : Fin (d - 1)), d - 2 - t'.val = n →
      extraEffectiveZWord v t' = sharedBlockParity v := by
    intro n; induction n with
    | zero => intro t' _; exact hlast t' (by omega)
    | succ n ih =>
      intro t' hn; have hlt : t'.val + 1 < d - 1 := by omega
      rw [hadj t'.val hlt]; exact ih ⟨t'.val + 1, hlt⟩ (by dsimp; omega)
  exact hstep (d - 2 - t.val) t rfl

private theorem outerEffectiveZWord_mem_overlappedRepetitionCode {k d ℓ : ℕ}
    (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) {v : BothShorCoord k d ℓ → ZMod 2}
    (hv : v ∈ (bothOverlappedShorCSS k d ℓ).zNormalizerCode)
    (hshared : sharedBlockParity v = 0) :
    outerEffectiveZWord v ∈ overlappedRepetitionCode k d ℓ := by
  rw [← checkedBy_overlapParityCheckMatrix hdℓ hℓ, Matrix.mem_checkedBy_iff]
  have hmul : bothShorXMatrix k d ℓ *ᵥ v = 0 :=
    (CSSCode.mem_zNormalizerCode_iff (bothOverlappedShorCSS k d ℓ) v).mp hv
  ext r; have hr := congrFun hmul (.inl r)
  simp only [mulVec, dotProduct, Pi.zero_apply] at hr ⊢
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, sum_bothKi_eq_add] at hr
  simp only [bothShorXMatrix_inl_outerCoordToInnerIdx hℓ, bothShorXMatrix_inl_extraInnerIdx,
    zero_mul, Finset.sum_const_zero, add_zero, bothShorXMatrix_inl_inr] at hr
  have h1 : (∑ c : OverlapCoord k d ℓ, ∑ x : Fin (d - ℓ),
      overlapParityCheckMatrix k d ℓ r c * v (.inl (outerCoordToInnerIdx c, x))) =
      ∑ c : OverlapCoord k d ℓ, overlapParityCheckMatrix k d ℓ r c * outerEffectiveZWord v c :=
    Finset.sum_congr rfl fun _ _ ↦ by
      simp [outerEffectiveZWord, unsharedBlockParity, Finset.mul_sum]
  have h2 : (∑ x : Fin ℓ,
      (if r = .inr (.inr ()) ∧ Even k ∧ 1 ≤ d - ℓ then (1 : ZMod 2) else 0) *
        v (.inr x)) = 0 := by
    rw [← Finset.mul_sum]
    change (if r = .inr (.inr ()) ∧ Even k ∧ 1 ≤ d - ℓ then (1 : ZMod 2) else 0) *
      sharedBlockParity v = 0
    rw [hshared, mul_zero]
  rw [h1, h2, add_zero] at hr; exact hr

private theorem exists_weight_d_logical_X_and_Z {k d ℓ : ℕ}
    (hk : 1 ≤ k) (hd : 2 ≤ d) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ d / 2) :
    (∃ u₀ ∈ (bothOverlappedShorCSS k d ℓ).xNormalizerCode,
        u₀ ∉ (bothOverlappedShorCSS k d ℓ).xStabilizerCode ∧ hammingNorm u₀ = d) ∧
      (∃ v₀ ∈ (bothOverlappedShorCSS k d ℓ).zNormalizerCode,
        v₀ ∉ (bothOverlappedShorCSS k d ℓ).zStabilizerCode ∧ hammingNorm v₀ = d) := by
  have hdℓ : 1 ≤ d - ℓ := by omega
  have hle : ℓ ≤ d := by omega
  let i₀ : Fin k := ⟨0, hk⟩; let j₀ : Fin (d - ℓ) := ⟨0, hdℓ⟩
  let c₀ : OverlapCoord k d ℓ := .inl (i₀, j₀)
  let B₀ : Fin (bothKi k d ℓ) := outerCoordToInnerIdx c₀
  let u₀ : BothShorCoord k d ℓ → ZMod 2 :=
    overlapEncodeLinearMap (bothKi k d ℓ) d ℓ (Pi.single B₀ 1)
  let w₀ : OverlapCoord k d ℓ → ZMod 2 := overlapEncodeLinearMap k d ℓ (Pi.single i₀ 1)
  let v₀ : BothShorCoord k d ℓ → ZMod 2 := fun col ↦
    match col with
    | .inl (B, j_in) =>
      match (innerBlockEquiv k d ℓ).symm B with
      | .inl c => if j_in = j₀ then w₀ c else 0
      | .inr _ => 0
    | .inr _ => 0
  have hu₀_norm : u₀ ∈ (bothOverlappedShorCSS k d ℓ).xNormalizerCode := by
    rw [bothOverlappedShorCSS_xNormalizerCode hdℓ hℓ1]
    exact mem_overlappedRepetitionCode_iff.mpr ⟨Pi.single B₀ 1, rfl⟩
  have hu₀_wt : hammingNorm u₀ = d :=
    hammingNorm_overlapEncodeLinearMap_single (bothKi k d ℓ) hle B₀
  have hv₀_outer : ∀ (c : OverlapCoord k d ℓ) (j_in : Fin (d - ℓ)),
      v₀ (.inl (outerCoordToInnerIdx c, j_in)) = if j_in = j₀ then w₀ c else 0 :=
    fun _ _ ↦ by simp [v₀]
  have hv₀_extra : ∀ (t : Fin (d - 1)) (j_in : Fin (d - ℓ)),
      v₀ (.inl (extraInnerIdx t, j_in)) = 0 := fun _ _ ↦ by simp [v₀]
  have hv₀_inr : ∀ s_in : Fin ℓ, v₀ (.inr s_in) = 0 := fun _ ↦ rfl
  have hv₀_wt : hammingNorm v₀ = d := by
    have hrew : hammingNorm v₀ = hammingNorm w₀ := by
      simp only [hammingNorm, Finset.card_filter]
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, sum_bothKi_eq_add]
      simp only [hv₀_outer, hv₀_extra, hv₀_inr, ne_eq, not_true_eq_false, ↓reduceIte,
        Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hinner : (fun x : Fin (d - ℓ) ↦
          if ¬(if x = j₀ then w₀ c else 0) = 0 then (1 : ℕ) else 0) =
          fun x : Fin (d - ℓ) ↦ if x = j₀ then (if w₀ c ≠ 0 then 1 else 0) else 0 := by
        ext x; by_cases hx : x = j₀ <;> simp [hx]
      rw [hinner, Finset.sum_ite_eq' Finset.univ j₀]; simp
    rw [hrew, hammingNorm_overlapEncodeLinearMap_single k hle i₀]
  have hv₀_norm : v₀ ∈ (bothOverlappedShorCSS k d ℓ).zNormalizerCode := by
    rw [CSSCode.mem_zNormalizerCode_iff, bothOverlappedShorCSS_hX]
    ext (r | t)
    · simp only [mulVec, dotProduct, Pi.zero_apply]
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, sum_bothKi_eq_add]
      simp only [bothShorXMatrix_inl_outerCoordToInnerIdx hℓ1, hv₀_outer,
        bothShorXMatrix_inl_extraInnerIdx, hv₀_extra, mul_zero, Finset.sum_const_zero, add_zero,
        hv₀_inr]
      have hsum : (∑ c : OverlapCoord k d ℓ, ∑ x : Fin (d - ℓ),
          overlapParityCheckMatrix k d ℓ r c * (if x = j₀ then w₀ c else 0)) =
          (overlapParityCheckMatrix k d ℓ *ᵥ w₀) r := by
        simp only [mulVec, dotProduct]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← Finset.mul_sum]; simp
      rw [hsum]
      have hw₀ : overlapParityCheckMatrix k d ℓ *ᵥ w₀ = 0 := by
        rw [← Matrix.mem_checkedBy_iff, checkedBy_overlapParityCheckMatrix hdℓ hℓ1]
        exact mem_overlappedRepetitionCode_iff.mpr ⟨Pi.single i₀ 1, rfl⟩
      exact congrFun hw₀ r
    · simp only [mulVec, dotProduct, Pi.zero_apply]
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, sum_bothKi_eq_add]
      simp [hv₀_extra, hv₀_inr]
  have hdot : u₀ ⬝ᵥ v₀ = 1 := by
    simp only [dotProduct]; rw [Fintype.sum_sum_type, Fintype.sum_prod_type, sum_bothKi_eq_add]
    simp only [hv₀_outer, hv₀_extra, hv₀_inr, mul_zero, Finset.sum_const_zero, add_zero]
    have hinner : (fun c : OverlapCoord k d ℓ ↦ ∑ x : Fin (d - ℓ),
          u₀ (.inl (outerCoordToInnerIdx c, x)) * (if x = j₀ then w₀ c else 0)) =
        fun c : OverlapCoord k d ℓ ↦ if c = c₀ then 1 else 0 := by
      ext c
      have h1 : (fun x : Fin (d - ℓ) ↦
          u₀ (.inl (outerCoordToInnerIdx c, x)) * (if x = j₀ then w₀ c else 0)) =
          fun x : Fin (d - ℓ) ↦
            if x = j₀ then u₀ (.inl (outerCoordToInnerIdx c, j₀)) * w₀ c else 0 := by
        ext x; by_cases hx : x = j₀ <;> simp [hx]
      rw [h1, Finset.sum_ite_eq' Finset.univ j₀]
      simp only [Finset.mem_univ, ↓reduceIte, u₀, overlapEncodeLinearMap_apply_inl]
      by_cases hc : c = c₀
      · subst hc; simp [B₀, c₀, w₀, overlapEncodeLinearMap_apply_inl]
      · have hneB : outerCoordToInnerIdx c ≠ B₀ :=
          fun h ↦ hc (outerCoordToInnerIdx_injective k d ℓ h)
        simp [Pi.single_eq_of_ne hneB, hc]
    rw [hinner, Finset.sum_ite_eq' Finset.univ c₀]; simp
  have hu₀_not_stab : u₀ ∉ (bothOverlappedShorCSS k d ℓ).xStabilizerCode := fun hstab ↦ by
    have hv₀_dual : v₀ ∈ (bothOverlappedShorCSS k d ℓ).xStabilizerCode.euclideanDual := by
      rw [CSSCode.xStabilizerCode_def, ← Matrix.checkedBy_eq_euclideanDual_generatedBy]
      exact hv₀_norm
    exact one_ne_zero (hdot ▸ Submodule.mem_euclideanDual.mp hv₀_dual u₀ hstab)
  have hv₀_not_stab : v₀ ∉ (bothOverlappedShorCSS k d ℓ).zStabilizerCode := fun hstab ↦ by
    have hu₀_dual : u₀ ∈ (bothOverlappedShorCSS k d ℓ).zStabilizerCode.euclideanDual := by
      rw [CSSCode.zStabilizerCode_def, ← Matrix.checkedBy_eq_euclideanDual_generatedBy]
      exact hu₀_norm
    exact one_ne_zero ((dotProduct_comm v₀ u₀ ▸ hdot) ▸ Submodule.mem_euclideanDual.mp hu₀_dual v₀
      hstab)
  exact ⟨⟨u₀, hu₀_norm, hu₀_not_stab, hu₀_wt⟩, ⟨v₀, hv₀_norm, hv₀_not_stab, hv₀_wt⟩⟩

/-- For $1 \le k$, $2 \le d$, $1 \le \ell$, and $\ell \le \lfloor d / 2 \rfloor$,
`bothOverlappedShorCSS k d ℓ` has exact $X$-distance $d$. -/
theorem bothOverlappedShorCSS_xDist {k d ℓ : ℕ}
    (hk : 1 ≤ k) (hd : 2 ≤ d) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ d / 2) :
    (bothOverlappedShorCSS k d ℓ).xDist = d := by
  have hdℓ : 1 ≤ d - ℓ := by omega
  refine xDist_eq_of_bounds ?_ (exists_weight_d_logical_X_and_Z hk hd hℓ1 hℓ2).1
  intro u hu_norm hu_not_stab
  rw [bothOverlappedShorCSS_xNormalizerCode hdℓ hℓ1, mem_overlappedRepetitionCode_iff] at hu_norm
  rcases hu_norm with ⟨m, rfl⟩
  have hm : m ≠ 0 := by
    rintro rfl; rw [map_zero] at hu_not_stab
    exact hu_not_stab (bothOverlappedShorCSS k d ℓ).xStabilizerCode.zero_mem
  exact le_hammingNorm_overlapEncodeLinearMap hm hℓ2

/-- For $1 \le k$, $2 \le d$, $1 \le \ell$, and $\ell \le \lfloor d / 2 \rfloor$,
`bothOverlappedShorCSS k d ℓ` has exact $Z$-distance $d$. -/
theorem bothOverlappedShorCSS_zDist {k d ℓ : ℕ}
    (hk : 1 ≤ k) (hd : 2 ≤ d) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ d / 2) :
    (bothOverlappedShorCSS k d ℓ).zDist = d := by
  have hdℓ : 1 ≤ d - ℓ := by omega
  refine zDist_eq_of_bounds ?_ (exists_weight_d_logical_X_and_Z hk hd hℓ1 hℓ2).2
  intro v hv_norm hv_not_stab
  have hle := hammingNorm_effective_le_hammingNorm v
  have hextra : ∀ t : Fin (d - 1), extraEffectiveZWord v t = sharedBlockParity v :=
    extraEffectiveZWord_eq_sharedBlockParity hdℓ hℓ1 hv_norm
  by_cases hsh : sharedBlockParity v = 0
  · have hextra0 : extraEffectiveZWord v = 0 := by ext t; rw [hextra t, hsh, Pi.zero_apply]
    have houter_ne : outerEffectiveZWord v ≠ 0 := by
      intro h0; apply hv_not_stab
      refine mem_zStabilizerCode_of_blockParities_eq_zero hdℓ hℓ1 ?_ hsh
      intro B; obtain ⟨c | t, rfl⟩ := (innerBlockEquiv k d ℓ).surjective B
      · exact congrFun h0 c
      · exact congrFun hextra0 t
    have houter_mem : outerEffectiveZWord v ∈ overlappedRepetitionCode k d ℓ :=
      outerEffectiveZWord_mem_overlappedRepetitionCode hdℓ hℓ1 hv_norm hsh
    obtain ⟨m, hm_eq⟩ := mem_overlappedRepetitionCode_iff.mp houter_mem
    have hm_ne : m ≠ 0 := by rintro rfl; rw [map_zero] at hm_eq; exact houter_ne hm_eq.symm
    have hd_le : d ≤ hammingNorm (outerEffectiveZWord v) := by
      rw [← hm_eq]; exact le_hammingNorm_overlapEncodeLinearMap hm_ne hℓ2
    omega
  · have hextra_wt : hammingNorm (extraEffectiveZWord v) = d - 1 := by
      simp [hammingNorm, hextra, hsh]
    simp only [hsh, ne_eq, not_false_eq_true, ↓reduceIte, hextra_wt] at hle; omega

/-- For $1 \le k$, $2 \le d$, $1 \le \ell$, and $\ell \le \lfloor d / 2 \rfloor$,
`bothOverlappedShorCSS k d ℓ` has exact CSS distance $d$. -/
theorem bothOverlappedShorCSS_dist {k d ℓ : ℕ}
    (hk : 1 ≤ k) (hd : 2 ≤ d) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ d / 2) :
    (bothOverlappedShorCSS k d ℓ).dist = d :=
  dist_eq_of_xDist_zDist (bothOverlappedShorCSS_xDist hk hd hℓ1 hℓ2)
    (bothOverlappedShorCSS_zDist hk hd hℓ1 hℓ2)

/-- For $1 \le k$, $2 \le d$, $1 \le \ell$, and $\ell \le \lfloor d / 2 \rfloor$, the operational
Pauli distance of `bothOverlappedShorCSS k d ℓ` is $d$. -/
theorem bothOverlappedShorCSS_pauliDistance {k d ℓ : ℕ}
    (hk : 1 ≤ k) (hd : 2 ≤ d) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ d / 2) :
    cssPauliDistance (bothOverlappedShorCSS k d ℓ) = d := by
  have hdℓ : 1 ≤ d - ℓ := by omega
  have hdim : 0 < (bothOverlappedShorCSS k d ℓ).logicalDim := by
    rw [bothOverlappedShorCSS_logicalDim hdℓ hℓ1]; omega
  rw [cssPauliDistance_eq_dist hdim, bothOverlappedShorCSS_dist hk hd hℓ1 hℓ2]

/-! ### 6. Asymptotic Code Rate and Average Stabilizer Weight Limits -/

/-- When $1 \le d - \ell$ and $1 \le \ell$, as $k \to \infty$, the quantum code rate of
`bothOverlappedShorCSS k d ℓ` converges to $1 / (d - \ell)^2$. -/
theorem tendsto_bothOverlappedShorCSS_codeRate {d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    Filter.Tendsto (fun k : ℕ ↦ (cssCodeRate (bothOverlappedShorCSS k d ℓ) : ℝ))
      Filter.atTop (nhds (1 / (((d - ℓ : ℕ) : ℝ) ^ 2))) := by
  have hsq_ne : ((d - ℓ : ℕ) : ℝ) ^ 2 ≠ 0 := (sq_pos_of_pos (Nat.cast_pos.mpr hdℓ)).ne'
  set C : ℝ := ((ℓ * (d - ℓ) + (d - 1) * (d - ℓ) + ℓ : ℕ) : ℝ)
  have hdiv : Filter.Tendsto (fun k : ℕ ↦ C / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hdenom : Filter.Tendsto (fun k : ℕ ↦ ((d - ℓ : ℕ) : ℝ) ^ 2 + C / (k : ℝ))
      Filter.atTop (nhds (((d - ℓ : ℕ) : ℝ) ^ 2)) := by simpa using tendsto_const_nhds.add hdiv
  refine (tendsto_const_nhds.div hdenom hsq_ne).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with k hk
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [cssCodeRate_def, bothOverlappedShorCSS_logicalDim hdℓ hℓ, card_bothShorCoord]
  simp only [Rat.cast_div, Rat.cast_natCast]
  have hcast : ((k * (d - ℓ) ^ 2 + ℓ * (d - ℓ) + (d - 1) * (d - ℓ) + ℓ : ℕ) : ℝ) =
      (k : ℝ) * ((d - ℓ : ℕ) : ℝ) ^ 2 + C := by dsimp [C]; push_cast; ring
  rw [hcast]; dsimp only [Pi.div_apply]; field_simp

/-- At maximal overlap $\ell = \lfloor d / 2 \rfloor$ for $d \ge 2$, the asymptotic code rate of
`bothOverlappedShorCSS k d (d / 2)` as $k \to \infty$ is $1 / (d - \lfloor d / 2 \rfloor)^2$. -/
theorem tendsto_bothOverlappedShorCSS_codeRate_half {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto (fun k : ℕ ↦ (cssCodeRate (bothOverlappedShorCSS k d (d / 2)) : ℝ))
      Filter.atTop (nhds (1 / (((d - d / 2 : ℕ) : ℝ) ^ 2))) :=
  tendsto_bothOverlappedShorCSS_codeRate (by omega) (by omega)

/-- For even $d > 0$, the maximal-overlap asymptotic code rate $4 / d^2$ equals four times the
standard $[[d^2, 1, d]]$ Shor code rate $1 / d^2$. -/
theorem bothAsymptoticRate_half_eq_four_mul_of_even (d : ℕ) :
    (4 : ℝ) / (d : ℝ) ^ 2 = 4 * (1 / (d : ℝ) ^ 2) := by
  ring

/-- For even $d > 0$ at maximal overlap $\ell = d / 2$, the asymptotic code rate of
`bothOverlappedShorCSS k d (d / 2)` as $k \to \infty$ is $4 / d^2$, achieving a fourfold rate
enhancement over the $1 / d^2$ rate of the standard $[[d^2, 1, d]]$ Shor code. -/
theorem tendsto_bothOverlappedShorCSS_codeRate_half_of_even
    {d : ℕ} (hd : 0 < d) (heven : Even d) :
    Filter.Tendsto (fun k : ℕ ↦ (cssCodeRate (bothOverlappedShorCSS k d (d / 2)) : ℝ))
      Filter.atTop (nhds (4 / ((d : ℝ) ^ 2))) := by
  obtain ⟨m, rfl⟩ := heven; have hm : 1 ≤ m := by omega
  have hsub : m + m - (m + m) / 2 = m := by omega
  have hlim := tendsto_bothOverlappedShorCSS_codeRate_half (d := m + m) (by omega)
  have heq : (1 : ℝ) / (((m + m - (m + m) / 2 : ℕ) : ℝ) ^ 2) = 4 / (((m + m : ℕ) : ℝ) ^ 2) := by
    rw [hsub]; have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp; ring
  rwa [heq] at hlim

/-- For odd $d \ge 3$ at maximal overlap $\ell = \lfloor d / 2 \rfloor$, the asymptotic code rate
of `bothOverlappedShorCSS k d (d / 2)` as $k \to \infty$ is $4 / (d + 1)^2$. -/
theorem tendsto_bothOverlappedShorCSS_codeRate_half_of_odd
    {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    Filter.Tendsto (fun k : ℕ ↦ (cssCodeRate (bothOverlappedShorCSS k d (d / 2)) : ℝ))
      Filter.atTop (nhds (4 / (((d : ℝ) + 1) ^ 2))) := by
  obtain ⟨m, rfl⟩ := hodd
  have hlim := tendsto_bothOverlappedShorCSS_codeRate_half (d := 2 * m + 1) (by omega)
  have hsub : 2 * m + 1 - (2 * m + 1) / 2 = m + 1 := by omega
  have heq : (1 : ℝ) / (((2 * m + 1 - (2 * m + 1) / 2 : ℕ) : ℝ) ^ 2) =
      4 / ((((2 * m + 1 : ℕ) : ℝ) + 1) ^ 2) := by
    rw [hsub]
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp; ring
  rwa [heq] at hlim

/-- Closed-form expression for `cssTotalStabilizerWeight (bothOverlappedShorCSS k d ℓ)` when
$1 \le d - \ell$ and $1 \le \ell$. -/
theorem bothTotalStabilizerWeight_eq {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    cssTotalStabilizerWeight (bothOverlappedShorCSS k d ℓ) =
      (k * (d - ℓ - 1) + (ℓ - 1)) * (2 * (d - ℓ)) + bothOuterCrossingWeight k d ℓ +
        ((d - 2) * (2 * (d - ℓ)) + d) +
        (2 * (bothKi k d ℓ * (d - ℓ - 1) + (ℓ - 1)) + (bothKi k d ℓ + 1)) := by
  rw [cssTotalStabilizerWeight_def, sum_bothOverlappedShorCSS_xCheckWeight hdℓ hℓ,
    sum_bothOverlappedShorCSS_zCheckWeight hdℓ hℓ]

private theorem bothTotalStabilizerWeight_cast_eq {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (cssTotalStabilizerWeight (bothOverlappedShorCSS k d ℓ) : ℝ) =
      (k : ℝ) * (4 * ((d - ℓ : ℕ) : ℝ) ^ 2 - 2 * ((d - ℓ : ℕ) : ℝ)) +
        (((ℓ - 1 : ℕ) : ℝ) * (2 * ((d - ℓ : ℕ) : ℝ)) + ((d - ℓ : ℕ) : ℝ) +
          ((d - 2 : ℕ) : ℝ) * (2 * ((d - ℓ : ℕ) : ℝ)) + (d : ℝ) +
          2 * ((((ℓ + (d - 1) : ℕ) : ℝ) * (((d - ℓ : ℕ) : ℝ) - 1) + ((ℓ - 1 : ℕ) : ℝ))) +
          (((ℓ + (d - 1) + 1 : ℕ) : ℝ))) +
        (if Odd k then (0 : ℝ) else (ℓ : ℝ)) := by
  rw [bothTotalStabilizerWeight_eq hdℓ hℓ, bothKi_def]
  have hsub : ((d - ℓ - 1 : ℕ) : ℝ) = ((d - ℓ : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub hdℓ, Nat.cast_one]
  have hcross : (bothOuterCrossingWeight k d ℓ : ℝ) =
      ((k : ℝ) + 1) * ((d - ℓ : ℕ) : ℝ) + (if Odd k then (0 : ℝ) else (ℓ : ℝ)) := by
    rw [bothOuterCrossingWeight_def]; split_ifs <;> push_cast <;> ring
  push_cast; rw [hsub, hcross]; ring

private theorem bothNumStabilizers_cast_eq {k d ℓ : ℕ} (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    ((Fintype.card (BothShorXIdx k d ℓ) +
        Fintype.card (OverlapCheckIdx (bothKi k d ℓ) d ℓ) : ℕ) : ℝ) =
      (k : ℝ) * (((d - ℓ : ℕ) : ℝ) ^ 2 - 1) +
        (((ℓ * (d - ℓ) + (d - 1) * (d - ℓ) + ℓ : ℕ) : ℝ)) := by
  rw [bothOverlappedShorCSS_numStabilizers hdℓ hℓ, card_bothShorCoord]
  have hle : k ≤ k * (d - ℓ) ^ 2 + ℓ * (d - ℓ) + (d - 1) * (d - ℓ) + ℓ := by
    have h1 : k ≤ k * (d - ℓ) ^ 2 := Nat.le_mul_of_pos_right k (Nat.pow_pos hdℓ); omega
  rw [Nat.cast_sub hle]; push_cast; ring

/-- As $k \to \infty$ (for $2 \le d - \ell$ and $1 \le \ell$), the average stabilizer weight
`cssAvgStabilizerWeight (bothOverlappedShorCSS k d ℓ)` converges to
$(4(d - \ell)^2 - 2(d - \ell)) / ((d - \ell)^2 - 1)$. -/
theorem tendsto_bothAvgStabilizerWeight {d ℓ : ℕ} (hdℓ : 2 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    Filter.Tendsto (fun k : ℕ ↦ (cssAvgStabilizerWeight (bothOverlappedShorCSS k d ℓ) : ℝ))
      Filter.atTop
      (nhds ((4 * ((d - ℓ : ℕ) : ℝ) ^ 2 - 2 * ((d - ℓ : ℕ) : ℝ)) /
        (((d - ℓ : ℕ) : ℝ) ^ 2 - 1))) := by
  have hdℓ1 : 1 ≤ d - ℓ := by omega
  set m : ℝ := ((d - ℓ : ℕ) : ℝ)
  set A : ℝ := 4 * m ^ 2 - 2 * m
  set B : ℝ := ((ℓ - 1 : ℕ) : ℝ) * (2 * m) + m + ((d - 2 : ℕ) : ℝ) * (2 * m) + (d : ℝ) +
    2 * ((((ℓ + (d - 1) : ℕ) : ℝ) * (m - 1) + ((ℓ - 1 : ℕ) : ℝ))) +
    (((ℓ + (d - 1) + 1 : ℕ) : ℝ))
  set C : ℝ := m ^ 2 - 1
  set D : ℝ := ((ℓ * (d - ℓ) + (d - 1) * (d - ℓ) + ℓ : ℕ) : ℝ)
  have hm2 : (2 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast hdℓ
  have hC_ne : C ≠ 0 := (show 0 < C by dsimp [C]; nlinarith).ne'
  have hB : Filter.Tendsto (fun k : ℕ ↦ B / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hD : Filter.Tendsto (fun k : ℕ ↦ D / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hℓ_div : Filter.Tendsto (fun k : ℕ ↦ (ℓ : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hpar : Filter.Tendsto
      (fun k : ℕ ↦ (if Odd k then (0 : ℝ) else (ℓ : ℝ)) / (k : ℝ)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hℓ_div
      (fun k ↦ by change (0 : ℝ) ≤ _; split_ifs <;> positivity) (fun k ↦ by
        change _ ≤ (ℓ : ℝ) / (k : ℝ); split_ifs
        · rw [zero_div]; positivity
        · exact le_rfl)
  have hnum : Filter.Tendsto
      (fun k : ℕ ↦ A + B / (k : ℝ) + (if Odd k then (0 : ℝ) else (ℓ : ℝ)) / (k : ℝ))
      Filter.atTop (nhds A) := by simpa using (tendsto_const_nhds.add hB).add hpar
  have hden : Filter.Tendsto (fun k : ℕ ↦ C + D / (k : ℝ)) Filter.atTop (nhds C) := by
    simpa using tendsto_const_nhds.add hD
  refine (hnum.div hden hC_ne).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with k hk
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [cssAvgStabilizerWeight_def]; simp only [Rat.cast_div, Rat.cast_natCast]
  rw [bothTotalStabilizerWeight_cast_eq hdℓ1 hℓ, bothNumStabilizers_cast_eq hdℓ1 hℓ]
  change (A + B / (k : ℝ) + (if Odd k then (0 : ℝ) else (ℓ : ℝ)) / (k : ℝ)) / (C + D / (k : ℝ)) =
    ((k : ℝ) * A + B + (if Odd k then (0 : ℝ) else (ℓ : ℝ))) / ((k : ℝ) * C + D)
  field_simp

/-- For any overlap schedule $\ell(d) \le \lfloor d / 2 \rfloor$, as $d \to \infty$, the
$k \to \infty$ average stabilizer weight limit
$(4(d - \ell(d))^2 - 2(d - \ell(d))) / ((d - \ell(d))^2 - 1)$ converges to $4$. -/
theorem tendsto_bothAvgStabilizerWeightLimit_atTop (ℓ : ℕ → ℕ) (hℓ : ∀ d, ℓ d ≤ d / 2) :
    Filter.Tendsto
      (fun d : ℕ ↦
        (4 * ((d - ℓ d : ℕ) : ℝ) ^ 2 - 2 * ((d - ℓ d : ℕ) : ℝ)) /
          (((d - ℓ d : ℕ) : ℝ) ^ 2 - 1))
      Filter.atTop (nhds 4) := by
  have hmono : Filter.Tendsto (fun d : ℕ ↦ d - ℓ d) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro b
    filter_upwards [Filter.eventually_ge_atTop (2 * b)] with d hd; have := hℓ d; omega
  have hm : Filter.Tendsto (fun d : ℕ ↦ ((d - ℓ d : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hmono
  have hnum : Filter.Tendsto (fun d : ℕ ↦ (4 : ℝ) - 2 / ((d - ℓ d : ℕ) : ℝ))
      Filter.atTop (nhds 4) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hm)
  have hden : Filter.Tendsto
      (fun d : ℕ ↦ (1 : ℝ) - 1 / (((d - ℓ d : ℕ) : ℝ) * ((d - ℓ d : ℕ) : ℝ)))
      Filter.atTop (nhds 1) := by
    have hinv2 := tendsto_const_nhds (x := (1 : ℝ)).div_atTop (hm.atTop_mul_atTop₀ hm)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv2
  have hquot := hnum.div hden one_ne_zero; rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with d hd
  have hℓd := hℓ d
  have hm_ne : ((d - ℓ d : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < d - ℓ d by omega)).ne'
  dsimp only [Pi.div_apply]; field_simp

/-- At maximal overlap $\ell = \lfloor d / 2 \rfloor$, as $d \to \infty$, the $k \to \infty$
average stabilizer weight limit
$(4(d - \lfloor d / 2 \rfloor)^2 - 2(d - \lfloor d / 2 \rfloor)) /
((d - \lfloor d / 2 \rfloor)^2 - 1)$ converges to $4$. -/
theorem tendsto_bothAvgStabilizerWeightLimit_half :
    Filter.Tendsto
      (fun d : ℕ ↦
        (4 * ((d - d / 2 : ℕ) : ℝ) ^ 2 - 2 * ((d - d / 2 : ℕ) : ℝ)) /
          (((d - d / 2 : ℕ) : ℝ) ^ 2 - 1))
      Filter.atTop (nhds 4) :=
  tendsto_bothAvgStabilizerWeightLimit_atTop (fun d ↦ d / 2) (fun _ ↦ le_rfl)

end Papers.arxiv_2510_21030
