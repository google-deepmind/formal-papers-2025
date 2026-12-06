module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geraldo A. Barbosa, "Polar Coding and
   Linear Decoding", arXiv:2507.19695, https://arxiv.org/abs/2507.19695. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases

/-!
# Arıkan's Polar Encoding, Bit-Reversal and Reverse-Shuffle Permutations, and Polar Codes

This module formalizes Arıkan's polar encoding kernel $F_0$, Kronecker powers $F^{\otimes n}$,
the reverse-shuffle permutation $R[2^n]$, the bit-reversal permutation $B[2^n]$, the generator
matrices $G_p[2^n] = B[2^n] F^{\otimes n}$ and $G_{\mathrm{shuf}}[2^n] = R[2^n]^T F^{\otimes n}$,
explicit $N = 2, 4, 8$ matrices and codewords, and the associated `TauCeti.LinearCode` parameters
(dimension and exact minimum Hamming distance) from Geraldo A. Barbosa, *"Polar Coding and Linear
Decoding"* (`arXiv:2507.19695`, `paper.md`, lines 313–464,
Eqs. (13)–(21)), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2507_19695.arikanKernel`: $2 \times 2$ polar kernel $F_0$ (Eq. (13)).
* `Papers.arxiv_2507_19695.polarTransformMatrix`: $n$-fold Kronecker power $F^{\otimes n}$
  over $\mathbb{F}_2$ (Eqs. (16), (19)).
* `Papers.arxiv_2507_19695.reverseShuffleMatrix`,
  `Papers.arxiv_2507_19695.bitReversalMatrix`:
  reverse-shuffle $R[2^n]$ and bit-reversal $B[2^n]$ permutation matrices (Eq. (15)).
* `Papers.arxiv_2507_19695.polarGeneratorPerm`,
  `Papers.arxiv_2507_19695.polarGeneratorShuffle`:
  permuted polar generators $G_p[2^n] = B[2^n] F^{\otimes n}$ (Eq. (17)) and
  $G[2^n] = R[2^n]^T F^{\otimes n}$ (Eq. (20)).
* `Papers.arxiv_2507_19695.polarSubmatrix`,
  `Papers.arxiv_2507_19695.polarLinearCode`,
  `Papers.arxiv_2507_19695.halfRateInfoSet`:
  linear polar codes in `TauCeti.LinearCode (ZMod 2) (Fin (2 ^ n))` and the paper's half-rate
  suffix information set.

## Main results

* `Papers.arxiv_2507_19695.vecMul_arikanKernel_eq`: Eq. (14) $(u_1, u_2) F_0 = (u_1 + u_2, u_2)$.
* `Papers.arxiv_2507_19695.polarTransformMatrix_succ_submatrix_finProdTwoEquiv`,
  `Papers.arxiv_2507_19695.polarTransformMatrix_succ_submatrix_twoProdFinEquiv`,
  `Papers.arxiv_2507_19695.polarTransformMatrix_mul_self`:
  Kronecker factorizations and involutivity $(F^{\otimes n})^2 = I_{2^n}$.
* `Papers.arxiv_2507_19695.bitReversalMatrix_succ_eq`:
  Arıkan's Eq. (15) $B[2^{n+1}] = R[2^{n+1}] (I_2 \otimes B[2^n])$.
* `Papers.arxiv_2507_19695.polarGeneratorPerm_two_eq_shuffle`,
  `Papers.arxiv_2507_19695.polarGeneratorPerm_three_ne_shuffle`,
  `Papers.arxiv_2507_19695.polarGeneratorShuffle_two_entries`,
  `Papers.arxiv_2507_19695.encode_four_eq`,
  `Papers.arxiv_2507_19695.encode_eight_eq`:
  exact verification of $G[4]$, $G[8]$, $x[4]$, $x[8]$ (lines 435–454) and proof that
  $G_p[8] \neq G[8]$.
* `Papers.arxiv_2507_19695.hammingMinDist_polarLinearCode_eq_inf'`,
  `Papers.arxiv_2507_19695.halfRate_polarCode_perm_eq_shuffle`,
  `Papers.arxiv_2507_19695.hammingMinDist_halfRate_polarCode`:
  exact polar code minimum distance $\min_{i \in A} 2^{\mathrm{wt}(i)}$ and proof that for every
  $n \ge 1$, Eq. (17) and Eq. (20) generate the exact same half-rate polar code with dimension
  $2^{n-1}$ and minimum Hamming distance $2$.
-/

public section

noncomputable section

open Finset Matrix TauCeti
open scoped BigOperators Kronecker

namespace Papers.arxiv_2507_19695

/-! ### 1. Arıkan's $2 \times 2$ kernel $F_0$ (Eqs. (13)–(14)) -/

/-- **Eq. (13)** (`paper.md`, line 335): Arıkan's $2 \times 2$ polar kernel matrix
$F_0 = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ over $\mathbb{F}_2$ (`ZMod 2`). -/
def arikanKernel : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 0 else 1

/-- Entrywise evaluation of `arikanKernel`. -/
@[simp]
theorem arikanKernel_apply (i j : Fin 2) :
    arikanKernel i j = if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 0 else 1 :=
  (rfl)

/-- $F_0$ is involutive over $\mathbb{F}_2$: $F_0^2 = I_2$. -/
@[simp]
theorem arikanKernel_mul_self : arikanKernel * arikanKernel = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- $F_0$ has determinant $1$ over $\mathbb{F}_2$. -/
@[simp]
theorem arikanKernel_det : arikanKernel.det = 1 := by
  decide

/-- **Eq. (14)** (`paper.md`, line 343): $(u_0, u_1) F_0 = (u_0 + u_1, u_1)$ over $\mathbb{F}_2$. -/
theorem vecMul_arikanKernel_eq (u : Fin 2 → ZMod 2) :
    (u ᵥ* arikanKernel) 0 = u 0 + u 1 ∧ (u ᵥ* arikanKernel) 1 = u 1 := by
  simp [vecMul, dotProduct, Fin.sum_univ_two]

/-! ### 2. Dyadic index equivalences and $n$-fold Kronecker power $F^{\otimes n}$ -/

/-- Least-significant-bit dyadic equivalence
$\mathrm{Fin}(2^n) \times \mathrm{Fin}\, 2 \simeq \mathrm{Fin}(2^{n+1})$ sending
$(i, a) \mapsto 2 i + a$. -/
def finProdTwoEquiv (n : ℕ) : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by
    have h1 := p.1.2
    have h2 := p.2.2
    rw [pow_succ']
    omega⟩
  invFun k := (⟨k.1 / 2, by
    have hk : k.1 < 2 * 2 ^ n := by rw [← pow_succ']; exact k.2
    omega⟩, ⟨k.1 % 2, by omega⟩)
  left_inv := fun ⟨i, a⟩ ↦ by
    have ha := a.2
    ext <;> simp <;> omega
  right_inv k := by
    ext
    simp
    omega

/-- Evaluation of `finProdTwoEquiv`. -/
@[simp]
theorem finProdTwoEquiv_apply (n : ℕ) (p : Fin (2 ^ n) × Fin 2) :
    (finProdTwoEquiv n p).1 = 2 * p.1.1 + p.2.1 :=
  (rfl)

/-- Most-significant-bit dyadic equivalence
$\mathrm{Fin}\, 2 \times \mathrm{Fin}(2^n) \simeq \mathrm{Fin}(2^{n+1})$ sending
$(a, i) \mapsto 2^n a + i$. -/
def twoProdFinEquiv (n : ℕ) : Fin 2 × Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) where
  toFun p := ⟨2 ^ n * p.1.1 + p.2.1, by
    have h1 : p.1.1 + 1 ≤ 2 := p.1.2
    have h2 : p.2.1 < 2 ^ n := p.2.2
    calc
      2 ^ n * p.1.1 + p.2.1 < 2 ^ n * p.1.1 + 2 ^ n := by omega
      _ = 2 ^ n * (p.1.1 + 1) := by ring
      _ ≤ 2 ^ n * 2 := Nat.mul_le_mul_left (2 ^ n) h1
      _ = 2 ^ (n + 1) := by rw [pow_succ]⟩
  invFun k := (⟨k.1 / 2 ^ n, by
    have hk : k.1 < 2 ^ n * 2 := by rw [← pow_succ]; exact k.2
    exact Nat.div_lt_of_lt_mul hk⟩,
    ⟨k.1 % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩)
  left_inv := fun ⟨a, i⟩ ↦ by
    have hi := i.2
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    ext
    · dsimp
      rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hi, add_zero]
    · dsimp
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  right_inv k := by
    ext
    dsimp
    exact Nat.div_add_mod k.1 (2 ^ n)

/-- Evaluation of `twoProdFinEquiv`. -/
@[simp]
theorem twoProdFinEquiv_apply (n : ℕ) (p : Fin 2 × Fin (2 ^ n)) :
    (twoProdFinEquiv n p).1 = 2 ^ n * p.1.1 + p.2.1 :=
  (rfl)

/-- **Eqs. (16) and (19)** (`paper.md`, lines 386, 425–426): the $2^n \times 2^n$ $n$-fold
Kronecker power $F^{\otimes n}$ of Arıkan's kernel over $\mathbb{F}_2$, whose $(i, j)$ entry is
$1$ iff every set binary bit of $j$ is also set in $i$ (`j &&& i = j`). -/
def polarTransformMatrix (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2) :=
  Matrix.of fun i j ↦ if (j.1 &&& i.1) = j.1 then 1 else 0

/-- Entrywise evaluation of `polarTransformMatrix n`. -/
theorem polarTransformMatrix_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    polarTransformMatrix n i j = if (j.1 &&& i.1) = j.1 then 1 else 0 :=
  (rfl)

private lemma land_eq_left_iff_testBit (a b : ℕ) :
    (a &&& b) = a ↔ ∀ k : ℕ, a.testBit k = true → b.testBit k = true := by
  constructor
  · intro h k ha
    have hk := congrArg (fun z ↦ z.testBit k) h
    rw [Nat.testBit_and, ha, Bool.true_and] at hk
    exact hk
  · intro h
    refine Nat.eq_of_testBit_eq fun k ↦ ?_
    rw [Nat.testBit_and]
    cases ha : a.testBit k
    · simp
    · simp [h k ha]

/-- Entry $(i, j)$ of $F^{\otimes n}$ equals $1$ iff every set bit of $j$ is set in $i$. -/
theorem polarTransformMatrix_eq_one_iff_testBit {n : ℕ} {i j : Fin (2 ^ n)} :
    polarTransformMatrix n i j = 1 ↔
      ∀ k : ℕ, j.1.testBit k = true → i.1.testBit k = true := by
  rw [polarTransformMatrix_apply, ← land_eq_left_iff_testBit]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- Entry $(i, j)$ of $F^{\otimes n}$ equals $0$ iff some set bit of $j$ is not set in $i$. -/
theorem polarTransformMatrix_eq_zero_iff_testBit {n : ℕ} {i j : Fin (2 ^ n)} :
    polarTransformMatrix n i j = 0 ↔
      ¬ ∀ k : ℕ, j.1.testBit k = true → i.1.testBit k = true := by
  rw [polarTransformMatrix_apply, ← land_eq_left_iff_testBit]
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_not.mpr h)
  · exact iff_of_true rfl h

/-- Diagonal entries of $F^{\otimes n}$ are $1$. -/
@[simp]
theorem polarTransformMatrix_diag (n : ℕ) (i : Fin (2 ^ n)) :
    polarTransformMatrix n i i = 1 :=
  polarTransformMatrix_eq_one_iff_testBit.mpr fun _ h ↦ h

/-- At $n = 0$, $F^{\otimes 0} = I_1$. -/
@[simp]
theorem polarTransformMatrix_zero : polarTransformMatrix 0 = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  exact polarTransformMatrix_diag 0 0

/-- At $n = 1$, $F^{\otimes 1} = F_0$ (Eq. (13)). -/
@[simp]
theorem polarTransformMatrix_one : polarTransformMatrix 1 = arikanKernel := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma testBit_two_mul_add (m : ℕ) (a : Fin 2) (k : ℕ) :
    (2 * m + a.1).testBit k =
      match k with
      | 0 => decide (a.1 = 1)
      | k' + 1 => m.testBit k' := by
  have hbit : 2 * m + a.1 = Nat.bit (decide (a.1 = 1)) m := by
    fin_cases a <;> rfl
  rw [hbit]
  cases k with
  | zero => exact Nat.testBit_bit_zero _ _
  | succ k' => exact Nat.testBit_bit_succ _ _ _

/-- **Right Kronecker factorization**: reindexing $F^{\otimes (n + 1)}$ along `finProdTwoEquiv n`
yields $F^{\otimes n} \otimes F_0$. -/
theorem polarTransformMatrix_succ_submatrix_finProdTwoEquiv (n : ℕ) :
    (polarTransformMatrix (n + 1)).submatrix (finProdTwoEquiv n) (finProdTwoEquiv n) =
      polarTransformMatrix n ⊗ₖ arikanKernel := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change polarTransformMatrix (n + 1) (finProdTwoEquiv n (i, a)) (finProdTwoEquiv n (j, b)) =
    polarTransformMatrix n i j * arikanKernel a b
  have hiff :
      (∀ k : ℕ, (2 * j.1 + b.1).testBit k = true → (2 * i.1 + a.1).testBit k = true) ↔
        (∀ k : ℕ, j.1.testBit k = true → i.1.testBit k = true) ∧ ¬ (a.1 = 0 ∧ b.1 = 1) := by
    constructor
    · intro h
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · have hsucc := h (k + 1)
        rw [testBit_two_mul_add, testBit_two_mul_add] at hsucc
        exact hsucc hk
      · have h0 := h 0
        rw [testBit_two_mul_add, testBit_two_mul_add] at h0
        dsimp only at h0
        fin_cases a <;> fin_cases b <;> revert h0 <;> decide
    · rintro ⟨hij, hab⟩ k hk
      cases k with
      | zero =>
        rw [testBit_two_mul_add] at hk ⊢
        dsimp only at hk ⊢
        fin_cases a <;> fin_cases b <;> revert hk hab <;> decide
      | succ k' =>
        rw [testBit_two_mul_add] at hk ⊢
        dsimp only at hk ⊢
        exact hij k' hk
  have hiff' :
      ((finProdTwoEquiv n (j, b)).1 &&& (finProdTwoEquiv n (i, a)).1) =
          (finProdTwoEquiv n (j, b)).1 ↔
        ((j.1 &&& i.1) = j.1) ∧ ¬ (a.1 = 0 ∧ b.1 = 1) := by
    simp only [finProdTwoEquiv_apply, land_eq_left_iff_testBit]
    exact hiff
  rw [polarTransformMatrix_apply, polarTransformMatrix_apply, arikanKernel_apply]
  simp only [hiff']
  by_cases h1 : (j.1 &&& i.1) = j.1 <;> fin_cases a <;> fin_cases b <;>
    simp [h1]

private lemma testBit_two_pow_mul_add {n : ℕ} (a : Fin 2) {x : ℕ} (hx : x < 2 ^ n) (k : ℕ) :
    (2 ^ n * a.1 + x).testBit k =
      if k = n then decide (a.1 = 1)
      else if k < n then x.testBit k
      else false := by
  fin_cases a
  · simp only [mul_zero, zero_add, zero_ne_one, decide_false]
    split_ifs with hkn hlt
    · subst hkn; exact Nat.testBit_lt_two_pow hx
    · rfl
    · have hle : n ≤ k := Nat.le_of_not_lt hlt
      exact Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by omega) hle))
  · simp only [mul_one, decide_true]
    split_ifs with hkn hlt
    · subst hkn
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_left _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hx]
      simp
    · rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le]
      have heven : 2 ∣ 2 ^ (n - k) := by
        have hpos : 1 ≤ n - k := by omega
        exact dvd_pow_self 2 (by omega)
      rcases heven with ⟨q, hq⟩
      rw [hpow, Nat.mul_add_div (Nat.two_pow_pos k), hq]
      simp
    · have hlt2 : 2 ^ n + x < 2 ^ k := by
        have hk1 : n + 1 ≤ k := by omega
        calc
          2 ^ n + x < 2 ^ n + 2 ^ n := by omega
          _ = 2 ^ (n + 1) := by rw [pow_succ]; ring
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk1
      exact Nat.testBit_lt_two_pow hlt2

/-- **Left Kronecker factorization**: reindexing $F^{\otimes (n + 1)}$ along `twoProdFinEquiv n`
yields $F_0 \otimes F^{\otimes n}$. -/
theorem polarTransformMatrix_succ_submatrix_twoProdFinEquiv (n : ℕ) :
    (polarTransformMatrix (n + 1)).submatrix (twoProdFinEquiv n) (twoProdFinEquiv n) =
      arikanKernel ⊗ₖ polarTransformMatrix n := by
  ext ⟨a, i⟩ ⟨b, j⟩
  change polarTransformMatrix (n + 1) (twoProdFinEquiv n (a, i)) (twoProdFinEquiv n (b, j)) =
    arikanKernel a b * polarTransformMatrix n i j
  have hiff :
      (∀ k : ℕ, (2 ^ n * b.1 + j.1).testBit k = true → (2 ^ n * a.1 + i.1).testBit k = true) ↔
        (∀ k : ℕ, j.1.testBit k = true → i.1.testBit k = true) ∧ ¬ (a.1 = 0 ∧ b.1 = 1) := by
    constructor
    · intro h
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · have hkn : k < n := by
          by_contra hge
          have hx0 : j.1.testBit k = false :=
            Nat.testBit_lt_two_pow
              (j.2.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
          rw [hx0] at hk
          contradiction
        have hstep := h k
        rw [testBit_two_pow_mul_add b j.2 k, testBit_two_pow_mul_add a i.2 k] at hstep
        simp only [ne_of_lt hkn, ↓reduceIte, hkn] at hstep
        exact hstep hk
      · have hn := h n
        rw [testBit_two_pow_mul_add b j.2 n, testBit_two_pow_mul_add a i.2 n] at hn
        simp only [↓reduceIte] at hn
        fin_cases a <;> fin_cases b <;> revert hn <;> decide
    · rintro ⟨hij, hab⟩ k hk
      rw [testBit_two_pow_mul_add b j.2 k] at hk
      rw [testBit_two_pow_mul_add a i.2 k]
      by_cases hkn : k = n
      · simp only [hkn, ↓reduceIte] at hk ⊢
        fin_cases a <;> fin_cases b <;> revert hk hab <;> decide
      · by_cases hlt : k < n
        · simp only [hkn, ↓reduceIte, hlt] at hk ⊢
          exact hij k hk
        · simp only [hkn, ↓reduceIte, hlt] at hk
          contradiction
  have hiff' :
      ((twoProdFinEquiv n (b, j)).1 &&& (twoProdFinEquiv n (a, i)).1) =
          (twoProdFinEquiv n (b, j)).1 ↔
        ((j.1 &&& i.1) = j.1) ∧ ¬ (a.1 = 0 ∧ b.1 = 1) := by
    simp only [twoProdFinEquiv_apply, land_eq_left_iff_testBit]
    exact hiff
  rw [polarTransformMatrix_apply, arikanKernel_apply, polarTransformMatrix_apply]
  simp only [hiff']
  by_cases h1 : (j.1 &&& i.1) = j.1 <;> fin_cases a <;> fin_cases b <;>
    simp [h1]

/-- **Involutivity of $F^{\otimes n}$**: $(F^{\otimes n})^2 = I_{2^n}$ over $\mathbb{F}_2$. -/
@[simp]
theorem polarTransformMatrix_mul_self (n : ℕ) :
    polarTransformMatrix n * polarTransformMatrix n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsub : (polarTransformMatrix (n + 1) * polarTransformMatrix (n + 1)).submatrix
        (finProdTwoEquiv n) (finProdTwoEquiv n) =
      (1 : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) (ZMod 2)).submatrix
        (finProdTwoEquiv n) (finProdTwoEquiv n) := by
      rw [← submatrix_mul_equiv _ _ _ (finProdTwoEquiv n) _,
        polarTransformMatrix_succ_submatrix_finProdTwoEquiv, ← mul_kronecker_mul, ih,
        arikanKernel_mul_self, one_kronecker_one, submatrix_one_equiv]
    ext i j
    have hij :=
      congrFun (congrFun hsub ((finProdTwoEquiv n).symm i)) ((finProdTwoEquiv n).symm j)
    rw [submatrix_apply, submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hij
    exact hij

/-- $F^{\otimes n}$ is an invertible unit in $M_{2^n}(\mathbb{F}_2)$. -/
theorem isUnit_polarTransformMatrix (n : ℕ) : IsUnit (polarTransformMatrix n) :=
  ⟨⟨polarTransformMatrix n, polarTransformMatrix n,
    polarTransformMatrix_mul_self n, polarTransformMatrix_mul_self n⟩, rfl⟩

/-- Applying $F^{\otimes n}$ twice to a row vector recovers the original vector. -/
theorem vecMul_polarTransformMatrix_vecMul (n : ℕ) (u : Fin (2 ^ n) → ZMod 2) :
    (u ᵥ* polarTransformMatrix n) ᵥ* polarTransformMatrix n = u := by
  rw [vecMul_vecMul, polarTransformMatrix_mul_self, vecMul_one]

/-- The rows of $F^{\otimes n}$ are linearly independent over $\mathbb{F}_2$. -/
theorem polarTransformMatrix_row_linearIndependent (n : ℕ) :
    LinearIndependent (ZMod 2) (polarTransformMatrix n).row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hvec : c ᵥ* polarTransformMatrix n = 0 := by
    ext j
    simpa [vecMul, dotProduct, Matrix.row] using congrFun hc j
  have hc0 : c = 0 := by
    calc
      c = (c ᵥ* polarTransformMatrix n) ᵥ* polarTransformMatrix n :=
        (vecMul_polarTransformMatrix_vecMul n c).symm
      _ = 0 ᵥ* polarTransformMatrix n := by rw [hvec]
      _ = 0 := zero_vecMul _
  exact congrFun hc0

/-! ### 3. Reverse-shuffle $R[2^n]$, bit-reversal $B[2^n]$, and generators -/

/-- Index bijection corresponding to Arıkan's reverse-shuffle $R[2^{n+1}]$: sends the first half
$j < 2^n$ to even 0-based indices $2 j$ (1-based odd positions) and the second half $2^n + k$ to
odd 0-based indices $2 k + 1$ (1-based even positions) (`paper.md`, line 375). -/
def unshuffleEquiv (n : ℕ) : Fin (2 ^ (n + 1)) ≃ Fin (2 ^ (n + 1)) :=
  (twoProdFinEquiv n).symm.trans ((Equiv.prodComm (Fin 2) (Fin (2 ^ n))).trans (finProdTwoEquiv n))

/-- Evaluation of `unshuffleEquiv n` on the first half $j < 2^n$: `2 * j`. -/
theorem unshuffleEquiv_lt (n : ℕ) {j : Fin (2 ^ (n + 1))} (hj : j.1 < 2 ^ n) :
    (unshuffleEquiv n j).1 = 2 * j.1 := by
  simp only [unshuffleEquiv, Equiv.trans_apply, Equiv.prodComm_apply, finProdTwoEquiv_apply,
    twoProdFinEquiv, Equiv.coe_fn_symm_mk, Prod.swap_prod_mk]
  rw [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, add_zero]

/-- Evaluation of `unshuffleEquiv n` on the second half $2^n \le j$: `2 * (j - 2^n) + 1`. -/
theorem unshuffleEquiv_ge (n : ℕ) {j : Fin (2 ^ (n + 1))} (hj : 2 ^ n ≤ j.1) :
    (unshuffleEquiv n j).1 = 2 * (j.1 - 2 ^ n) + 1 := by
  have hlt : j.1 < 2 ^ n * 2 := by rw [← pow_succ]; exact j.2
  have hdiv : j.1 / 2 ^ n = 1 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  have hmod : j.1 % 2 ^ n = j.1 - 2 ^ n := by
    have hdm := Nat.div_add_mod j.1 (2 ^ n)
    rw [hdiv, mul_one] at hdm
    omega
  simp only [unshuffleEquiv, Equiv.trans_apply, Equiv.prodComm_apply, finProdTwoEquiv_apply,
    twoProdFinEquiv, Equiv.coe_fn_symm_mk, Prod.swap_prod_mk, hdiv, hmod]

/-- Permutation matrix $P_\sigma$ associated to a bijection $\sigma : \iota \simeq \iota$ such
that $(u \cdot P_\sigma)_j = u_{\sigma(j)}$ and $(P_\sigma^T M)_{i, j} = M_{\sigma(i), j}$. -/
def permMatrix {ι : Type*} [DecidableEq ι] (σ : ι ≃ ι) : Matrix ι ι (ZMod 2) :=
  Matrix.of fun i j ↦ if i = σ j then 1 else 0

/-- Right-multiplying a row vector by `permMatrix σ` permutes coordinates by `σ`. -/
@[simp]
theorem vecMul_permMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι ≃ ι)
    (u : ι → ZMod 2) (j : ι) :
    (u ᵥ* permMatrix σ) j = u (σ j) := by
  simp only [vecMul, dotProduct, permMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ j)]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Composition law for permutation matrices:
`permMatrix σ * permMatrix τ = permMatrix (τ.trans σ)`. -/
theorem permMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (σ τ : ι ≃ ι) :
    permMatrix σ * permMatrix τ = permMatrix (τ.trans σ) := by
  ext i j
  simp only [Matrix.mul_apply, permMatrix, Matrix.of_apply, Equiv.trans_apply]
  rw [Finset.sum_eq_single (τ j)]
  · by_cases h : i = σ (τ j) <;> simp [h]
  · intro k _ hk
    simp [hk]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Transpose of `permMatrix σ` is `permMatrix σ.symm`. -/
@[simp]
theorem permMatrix_transpose {ι : Type*} [DecidableEq ι] (σ : ι ≃ ι) :
    (permMatrix σ)ᵀ = permMatrix σ.symm := by
  ext i j
  simp only [Matrix.transpose_apply, permMatrix, Matrix.of_apply]
  by_cases h : j = σ i
  · subst h; simp
  · have h' : i ≠ σ.symm j := fun heq ↦ h (by rw [heq, Equiv.apply_symm_apply])
    simp [h, h']

/-- `permMatrix σ` is invertible with right inverse `(permMatrix σ)ᵀ = permMatrix σ.symm`. -/
theorem permMatrix_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι ≃ ι) :
    permMatrix σ * (permMatrix σ)ᵀ = 1 := by
  rw [permMatrix_transpose, permMatrix_mul]
  ext i j
  simp [permMatrix, Matrix.one_apply]

/-- `(permMatrix σ)ᵀ * permMatrix σ = 1`. -/
theorem permMatrix_transpose_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι ≃ ι) :
    (permMatrix σ)ᵀ * permMatrix σ = 1 := by
  rw [permMatrix_transpose, permMatrix_mul]
  ext i j
  simp [permMatrix, Matrix.one_apply]

/-- Left-multiplying `M` by `(permMatrix σ)ᵀ` selects row `σ i` as row `i`. -/
theorem permMatrix_transpose_mul_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ι ≃ ι) (M : Matrix ι κ (ZMod 2)) (i : ι) (j : κ) :
    ((permMatrix σ)ᵀ * M) i j = M (σ i) j := by
  rw [permMatrix_transpose, Matrix.mul_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp [permMatrix]
  · intro k _ hk
    have hne : i ≠ σ.symm k := fun h ↦ hk (by rw [h, Equiv.apply_symm_apply])
    simp [permMatrix, hne]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- **Reverse-shuffle matrix $R[2^{n+1}]$** (`paper.md`, line 375): maps row vector
$(s_1, s_2, \dots, s_N)$ to $(s_1, s_3, \dots, s_{N-1}, s_2, s_4, \dots, s_N)$. -/
def reverseShuffleMatrix (n : ℕ) : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) (ZMod 2) :=
  permMatrix (unshuffleEquiv n)

/-- Exact action of $R[4]$ on a 4-bit row vector (`paper.md`, line 375):
$\{s_1, s_2, s_3, s_4\} \mapsto \{s_1, s_3, s_2, s_4\}$. -/
theorem vecMul_reverseShuffleMatrix_four (s : Fin 4 → ZMod 2) :
    (s ᵥ* reverseShuffleMatrix 1) 0 = s 0 ∧
    (s ᵥ* reverseShuffleMatrix 1) 1 = s 2 ∧
    (s ᵥ* reverseShuffleMatrix 1) 2 = s 1 ∧
    (s ᵥ* reverseShuffleMatrix 1) 3 = s 3 := by
  simp only [reverseShuffleMatrix, vecMul_permMatrix]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

/-- $n$-bit reversal function on $\mathrm{Fin}(2^n)$, recursively reversing the $n$ binary
digits. -/
def bitRevNat : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, k => (k % 2) * 2 ^ n + bitRevNat n (k / 2)

private lemma bitRevNat_lt (n k : ℕ) : bitRevNat n k < 2 ^ n := by
  induction n generalizing k with
  | zero => simp [bitRevNat]
  | succ n ih =>
    simp only [bitRevNat]
    have hmod : k % 2 ≤ 1 := by omega
    have hsub := ih (k / 2)
    rw [pow_succ']
    nlinarith

private lemma testBit_bitRevNat (n k m : ℕ) :
    (bitRevNat n k).testBit m = if m < n then k.testBit (n - 1 - m) else false := by
  induction n generalizing k m with
  | zero => simp [bitRevNat]
  | succ n ih =>
    have hlt := bitRevNat_lt n (k / 2)
    have hstep : bitRevNat (n + 1) k = 2 ^ n * (k % 2) + bitRevNat n (k / 2) := by
      simp [bitRevNat, mul_comm]
    rw [hstep]
    have h := testBit_two_pow_mul_add ⟨k % 2, by omega⟩ hlt m
    simp only at h
    rw [h]
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte, Nat.lt_add_one, Nat.add_sub_cancel_right, Nat.sub_self,
        Nat.testBit_zero]
    · by_cases hltm : m < n
      · have hlt_succ : m < n + 1 := Nat.lt_succ_of_lt hltm
        have hsub : n + 1 - 1 - m = (n - 1 - m) + 1 := by omega
        simp only [hmn, ↓reduceIte, hltm, hlt_succ, hsub]
        rw [ih (k / 2) m, ite_eq_left hltm, Nat.testBit_div_two]
      · have hge : ¬ m < n + 1 := by omega
        simp only [hmn, ↓reduceIte, hltm, hge]

private lemma bitRevNat_invol {n k : ℕ} (hk : k < 2 ^ n) : bitRevNat n (bitRevNat n k) = k := by
  refine Nat.eq_of_testBit_eq fun m ↦ ?_
  rw [testBit_bitRevNat]
  split_ifs with hmn
  · rw [testBit_bitRevNat, ite_eq_left (by omega)]
    congr 1
    omega
  · exact (Nat.testBit_lt_two_pow
      (hk.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hmn)))).symm

/-- $n$-bit reversal bijection on $\mathrm{Fin}(2^n)$. -/
def bitRevEquiv (n : ℕ) : Fin (2 ^ n) ≃ Fin (2 ^ n) where
  toFun k := ⟨bitRevNat n k.1, bitRevNat_lt n k.1⟩
  invFun k := ⟨bitRevNat n k.1, bitRevNat_lt n k.1⟩
  left_inv k := Fin.ext (bitRevNat_invol k.2)
  right_inv k := Fin.ext (bitRevNat_invol k.2)

/-- `bitRevEquiv n` is an involution. -/
@[simp]
theorem bitRevEquiv_symm (n : ℕ) : (bitRevEquiv n).symm = bitRevEquiv n :=
  (rfl)

/-- **Bit-reversal permutation matrix $B[2^n]$** (`paper.md`, Eq. (15), line 379). -/
def bitReversalMatrix (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2) :=
  permMatrix (bitRevEquiv n)

/-- $B[2^n]$ is symmetric: $B[2^n]^T = B[2^n]$. -/
@[simp]
theorem bitReversalMatrix_transpose (n : ℕ) :
    (bitReversalMatrix n)ᵀ = bitReversalMatrix n := by
  rw [bitReversalMatrix, permMatrix_transpose, bitRevEquiv_symm]

/-- $B[2^n]$ is an involution: $B[2^n]^2 = I_{2^n}$. -/
@[simp]
theorem bitReversalMatrix_mul_self (n : ℕ) :
    bitReversalMatrix n * bitReversalMatrix n = 1 := by
  calc
    bitReversalMatrix n * bitReversalMatrix n
      = bitReversalMatrix n * (bitReversalMatrix n)ᵀ := by rw [bitReversalMatrix_transpose]
    _ = 1 := permMatrix_mul_transpose (bitRevEquiv n)

/-- **Eq. (15)** (`paper.md`, line 379): Arıkan's recursive bit-reversal factorization
$B[2^{n+1}] = R[2^{n+1}] (I_2 \otimes B[2^n])$, where $I_2 \otimes B[2^n]$ is reindexed along
`twoProdFinEquiv n`. -/
theorem bitReversalMatrix_succ_eq (n : ℕ) :
    bitReversalMatrix (n + 1) =
      reverseShuffleMatrix n *
        ((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ⊗ₖ bitReversalMatrix n).submatrix
          (twoProdFinEquiv n).symm (twoProdFinEquiv n).symm := by
  have hblock :
      ((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ⊗ₖ bitReversalMatrix n).submatrix
          (twoProdFinEquiv n).symm (twoProdFinEquiv n).symm =
        permMatrix ((twoProdFinEquiv n).symm.trans
          ((Equiv.prodCongr (Equiv.refl (Fin 2)) (bitRevEquiv n)).trans (twoProdFinEquiv n))) := by
    ext r c
    simp only [submatrix_apply, kroneckerMap_apply, Matrix.one_apply, bitReversalMatrix,
      permMatrix, Matrix.of_apply, Equiv.trans_apply, Equiv.prodCongr_apply]
    have hmap : Prod.map (⇑(Equiv.refl (Fin 2))) (⇑(bitRevEquiv n)) ((twoProdFinEquiv n).symm c) =
        (((twoProdFinEquiv n).symm c).1, bitRevEquiv n ((twoProdFinEquiv n).symm c).2) := rfl
    rw [hmap]
    have hiff :
        r = twoProdFinEquiv n (((twoProdFinEquiv n).symm c).1,
            bitRevEquiv n ((twoProdFinEquiv n).symm c).2) ↔
          ((twoProdFinEquiv n).symm r).1 = ((twoProdFinEquiv n).symm c).1 ∧
          ((twoProdFinEquiv n).symm r).2 = bitRevEquiv n ((twoProdFinEquiv n).symm c).2 := by
      constructor
      · intro h
        rw [h, Equiv.symm_apply_apply]
        exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        apply (twoProdFinEquiv n).symm.injective
        rw [Equiv.symm_apply_apply]
        exact Prod.ext h1 h2
    simp only [hiff]
    by_cases h1 : ((twoProdFinEquiv n).symm r).1 = ((twoProdFinEquiv n).symm c).1 <;>
      by_cases h2 :
        ((twoProdFinEquiv n).symm r).2 = bitRevEquiv n ((twoProdFinEquiv n).symm c).2 <;>
      simp [h1, h2]
  rw [bitReversalMatrix, reverseShuffleMatrix, hblock, permMatrix_mul]
  congr 1
  ext k
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply,
    unshuffleEquiv, Equiv.symm_apply_apply, Equiv.prodComm_apply,
    finProdTwoEquiv_apply]
  symm
  change 2 * bitRevNat n (k.1 % 2 ^ n) + k.1 / 2 ^ n = bitRevNat (n + 1) k.1
  refine Nat.eq_of_testBit_eq fun m ↦ ?_
  have hdiv_lt : k.1 / 2 ^ n < 2 := by
    have hk : k.1 < 2 ^ n * 2 := by rw [← pow_succ]; exact k.2
    exact Nat.div_lt_of_lt_mul hk
  have h1 := testBit_two_mul_add (bitRevNat n (k.1 % 2 ^ n)) ⟨k.1 / 2 ^ n, hdiv_lt⟩ m
  simp only at h1
  rw [h1, testBit_bitRevNat]
  cases m with
  | zero =>
    simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel_right, Nat.sub_zero]
    have htest := testBit_two_pow_mul_add ⟨k.1 / 2 ^ n, hdiv_lt⟩
      (Nat.mod_lt k.1 (Nat.two_pow_pos n)) n
    have hdm : 2 ^ n * (k.1 / 2 ^ n) + k.1 % 2 ^ n = k.1 := Nat.div_add_mod k.1 (2 ^ n)
    simp only [hdm, ↓reduceIte] at htest
    exact htest.symm
  | succ m' =>
    dsimp only
    rw [testBit_bitRevNat]
    split_ifs with hlt hlt'
    · have hsub : n + 1 - 1 - (m' + 1) = n - 1 - m' := by omega
      rw [hsub, Nat.testBit_mod_two_pow]
      have hlt2 : n - 1 - m' < n := by omega
      simp [hlt2]
    · omega
    · omega
    · rfl

/-- **Eq. (17)** (`paper.md`, line 394): Arıkan's bit-reversed polar generator matrix
$G_p[2^n] = B[2^n] F^{\otimes n}$. -/
def polarGeneratorPerm (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2) :=
  bitReversalMatrix n * polarTransformMatrix n

/-- **Eq. (20)** (`paper.md`, line 432, producing `G[4]` and `G[8]` on line 435): single
reverse-shuffle row-permuted polar generator matrix $G[2^{n+1}] = R[2^{n+1}]^T F^{\otimes (n+1)}$,
whose rows are the odd-indexed (1-based) rows of $F^{\otimes (n+1)}$ followed by the even-indexed
rows. -/
def polarGeneratorShuffle (n : ℕ) : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) (ZMod 2) :=
  (reverseShuffleMatrix n)ᵀ * polarTransformMatrix (n + 1)

/-- Entrywise formula for `polarGeneratorPerm n`: row $i$ is row $\mathrm{bitRev}_n(i)$ of
$F^{\otimes n}$. -/
@[simp]
theorem polarGeneratorPerm_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    polarGeneratorPerm n i j = polarTransformMatrix n (bitRevEquiv n i) j := by
  rw [polarGeneratorPerm, ← bitReversalMatrix_transpose, bitReversalMatrix,
    permMatrix_transpose_mul_apply]

/-- Entrywise formula for `polarGeneratorShuffle n`: row $i$ is row $\mathrm{unshuffle}_n(i)$ of
$F^{\otimes (n+1)}$. -/
@[simp]
theorem polarGeneratorShuffle_apply (n : ℕ) (i j : Fin (2 ^ (n + 1))) :
    polarGeneratorShuffle n i j = polarTransformMatrix (n + 1) (unshuffleEquiv n i) j := by
  rw [polarGeneratorShuffle, reverseShuffleMatrix, permMatrix_transpose_mul_apply]

/-- $G_p[2^n]$ is invertible over $\mathbb{F}_2$ with inverse $F^{\otimes n} B[2^n]$. -/
theorem polarGeneratorPerm_mul_inv (n : ℕ) :
    polarGeneratorPerm n * (polarTransformMatrix n * bitReversalMatrix n) = 1 := by
  rw [polarGeneratorPerm, Matrix.mul_assoc, ← Matrix.mul_assoc (polarTransformMatrix n),
    polarTransformMatrix_mul_self, Matrix.one_mul, bitReversalMatrix_mul_self]

/-- Left inverse of $G_p[2^n]$: $(F^{\otimes n} B[2^n]) G_p[2^n] = I_{2^n}$. -/
theorem inv_mul_polarGeneratorPerm (n : ℕ) :
    (polarTransformMatrix n * bitReversalMatrix n) * polarGeneratorPerm n = 1 := by
  rw [polarGeneratorPerm, Matrix.mul_assoc, ← Matrix.mul_assoc (bitReversalMatrix n),
    bitReversalMatrix_mul_self, Matrix.one_mul, polarTransformMatrix_mul_self]

/-- $G_p[2^n]$ is a unit in $M_{2^n}(\mathbb{F}_2)$. -/
theorem isUnit_polarGeneratorPerm (n : ℕ) : IsUnit (polarGeneratorPerm n) :=
  ⟨⟨polarGeneratorPerm n, polarTransformMatrix n * bitReversalMatrix n,
    polarGeneratorPerm_mul_inv n, inv_mul_polarGeneratorPerm n⟩, rfl⟩

/-- $G[2^{n+1}]$ (Eq. (20)) is invertible over $\mathbb{F}_2$ with inverse
$F^{\otimes (n+1)} R[2^{n+1}]$. -/
theorem polarGeneratorShuffle_mul_inv (n : ℕ) :
    polarGeneratorShuffle n * (polarTransformMatrix (n + 1) * reverseShuffleMatrix n) = 1 := by
  rw [polarGeneratorShuffle, Matrix.mul_assoc, ← Matrix.mul_assoc (polarTransformMatrix (n + 1)),
    polarTransformMatrix_mul_self, Matrix.one_mul, reverseShuffleMatrix, permMatrix_transpose_mul]

/-- Left inverse of $G[2^{n+1}]$ (Eq. (20)). -/
theorem inv_mul_polarGeneratorShuffle (n : ℕ) :
    (polarTransformMatrix (n + 1) * reverseShuffleMatrix n) * polarGeneratorShuffle n = 1 := by
  rw [polarGeneratorShuffle, Matrix.mul_assoc, ← Matrix.mul_assoc (reverseShuffleMatrix n),
    reverseShuffleMatrix, permMatrix_mul_transpose, Matrix.one_mul, polarTransformMatrix_mul_self]

/-- $G[2^{n+1}]$ (Eq. (20)) is a unit in $M_{2^{n+1}}(\mathbb{F}_2)$. -/
theorem isUnit_polarGeneratorShuffle (n : ℕ) : IsUnit (polarGeneratorShuffle n) :=
  ⟨⟨polarGeneratorShuffle n, polarTransformMatrix (n + 1) * reverseShuffleMatrix n,
    polarGeneratorShuffle_mul_inv n, inv_mul_polarGeneratorShuffle n⟩, rfl⟩

/-- At $N = 4$ ($n = 2$), Eq. (17) ($B[4] F^{\otimes 2}$) and Eq. (20)
($R[4]^T F^{\otimes 2}$) coincide identically. -/
theorem polarGeneratorPerm_two_eq_shuffle :
    polarGeneratorPerm 2 = polarGeneratorShuffle 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- At $N = 8$ ($n = 3$), Arıkan's bit-reversed generator $G_p[8] = B[8] F^{\otimes 3}$ (Eq. (17))
differs from the single-shuffle generator $G[8] = R[8]^T F^{\otimes 3}$ (Eq. (20), line 435), e.g.
at entry $(1, 2)$ where $G_p[8]_{1, 2} = 0$ and $G[8]_{1, 2} = 1$. -/
theorem polarGeneratorPerm_three_ne_shuffle :
    polarGeneratorPerm 3 ≠ polarGeneratorShuffle 2 := by
  intro h
  have h12 := congrFun (congrFun h ⟨1, by decide⟩) ⟨2, by decide⟩
  revert h12
  decide

/-! ### 4. Explicit $N = 4$ and $N = 8$ matrices and codewords (lines 435–454, Eq. (21)) -/

/-- Exact $4 \times 4$ matrix $G[4]$ displayed on `paper.md`, line 435. -/
theorem polarGeneratorShuffle_two_entries :
    (polarGeneratorShuffle 1 0 0, polarGeneratorShuffle 1 0 1,
     polarGeneratorShuffle 1 0 2, polarGeneratorShuffle 1 0 3) = (1, 0, 0, 0) ∧
    (polarGeneratorShuffle 1 1 0, polarGeneratorShuffle 1 1 1,
     polarGeneratorShuffle 1 1 2, polarGeneratorShuffle 1 1 3) = (1, 0, 1, 0) ∧
    (polarGeneratorShuffle 1 2 0, polarGeneratorShuffle 1 2 1,
     polarGeneratorShuffle 1 2 2, polarGeneratorShuffle 1 2 3) = (1, 1, 0, 0) ∧
    (polarGeneratorShuffle 1 3 0, polarGeneratorShuffle 1 3 1,
     polarGeneratorShuffle 1 3 2, polarGeneratorShuffle 1 3 3) = (1, 1, 1, 1) := by
  decide

/-- **Eq. (21), $N = 4$** (`paper.md`, line 449):
$x[4] = u[4] \cdot G[4] = (u_1 + u_2 + u_3 + u_4,\; u_3 + u_4,\; u_2 + u_4,\; u_4) \pmod 2$. -/
theorem encode_four_eq (u : Fin 4 → ZMod 2) :
    (u ᵥ* polarGeneratorShuffle 1) 0 = u 0 + u 1 + u 2 + u 3 ∧
    (u ᵥ* polarGeneratorShuffle 1) 1 = u 2 + u 3 ∧
    (u ᵥ* polarGeneratorShuffle 1) 2 = u 1 + u 3 ∧
    (u ᵥ* polarGeneratorShuffle 1) 3 = u 3 := by
  simp only [vecMul, dotProduct, Fin.sum_univ_four]
  have h := polarGeneratorShuffle_two_entries
  rcases h with ⟨h0, h1, h2, h3⟩
  simp only [Prod.mk.injEq] at h0 h1 h2 h3
  rcases h0 with ⟨h00, h01, h02, h03⟩
  rcases h1 with ⟨h10, h11, h12, h13⟩
  rcases h2 with ⟨h20, h21, h22, h23⟩
  rcases h3 with ⟨h30, h31, h32, h33⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h00, h10, h20, h30]; ring
  · rw [h01, h11, h21, h31]; ring
  · rw [h02, h12, h22, h32]; ring
  · rw [h03, h13, h23, h33]; ring

/-- **Eq. (21), $N = 8$** (`paper.md`, lines 450–453): exact eight-coordinate codeword
$x[8] = u[8] \cdot G[8] \pmod 2$ matching line 435's $G[8]$. -/
theorem encode_eight_eq (u : Fin 8 → ZMod 2) :
    (u ᵥ* polarGeneratorShuffle 2) 0 = u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7 ∧
    (u ᵥ* polarGeneratorShuffle 2) 1 = u 4 + u 5 + u 6 + u 7 ∧
    (u ᵥ* polarGeneratorShuffle 2) 2 = u 1 + u 3 + u 5 + u 7 ∧
    (u ᵥ* polarGeneratorShuffle 2) 3 = u 5 + u 7 ∧
    (u ᵥ* polarGeneratorShuffle 2) 4 = u 2 + u 3 + u 6 + u 7 ∧
    (u ᵥ* polarGeneratorShuffle 2) 5 = u 6 + u 7 ∧
    (u ᵥ* polarGeneratorShuffle 2) 6 = u 3 + u 7 ∧
    (u ᵥ* polarGeneratorShuffle 2) 7 = u 7 := by
  let G8 := polarGeneratorShuffle 2
  have hc0 : G8.col 0 = ![1, 1, 1, 1, 1, 1, 1, 1] := by ext i; fin_cases i <;> decide
  have hc1 : G8.col 1 = ![0, 0, 0, 0, 1, 1, 1, 1] := by ext i; fin_cases i <;> decide
  have hc2 : G8.col 2 = ![0, 1, 0, 1, 0, 1, 0, 1] := by ext i; fin_cases i <;> decide
  have hc3 : G8.col 3 = ![0, 0, 0, 0, 0, 1, 0, 1] := by ext i; fin_cases i <;> decide
  have hc4 : G8.col 4 = ![0, 0, 1, 1, 0, 0, 1, 1] := by ext i; fin_cases i <;> decide
  have hc5 : G8.col 5 = ![0, 0, 0, 0, 0, 0, 1, 1] := by ext i; fin_cases i <;> decide
  have hc6 : G8.col 6 = ![0, 0, 0, 1, 0, 0, 0, 1] := by ext i; fin_cases i <;> decide
  have hc7 : G8.col 7 = ![0, 0, 0, 0, 0, 0, 0, 1] := by ext i; fin_cases i <;> decide
  have hcol : ∀ (j : Fin 8), (u ᵥ* polarGeneratorShuffle 2) j = u ⬝ᵥ G8.col j := fun _ ↦ rfl
  rw [hcol 0, hc0, hcol 1, hc1, hcol 2, hc2, hcol 3, hc3,
    hcol 4, hc4, hcol 5, hc5, hcol 6, hc6, hcol 7, hc7]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [dotProduct, Fin.sum_univ_eight]

/-! ### 5. Row weights, coset weight bound, and polar linear codes (`TauCeti.LinearCode`) -/

/-- Set of bit positions $k < n$ set in the binary expansion of `x`. -/
def bitSupport (n x : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun k ↦ x.testBit k = true

/-- Number of $1$-bits of `x` below $2^n$. -/
def bitWeight (n x : ℕ) : ℕ :=
  (bitSupport n x).card

/-- Every bit position in `bitSupport n x` is strictly below `n` and set in `x`. -/
theorem mem_bitSupport_iff {n x k : ℕ} :
    k ∈ bitSupport n x ↔ k < n ∧ x.testBit k = true := by
  simp [bitSupport]

private lemma sum_two_pow_bitSupport {n x : ℕ} (hx : x < 2 ^ n) :
    ∑ k ∈ bitSupport n x, 2 ^ k = x := by
  induction n generalizing x with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0
    simp [bitSupport]
  | succ n ih =>
    have hdiv_lt : x / 2 < 2 ^ n := by
      rw [pow_succ'] at hx
      omega
    have hsub : bitSupport (n + 1) x =
        (if x % 2 = 1 then {0} else ∅) ∪
          (bitSupport n (x / 2)).image (· + 1) := by
      ext k
      simp only [mem_bitSupport_iff, Finset.mem_union, Finset.mem_image]
      cases k with
      | zero =>
        simp only [Nat.zero_lt_succ, true_and, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          exists_false, or_false]
        rw [Nat.testBit_zero]
        by_cases hodd : x % 2 = 1 <;> simp [hodd]
      | succ k' =>
        have hnot0 : k' + 1 ∉ (if x % 2 = 1 then ({0} : Finset ℕ) else ∅) := by
          split_ifs <;> simp
        simp only [hnot0, false_or, Nat.add_right_cancel_iff, exists_eq_right,
          Nat.add_lt_add_iff_right, Nat.testBit_div_two]
    have hdisj : Disjoint (if x % 2 = 1 then ({0} : Finset ℕ) else ∅)
        ((bitSupport n (x / 2)).image (· + 1)) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      rcases Finset.mem_image.mp ha2 with ⟨b, _, rfl⟩
      split_ifs at ha1 <;> simp at ha1
    rw [hsub, Finset.sum_union hdisj, Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj h)]
    have himg : ∑ k ∈ bitSupport n (x / 2), 2 ^ (k + 1) =
        2 * ∑ k ∈ bitSupport n (x / 2), 2 ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
    rw [himg, ih hdiv_lt]
    split_ifs with hodd <;> simp <;> omega

private lemma bitSupport_sum_two_pow {n : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range n) :
    bitSupport n (∑ k ∈ s, 2 ^ k) = s := by
  induction n generalizing s with
  | zero =>
    have hs0 : s = ∅ := Finset.subset_empty.mp (by simpa using hs)
    subst hs0
    simp [bitSupport]
  | succ n ih =>
    let s' := (s.erase 0).image (· - 1)
    have hs'_sub : s' ⊆ Finset.range n := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
      have ha_ne : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have ha_lt : a < n + 1 := Finset.mem_range.mp (hs (Finset.mem_erase.mp ha).2)
      exact Finset.mem_range.mpr (by omega)
    have hsum_eq : ∑ k ∈ s, 2 ^ k = (if 0 ∈ s then 1 else 0) + 2 * ∑ b ∈ s', 2 ^ b := by
      have hdecomp : ∑ k ∈ s, 2 ^ k = (if 0 ∈ s then 1 else 0) + ∑ k ∈ s.erase 0, 2 ^ k := by
        by_cases h0 : 0 ∈ s
        · rw [ite_eq_left h0, ← Finset.add_sum_erase s _ h0, pow_zero]
        · rw [ite_eq_right h0, zero_add, Finset.erase_eq_of_notMem h0]
      rw [hdecomp]
      congr 1
      have hbij : ∑ k ∈ s.erase 0, 2 ^ k = ∑ b ∈ s', 2 ^ (b + 1) := by
        refine Finset.sum_nbij (· - 1) ?_ ?_ ?_ ?_
        · intro a ha; exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
        · intro a ha b hb h
          have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
          have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
          have heq : a - 1 = b - 1 := h
          omega
        · intro b hb
          rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
          exact ⟨a, ha, rfl⟩
        · intro a ha
          have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
          congr 1; omega
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by rw [pow_succ']
    rw [hsum_eq]
    have hdiv : ((if 0 ∈ s then 1 else 0) + 2 * ∑ b ∈ s', 2 ^ b) / 2 = ∑ b ∈ s', 2 ^ b := by
      split_ifs <;> omega
    have hmod : ((if 0 ∈ s then 1 else 0) + 2 * ∑ b ∈ s', 2 ^ b) % 2 = if 0 ∈ s then 1 else 0 := by
      split_ifs <;> omega
    ext k
    rw [mem_bitSupport_iff]
    cases k with
    | zero =>
      simp only [Nat.zero_lt_succ, true_and, Nat.testBit_zero, hmod]
      by_cases h0 : 0 ∈ s <;> simp [h0]
    | succ k' =>
      rw [Nat.testBit_succ, hdiv]
      have hk_ih := Finset.ext_iff.mp (ih hs'_sub) k'
      rw [mem_bitSupport_iff] at hk_ih
      constructor
      · rintro ⟨hlt, hbit⟩
        have hk'_mem : k' ∈ s' := hk_ih.mp ⟨by omega, hbit⟩
        rcases Finset.mem_image.mp hk'_mem with ⟨a, ha, hka⟩
        have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
        have ha_eq : a = k' + 1 := by omega
        rw [← ha_eq]
        exact (Finset.mem_erase.mp ha).2
      · intro hk_mem
        have hlt : k' + 1 < n + 1 := Finset.mem_range.mp (hs hk_mem)
        have hk'_mem : k' ∈ s' := Finset.mem_image.mpr ⟨k' + 1,
          Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k', hk_mem⟩, by omega⟩
        exact ⟨hlt, (hk_ih.mpr hk'_mem).2⟩

private lemma sum_two_pow_lt_of_subset_range {n : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range n) :
    ∑ k ∈ s, 2 ^ k < 2 ^ n := by
  have hle := Finset.sum_le_sum_of_subset (f := fun k ↦ 2 ^ k) hs
  have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, 2 ^ k + 1 = 2 ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hp : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ']; omega
      rw [Finset.sum_range_succ, hp]
      omega
  have := hgeom n
  omega

/-- Exact Hamming weight of the $i$-th row of $F^{\otimes n}$:
$\mathrm{wt}((F^{\otimes n})_i) = 2^{\mathrm{bitWeight}(n, i)}$. -/
@[simp]
theorem hammingNorm_polarTransformRow (n : ℕ) (i : Fin (2 ^ n)) :
    hammingNorm ((polarTransformMatrix n).row i) = 2 ^ bitWeight n i.1 := by
  rw [hammingNorm, bitWeight, ← Finset.card_powerset]
  refine Finset.card_bij (fun (j : Fin (2 ^ n)) _ ↦ bitSupport n j.1) ?_ ?_ ?_
  · intro j hj
    have hj_ne : polarTransformMatrix n i j ≠ 0 := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_powerset]
    intro k hk
    rw [mem_bitSupport_iff] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have hone : polarTransformMatrix n i j = 1 := by
      rw [polarTransformMatrix_apply] at hj_ne ⊢
      split_ifs at hj_ne ⊢ <;> tauto
    exact polarTransformMatrix_eq_one_iff_testBit.mp hone k hk.2
  · intro j₁ _ j₂ _ h
    apply Fin.ext
    rw [← sum_two_pow_bitSupport j₁.2, ← sum_two_pow_bitSupport j₂.2, h]
  · intro s hs
    rw [Finset.mem_powerset] at hs
    have hs_range : s ⊆ Finset.range n := hs.trans (Finset.filter_subset _ _)
    refine ⟨⟨∑ k ∈ s, 2 ^ k, sum_two_pow_lt_of_subset_range hs_range⟩, ?_,
      bitSupport_sum_two_pow hs_range⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change polarTransformMatrix n i ⟨∑ k ∈ s, 2 ^ k, sum_two_pow_lt_of_subset_range hs_range⟩ ≠ 0
    have hone : polarTransformMatrix n i ⟨∑ k ∈ s, 2 ^ k, sum_two_pow_lt_of_subset_range hs_range⟩
        = 1 := by
      rw [polarTransformMatrix_eq_one_iff_testBit]
      intro k hk
      have hkn : k < n := by
        by_contra hge
        have := Nat.testBit_lt_two_pow ((sum_two_pow_lt_of_subset_range hs_range).trans_le
          (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
        rw [this] at hk
        contradiction
      have hks : k ∈ s := by
        rw [← bitSupport_sum_two_pow hs_range, mem_bitSupport_iff]
        exact ⟨hkn, hk⟩
      exact (mem_bitSupport_iff.mp (hs hks)).2
    rw [hone]
    decide

private lemma hammingNorm_add_le_add {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    hammingNorm (x + y) ≤ hammingNorm x + hammingNorm y := by
  have htri := hammingDist_triangle (x + y) x 0
  have h1 : hammingDist (x + y) x = hammingNorm y := by
    simp only [hammingDist, hammingNorm]
    congr 1
    ext i
    simp
  rw [h1, hammingDist_zero_right, hammingDist_zero_right] at htri
  omega

/-- **Coset weight lower bound for $F^{\otimes n}$**: if $m$ is the minimum index with $u_m \neq 0$,
then $\mathrm{wt}(u F^{\otimes n}) \ge 2^{\mathrm{bitWeight}(n, m)}$. -/
theorem hammingNorm_vecMul_polarTransformMatrix_ge_of_min (n : ℕ)
    {u : Fin (2 ^ n) → ZMod 2} {m : Fin (2 ^ n)}
    (hm : u m ≠ 0) (hmin : ∀ k < m, u k = 0) :
    2 ^ bitWeight n m.1 ≤ hammingNorm (u ᵥ* polarTransformMatrix n) := by
  induction n with
  | zero =>
    have hm0 : m = ⟨0, by simp⟩ := Fin.ext (by have := m.2; simp at this; omega)
    subst hm0
    have hwt : (2 : ℕ) ^ bitWeight 0 (0 : ℕ) = 1 := by simp [bitWeight, bitSupport]
    change 2 ^ bitWeight 0 0 ≤ hammingNorm (u ᵥ* polarTransformMatrix 0)
    rw [hwt]
    have hne : (u ᵥ* polarTransformMatrix 0) ⟨0, by simp⟩ ≠ 0 := by
      simpa [polarTransformMatrix_zero] using hm
    exact Finset.card_pos.mpr ⟨⟨0, by simp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  | succ n ih =>
    let u₀ : Fin (2 ^ n) → ZMod 2 := fun i ↦ u (twoProdFinEquiv n (0, i))
    let u₁ : Fin (2 ^ n) → ZMod 2 := fun i ↦ u (twoProdFinEquiv n (1, i))
    have h00 : arikanKernel 0 0 = 1 := by decide
    have h10 : arikanKernel 1 0 = 1 := by decide
    have h01 : arikanKernel 0 1 = 0 := by decide
    have h11 : arikanKernel 1 1 = 1 := by decide
    have hsplit_out : ∀ j : Fin (2 ^ n),
        (u ᵥ* polarTransformMatrix (n + 1)) (twoProdFinEquiv n (0, j)) =
          ((u₀ + u₁) ᵥ* polarTransformMatrix n) j ∧
        (u ᵥ* polarTransformMatrix (n + 1)) (twoProdFinEquiv n (1, j)) =
          (u₁ ᵥ* polarTransformMatrix n) j := by
      intro j
      have hcomp := polarTransformMatrix_succ_submatrix_twoProdFinEquiv n
      have hsum : ∀ b : Fin 2,
          (u ᵥ* polarTransformMatrix (n + 1)) (twoProdFinEquiv n (b, j)) =
            ∑ a : Fin 2, ∑ i : Fin (2 ^ n),
              u (twoProdFinEquiv n (a, i)) * (arikanKernel a b * polarTransformMatrix n i j) := by
        intro b
        simp only [vecMul, dotProduct]
        rw [← (twoProdFinEquiv n).sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hent := congrFun (congrFun hcomp (a, i)) (b, j)
        simp only [submatrix_apply, kroneckerMap_apply] at hent
        rw [hent]
      constructor
      · rw [hsum 0, Fin.sum_univ_two]
        simp only [h00, h10, one_mul, vecMul, dotProduct, Pi.add_apply, add_mul,
          Finset.sum_add_distrib, u₀, u₁]
      · rw [hsum 1, Fin.sum_univ_two]
        simp only [h01, h11, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, one_mul,
          vecMul, dotProduct, u₁]
    have hnorm_split :
        hammingNorm (u ᵥ* polarTransformMatrix (n + 1)) =
          hammingNorm ((u₀ + u₁) ᵥ* polarTransformMatrix n) +
            hammingNorm (u₁ ᵥ* polarTransformMatrix n) := by
      have hcard :
          hammingNorm (u ᵥ* polarTransformMatrix (n + 1)) =
            ∑ p : Fin 2 × Fin (2 ^ n),
              if (u ᵥ* polarTransformMatrix (n + 1)) (twoProdFinEquiv n p) ≠ 0 then 1 else 0 := by
        rw [hammingNorm, Finset.card_filter, ← (twoProdFinEquiv n).sum_comp]
      rw [hcard, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp_rw [(hsplit_out _).1, (hsplit_out _).2, ← Finset.card_filter]
      rfl
    rw [hnorm_split]
    by_cases hlt : m.1 < 2 ^ n
    · let m' : Fin (2 ^ n) := ⟨m.1, hlt⟩
      have hm_eq : twoProdFinEquiv n (0, m') = m := Fin.ext (by simp [m'])
      have hu₀_m : u₀ m' ≠ 0 := by simpa [u₀, hm_eq] using hm
      have hu₀_min : ∀ k < m', u₀ k = 0 := fun k hk ↦
        hmin (twoProdFinEquiv n (0, k)) (by simpa [Fin.lt_def, m'] using hk)
      have hwt_eq : bitWeight (n + 1) m.1 = bitWeight n m'.1 := by
        simp only [bitWeight]
        congr 1
        ext k
        simp only [mem_bitSupport_iff, m']
        constructor
        · rintro ⟨hk, hbit⟩
          refine ⟨?_, hbit⟩
          by_contra hge
          have := Nat.testBit_lt_two_pow
            (hlt.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
          rw [this] at hbit
          contradiction
        · rintro ⟨hk, hbit⟩
          exact ⟨Nat.lt_succ_of_lt hk, hbit⟩
      have hcancel :
          ((u₀ + u₁) ᵥ* polarTransformMatrix n) + (u₁ ᵥ* polarTransformMatrix n) =
            u₀ ᵥ* polarTransformMatrix n := by
        ext j
        simp only [Pi.add_apply, vecMul, dotProduct, add_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
        have hcalc : (u₀ i * polarTransformMatrix n i j + u₁ i * polarTransformMatrix n i j) +
            u₁ i * polarTransformMatrix n i j =
            u₀ i * polarTransformMatrix n i j +
              (u₁ i * polarTransformMatrix n i j + u₁ i * polarTransformMatrix n i j) := by ring
        rw [hcalc, h2, add_zero]
      rw [hwt_eq]
      calc
        2 ^ bitWeight n m'.1 ≤ hammingNorm (u₀ ᵥ* polarTransformMatrix n) :=
          ih hu₀_m hu₀_min
        _ = hammingNorm (((u₀ + u₁) ᵥ* polarTransformMatrix n) +
              (u₁ ᵥ* polarTransformMatrix n)) := by rw [hcancel]
        _ ≤ hammingNorm ((u₀ + u₁) ᵥ* polarTransformMatrix n) +
              hammingNorm (u₁ ᵥ* polarTransformMatrix n) := hammingNorm_add_le_add _ _
    · have hge : 2 ^ n ≤ m.1 := Nat.le_of_not_lt hlt
      have hu₀_zero : u₀ = 0 := by
        ext k
        exact hmin (twoProdFinEquiv n (0, k)) (by
          change 2 ^ n * 0 + k.1 < m.1
          omega)
      let m' : Fin (2 ^ n) := ⟨m.1 - 2 ^ n, by
        have hm2 : m.1 < 2 ^ n * 2 := by rw [← pow_succ]; exact m.2
        omega⟩
      have hm_eq : twoProdFinEquiv n (1, m') = m := Fin.ext (by
        change 2 ^ n * 1 + (m.1 - 2 ^ n) = m.1
        omega)
      have hu₁_m : u₁ m' ≠ 0 := by simpa [u₁, hm_eq] using hm
      have hu₁_min : ∀ k < m', u₁ k = 0 := fun k hk ↦
        hmin (twoProdFinEquiv n (1, k)) (by
          change 2 ^ n * 1 + k.1 < m.1
          change k.1 < m.1 - 2 ^ n at hk
          omega)
      have hwt_eq : bitWeight (n + 1) m.1 = bitWeight n m'.1 + 1 := by
        have hsub : bitSupport (n + 1) m.1 = insert n (bitSupport n m'.1) := by
          have hm_decomp : m.1 = 2 ^ n * (1 : Fin 2).1 + m'.1 := by
            simp only [Fin.val_one, mul_one, m']; omega
          ext k
          simp only [mem_bitSupport_iff, Finset.mem_insert]
          rw [hm_decomp, testBit_two_pow_mul_add 1 m'.2 k]
          split_ifs with hkn hlt'
          · subst hkn; simp
          · have hne : k ≠ n := ne_of_lt hlt'
            have hlt_s : k < n + 1 := Nat.lt_succ_of_lt hlt'
            simp [hne, hlt', hlt_s]
          · simp only [and_false, false_iff, not_or, not_and]
            exact ⟨hkn, fun hlt2 _ ↦ hlt' hlt2⟩
        have hnotMem : n ∉ bitSupport n m'.1 := by
          simp [mem_bitSupport_iff]
        rw [bitWeight, bitWeight, hsub, Finset.card_insert_of_notMem hnotMem]
      rw [hu₀_zero, zero_add, hwt_eq, pow_succ]
      have hih := ih hu₁_m hu₁_min
      omega

/-- Submatrix of an arbitrary $2^n \times 2^n$ generator matrix $G$ restricted to information
row indices $A \subseteq \mathrm{Fin}(2^n)$. -/
def polarSubmatrix {n : ℕ} (G : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2))
    (A : Finset (Fin (2 ^ n))) : Matrix A (Fin (2 ^ n)) (ZMod 2) :=
  G.submatrix Subtype.val id

/-- Linear polar code `LinearCode (ZMod 2) (Fin (2 ^ n))` generated by the rows of $G$ indexed by
information set $A$ (`TauCeti.LinearCode`). -/
def polarLinearCode {n : ℕ} (G : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2))
    (A : Finset (Fin (2 ^ n))) : LinearCode (ZMod 2) (Fin (2 ^ n)) :=
  (polarSubmatrix G A).generatedBy

/-- Unfolding identity identifying `polarLinearCode G A` with the `TauCeti` linear code generated
by the row submatrix `G.submatrix Subtype.val id`. -/
theorem polarLinearCode_eq_generatedBy {n : ℕ}
    (G : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) (A : Finset (Fin (2 ^ n))) :
    polarLinearCode G A = (G.submatrix (Subtype.val : A → Fin (2 ^ n)) id).generatedBy :=
  (rfl)

/-- Characterization of codewords in `polarLinearCode G A`: $x = u G$ for some $u$ vanishing on
all frozen coordinates $i \notin A$. -/
theorem mem_polarLinearCode_iff {n : ℕ}
    (G : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2))
    (A : Finset (Fin (2 ^ n))) (x : Fin (2 ^ n) → ZMod 2) :
    x ∈ polarLinearCode G A ↔
      ∃ u : Fin (2 ^ n) → ZMod 2, (∀ i ∉ A, u i = 0) ∧ u ᵥ* G = x := by
  classical
  rw [polarLinearCode, Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨fun i ↦ if h : i ∈ A then a ⟨i, h⟩ else 0,
      fun i hi ↦ dite_eq_right_iff.mpr fun h ↦ (hi h).elim, ?_⟩
    ext j
    simp only [vecMul, dotProduct, polarSubmatrix, submatrix_apply, id_eq]
    calc
      ∑ i : Fin (2 ^ n), (if h : i ∈ A then a ⟨i, h⟩ else 0) * G i j
        = ∑ i ∈ A, (if h : i ∈ A then a ⟨i, h⟩ else 0) * G i j := by
          refine (Finset.sum_subset (Finset.subset_univ A) ?_).symm
          intro i _ hi; simp [hi]
      _ = ∑ r ∈ A.attach, (if h : r.1 ∈ A then a ⟨r.1, h⟩ else 0) * G r.1 j :=
          (Finset.sum_attach A _).symm
      _ = ∑ r : A, a r * G r.1 j := by
          rw [Finset.univ_eq_attach]
          exact Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun r ↦ u r.1, ?_⟩
    ext j
    simp only [vecMul, dotProduct, polarSubmatrix, submatrix_apply, id_eq]
    calc
      ∑ r : A, u r.1 * G r.1 j
        = ∑ r ∈ A.attach, u r.1 * G r.1 j := by rw [Finset.univ_eq_attach]
      _ = ∑ i ∈ A, u i * G i j := Finset.sum_attach A (fun i ↦ u i * G i j)
      _ = ∑ i : Fin (2 ^ n), u i * G i j := by
          refine Finset.sum_subset (Finset.subset_univ A) ?_
          intro i _ hi; simp [hu i hi]

/-- Whenever the rows of $G$ are linearly independent (in particular for any invertible $G$), the
dimension of `polarLinearCode G A` equals $|A|$. -/
theorem finrank_polarLinearCode {n : ℕ}
    {G : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)}
    (hli : LinearIndependent (ZMod 2) G.row) (A : Finset (Fin (2 ^ n))) :
    Module.finrank (ZMod 2) (polarLinearCode G A) = A.card := by
  have hrow_li : LinearIndependent (ZMod 2) (polarSubmatrix G A).row := by
    have hfun : (polarSubmatrix G A).row = G.row ∘ Subtype.val := funext fun r ↦ rfl
    rw [hfun]
    exact hli.comp Subtype.val Subtype.val_injective
  rw [polarLinearCode, ← Fintype.card_coe,
    LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy (polarSubmatrix G A)) hrow_li]

/-- Exact minimum Hamming distance of a polar code $\mathcal{P}(n, A)$ generated by rows $A$ of
$F^{\otimes n}$: $d_{\min}(\mathcal{P}(n, A)) = \min_{i \in A} 2^{\mathrm{bitWeight}(n, i)}$. -/
theorem hammingMinDist_polarLinearCode_eq_inf' (n : ℕ) {A : Finset (Fin (2 ^ n))}
    (hA : A.Nonempty) :
    Set.hammingMinDist (polarLinearCode (polarTransformMatrix n) A :
      Set (Fin (2 ^ n) → ZMod 2)) =
      A.inf' hA (fun i ↦ 2 ^ bitWeight n i.1) := by
  classical
  have hbot : (polarLinearCode (polarTransformMatrix n) A).toAddSubgroup ≠ ⊥ := by
    intro h
    obtain ⟨i₀, hi₀⟩ := hA
    have hmem : (polarTransformMatrix n).row i₀ ∈
        (polarLinearCode (polarTransformMatrix n) A).toAddSubgroup := by
      change (polarTransformMatrix n).row i₀ ∈ polarLinearCode (polarTransformMatrix n) A
      rw [mem_polarLinearCode_iff]
      refine ⟨Pi.single i₀ (1 : ZMod 2), fun i hi ↦ ?_, ?_⟩
      · exact Pi.single_eq_of_ne (M := fun _ : Fin (2 ^ n) ↦ ZMod 2)
          (fun heq : i = i₀ ↦ hi (heq ▸ hi₀)) (1 : ZMod 2)
      ext j
      simp [vecMul, dotProduct, Pi.single_apply]
    rw [h, AddSubgroup.mem_bot] at hmem
    have hw := congrArg hammingNorm hmem
    rw [hammingNorm_polarTransformRow, hammingNorm_zero] at hw
    exact (Nat.two_pow_pos _).ne' hw
  apply le_antisymm
  · obtain ⟨i₀, hi₀, heq⟩ :=
      Finset.exists_mem_eq_inf' hA (fun i : Fin (2 ^ n) ↦ 2 ^ bitWeight n i.1)
    rw [heq]
    have hmem : (polarTransformMatrix n).row i₀ ∈
        (polarLinearCode (polarTransformMatrix n) A : Set (Fin (2 ^ n) → ZMod 2)) := by
      change (polarTransformMatrix n).row i₀ ∈ polarLinearCode (polarTransformMatrix n) A
      rw [mem_polarLinearCode_iff]
      refine ⟨Pi.single i₀ (1 : ZMod 2), fun i hi ↦ ?_, ?_⟩
      · exact Pi.single_eq_of_ne (M := fun _ : Fin (2 ^ n) ↦ ZMod 2)
          (fun heq : i = i₀ ↦ hi (heq ▸ hi₀)) (1 : ZMod 2)
      ext j
      simp [vecMul, dotProduct, Pi.single_apply]
    have hne0 : (polarTransformMatrix n).row i₀ ≠ 0 := by
      rw [← hammingNorm_ne_zero_iff, hammingNorm_polarTransformRow]
      exact (Nat.two_pow_pos _).ne'
    simpa [hammingNorm_polarTransformRow] using
      Set.hammingMinDist_le_hammingNorm
        (polarLinearCode (polarTransformMatrix n) A).zero_mem hmem hne0
  · change _ ≤ Set.hammingMinDist
      ((polarLinearCode (polarTransformMatrix n) A).toAddSubgroup : Set (Fin (2 ^ n) → ZMod 2))
    rw [Set.le_hammingMinDist_iff_hammingNorm hbot]
    intro x hx hx0
    obtain ⟨u, hu, rfl⟩ := (mem_polarLinearCode_iff _ _ _).mp hx
    let S : Finset (Fin (2 ^ n)) := Finset.univ.filter fun i ↦ u i ≠ 0
    have hS : S.Nonempty := by
      by_contra hSe
      rw [Finset.not_nonempty_iff_eq_empty] at hSe
      apply hx0
      have hu0 : u = 0 := by
        ext i
        by_contra hi
        have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hSe] at this
        exact Finset.notMem_empty i this
      rw [hu0, zero_vecMul]
    let m := S.min' hS
    have hmS : m ∈ S := Finset.min'_mem S hS
    have hum_ne : u m ≠ 0 := (Finset.mem_filter.mp hmS).2
    have hmA : m ∈ A := by
      by_contra hmA
      exact hum_ne (hu m hmA)
    have hmin : ∀ k < m, u k = 0 := fun k hk ↦ by
      by_contra huk
      exact not_le_of_gt hk (Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, huk⟩))
    exact (Finset.inf'_le (fun i : Fin (2 ^ n) ↦ 2 ^ bitWeight n i.1) hmA).trans
      (hammingNorm_vecMul_polarTransformMatrix_ge_of_min n hum_ne hmin)

/-- Half-rate suffix information set $\{2^n, 2^n + 1, \dots, 2^{n+1} - 1\}$ used in the paper's
linear decoding examples (`ujoined = Join[fb, mssg]`, `paper.md`, lines 269, 652, 701). -/
def halfRateInfoSet (n : ℕ) : Finset (Fin (2 ^ (n + 1))) :=
  Finset.univ.filter fun i ↦ 2 ^ n ≤ i.1

/-- The paper's half-rate suffix information set has cardinality $2^n = N / 2$. -/
@[simp]
theorem card_halfRateInfoSet (n : ℕ) : (halfRateInfoSet n).card = 2 ^ n := by
  have heq : halfRateInfoSet n =
      Finset.univ.image (fun j : Fin (2 ^ n) ↦ twoProdFinEquiv n (1, j)) := by
    ext i
    simp only [halfRateInfoSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      have hlt : i.1 < 2 ^ n * 2 := by rw [← pow_succ]; exact i.2
      refine ⟨⟨i.1 - 2 ^ n, by omega⟩, Fin.ext ?_⟩
      change 2 ^ n * 1 + (i.1 - 2 ^ n) = i.1
      omega
    · rintro ⟨j, rfl⟩
      change 2 ^ n ≤ 2 ^ n * 1 + j.1
      omega
  rw [heq, Finset.card_image_of_injective _ fun a b h ↦ by
    have := (twoProdFinEquiv n).injective h
    exact (Prod.mk.inj this).2, Finset.card_univ, Fintype.card_fin]

/-- Odd-indexed rows of $F^{\otimes (n+1)}$ (`i.1 % 2 = 1`). -/
def oddRowInfoSet (n : ℕ) : Finset (Fin (2 ^ (n + 1))) :=
  Finset.univ.filter fun i ↦ i.1 % 2 = 1

/-- Membership characterization for `oddRowInfoSet`. -/
@[simp]
theorem mem_oddRowInfoSet_iff {n : ℕ} {i : Fin (2 ^ (n + 1))} :
    i ∈ oddRowInfoSet n ↔ i.1 % 2 = 1 := by
  simp [oddRowInfoSet]

/-- Left-multiplying $G$ by `(permMatrix σ)ᵀ` identifies `polarLinearCode ((permMatrix σ)ᵀ * G) A`
with `polarLinearCode G (A.image σ)`. -/
theorem polarLinearCode_permMatrix_transpose_mul {n : ℕ}
    (σ : Fin (2 ^ n) ≃ Fin (2 ^ n))
    (G : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2)) (A : Finset (Fin (2 ^ n))) :
    polarLinearCode ((permMatrix σ)ᵀ * G) A = polarLinearCode G (A.image σ) := by
  ext x
  rw [mem_polarLinearCode_iff, mem_polarLinearCode_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u ∘ σ.symm, fun i hi ↦ ?_, ?_⟩
    · apply hu (σ.symm i)
      intro hmem
      exact hi (Finset.mem_image.mpr ⟨σ.symm i, hmem, Equiv.apply_symm_apply σ i⟩)
    · ext j
      simp only [vecMul, dotProduct, Function.comp_apply, permMatrix_transpose_mul_apply]
      rw [← σ.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v ∘ σ, fun i hi ↦ ?_, ?_⟩
    · apply hv (σ i)
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨a, ha, hσ⟩
      exact hi (σ.injective hσ ▸ ha)
    · ext j
      simp only [vecMul, dotProduct, Function.comp_apply, permMatrix_transpose_mul_apply]
      exact σ.sum_comp fun i ↦ v i * G i j

/-- **Half-rate code identity**: for every $n \ge 0$ (block length $N = 2^{n+1}$), Arıkan's
bit-reversed generator $G_p[2^{n+1}]$ (Eq. (17)) and the paper's single-shuffle generator
$G[2^{n+1}]$ (Eq. (20)) generate the **exact same** linear code on `halfRateInfoSet n`, namely
the polar code spanned by all odd-indexed rows of $F^{\otimes (n+1)}$. -/
theorem halfRate_polarCode_perm_eq_shuffle (n : ℕ) :
    polarLinearCode (polarGeneratorPerm (n + 1)) (halfRateInfoSet n) =
      polarLinearCode (polarTransformMatrix (n + 1)) (oddRowInfoSet n) ∧
    polarLinearCode (polarGeneratorShuffle n) (halfRateInfoSet n) =
      polarLinearCode (polarTransformMatrix (n + 1)) (oddRowInfoSet n) := by
  have himg_bitRev : (halfRateInfoSet n).image (bitRevEquiv (n + 1)) = oddRowInfoSet n := by
    ext j
    simp only [Finset.mem_image, halfRateInfoSet, oddRowInfoSet, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have htest := testBit_bitRevNat (n + 1) i.1 0
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel_right, Nat.sub_zero,
        Nat.testBit_zero] at htest
      have hlt : i.1 < 2 ^ n * 2 := by rw [← pow_succ]; exact i.2
      have hdiv : i.1 / 2 ^ n = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hbitn : i.1.testBit n = true := by
        have hdm : 2 ^ n * (1 : Fin 2).1 + i.1 % 2 ^ n = i.1 := by
          have h := Nat.div_add_mod i.1 (2 ^ n)
          rw [hdiv] at h
          simpa using h
        have h := testBit_two_pow_mul_add (1 : Fin 2) (Nat.mod_lt i.1 (Nat.two_pow_pos n)) n
        rw [hdm] at h
        simpa using h
      rw [hbitn] at htest
      have hne0 : (bitRevEquiv (n + 1) i).1 % 2 ≠ 0 := by
        change (bitRevNat (n + 1) i.1) % 2 ≠ 0
        intro h0
        rw [h0] at htest
        contradiction
      omega
    · intro hj
      refine ⟨bitRevEquiv (n + 1) j, ?_, ?_⟩
      · have htest := testBit_bitRevNat (n + 1) j.1 n
        simp only [Nat.lt_add_one, ↓reduceIte, Nat.add_sub_cancel_right, Nat.sub_self,
          Nat.testBit_zero, hj, decide_true] at htest
        by_contra hlt
        have hfalse := Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hlt)
        change (bitRevNat (n + 1) j.1).testBit n = false at hfalse
        rw [hfalse] at htest
        contradiction
      · exact (bitRevEquiv (n + 1)).left_inv j
  have himg_shuf : (halfRateInfoSet n).image (unshuffleEquiv n) = oddRowInfoSet n := by
    ext j
    simp only [Finset.mem_image, halfRateInfoSet, oddRowInfoSet, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [unshuffleEquiv_ge n hi]
      omega
    · intro hj
      have hj_lt : j.1 < 2 ^ n * 2 := by rw [← pow_succ]; exact j.2
      have hbound : 2 ^ n + j.1 / 2 < 2 ^ (n + 1) := by
        have hp : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
        omega
      let idx : Fin (2 ^ (n + 1)) := ⟨2 ^ n + j.1 / 2, hbound⟩
      have hidx_ge : 2 ^ n ≤ idx.1 := by change 2 ^ n ≤ 2 ^ n + j.1 / 2; omega
      refine ⟨idx, hidx_ge, Fin.ext ?_⟩
      rw [unshuffleEquiv_ge n hidx_ge]
      change 2 * (2 ^ n + j.1 / 2 - 2 ^ n) + 1 = j.1
      omega
  constructor
  · rw [polarGeneratorPerm, ← bitReversalMatrix_transpose, bitReversalMatrix,
      polarLinearCode_permMatrix_transpose_mul, himg_bitRev]
  · rw [polarGeneratorShuffle, reverseShuffleMatrix,
      polarLinearCode_permMatrix_transpose_mul, himg_shuf]

/-- **Exact minimum Hamming distance $d_{\min} = 2$** of the paper's half-rate polar code for
every block length $N = 2^{n+1}$ ($n \ge 0$), under both Eq. (17) ($G_p$) and Eq. (20) ($G$). -/
theorem hammingMinDist_halfRate_polarCode (n : ℕ) :
    Set.hammingMinDist (polarLinearCode (polarGeneratorShuffle n) (halfRateInfoSet n) :
      Set (Fin (2 ^ (n + 1)) → ZMod 2)) = 2 ∧
    Set.hammingMinDist (polarLinearCode (polarGeneratorPerm (n + 1)) (halfRateInfoSet n) :
      Set (Fin (2 ^ (n + 1)) → ZMod 2)) = 2 := by
  have heq := halfRate_polarCode_perm_eq_shuffle n
  rw [heq.1, heq.2]
  have hone_lt : 1 < 2 ^ (n + 1) := by
    have := Nat.two_pow_pos n
    rw [pow_succ']
    omega
  let i₁ : Fin (2 ^ (n + 1)) := ⟨1, hone_lt⟩
  have hi₁_mem : i₁ ∈ oddRowInfoSet n := by
    simp [oddRowInfoSet, i₁]
  have hne : (oddRowInfoSet n).Nonempty := ⟨i₁, hi₁_mem⟩
  have hmin : (oddRowInfoSet n).inf' hne (fun i ↦ 2 ^ bitWeight (n + 1) i.1) = 2 := by
    apply le_antisymm
    · have hwt1 : bitWeight (n + 1) 1 = 1 := by
        have hsup : bitSupport (n + 1) 1 = {0} := by
          ext k
          simp only [mem_bitSupport_iff, Finset.mem_singleton]
          cases k with
          | zero => simp
          | succ k' =>
            have hfalse : (1 : ℕ).testBit (k' + 1) = false :=
              Nat.testBit_lt_two_pow (by
                calc
                  1 < 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ (k' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
            simp [hfalse]
        rw [bitWeight, hsup, Finset.card_singleton]
      exact (Finset.inf'_le (fun i : Fin (2 ^ (n + 1)) ↦ 2 ^ bitWeight (n + 1) i.1)
        hi₁_mem).trans_eq (by simp [i₁, hwt1])
    · rw [Finset.le_inf'_iff]
      intro i hi
      have hodd : i.1 % 2 = 1 := (Finset.mem_filter.mp hi).2
      have h0mem : 0 ∈ bitSupport (n + 1) i.1 := by
        rw [mem_bitSupport_iff]
        exact ⟨Nat.succ_pos n, by simp [Nat.testBit_zero, hodd]⟩
      have hpos : 1 ≤ bitWeight (n + 1) i.1 := Finset.card_pos.mpr ⟨0, h0mem⟩
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ bitWeight (n + 1) i.1 := Nat.pow_le_pow_right (by norm_num) hpos
  have hdist := hammingMinDist_polarLinearCode_eq_inf' (n + 1) hne
  rw [hmin] at hdist
  exact ⟨hdist, hdist⟩

end Papers.arxiv_2507_19695
