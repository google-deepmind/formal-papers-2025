module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miriam Manoel, Leandro Nery, "On affine
   homogeneous polynomial centrosymmetric matrices", arXiv:2503.20141v1,
   https://arxiv.org/abs/2503.20141. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20141.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Identities, Column Sums, and Centrosymmetry of DNA Matrices

This module establishes the core combinatorial identities and structural properties of the
`(n + 1) × (n + 1)` DNA matrices `dnaMatrix n α β` over an arbitrary commutative ring `R` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_20141.pStifel_relation`: the `p`-iterated Stifel / Chu–Vandermonde identity
  for `zBinom`.
* `Papers.arxiv_2503_20141.alternating_choose_sum_eq_neg_one`,
  `Papers.arxiv_2503_20141.alternating_choose_sum_eq_zero`,
  `Papers.arxiv_2503_20141.dnaSecondSum_eq_ite`: evaluation of the alternating binomial sum
  `dnaSecondSum n i j` as `-1` on the diagonal `i = j` and `0` off the diagonal.
* `Papers.arxiv_2503_20141.linAction2x2_sub_self_homogPolyOfVec`: matrix representation of the
  invariance operator `f ↦ f ∘ M_{α,β} - f` on homogeneous polynomials of degree `n` in the
  ordered monomial basis `{x^{n - j} y^j}`.
* `Papers.arxiv_2503_20141.dnaMatrix_col_sum`: every column sum of `dnaMatrix n α β` equals
  `(α + β) ^ n - 1`.
* `Papers.arxiv_2503_20141.dnaMatrix_isCentrosymmetric`: `dnaMatrix n α β` is centrosymmetric for
  all `n : ℕ` and `α, β : R`.

## Source correspondence

Corresponds to `centrosymetric_matrices.tex` (`arXiv:2503.20141v1`):
* Section 2, Eq. (4) (lines 194–196): `linAction2x2_sub_self_homogPolyOfVec`.
* Section 3, Lemma 3.1, Eq. (5) (lines 210–215):
  `pStifel_relation`, `counterexample_pStifel_lt`.
* Section 3, Lemma 3.2: `alternating_choose_sum_eq_neg_one`,
  `alternating_choose_sum_eq_zero`, `dnaSecondSum_eq_ite`.
* Section 3, Theorem 3.3: `dnaMatrix_col_sum`.
* Section 3, Theorem 3.4: `dnaMatrix_isCentrosymmetric`.
-/

public section

namespace Papers.arxiv_2503_20141

open MvPolynomial
open scoped Matrix

/-! ### 1. The p-iterated Stifel relation -/

section PStifel

/-- The `p`-iterated Stifel identity expressing `\binom{n}{k}` as a binomial convolution of
`\binom{p}{i}` and `zBinom (n - p) (k - (p - i))` for `p ≤ n`. -/
theorem pStifel_relation (p n k : ℕ) (hp : p ≤ n) :
    n.choose k =
      ∑ i ∈ Finset.range (p + 1), p.choose i * zBinom (n - p) ((k : ℤ) - (p - i)) := by
  induction p with
  | zero =>
    simp [zBinom_natCast]
  | succ p ih =>
    let f : ℕ → ℕ :=
      fun i ↦ p.choose i * zBinom (n - (p + 1)) ((k : ℤ) - ((p + 1 : ℕ) - i))
    have h1 :
        ∑ i ∈ Finset.range (p + 2),
          (p + 1).choose i * zBinom (n - (p + 1)) ((k : ℤ) - ((p + 1 : ℕ) - i)) =
        (∑ m ∈ Finset.range (p + 1),
          (p + 1).choose (m + 1) * zBinom (n - (p + 1)) ((k : ℤ) - ((p + 1 : ℕ) - (m + 1 : ℕ)))) +
          (p + 1).choose 0 * zBinom (n - (p + 1)) ((k : ℤ) - ((p + 1 : ℕ) - (0 : ℕ))) :=
      Finset.sum_range_succ'
        (fun i ↦ (p + 1).choose i * zBinom (n - (p + 1)) ((k : ℤ) - ((p + 1 : ℕ) - i))) (p + 1)
    have hsplit :
        ∑ m ∈ Finset.range (p + 1),
          (p + 1).choose (m + 1) * zBinom (n - (p + 1)) ((k : ℤ) - ((p + 1 : ℕ) - (m + 1 : ℕ))) =
        (∑ m ∈ Finset.range (p + 1),
          p.choose m * zBinom (n - (p + 1)) ((k : ℤ) - ((p + 1 : ℕ) - (m + 1 : ℕ)))) +
        ∑ m ∈ Finset.range (p + 1), f (m + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [f]
      rw [Nat.choose_succ_succ, Nat.add_mul]
    have hshift :
        (∑ m ∈ Finset.range (p + 1), f (m + 1)) +
          (p + 1).choose 0 * zBinom (n - (p + 1)) ((k : ℤ) - ((p + 1 : ℕ) - (0 : ℕ))) =
        ∑ i ∈ Finset.range (p + 1), f i := by
      rw [Finset.sum_range_succ (fun m ↦ f (m + 1)) p]
      have hfp : f (p + 1) = 0 := by
        dsimp only [f]
        rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self p), zero_mul]
      have hf0 :
          (p + 1).choose 0 * zBinom (n - (p + 1)) ((k : ℤ) - ((p + 1 : ℕ) - (0 : ℕ))) = f 0 := by
        dsimp only [f]
        rw [Nat.choose_zero_right, Nat.choose_zero_right]
      rw [hfp, add_zero, hf0, ← Finset.sum_range_succ' f p]
    rw [h1, hsplit, add_assoc, hshift, ← Finset.sum_add_distrib, ih (by omega)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hip : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hip1 : i ≤ p + 1 := Nat.le_succ_of_le hip
    dsimp only [f]
    rw [← Nat.mul_add]
    congr 1
    have hq1 :
        (k : ℤ) - ((p + 1 : ℕ) - (i + 1 : ℕ)) = (k : ℤ) - (p - i) := by
      push_cast
      ring
    have hq2 : (k : ℤ) - ((p + 1 : ℕ) - i) = (k : ℤ) - (p - i) - 1 := by
      push_cast
      ring
    have hnp : n - p = (n - (p + 1)) + 1 := by omega
    rw [hq1, hq2, Nat.add_comm, ← zBinom_succ_succ, ← hnp]

/-- Boundary counterexample for Lemma 3.1 (`pStifel_relation`) without `p ≤ n`: at
`(p, n, k) = (2, 1, 1)`, `Nat.choose 1 1 = 1`, whereas with `Nat` subtraction `1 - 2 = 0`
the right-hand side evaluates to `2` (and under the Definition 1.1 convention
`\binom{-1}{q} = 0` it evaluates to `0`). -/
theorem counterexample_pStifel_lt :
    (1 : ℕ).choose 1 ≠
      ∑ i ∈ Finset.range (2 + 1),
        (2 : ℕ).choose i * zBinom (1 - 2) ((1 : ℤ) - (2 - i)) := by
  simp [Finset.sum_range_succ, zBinom_def]

end PStifel

/-! ### 2. Alternating binomial sums and `dnaSecondSum` -/

section AlternatingSums

private lemma choose_sub_mul_choose {i j r : ℕ} (hij : i < j) (hr : r ≤ j - i) :
    (j + 1 - r).choose (i + 1) * (j + 1).choose r =
      (j + 1).choose (i + 1) * (j - i).choose r := by
  have hrj : r ≤ j + 1 := by omega
  have hir : i + 1 ≤ j + 1 - r := by omega
  calc
    (j + 1 - r).choose (i + 1) * (j + 1).choose r
      = (j + 1).choose (j + 1 - r) * (j + 1 - r).choose (i + 1) := by
          rw [Nat.choose_symm hrj, Nat.mul_comm]
    _ = (j + 1).choose (i + 1) * ((j + 1) - (i + 1)).choose ((j + 1 - r) - (i + 1)) :=
          Nat.choose_mul hir
    _ = (j + 1).choose (i + 1) * (j - i).choose (j - i - r) := by
          congr 1
          have h1 : j + 1 - (i + 1) = j - i := by omega
          have h2 : j + 1 - r - (i + 1) = j - i - r := by omega
          rw [h1, h2]
    _ = (j + 1).choose (i + 1) * (j - i).choose r := by
          rw [Nat.choose_symm hr]

/-- On the diagonal `j = i`, the alternating binomial sum in `dnaSecondSum` evaluates to `-1`. -/
theorem alternating_choose_sum_eq_neg_one {R : Type*} [Ring R] (i : ℕ) :
    (∑ r ∈ Finset.range (i + 1),
      (-1 : R) ^ (r + 1) * ((i + 1 - r).choose (i + 1) : R) * ((i + 1).choose r : R)) = -1 := by
  rw [Finset.sum_range_succ']
  have hzero :
      ∑ r ∈ Finset.range i,
        (-1 : R) ^ (r + 1 + 1) * ((i + 1 - (r + 1)).choose (i + 1) : R) *
          ((i + 1).choose (r + 1) : R) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hlt : i + 1 - (r + 1) < i + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp
  rw [hzero, zero_add]
  simp

/-- Off the diagonal `i ≠ j`, the alternating binomial sum in `dnaSecondSum` vanishes. -/
theorem alternating_choose_sum_eq_zero {R : Type*} [Ring R] {i j : ℕ} (hij : i ≠ j) :
    (∑ r ∈ Finset.range (j + 1),
      (-1 : R) ^ (r + 1) * ((j + 1 - r).choose (i + 1) : R) * ((j + 1).choose r : R)) = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hsub :
        ∑ r ∈ Finset.range (j + 1),
          (-1 : R) ^ (r + 1) * ((j + 1 - r).choose (i + 1) : R) * ((j + 1).choose r : R) =
        ∑ r ∈ Finset.range (j - i + 1),
          (-1 : R) ^ (r + 1) * ((j + 1 - r).choose (i + 1) : R) * ((j + 1).choose r : R) := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr ↦ ?_).symm
      simp only [Finset.mem_range, not_lt] at hr
      have hlt' : j + 1 - r < i + 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hlt']
      simp
    rw [hsub]
    have hfactor :
        ∑ r ∈ Finset.range (j - i + 1),
          (-1 : R) ^ (r + 1) * ((j + 1 - r).choose (i + 1) : R) * ((j + 1).choose r : R) =
        -((j + 1).choose (i + 1) : R) *
          ∑ r ∈ Finset.range (j - i + 1), (-1 : R) ^ r * ((j - i).choose r : R) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr' : r ≤ j - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hid :
          (((j + 1 - r).choose (i + 1) * (j + 1).choose r : ℕ) : R) =
            (((j + 1).choose (i + 1) * (j - i).choose r : ℕ) : R) :=
        congrArg (Nat.cast : ℕ → R) (choose_sub_mul_choose hlt hr')
      push_cast at hid
      have hcomm :
          (-1 : R) ^ r * ((j + 1).choose (i + 1) : R) =
            ((j + 1).choose (i + 1) : R) * (-1 : R) ^ r :=
        (Commute.neg_one_left _).pow_left r
      calc
        (-1 : R) ^ (r + 1) * ((j + 1 - r).choose (i + 1) : R) * ((j + 1).choose r : R)
          = (-1 : R) ^ (r + 1) * (((j + 1 - r).choose (i + 1) : R) * ((j + 1).choose r : R)) := by
              rw [mul_assoc]
        _ = (-1 : R) ^ (r + 1) * (((j + 1).choose (i + 1) : R) * ((j - i).choose r : R)) := by
              rw [hid]
        _ = -((j + 1).choose (i + 1) : R) * ((-1 : R) ^ r * ((j - i).choose r : R)) := by
              rw [pow_succ', neg_one_mul, neg_mul, ← mul_assoc, hcomm, mul_assoc, neg_mul]
    rw [hfactor]
    have hint :
        ∑ r ∈ Finset.range (j - i + 1), (-1 : R) ^ r * ((j - i).choose r : R) =
          Int.castRingHom R
            (∑ r ∈ Finset.range (j - i + 1), ((-1 : ℤ) ^ r * ((j - i).choose r : ℤ))) := by
      simp [map_sum]
    rw [hint, Int.alternating_sum_range_choose_of_ne (by omega : j - i ≠ 0), map_zero, mul_zero]
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hlt' : j + 1 - r < i + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hlt']
    simp

/-- Closed form `dnaSecondSum n i j = if i = j then -1 else 0` for all `i, j : Fin (n + 1)`. -/
theorem dnaSecondSum_eq_ite {R : Type*} [CommRing R] (n : ℕ) (i j : Fin (n + 1)) :
    dnaSecondSum (R := R) n i j = if i = j then -1 else 0 := by
  rw [dnaSecondSum_def]
  split_ifs with hij
  · subst hij
    exact alternating_choose_sum_eq_neg_one i.1
  · exact alternating_choose_sum_eq_zero (Fin.val_ne_of_ne hij)

end AlternatingSums

/-! ### 3. Matrix representation of the linear action on homogeneous polynomials -/

section PolynomialEquation

private lemma linAction2x2_monomial {R : Type*} [CommRing R] (n : ℕ) (α β : R)
    (j : Fin (n + 1)) :
    linAction2x2 α β (X 0 ^ (n - j.1) * X 1 ^ j.1) =
      ∑ i : Fin (n + 1), C (dnaFirstSum n α β i j) * X 0 ^ (n - i.1) * X 1 ^ i.1 := by
  rw [map_mul, map_pow, map_pow, linAction2x2_X_zero, linAction2x2_X_one, add_pow, add_pow,
    Finset.sum_mul_sum, ← Finset.sum_product']
  have hL :
      ∑ p ∈ Finset.range (n - j.1 + 1) ×ˢ Finset.range (j.1 + 1),
        (C α * X 0) ^ p.1 * (C β * X 1) ^ (n - j.1 - p.1) *
          ((n - j.1).choose p.1 : MvPolynomial (Fin 2) R) *
        ((C β * X 0) ^ p.2 * (C α * X 1) ^ (j.1 - p.2) *
          (j.1.choose p.2 : MvPolynomial (Fin 2) R)) =
      ∑ p ∈ Finset.range (n - j.1 + 1) ×ˢ Finset.range (j.1 + 1),
        C ((j.1.choose p.2 : R) * ((n - j.1).choose p.1 : R) *
          α ^ (p.1 + (j.1 - p.2)) * β ^ ((n - j.1 - p.1) + p.2)) *
          X 0 ^ (p.1 + p.2) * X 1 ^ (n - (p.1 + p.2)) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hu, hs⟩ := Finset.mem_product.mp hp
    have hu' : p.1 ≤ n - j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    have hs' : p.2 ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hexp : n - j.1 - p.1 + (j.1 - p.2) = n - (p.1 + p.2) := by omega
    simp only [mul_pow, ← C_pow, ← map_natCast C, pow_add]
    rw [← hexp, pow_add]
    simp only [map_mul]
    ring
  have hR :
      (∑ i : Fin (n + 1), C (dnaFirstSum n α β i j) * X (0 : Fin 2) ^ (n - i.1) * X 1 ^ i.1) =
        ∑ q ∈ (Finset.univ ×ˢ Finset.range (j.1 + 1)).filter
            (fun q : Fin (n + 1) × ℕ ↦ j.1 ≤ q.1.1 + q.2 ∧ q.1.1 + q.2 ≤ n),
          C ((j.1.choose q.2 : R) * ((n - j.1).choose (q.1.1 + q.2 - j.1) : R) *
            α ^ (n - (q.1.1 + q.2 - j.1 + q.2)) * β ^ (q.1.1 + q.2 - j.1 + q.2)) *
            X (0 : Fin 2) ^ (n - q.1.1) * X 1 ^ q.1.1 := by
    simp_rw [dnaFirstSum_eq_sum_filter, map_sum, Finset.sum_mul]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
  have hbij :
      ∑ p ∈ Finset.range (n - j.1 + 1) ×ˢ Finset.range (j.1 + 1),
        C ((j.1.choose p.2 : R) * ((n - j.1).choose p.1 : R) *
          α ^ (p.1 + (j.1 - p.2)) * β ^ ((n - j.1 - p.1) + p.2)) *
          X (0 : Fin 2) ^ (p.1 + p.2) * X 1 ^ (n - (p.1 + p.2)) =
      ∑ q ∈ (Finset.univ ×ˢ Finset.range (j.1 + 1)).filter
          (fun q : Fin (n + 1) × ℕ ↦ j.1 ≤ q.1.1 + q.2 ∧ q.1.1 + q.2 ≤ n),
        C ((j.1.choose q.2 : R) * ((n - j.1).choose (q.1.1 + q.2 - j.1) : R) *
          α ^ (n - (q.1.1 + q.2 - j.1 + q.2)) * β ^ (q.1.1 + q.2 - j.1 + q.2)) *
          X (0 : Fin 2) ^ (n - q.1.1) * X 1 ^ q.1.1 := by
    refine Finset.sum_nbij (fun p : ℕ × ℕ ↦ (⟨n - (p.1 + p.2), by omega⟩, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hu, hs⟩ := Finset.mem_product.mp hp
      have hu' : p.1 ≤ n - j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have hs' : p.2 ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨hs, by omega, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
      have hfst : n - (p₁.1 + p₁.2) = n - (p₂.1 + p₂.2) := congrArg (fun q ↦ q.1.1) heq
      have hsnd : p₁.2 = p₂.2 := congrArg (Prod.snd : Fin (n + 1) × ℕ → ℕ) heq
      exact Prod.ext (by omega) hsnd
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hq
      obtain ⟨hs, hlo, hhi⟩ := hq
      refine ⟨(n - q.1.1 - q.2, q.2), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hs⟩
      · ext
        · dsimp only; omega
        · rfl
    · intro p hp
      obtain ⟨hu, hs⟩ := Finset.mem_product.mp hp
      have hu' : p.1 ≤ n - j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have hs' : p.2 ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hidx : n - (p.1 + p.2) + p.2 - j.1 = n - j.1 - p.1 := by omega
      have hch : (n - j.1).choose p.1 = (n - j.1).choose (n - (p.1 + p.2) + p.2 - j.1) := by
        rw [hidx, Nat.choose_symm hu']
      have ha : p.1 + (j.1 - p.2) = n - (n - (p.1 + p.2) + p.2 - j.1 + p.2) := by omega
      have hb : n - j.1 - p.1 + p.2 = n - (p.1 + p.2) + p.2 - j.1 + p.2 := by omega
      have hx0 : p.1 + p.2 = n - (n - (p.1 + p.2)) := by omega
      dsimp only
      rw [hch, ha, hb, ← hx0]
  exact hL.trans (hbij.trans hR.symm)

/-- In the ordered monomial basis `{X 0 ^ (n - j) * X 1 ^ j}`, the operator
`f ↦ linAction2x2 α β f - f` on homogeneous polynomials of degree `n` is represented by
`dnaMatrix n α β`. -/
theorem linAction2x2_sub_self_homogPolyOfVec {R : Type*} [CommRing R] (n : ℕ) (α β : R)
    (c : Fin (n + 1) → R) :
    linAction2x2 α β (homogPolyOfVec n c) - homogPolyOfVec n c =
      homogPolyOfVec n (dnaMatrix n α β *ᵥ c) := by
  rw [homogPolyOfVec_def, homogPolyOfVec_def, map_sum, ← Finset.sum_sub_distrib]
  have hterm :
      ∀ j : Fin (n + 1),
        linAction2x2 α β (C (c j) * X (0 : Fin 2) ^ (n - j.1) * X 1 ^ j.1) -
            C (c j) * X (0 : Fin 2) ^ (n - j.1) * X 1 ^ j.1 =
          ∑ i : Fin (n + 1),
            C (dnaMatrix n α β i j * c j) * X (0 : Fin 2) ^ (n - i.1) * X 1 ^ i.1 := by
    intro j
    have hcomm : linAction2x2 α β (C (c j)) = C (c j) := AlgHom.commutes _ (c j)
    have hdiag :
        C (c j) * X (0 : Fin 2) ^ (n - j.1) * X 1 ^ j.1 =
          ∑ i : Fin (n + 1),
            C (-dnaSecondSum n i j * c j) * X (0 : Fin 2) ^ (n - i.1) * X 1 ^ i.1 := by
      rw [Finset.sum_eq_single j]
      · simp [dnaSecondSum_eq_ite]
      · intro i _ hij
        simp [dnaSecondSum_eq_ite, hij]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    have hstep1 :
        linAction2x2 α β (C (c j) * X (0 : Fin 2) ^ (n - j.1) * X 1 ^ j.1) =
          ∑ i : Fin (n + 1),
            C (c j) * (C (dnaFirstSum n α β i j) * X (0 : Fin 2) ^ (n - i.1) * X 1 ^ i.1) := by
      rw [mul_assoc (C (c j)), map_mul, hcomm, linAction2x2_monomial, Finset.mul_sum]
    have hstep2 :
        linAction2x2 α β (C (c j) * X (0 : Fin 2) ^ (n - j.1) * X 1 ^ j.1) -
            C (c j) * X (0 : Fin 2) ^ (n - j.1) * X 1 ^ j.1 =
          (∑ i : Fin (n + 1),
            C (c j) * (C (dnaFirstSum n α β i j) * X (0 : Fin 2) ^ (n - i.1) * X 1 ^ i.1)) -
          ∑ i : Fin (n + 1),
            C (-dnaSecondSum n i j * c j) * X (0 : Fin 2) ^ (n - i.1) * X 1 ^ i.1 :=
      congrArg₂ (· - ·) hstep1 hdiag
    rw [hstep2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [dnaMatrix_apply, map_add, map_mul, map_neg]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, map_sum, Finset.sum_mul]

end PolynomialEquation

/-! ### 4. Column sum and centrosymmetry of DNA matrices -/

section ColumnSumAndCentrosymmetry

private lemma dnaFirstSum_col_sum {R : Type*} [CommRing R] (n : ℕ) (α β : R) (j : Fin (n + 1)) :
    ∑ i : Fin (n + 1), dnaFirstSum n α β i j = (α + β) ^ n := by
  have h1 :
      ∑ i : Fin (n + 1), dnaFirstSum n α β i j =
        ∑ p ∈ (Finset.univ ×ˢ Finset.range (j.1 + 1)).filter
            (fun p : Fin (n + 1) × ℕ ↦ j.1 ≤ p.1.1 + p.2 ∧ p.1.1 + p.2 ≤ n),
          (j.1.choose p.2 : R) * ((n - j.1).choose (p.1.1 + p.2 - j.1) : R) *
            α ^ (n - (p.1.1 + p.2 - j.1 + p.2)) * β ^ (p.1.1 + p.2 - j.1 + p.2) := by
    simp_rw [dnaFirstSum_eq_sum_filter]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
  have h2 :
      ∑ p ∈ (Finset.univ ×ˢ Finset.range (j.1 + 1)).filter
          (fun p : Fin (n + 1) × ℕ ↦ j.1 ≤ p.1.1 + p.2 ∧ p.1.1 + p.2 ≤ n),
        (j.1.choose p.2 : R) * ((n - j.1).choose (p.1.1 + p.2 - j.1) : R) *
          α ^ (n - (p.1.1 + p.2 - j.1 + p.2)) * β ^ (p.1.1 + p.2 - j.1 + p.2) =
      ∑ q ∈ (Finset.range (n + 1) ×ˢ Finset.range (j.1 + 1)).filter
          (fun q : ℕ × ℕ ↦ q.2 ≤ q.1 ∧ q.1 - q.2 ≤ n - j.1),
        (j.1.choose q.2 : R) * (zBinom (n - j.1) ((q.1 : ℤ) - q.2) : R) *
          α ^ (n - q.1) * β ^ q.1 := by
    refine Finset.sum_nbij (fun p : Fin (n + 1) × ℕ ↦ (p.1.1 + p.2 - j.1 + p.2, p.2))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      obtain ⟨hs, hlo, hhi⟩ := hp
      have hs' : p.2 < j.1 + 1 := Finset.mem_range.mp hs
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, hs'⟩, by omega, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hp₁ hp₂
      have hfst : p₁.1.1 + p₁.2 - j.1 + p₁.2 = p₂.1.1 + p₂.2 - j.1 + p₂.2 := congrArg Prod.fst heq
      have hsnd : p₁.2 = p₂.2 := congrArg (Prod.snd : ℕ × ℕ → ℕ) heq
      have hlo₁ := hp₁.2.1
      have hlo₂ := hp₂.2.1
      exact Prod.ext (Fin.ext (by omega)) hsnd
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      obtain ⟨⟨hk, hs⟩, hlo, hhi⟩ := hq
      refine ⟨(⟨q.1 + j.1 - 2 * q.2, by omega⟩, q.2), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and]
        exact ⟨Finset.mem_range.mpr hs, by omega, by omega⟩
      · ext
        · dsimp only; omega
        · rfl
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      obtain ⟨_, hlo, _⟩ := hp
      have hsub : ((p.1.1 + p.2 - j.1 + p.2 : ℕ) : ℤ) - p.2 =
          ((p.1.1 + p.2 - j.1 : ℕ) : ℤ) := by omega
      dsimp only
      rw [hsub, zBinom_natCast]
  have h3 :
      ∑ q ∈ (Finset.range (n + 1) ×ˢ Finset.range (j.1 + 1)).filter
          (fun q : ℕ × ℕ ↦ q.2 ≤ q.1 ∧ q.1 - q.2 ≤ n - j.1),
        (j.1.choose q.2 : R) * (zBinom (n - j.1) ((q.1 : ℤ) - q.2) : R) *
          α ^ (n - q.1) * β ^ q.1 =
      ∑ k ∈ Finset.range (n + 1),
        (∑ s ∈ Finset.range (j.1 + 1),
          (j.1.choose s : R) * (zBinom (n - j.1) ((k : ℤ) - s) : R)) *
          α ^ (n - k) * β ^ k := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsj : s ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    split_ifs with hcond
    · rfl
    · simp only [not_and_or, not_le] at hcond
      rcases hcond with hlt | hgt
      · have hneg : (k : ℤ) - s < 0 := by omega
        simp [zBinom_of_neg _ hneg]
      · have hbig : ((n - j.1 : ℕ) : ℤ) < (k : ℤ) - s := by omega
        simp [zBinom_of_gt hbig]
  rw [h1, h2, h3]
  have hstifel :
      ∑ k ∈ Finset.range (n + 1),
        (∑ s ∈ Finset.range (j.1 + 1),
          (j.1.choose s : R) * (zBinom (n - j.1) ((k : ℤ) - s) : R)) *
          α ^ (n - k) * β ^ k =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * α ^ (n - k) * β ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrefl :
        ∑ s ∈ Finset.range (j.1 + 1),
          (j.1.choose s : R) * (zBinom (n - j.1) ((k : ℤ) - s) : R) =
        ∑ s ∈ Finset.range (j.1 + 1),
          (j.1.choose s : R) * (zBinom (n - j.1) ((k : ℤ) - (j.1 - s)) : R) := by
      rw [← Finset.sum_range_reflect
        (fun s ↦ (j.1.choose s : R) * (zBinom (n - j.1) ((k : ℤ) - (j.1 - s)) : R)) (j.1 + 1)]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsj : s ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hsub1 : j.1 + 1 - 1 - s = j.1 - s := by omega
      have hsub2 : (j.1 : ℤ) - ((j.1 - s : ℕ) : ℤ) = (s : ℤ) := by omega
      rw [hsub1, hsub2, Nat.choose_symm hsj]
    have hp : (n.choose k : R) =
        ∑ s ∈ Finset.range (j.1 + 1),
          (j.1.choose s : R) * (zBinom (n - j.1) ((k : ℤ) - (j.1 - s)) : R) := by
      have hpNat := congrArg (Nat.cast : ℕ → R) (pStifel_relation j.1 n k (Nat.lt_succ_iff.mp j.2))
      simpa only [Nat.cast_sum, Nat.cast_mul] using hpNat
    rw [hrefl, ← hp]
  rw [hstifel, add_comm α β, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The sum of all entries in any column `j` of `dnaMatrix n α β` equals `(α + β) ^ n - 1`. -/
theorem dnaMatrix_col_sum {R : Type*} [CommRing R] (n : ℕ) (α β : R) (j : Fin (n + 1)) :
    ∑ i : Fin (n + 1), dnaMatrix n α β i j = (α + β) ^ n - 1 := by
  simp_rw [dnaMatrix_apply]
  rw [Finset.sum_add_distrib, dnaFirstSum_col_sum]
  simp_rw [dnaSecondSum_eq_ite]
  rw [Finset.sum_ite_eq']
  simp [sub_eq_add_neg]

private lemma dnaFirstSum_rev_rev {R : Type*} [CommRing R] (n : ℕ) (α β : R)
    (i j : Fin (n + 1)) :
    dnaFirstSum n α β i.rev j.rev = dnaFirstSum n α β i j := by
  rw [dnaFirstSum_eq_sum_filter, dnaFirstSum_eq_sum_filter]
  refine Finset.sum_nbij (fun t : ℕ ↦ (n - i.1) + t - (n - j.1)) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_range, Fin.val_rev, Fin.val_rev] at ht
    obtain ⟨htr, hlo, hhi⟩ := ht
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega, by omega⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Fin.val_rev, Fin.val_rev] at ht₁ ht₂
    have hlo₁ := ht₁.2.1
    have hlo₂ := ht₂.2.1
    dsimp only at heq
    omega
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hs
    obtain ⟨hsr, hlo, hhi⟩ := hs
    refine ⟨i.1 + s - j.1, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Fin.val_rev, Fin.val_rev]
      exact ⟨by omega, by omega, by omega⟩
    · dsimp only; omega
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_range, Fin.val_rev, Fin.val_rev] at ht
    obtain ⟨htr, hlo, hhi⟩ := ht
    have hi : (i.rev).1 = n - i.1 := by simp [Fin.val_rev]
    have hj : (j.rev).1 = n - j.1 := by simp [Fin.val_rev]
    have h1 : n - (n - j.1) = j.1 := by omega
    have h2 : i.1 + (n - i.1 + t - (n - j.1)) - j.1 = t := by omega
    have hcomm : n - i.1 + t - (n - j.1) + t = t + (n - i.1 + t - (n - j.1)) :=
      Nat.add_comm _ _
    rw [hi, hj, h1, h2, hcomm]
    ring

/-- Every DNA matrix `dnaMatrix n α β` is centrosymmetric. -/
theorem dnaMatrix_isCentrosymmetric {R : Type*} [CommRing R] (n : ℕ) (α β : R) :
    (dnaMatrix n α β).IsCentrosymmetric := by
  rw [Matrix.isCentrosymmetric_def]
  intro i j
  rw [dnaMatrix_apply, dnaMatrix_apply, dnaFirstSum_rev_rev, dnaSecondSum_eq_ite,
    dnaSecondSum_eq_ite]
  simp only [Fin.rev_inj]

end ColumnSumAndCentrosymmetry

end Papers.arxiv_2503_20141
