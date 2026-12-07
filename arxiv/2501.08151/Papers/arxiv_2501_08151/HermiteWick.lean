module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Renormalising
   Feynman diagrams with multi-indices", arXiv:2501.08151 (v3),
   https://arxiv.org/abs/2501.08151v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Partition.Pairing
public import PaperLib.Probability.Moments.Isserlis
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scaled Hermite Polynomials, Wick Pairings, and `lemma:expectation`

Formalizes variance-scaled Hermite polynomials `H_n(x; v)`, their partial-pairing expansion,
the discrete Hermite–Isserlis Wick theorem (`wick_prod_scaledHermite`), and `lemma:expectation`
from Section 3 of Yvain Bruned and Yingtong Hou, *Renormalising Feynman diagrams with
multi-indices* (`arXiv:2501.08151v3`), under standard Lean axioms.

## Main declarations

- `scaledHermite`, `eval_scaledHermite_sq`, `eval_scaledHermite_eq_deriv_gaussian`: variance-scaled
  Hermite polynomials `H_n(x; v)` and their Gaussian-derivative representation (`L1884`).
- `IsPartialPairing`, `PartialPairing`, `eval_scaledHermite_eq_sum_partialPairing`,
  `looplessVertexPairings`, `wick_prod_scaledHermite`, `lemma_expectation`,
  `lemma_expectation_cov`: partial-pairing expansion, discrete Hermite–Isserlis Wick theorem, and
  `lemma:expectation` (`L1888–1896`).

## Source correspondence

- Hermite polynomials and `lemma:expectation` (`multi_indices_QFT.tex`, `L1882–1896`)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators Nat Matrix RealInnerProductSpace
open MeasureTheory ProbabilityTheory

public section

/-! ### 1. Variance-Scaled Hermite Polynomials -/

/-- Variance-scaled probabilists' Hermite polynomial `H_n(x; v)` with variance parameter `v`. -/
noncomputable def scaledHermite (n : ℕ) (v : ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((((Polynomial.hermite n).coeff k : ℤ) : ℝ) * v ^ ((n - k) / 2)) *
      Polynomial.X ^ k

/-- Unfolding lemma for `scaledHermite`. -/
theorem scaledHermite_def (n : ℕ) (v : ℝ) :
    scaledHermite n v =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((((Polynomial.hermite n).coeff k : ℤ) : ℝ) * v ^ ((n - k) / 2)) *
          Polynomial.X ^ k := by rfl

/-- Coefficient formula for `scaledHermite`. -/
@[simp] theorem scaledHermite_coeff (n : ℕ) (v : ℝ) (k : ℕ) :
    (scaledHermite n v).coeff k =
      (((Polynomial.hermite n).coeff k : ℤ) : ℝ) * v ^ ((n - k) / 2) := by
  change Polynomial.lcoeff ℝ k (scaledHermite n v) = _
  rw [scaledHermite_def, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ n
  · rw [Finset.sum_eq_single k (fun _ _ hjk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjk)
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h)]; simp
  · rw [Polynomial.coeff_hermite_of_lt (Nat.lt_of_not_ge hk), Int.cast_zero, zero_mul]
    exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ by
      have := Finset.mem_range.mp hj; omega

/-- `H_0(x; v) = 1`. -/
@[simp] theorem scaledHermite_zero (v : ℝ) : scaledHermite 0 v = 1 := by
  ext k; rw [scaledHermite_coeff, Polynomial.hermite_zero]; cases k <;> simp [Polynomial.coeff_one]

/-- `H_1(x; v) = X`. -/
@[simp] theorem scaledHermite_one (v : ℝ) : scaledHermite 1 v = Polynomial.X := by
  ext k; rw [scaledHermite_coeff, Polynomial.hermite_one]
  match k with | 0 | 1 => simp | _ + 2 => simp [Polynomial.coeff_X]

/-- Differential recurrence `H_{n+1}(x; v) = X H_n(x; v) - v H_n'(x; v)`. -/
theorem scaledHermite_succ_eq (n : ℕ) (v : ℝ) :
    scaledHermite (n + 1) v =
      Polynomial.X * scaledHermite n v -
        Polynomial.C v * Polynomial.derivative (scaledHermite n v) := by
  ext k
  rw [scaledHermite_coeff, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_derivative, scaledHermite_coeff]
  cases k with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, Polynomial.coeff_hermite_succ_zero]
    cases n with
    | zero => simp [Polynomial.coeff_one]
    | succ m =>
      rw [show (m + 1 + 1 - 0) / 2 = (m + 1 - 1) / 2 + 1 by omega, pow_succ]; push_cast; ring
  | succ k =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_hermite_succ_succ, scaledHermite_coeff]
    by_cases hlt : n < k + 2
    · rw [Polynomial.coeff_hermite_of_lt hlt]; simp
    · rw [show n + 1 - (k + 1) = n - k by omega,
        show (n - k) / 2 = (n - (k + 2)) / 2 + 1 by omega, pow_succ]; push_cast; ring

/-- Appell derivative property `H_{n+1}'(x; v) = (n + 1) H_n(x; v)`. -/
theorem derivative_scaledHermite_succ (n : ℕ) (v : ℝ) :
    Polynomial.derivative (scaledHermite (n + 1) v) =
      Polynomial.C ((n + 1 : ℕ) : ℝ) * scaledHermite n v := by
  ext k
  rw [Polynomial.coeff_derivative, scaledHermite_coeff, Polynomial.coeff_C_mul, scaledHermite_coeff,
    Polynomial.coeff_hermite, Polynomial.coeff_hermite]
  have hev : Even (n + 1 + (k + 1)) ↔ Even (n + k) := by
    rw [show n + 1 + (k + 1) = n + k + 2 by omega, Nat.even_add]; simp
  by_cases h : Even (n + k)
  · simp only [hev.mpr h, h, ↓reduceIte, show n + 1 - (k + 1) = n - k by omega]
    have hch : (((k + 1 : ℕ) : ℝ) * (Nat.choose (n + 1) (k + 1) : ℝ)) =
        ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ) := by
      exact_mod_cast (by rw [mul_comm]; exact (Nat.add_one_mul_choose_eq n k).symm :
        (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k)
    push_cast at hch ⊢
    linear_combination (-1 : ℝ) ^ ((n - k) / 2) * ((n - k - 1)‼ : ℝ) * v ^ ((n - k) / 2) * hch
  · simp [mt hev.mp h, h]

/-- Three-term recurrence `H_{n+2}(x; v) = X H_{n+1}(x; v) - (n + 1) v H_n(x; v)`. -/
theorem scaledHermite_succ_succ (n : ℕ) (v : ℝ) :
    scaledHermite (n + 2) v =
      Polynomial.X * scaledHermite (n + 1) v -
        Polynomial.C (((n + 1 : ℕ) : ℝ) * v) * scaledHermite n v := by
  rw [scaledHermite_succ_eq (n + 1) v, derivative_scaledHermite_succ, ← mul_assoc, ← map_mul,
    mul_comm v]

/-- `H_2(x; v) = X^2 - v`. -/
theorem scaledHermite_two (v : ℝ) : scaledHermite 2 v = Polynomial.X ^ 2 - Polynomial.C v := by
  rw [scaledHermite_succ_succ 0, scaledHermite_one, scaledHermite_zero]; simp; ring

/-- `H_3(x; v) = X^3 - 3 v X`. -/
theorem scaledHermite_three (v : ℝ) :
    scaledHermite 3 v = Polynomial.X ^ 3 - Polynomial.C (3 * v) * Polynomial.X := by
  rw [scaledHermite_succ_succ 1, scaledHermite_two, scaledHermite_one]
  push_cast; simp only [map_mul, map_ofNat]; ring

/-- `H_4(x; v) = X^4 - 6 v X^2 + 3 v^2`. -/
theorem scaledHermite_four (v : ℝ) :
    scaledHermite 4 v =
      Polynomial.X ^ 4 - Polynomial.C (6 * v) * Polynomial.X ^ 2 + Polynomial.C (3 * v ^ 2) := by
  rw [scaledHermite_succ_succ 2, scaledHermite_three, scaledHermite_two]
  push_cast; simp only [map_mul, map_pow, map_ofNat]; ring

/-- At unit variance `v = 1`, `scaledHermite n 1` is `Polynomial.hermite n` mapped to `ℝ`. -/
@[simp] theorem scaledHermite_one_var (n : ℕ) :
    scaledHermite n 1 = (Polynomial.hermite n).map (Int.castRingHom ℝ) := by
  ext k; simp [scaledHermite_coeff]

/-- At zero variance `v = 0`, `H_n(x; 0) = x^n`. -/
@[simp] theorem eval_scaledHermite_zero_var (n : ℕ) (x : ℝ) :
    (scaledHermite n 0).eval x = x ^ n := by
  have hpoly : scaledHermite n 0 = Polynomial.X ^ n := by
    ext k; rw [scaledHermite_coeff, Polynomial.coeff_X_pow]
    by_cases hkn : k = n
    · subst hkn; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn]
      by_cases hlt : n < k
      · rw [Polynomial.coeff_hermite_of_lt hlt]; simp
      · by_cases hodd : Odd (n + k)
        · rw [Polynomial.coeff_hermite_of_odd_add hodd]; simp
        · obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hodd
          rw [zero_pow (by omega : (n - k) / 2 ≠ 0), mul_zero]
  rw [hpoly, Polynomial.eval_pow, Polynomial.eval_X]

/-- Scaling relation `H_n(x; s^2) = s^n He_n(x / s)` for `s ≠ 0`. -/
theorem eval_scaledHermite_sq (n : ℕ) {s : ℝ} (hs : s ≠ 0) (x : ℝ) :
    (scaledHermite n (s ^ 2)).eval x =
      s ^ n * Polynomial.aeval (x / s) (Polynomial.hermite n) := by
  rw [scaledHermite_def, ← Polynomial.coe_evalRingHom, map_sum, Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum_range, Polynomial.natDegree_hermite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, eq_intCast]
  by_cases hodd : Odd (n + k)
  · rw [Polynomial.coeff_hermite_of_odd_add hodd]; simp
  · obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hodd
    rw [← pow_mul, show 2 * ((n - k) / 2) = n - k by omega, div_pow,
      show s ^ n = s ^ (n - k) * s ^ k by rw [← pow_add, Nat.sub_add_cancel hle]]
    field_simp [pow_ne_zero k hs]

private theorem deriv_iter_gaussian_scaled {v : ℝ} (hv : v ≠ 0) (n : ℕ) :
    deriv^[n] (fun y : ℝ ↦ Real.exp (-(y ^ 2) / (2 * v))) =
      fun x : ℝ ↦ (-v)⁻¹ ^ n * (scaledHermite n v).eval x * Real.exp (-(x ^ 2) / (2 * v)) := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]; ext x
    have h2 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / (2 * v)) (-x / v) x := by
      convert ((hasDerivAt_pow 2 x).neg).div_const (2 * v) using 1; field_simp [hv]; ring
    have hprod := (((scaledHermite n v).hasDerivAt x).const_mul ((-v)⁻¹ ^ n)).mul h2.exp
    change deriv ((fun y : ℝ ↦ (-v)⁻¹ ^ n * (scaledHermite n v).eval y) *
      (fun y : ℝ ↦ Real.exp (-(y ^ 2) / (2 * v)))) x = _
    rw [hprod.deriv, scaledHermite_succ_eq]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    have hvi : v * v⁻¹ = 1 := mul_inv_cancel₀ hv
    have hinv : (-v)⁻¹ = (-1 : ℝ) * v⁻¹ := by
      refine inv_eq_of_mul_eq_one_right ?_
      calc (-v) * ((-1 : ℝ) * v⁻¹) = v * v⁻¹ := by ring
        _ = 1 := hvi
    have hpow : (-v)⁻¹ ^ n = (-1 : ℝ) ^ n * v⁻¹ ^ n := by rw [hinv, mul_pow]
    rw [pow_succ (-v)⁻¹ n, hpow, hinv]
    simp only [div_eq_mul_inv]
    linear_combination (-1 : ℝ) ^ n * v⁻¹ ^ n * (scaledHermite n v).derivative.eval x *
      Real.exp (-(x ^ 2) * (2 * v)⁻¹) * (-hvi)

/-- Gaussian-derivative representation (`multi_indices_QFT.tex`, `L1884`): for `0 < v`,
`H_n(x; v) = (-v)^n \exp(x^2 / (2v)) (d^n / dx^n) \exp(-x^2 / (2v))`. -/
theorem eval_scaledHermite_eq_deriv_gaussian (n : ℕ) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    (scaledHermite n v).eval x =
      (-v) ^ n * Real.exp (x ^ 2 / (2 * v)) *
        deriv^[n] (fun y : ℝ ↦ Real.exp (-(y ^ 2) / (2 * v))) x := by
  rw [deriv_iter_gaussian_scaled hv.ne' n]
  have hnegv : (-v) ^ n * (-v)⁻¹ ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (neg_ne_zero.mpr hv.ne'), one_pow]
  have hexp : Real.exp (x ^ 2 / (2 * v)) * Real.exp (-(x ^ 2) / (2 * v)) = 1 := by
    rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
  linear_combination
    -((scaledHermite n v).eval x * Real.exp (x ^ 2 / (2 * v)) * Real.exp (-(x ^ 2) / (2 * v))) *
      hnegv - (scaledHermite n v).eval x * hexp

/-! ### 2. Partial Pairings, Discrete Wick Theorem, and `lemma:expectation` -/

/-- A collection of pairwise disjoint `2`-element subsets of `α` (a partial pairing). -/
def IsPartialPairing {α : Type*} (M : Finset (Finset α)) : Prop :=
  (M : Set (Finset α)).PairwiseDisjoint id ∧ ∀ B ∈ M, B.card = 2

/-- Unfolding lemma for `IsPartialPairing`. -/
theorem isPartialPairing_iff {α : Type*} (M : Finset (Finset α)) :
    IsPartialPairing M ↔ (M : Set (Finset α)).PairwiseDisjoint id ∧ ∀ B ∈ M, B.card = 2 := by rfl

/-- Decidability of `IsPartialPairing` on types with decidable equality. -/
instance instDecidablePredIsPartialPairing {α : Type*} [DecidableEq α] :
    DecidablePred (IsPartialPairing (α := α)) := fun M ↦
  decidable_of_iff ((∀ B ∈ M, ∀ C ∈ M, B ≠ C → Disjoint B C) ∧ ∀ B ∈ M, B.card = 2) <| by
    rw [isPartialPairing_iff]
    exact and_congr ⟨fun h _ hB _ hC hne ↦ h _ hB _ hC hne,
      fun h _ hB _ hC hne ↦ h hB hC hne⟩ Iff.rfl

/-- Partial pairings on a finite type `α`. -/
abbrev PartialPairing (α : Type*) := { M : Finset (Finset α) // IsPartialPairing M }

private theorem card_sup_id_of_isPartialPairing {α : Type*} [DecidableEq α]
    {M : Finset (Finset α)} (hM : IsPartialPairing M) : (M.sup id).card = 2 * M.card := by
  have heq : M.sup id = M.biUnion id := by ext x; simp [Finset.mem_sup]
  rw [heq, Finset.card_biUnion fun _ hB _ hC hne ↦ hM.1 hB hC hne]
  simp only [id_eq]
  rw [Finset.sum_congr rfl fun B hB ↦ hM.2 B hB, Finset.sum_const, smul_eq_mul, mul_comm]

private def mkPairingPartition {α : Type*} [DecidableEq α] {s : Finset α}
    (M : Finset (Finset α)) (hM : IsPartialPairing M) (hsup : M.sup id = s) :
    { P : Finpartition s // P.IsPairing } :=
  ⟨{ parts := M
     supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr hM.1
     sup_parts := hsup
     bot_notMem := fun h ↦ by have := hM.2 ⊥ h; simp at this },
   Finpartition.isPairing_iff.mpr hM.2⟩

private theorem finpartition_subtype_heq {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α}
    (hs : s₁ = s₂) {P₁ : { P : Finpartition s₁ // P.IsPairing }}
    {P₂ : { P : Finpartition s₂ // P.IsPairing }} (hp : P₁.1.parts = P₂.1.parts) : HEq P₁ P₂ := by
  subst hs; exact heq_of_eq (Subtype.ext (Finpartition.ext hp))

private def partialPairingEquivSigmaFinpartition (α : Type*) [DecidableEq α] :
    PartialPairing α ≃ Σ s : Finset α, { P : Finpartition s // P.IsPairing } where
  toFun M := ⟨M.1.sup id, mkPairingPartition M.1 M.2 rfl⟩
  invFun p := ⟨p.2.1.parts, ⟨Finset.supIndep_iff_pairwiseDisjoint.mp p.2.1.supIndep,
    Finpartition.isPairing_iff.mp p.2.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv := fun ⟨_, ⟨P, _⟩⟩ ↦ Sigma.ext P.sup_parts (finpartition_subtype_heq P.sup_parts rfl)

/-- Partial-pairing expansion of the variance-scaled Hermite polynomial:
`H_k(x; v) = \sum_{M} (-v)^{|M|} x^{k - 2|M|}`. -/
theorem eval_scaledHermite_eq_sum_partialPairing (k : ℕ) (v x : ℝ) :
    (scaledHermite k v).eval x =
      ∑ M : PartialPairing (Fin k), (-v) ^ M.1.card * x ^ (k - 2 * M.1.card) := by
  have h1 : (∑ M : PartialPairing (Fin k), (-v) ^ M.1.card * x ^ (k - 2 * M.1.card)) =
      ∑ s : Finset (Fin k), ∑ _P : { P : Finpartition s // P.IsPairing },
        (-v) ^ (s.card / 2) * x ^ (k - s.card) := by
    rw [Fintype.sum_equiv (partialPairingEquivSigmaFinpartition (Fin k)) _
      (fun p ↦ (-v) ^ (p.1.card / 2) * x ^ (k - p.1.card)) (fun M ↦ by
        change (-v) ^ M.1.card * x ^ (k - 2 * M.1.card) =
          (-v) ^ ((M.1.sup id).card / 2) * x ^ (k - (M.1.sup id).card)
        rw [card_sup_id_of_isPartialPairing M.2, Nat.mul_div_right _ (by omega)]),
      Fintype.sum_sigma]
  rw [h1]
  simp_rw [Finset.sum_const, Finset.card_univ, Finpartition.card_subtype_isPairing, nsmul_eq_mul]
  have h2 : (∑ s : Finset (Fin k), ((if Even s.card then (s.card - 1)‼ else 0 : ℕ) : ℝ) *
        ((-v) ^ (s.card / 2) * x ^ (k - s.card))) =
      ∑ c ∈ Finset.range (k + 1), (Nat.choose k c : ℝ) *
        (((if Even c then (c - 1)‼ else 0 : ℕ) : ℝ) * ((-v) ^ (c / 2) * x ^ (k - c))) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (k + 1))
      fun s _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using s.card_le_univ))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_congr rfl (fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]), Finset.sum_const,
      nsmul_eq_mul, show (Finset.univ.filter (fun s : Finset (Fin k) ↦ s.card = c)) =
        (Finset.univ : Finset (Fin k)).powersetCard c by ext s; simp,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [h2, ← Finset.sum_range_reflect, scaledHermite_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, show k + 1 - 1 - j = k - j by omega,
    Polynomial.coeff_hermite, Nat.sub_sub_self hjle]
  have hev : Even (k - j) ↔ Even (k + j) := by rw [Nat.even_sub hjle, Nat.even_add]
  by_cases h : Even (k + j)
  · simp only [h, hev.mpr h, ↓reduceIte]
    rw [Nat.choose_symm hjle, neg_eq_neg_one_mul, mul_pow]; push_cast; ring
  · simp [h, mt hev.mp h]

/-- Loopless pair partitions of vertex half-edges `Σ i : ι, Fin (k i)`: every pair connects two
distinct vertices. -/
def looplessVertexPairings {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) :
    Finset (Finpartition (Finset.univ : Finset (Σ i : ι, Fin (k i)))) :=
  Finset.univ.filter fun Q ↦ Q.IsPairing ∧ ∀ B ∈ Q.parts, ∀ u ∈ B, ∀ v ∈ B, u ≠ v → u.1 ≠ v.1

/-- Membership characterization for `looplessVertexPairings`. -/
@[simp] theorem mem_looplessVertexPairings {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → ℕ}
    {Q : Finpartition (Finset.univ : Finset (Σ i : ι, Fin (k i)))} :
    Q ∈ looplessVertexPairings k ↔
      Q.IsPairing ∧ ∀ B ∈ Q.parts, ∀ u ∈ B, ∀ v ∈ B, u ≠ v → u.1 ≠ v.1 := by
  simp [looplessVertexPairings]

private def selfLoopBlocks {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → ℕ}
    (Q : Finpartition (Finset.univ : Finset (Σ i : ι, Fin (k i)))) :
    Finset (Finset (Σ i : ι, Fin (k i))) :=
  Q.parts.filter fun B ↦ ∀ u ∈ B, ∀ v ∈ B, u.1 = v.1

private theorem selfLoopBlocks_eq_empty_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → ℕ}
    {Q : Finpartition (Finset.univ : Finset (Σ i : ι, Fin (k i)))} (hQ : Q.IsPairing) :
    selfLoopBlocks Q = ∅ ↔ ∀ B ∈ Q.parts, ∀ u ∈ B, ∀ v ∈ B, u ≠ v → u.1 ≠ v.1 := by
  rw [selfLoopBlocks, Finset.filter_eq_empty_iff]
  refine ⟨fun h B hB u hu v hv huv hfst ↦ ?_, fun h B hB hall ↦ ?_⟩
  · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp (Finpartition.isPairing_iff.mp hQ B hB)
    refine h hB fun x hx y hy ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hx hy
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [hfst]
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [hfst]
    · exact absurd rfl huv
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finpartition.isPairing_iff.mp hQ B hB)
    exact h {a, b} hB a (by simp) b (by simp) hab (hall a (by simp) b (by simp))

private theorem sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (s : Finset α) :
    (∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card) = if s = ∅ then 1 else 0 := by
  by_cases hs : s = ∅
  · subst hs; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]
    have hbin : ((-1 : ℝ) + 1) ^ s.card = ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card := by
      simpa using Finset.prod_add (fun _ : α ↦ (-1 : ℝ)) (fun _ : α ↦ (1 : ℝ)) s
    rw [← hbin, neg_add_cancel, zero_pow (Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr hs)).ne']

/-- **Discrete Hermite–Isserlis Wick Formula**: for a centered jointly Gaussian vector
`X : ι → Ω → ℝ` with covariance matrix `S` (`S.PosSemidef`) and vertex arities `k : ι → ℕ`,
the expectation of `\prod_i H_{k_i}(X_i; S_{ii})` equals the sum over loopless half-edge
pairings of products of pair covariances. -/
theorem wick_prod_scaledHermite {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (k : ι → ℕ) :
    ∫ ω, (∏ i : ι, (scaledHermite (k i) (S i i)).eval (X i ω)) ∂P =
      ∑ Q ∈ looplessVertexPairings k,
        ∏ B ∈ Q.parts, pairBlockWeight (fun u v : Σ i : ι, Fin (k i) ↦ S u.1 v.1) B := by
  let V := Σ i : ι, Fin (k i)
  let K : V → V → ℝ := fun u v ↦ S u.1 v.1
  let F := ∀ i : ι, PartialPairing (Fin (k i))
  let mkV : ∀ i : ι, Fin (k i) → V := fun i a ↦ ⟨i, a⟩
  have hmkV_inj : ∀ i, Function.Injective (mkV i) := fun _ _ _ h ↦
    eq_of_heq (Sigma.mk.inj_iff.mp h).2
  let liftI : ∀ i : ι, Finset (Fin (k i)) → Finset V := fun i ↦ Finset.image (mkV i)
  let liftSet : F → Finset (Finset V) := fun f ↦ Finset.univ.biUnion fun i ↦ (f i).1.image (liftI i)
  let uncov : F → Finset V := fun f ↦ Finset.univ \ (liftSet f).sup id
  have hlift_cp : ∀ (f : F) B, B ∈ liftSet f → B.card = 2 ∧ ∃ i, ∃ C ∈ (f i).1, B = liftI i C :=
    fun f B hB ↦ by
      obtain ⟨i, _, hBi⟩ := Finset.mem_biUnion.mp hB; obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hBi
      exact ⟨by rw [Finset.card_image_of_injective _ (hmkV_inj i)]; exact (f i).2.2 C hC,
        i, C, hC, rfl⟩
  have hlift_disj_i : ∀ (f : F) (i₁ i₂ : ι), i₁ ≠ i₂ →
      Disjoint ((f i₁).1.image (liftI i₁)) ((f i₂).1.image (liftI i₂)) := fun f i₁ i₂ hne ↦
    Finset.disjoint_left.mpr fun B hB₁ hB₂ ↦ by
      obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hB₁
      obtain ⟨C₂, _, hEq⟩ := Finset.mem_image.mp hB₂
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [(f i₁).2.2 C₁ hC₁]; omega)
      have hmem : mkV i₁ a ∈ liftI i₁ C₁ := Finset.mem_image_of_mem (mkV i₁) ha
      rw [← hEq] at hmem
      obtain ⟨_, _, hEq'⟩ := Finset.mem_image.mp hmem
      exact hne (congrArg Sigma.fst hEq').symm
  have hlift_disj : ∀ (f : F), (liftSet f : Set (Finset V)).PairwiseDisjoint id :=
    fun f B₁ hB₁ B₂ hB₂ hne ↦ by
      obtain ⟨_, i₁, C₁, hC₁, rfl⟩ := hlift_cp f B₁ hB₁
      obtain ⟨_, i₂, C₂, hC₂, rfl⟩ := hlift_cp f B₂ hB₂
      exact Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
        obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hu₁
        obtain ⟨a₂, ha₂, hEq⟩ := Finset.mem_image.mp hu₂; cases hEq
        exact Finset.disjoint_left.mp ((f i₁).2.1 hC₁ hC₂ fun h ↦ hne (by rw [h])) ha₁ ha₂
  have hlift_sup : ∀ (f : F) (u : V), u ∈ (liftSet f).sup id ↔ u.2 ∈ (f u.1).1.sup id := by
    intro f ⟨i, a⟩; simp only [Finset.mem_sup, id_eq]; constructor
    · rintro ⟨B, hB, ha⟩; obtain ⟨_, _, C, hC, rfl⟩ := hlift_cp f B hB
      obtain ⟨_, hb, hEq⟩ := Finset.mem_image.mp ha; cases hEq; exact ⟨C, hC, hb⟩
    · rintro ⟨C, hC, ha⟩
      exact ⟨liftI i C, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hC⟩,
        Finset.mem_image_of_mem _ ha⟩
  have hlift_wt : ∀ f : F, (∏ i : ι, (-S i i) ^ (f i).1.card) =
      (-1 : ℝ) ^ (liftSet f).card * ∏ B ∈ liftSet f, pairBlockWeight K B := fun f ↦ by
    rw [Finset.card_biUnion (fun i₁ _ i₂ _ hne ↦ hlift_disj_i f i₁ i₂ hne),
      Finset.sum_congr rfl (fun i _ ↦ Finset.card_image_of_injective _
        (Finset.image_injective (hmkV_inj i))),
      Finset.prod_biUnion (fun i₁ _ i₂ _ hne ↦ hlift_disj_i f i₁ i₂ hne),
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_image fun _ _ _ _ h ↦ Finset.image_injective (hmkV_inj i) h]
    have hpair : ∀ C ∈ (f i).1, pairBlockWeight K (liftI i C) = S i i := fun C hC ↦ by
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp ((f i).2.2 C hC)
      rw [show liftI i {a, b} = {mkV i a, mkV i b} by simp [liftI],
        pairBlockWeight_pair (fun h ↦ hab (hmkV_inj i h)) rfl]
    rw [Finset.prod_congr rfl hpair, Finset.prod_const, ← mul_pow, neg_one_mul]
  have huncov_prod : ∀ (f : F) (ω : Ω), (∏ i : ι, (X i ω) ^ (k i - 2 * (f i).1.card)) =
      ∏ u ∈ uncov f, X u.1 ω := fun f ω ↦ by
    rw [← Finset.prod_fiberwise_of_maps_to (g := Sigma.fst) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_congr rfl (fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]), Finset.prod_const]
    have heq : (uncov f).filter (fun u : V ↦ u.1 = i) = liftI i (Finset.univ \ (f i).1.sup id) := by
      ext ⟨j, a⟩; simp only [Finset.mem_filter, uncov, Finset.mem_sdiff, Finset.mem_univ, true_and,
        hlift_sup, liftI, Finset.mem_image]
      exact ⟨fun ⟨ha, hj⟩ ↦ hj ▸ ⟨a, ha, rfl⟩, fun ⟨_, hb, hEq⟩ ↦ by cases hEq; exact ⟨hb, rfl⟩⟩
    rw [heq, Finset.card_image_of_injective _ (hmkV_inj i), Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin, card_sup_id_of_isPartialPairing (f i).2]
  have hexpand : ∀ ω : Ω, (∏ i : ι, (scaledHermite (k i) (S i i)).eval (X i ω)) =
      ∑ f : F, (∏ i : ι, (-S i i) ^ (f i).1.card) * (∏ u ∈ uncov f, X u.1 ω) := fun ω ↦ by
    simp_rw [eval_scaledHermite_eq_sum_partialPairing, Fintype.prod_sum, Finset.prod_mul_distrib,
      huncov_prod]
    convert rfl
  simp_rw [hexpand]
  rw [MeasureTheory.integral_finsetSum _ fun f _ ↦
    (integrable_prod_of_hasLaw_multivariateGaussian_zero hX (uncov f) Sigma.fst).const_mul _]
  simp_rw [integral_const_mul, integral_prod_of_hasLaw_multivariateGaussian_zero hX hS,
    integral_mul_of_hasLaw_multivariateGaussian_zero hX hS, hlift_wt, Finset.mul_sum]
  let LHS := Σ f : F, { R : Finpartition (uncov f) // R.IsPairing }
  let RHS := Σ Q : { Q : Finpartition (Finset.univ : Finset V) // Q.IsPairing },
    { L : Finset (Finset V) // L ⊆ selfLoopBlocks Q.1 }
  have hdisj_parts : ∀ (f : F) (R : Finpartition (uncov f)), Disjoint (liftSet f) R.parts :=
    fun f R ↦ Finset.disjoint_left.mpr fun B hBL hBR ↦ by
      obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr (R.ne_bot hBR)
      exact (Finset.mem_sdiff.mp (R.le hBR hu)).2 (Finset.mem_sup.mpr ⟨B, hBL, hu⟩)
  let toQ : LHS → { Q : Finpartition (Finset.univ : Finset V) // Q.IsPairing } := fun ⟨f, R⟩ ↦
    mkPairingPartition (liftSet f ∪ R.1.parts)
      ⟨fun B₁ hB₁ B₂ hB₂ hne ↦ by
        simp only [Finset.mem_coe, Finset.mem_union] at hB₁ hB₂
        rcases hB₁ with h1 | h1 <;> rcases hB₂ with h2 | h2
        · exact hlift_disj f h1 h2 hne
        · exact Finset.disjoint_left.mpr fun u hu1 hu2 ↦
            (Finset.mem_sdiff.mp (R.1.le h2 hu2)).2 (Finset.mem_sup.mpr ⟨B₁, h1, hu1⟩)
        · exact Finset.disjoint_left.mpr fun u hu1 hu2 ↦
            (Finset.mem_sdiff.mp (R.1.le h1 hu1)).2 (Finset.mem_sup.mpr ⟨B₂, h2, hu2⟩)
        · exact Finset.supIndep_iff_pairwiseDisjoint.mp R.1.supIndep h1 h2 hne,
       fun B hB ↦ (Finset.mem_union.mp hB).elim (fun h ↦ (hlift_cp f B h).1)
        (fun h ↦ Finpartition.isPairing_iff.mp R.2 B h)⟩
      (by rw [Finset.sup_union, R.1.sup_parts]; ext u; simp [uncov])
  let projB : ∀ i : ι, Finset V → Finset (Fin (k i)) :=
    fun i B ↦ Finset.univ.filter fun a : Fin (k i) ↦ mkV i a ∈ B
  have hlift_proj : ∀ {i : ι} {B : Finset V}, (∀ u ∈ B, u.1 = i) → liftI i (projB i B) = B := by
    intro i B hall; ext ⟨j, a⟩
    simp only [liftI, projB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hb, hEq⟩ ↦ by cases hEq; exact hb,
      fun h ↦ by have hj := hall ⟨j, a⟩ h; subst hj; exact ⟨a, h, rfl⟩⟩
  let fromL : ∀ {Q : Finpartition (Finset.univ : Finset V)}, Q.IsPairing →
      ∀ L, L ⊆ selfLoopBlocks Q → F := fun {Q} hQ L hL i ↦
    ⟨(L.filter fun B ↦ ∀ u ∈ B, u.1 = i).image (projB i),
      ⟨fun C₁ hC₁ C₂ hC₂ hne ↦ by
        obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hC₁
        obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hC₂
        exact Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ Finset.disjoint_left.mp
          (Finset.supIndep_iff_pairwiseDisjoint.mp Q.supIndep
            (Finset.mem_filter.mp (hL (Finset.mem_filter.mp hB₁).1)).1
            (Finset.mem_filter.mp (hL (Finset.mem_filter.mp hB₂).1)).1
            fun h ↦ hne (by rw [h])) (Finset.mem_filter.mp ha₁).2 (Finset.mem_filter.mp ha₂).2,
       fun C hC ↦ by
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
        rw [← Finset.card_image_of_injective _ (hmkV_inj i)]
        change (liftI i (projB i B)).card = 2
        rw [hlift_proj (Finset.mem_filter.mp hB).2]
        exact Finpartition.isPairing_iff.mp hQ B
          (Finset.mem_filter.mp (hL (Finset.mem_filter.mp hB).1)).1⟩⟩
  have hlift_fromL : ∀ {Q : Finpartition (Finset.univ : Finset V)} (hQ : Q.IsPairing)
      (L : Finset (Finset V)) (hL : L ⊆ selfLoopBlocks Q), liftSet (fromL hQ L hL) = L := by
    intro Q hQ L hL; ext B
    simp only [liftSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, fromL]
    exact ⟨fun ⟨_, _, ⟨B₀, hB₀, hEq₁⟩, hEq₂⟩ ↦ by
        rw [← hEq₂, ← hEq₁, hlift_proj (Finset.mem_filter.mp hB₀).2]
        exact (Finset.mem_filter.mp hB₀).1,
      fun hB ↦ by
        obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr
          (Q.ne_bot (Finset.mem_filter.mp (hL hB)).1)
        have hall : ∀ v ∈ B, v.1 = u₀.1 := fun v hv ↦ (Finset.mem_filter.mp (hL hB)).2 v hv u₀ hu₀
        exact ⟨u₀.1, projB u₀.1 B, ⟨B, Finset.mem_filter.mpr ⟨hB, hall⟩, rfl⟩, hlift_proj hall⟩⟩
  let toRHS : LHS → RHS := fun x ↦
    ⟨toQ x, ⟨liftSet x.1, fun B hB ↦ Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hB,
      fun u hu v hv ↦ by
        obtain ⟨_, _, _, _, rfl⟩ := hlift_cp x.1 B hB
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hv; rfl⟩⟩⟩
  let fromRHS : RHS → LHS := fun ⟨⟨Q, hQ⟩, ⟨L, hL⟩⟩ ↦
    ⟨fromL hQ L hL, mkPairingPartition (Q.parts \ L)
      ⟨Finset.supIndep_iff_pairwiseDisjoint.mp (Q.supIndep.subset Finset.sdiff_subset),
       fun B hB ↦ Finpartition.isPairing_iff.mp hQ B (Finset.mem_sdiff.mp hB).1⟩
      (by
        dsimp only [uncov]
        rw [hlift_fromL hQ L hL]; ext u
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_sup, id_eq]
        exact ⟨fun ⟨B, hBs, hu⟩ ⟨C, hCL, huC⟩ ↦ hBs.2
            (Q.eq_of_mem_parts hBs.1 (Finset.mem_filter.mp (hL hCL)).1 hu huC ▸ hCL),
          fun hnot ↦ by
            obtain ⟨B, hBQ, huB⟩ := Finset.mem_sup.mp (Q.sup_parts.symm ▸ Finset.mem_univ u)
            exact ⟨B, ⟨hBQ, fun hBL ↦ hnot ⟨B, hBL, huB⟩⟩, huB⟩⟩)⟩
  let eqv : LHS ≃ RHS :=
    { toFun := toRHS, invFun := fromRHS
      left_inv := fun ⟨f, ⟨R, hR⟩⟩ ↦ by
        have hf : fromL (toQ ⟨f, ⟨R, hR⟩⟩).2 (liftSet f) (toRHS ⟨f, ⟨R, hR⟩⟩).2.2 = f := by
          funext i; apply Subtype.ext; ext C
          simp only [fromL, Finset.mem_image, Finset.mem_filter]
          exact ⟨fun ⟨B, ⟨hBL, hall⟩, hEq⟩ ↦ by
              obtain ⟨_, j, C₀, hC₀, rfl⟩ := hlift_cp f B hBL
              obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [(f j).2.2 C₀ hC₀]; omega)
              have hj : j = i := hall (mkV j a) (Finset.mem_image_of_mem _ ha)
              subst hj; convert hC₀ using 1; rw [← hEq]; ext b
              simp only [projB, liftI, mkV, Finset.mem_filter, Finset.mem_univ, Finset.mem_image,
                true_and]
              exact ⟨fun ⟨a, ha', h⟩ ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2 ▸ ha',
                fun hb ↦ ⟨b, hb, rfl⟩⟩,
            fun hC ↦ ⟨liftI i C, ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
              Finset.mem_image_of_mem _ hC⟩, fun u hu ↦ by
                obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hu; rfl⟩,
              by
                ext b
                simp only [projB, liftI, mkV, Finset.mem_filter, Finset.mem_univ, Finset.mem_image,
                  true_and]
                exact ⟨fun ⟨a, ha', h⟩ ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2 ▸ ha',
                  fun hb ↦ ⟨b, hb, rfl⟩⟩⟩⟩
        exact Sigma.ext hf (finpartition_subtype_heq (congrArg uncov hf)
          (Finset.union_sdiff_cancel_left (hdisj_parts f R)))
      right_inv := fun ⟨⟨Q, hQ⟩, ⟨L, hL⟩⟩ ↦ by
        have hQeq : (toQ (fromRHS ⟨⟨Q, hQ⟩, ⟨L, hL⟩⟩)).1 = Q := Finpartition.ext <| by
          change liftSet (fromL hQ L hL) ∪ (Q.parts \ L) = Q.parts
          rw [hlift_fromL hQ L hL,
            Finset.union_sdiff_of_subset fun B hB ↦ (Finset.mem_filter.mp (hL hB)).1]
        exact Sigma.ext (Subtype.ext hQeq)
          ((Subtype.heq_iff_coe_eq fun _ ↦ by rw [hQeq]).mpr (hlift_fromL hQ L hL)) }
  have hsumLHS : (∑ f : F, ∑ R ∈ Finset.univ.filter (fun R : Finpartition (uncov f) ↦ R.IsPairing),
        (-1 : ℝ) ^ (liftSet f).card * (∏ B ∈ liftSet f, pairBlockWeight K B) *
          ∏ B ∈ R.parts, pairBlockWeight K B) =
      ∑ x : LHS, (-1 : ℝ) ^ (liftSet x.1).card * ∏ B ∈ (toQ x).1.parts, pairBlockWeight K B := by
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.sum_subtype (Finset.univ.filter fun R : Finpartition (uncov f) ↦ R.IsPairing)
      (p := fun R : Finpartition (uncov f) ↦ R.IsPairing)
      (fun _ ↦ by simp) (fun R ↦ (-1 : ℝ) ^ (liftSet f).card *
        (∏ B ∈ liftSet f, pairBlockWeight K B) * ∏ B ∈ R.parts, pairBlockWeight K B)]
    exact Finset.sum_congr rfl fun R _ ↦ by
      rw [mul_assoc, ← Finset.prod_union (hdisj_parts f R.1)]; rfl
  have hsumRHS : (∑ x : LHS, (-1 : ℝ) ^ (liftSet x.1).card *
        ∏ B ∈ (toQ x).1.parts, pairBlockWeight K B) =
      ∑ Q : { Q : Finpartition (Finset.univ : Finset V) // Q.IsPairing },
        (∑ L ∈ (selfLoopBlocks Q.1).powerset, (-1 : ℝ) ^ L.card) *
          ∏ B ∈ Q.1.parts, pairBlockWeight K B := by
    rw [Fintype.sum_equiv eqv
        (fun x : LHS ↦ (-1 : ℝ) ^ (liftSet x.1).card * ∏ B ∈ (toQ x).1.parts, pairBlockWeight K B)
        (fun y : RHS ↦ (-1 : ℝ) ^ y.2.1.card * ∏ B ∈ y.1.1.parts, pairBlockWeight K B)
        (fun _ ↦ rfl),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [Finset.sum_mul]
    exact (Finset.sum_subtype (selfLoopBlocks Q.1).powerset (fun _ ↦ Finset.mem_powerset)
      (fun L ↦ (-1 : ℝ) ^ L.card * ∏ B ∈ Q.1.parts, pairBlockWeight K B)).symm
  rw [hsumLHS, hsumRHS]
  simp_rw [sum_powerset_neg_one_pow, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_subtype (Finset.univ.filter fun Q : Finpartition (Finset.univ : Finset V) ↦
      Q.IsPairing) (fun _ ↦ by simp)
      (fun Q ↦ if selfLoopBlocks Q = ∅ then ∏ B ∈ Q.parts, pairBlockWeight K B else 0),
    Finset.sum_filter]
  conv_rhs => rw [looplessVertexPairings, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  by_cases hQ : Q.IsPairing
  · simp only [hQ, true_and, ↓reduceIte, selfLoopBlocks_eq_empty_iff hQ]; rfl
  · simp [hQ]

/-- Lemma `lemma:expectation` (`multi_indices_QFT.tex`, `L1888–1896`): for centered jointly
Gaussian random variables `X, Y` with covariance matrix `S : Matrix (Fin 2) (Fin 2) ℝ`
(`S.PosSemidef`), `\mathbb{E}[H_n(X; S_{00}) H_m(Y; S_{11})] = \delta_n^m n! (S_{01})^n`. -/
theorem lemma_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hXY : HasLaw (fun ω ↦ WithLp.toLp 2 ![X ω, Y ω]) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (n m : ℕ) :
    ∫ ω, (scaledHermite n (S 0 0)).eval (X ω) * (scaledHermite m (S 1 1)).eval (Y ω) ∂P =
      if n = m then (n.factorial : ℝ) * (S 0 1) ^ n else 0 := by
  let k2 : Fin 2 → ℕ := fun i ↦ if i = 0 then n else m
  have hlaw : HasLaw (fun ω ↦ WithLp.toLp 2 fun i : Fin 2 ↦ (![X, Y] i) ω)
      (multivariateGaussian 0 S) P := by
    convert hXY using 2; exact PiLp.ext fun i ↦ by fin_cases i <;> rfl
  have hwick := wick_prod_scaledHermite hlaw hS k2
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, k2, ↓reduceIte,
    Fin.one_eq_zero_iff, Nat.succ_ne_self] at hwick
  rw [hwick]
  let V := Σ i : Fin 2, Fin (k2 i)
  change (∑ Q ∈ looplessVertexPairings k2,
    ∏ B ∈ Q.parts, pairBlockWeight (fun u v : V ↦ S u.1 v.1) B) = _
  have hSsym : S 0 1 = S 1 0 := by
    have := congrFun (congrFun hS.isHermitian 1) 0; simpa using this
  let mk0 : Fin n → V := fun a ↦ ⟨0, a⟩
  let mk1 : Fin m → V := fun b ↦ ⟨1, b⟩
  have hmk0 : Function.Injective mk0 := fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have hmk1 : Function.Injective mk1 := fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have h01 : ∀ a b, mk0 a ≠ mk1 b := fun _ _ h ↦ Fin.zero_ne_one (congrArg Sigma.fst h)
  have hVc : ∀ u : V, (∃ a, u = mk0 a) ∨ (∃ b, u = mk1 b) := fun ⟨i, c⟩ ↦ by
    match i with | ⟨0, _⟩ => exact Or.inl ⟨c, rfl⟩ | ⟨1, _⟩ => exact Or.inr ⟨c, rfl⟩
  have hpair_inj : ∀ e : Fin n ≃ Fin m,
      Function.Injective fun a : Fin n ↦ ({mk0 a, mk1 (e a)} : Finset V) := fun e a₁ a₂ h ↦ by
    dsimp only at h
    have hmem : mk0 a₁ ∈ ({mk0 a₂, mk1 (e a₂)} : Finset V) := by rw [← h]; simp
    exact (Finset.mem_insert.mp hmem).elim (fun h' ↦ hmk0 h') fun h' ↦
      absurd (Finset.mem_singleton.mp h') (h01 a₁ (e a₂))
  let ofEquiv : (Fin n ≃ Fin m) → { Q // Q ∈ looplessVertexPairings k2 } := fun e ↦
    ⟨(mkPairingPartition (Finset.univ.image fun a : Fin n ↦ ({mk0 a, mk1 (e a)} : Finset V))
      ⟨fun B₁ hB₁ B₂ hB₂ hne ↦ by
        obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hB₁
        obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp hB₂
        have ha : a₁ ≠ a₂ := fun h ↦ hne (by rw [h])
        exact Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
          simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
          rcases hu₁ with rfl | rfl <;> rcases hu₂ with h | h
          · exact ha (hmk0 h)
          · exact h01 a₁ (e a₂) h
          · exact h01 a₂ (e a₁) h.symm
          · exact ha (e.injective (hmk1 h)),
       fun B hB ↦ by obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hB; exact Finset.card_pair (h01 _ _)⟩
      (by
        ext u; simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ, true_and,
          iff_true]
        rcases hVc u with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact ⟨{mk0 a, mk1 (e a)}, ⟨a, rfl⟩, by simp⟩
        · exact ⟨{mk0 (e.symm b), mk1 b}, ⟨e.symm b, by rw [e.apply_symm_apply]⟩, by simp⟩)).1,
     mem_looplessVertexPairings.mpr ⟨(mkPairingPartition _ _ _).2, fun B hB u hu v hv huv ↦ by
       obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hB
       simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
       rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
       · exact absurd rfl huv
       · exact Fin.zero_ne_one
       · exact Fin.zero_ne_one.symm
       · exact absurd rfl huv⟩⟩
  have hbi : ∀ Q : { Q // Q ∈ looplessVertexPairings k2 }, ∃ e : Fin n ≃ Fin m, ofEquiv e = Q := by
    rintro ⟨Q, hQ⟩; obtain ⟨hPair, hLoop⟩ := mem_looplessVertexPairings.mp hQ
    have hP0 : ∀ a : Fin n, ∃! b : Fin m, ({mk0 a, mk1 b} : Finset V) ∈ Q.parts := fun a ↦ by
      obtain ⟨y, hy, huniq⟩ := hPair.existsUnique_partner (Finset.mem_univ (mk0 a))
      rcases hVc y with ⟨a', rfl⟩ | ⟨b, rfl⟩
      · exact absurd rfl (hLoop _ hy.2 (mk0 a) (by simp) (mk0 a') (by simp)
          (Finset.mem_erase.mp hy.1).1.symm)
      · exact ⟨b, hy.2, fun b' hb' ↦ hmk1 (huniq (mk1 b')
          ⟨Finset.mem_erase.mpr ⟨(h01 a b').symm, Finset.mem_univ _⟩, hb'⟩)⟩
    have hP1 : ∀ b : Fin m, ∃! a : Fin n, ({mk0 a, mk1 b} : Finset V) ∈ Q.parts := fun b ↦ by
      obtain ⟨x, hx, huniq⟩ := hPair.existsUnique_partner (Finset.mem_univ (mk1 b))
      rcases hVc x with ⟨a, rfl⟩ | ⟨b', rfl⟩
      · exact ⟨a, by simpa [Finset.pair_comm] using hx.2, fun a' ha' ↦ hmk0 (huniq (mk0 a')
          ⟨Finset.mem_erase.mpr ⟨h01 a' b, Finset.mem_univ _⟩,
            by simpa [Finset.pair_comm] using ha'⟩)⟩
      · exact absurd rfl (hLoop _ hx.2 (mk1 b) (by simp) (mk1 b') (by simp)
          (Finset.mem_erase.mp hx.1).1.symm)
    let e : Fin n ≃ Fin m :=
      { toFun := fun a ↦ (hP0 a).choose, invFun := fun b ↦ (hP1 b).choose
        left_inv := fun a ↦ (hP1 _).unique (hP1 _).choose_spec.1 (hP0 a).choose_spec.1
        right_inv := fun b ↦ (hP0 _).unique (hP0 _).choose_spec.1 (hP1 b).choose_spec.1 }
    refine ⟨e, Subtype.ext <| Finpartition.ext ?_⟩
    ext B; simp only [ofEquiv, mkPairingPartition, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨a, hEq⟩ ↦ hEq ▸ (hP0 a).choose_spec.1, fun hB ↦ ?_⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finpartition.isPairing_iff.mp hPair B hB)
    have hfst := hLoop {u, v} hB u (by simp) v (by simp) huv
    rcases hVc u with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rcases hVc v with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · exact absurd rfl hfst
    · exact ⟨a, by rw [show e a = b' from ((hP0 a).unique hB (hP0 a).choose_spec.1).symm]⟩
    · exact ⟨a', by rw [show e a' = b from ((hP0 a').unique
        (by simpa [Finset.pair_comm] using hB) (hP0 a').choose_spec.1).symm, Finset.pair_comm]⟩
    · exact absurd rfl hfst
  have hofEquiv_inj : Function.Injective ofEquiv := fun e₁ e₂ hEq ↦ Equiv.ext fun a ↦ by
    have hmem : ({mk0 a, mk1 (e₁ a)} : Finset V) ∈ (ofEquiv e₂).1.parts := by
      rw [← hEq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hmem
    have h0 : mk0 b ∈ ({mk0 a, mk1 (e₁ a)} : Finset V) := by rw [← hb]; simp
    have hba : b = a := (Finset.mem_insert.mp h0).elim (fun h ↦ hmk0 h) fun h ↦
      absurd (Finset.mem_singleton.mp h) (h01 b (e₁ a))
    subst hba
    have h1 : mk1 (e₂ b) ∈ ({mk0 b, mk1 (e₁ b)} : Finset V) := by rw [← hb]; simp
    exact ((Finset.mem_insert.mp h1).elim (fun h ↦ absurd h.symm (h01 b (e₂ b)))
      fun h ↦ hmk1 (Finset.mem_singleton.mp h)).symm
  let eqv := Equiv.ofBijective ofEquiv ⟨hofEquiv_inj, hbi⟩
  rw [← Finset.sum_coe_sort (looplessVertexPairings k2),
    ← Fintype.sum_equiv eqv (fun _ ↦ (S 0 1) ^ n) _ (fun e ↦ by
      have hB : ∀ B ∈ (ofEquiv e).1.parts, pairBlockWeight (fun u v : V ↦ S u.1 v.1) B = S 0 1 :=
        fun B hB ↦ by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hB
          exact pairBlockWeight_pair (h01 a (e a)) hSsym
      rw [show (eqv e).1 = (ofEquiv e).1 from rfl, Finset.prod_congr rfl hB, Finset.prod_const]
      change _ = (S 0 1) ^ (Finset.univ.image fun a : Fin n ↦ ({mk0 a, mk1 (e a)} : Finset V)).card
      rw [Finset.card_image_of_injective _ (hpair_inj e), Finset.card_univ, Fintype.card_fin])]
  split_ifs with hnm
  · subst hnm
    rw [Finset.sum_const, Finset.card_univ]
    change Fintype.card (Equiv.Perm (Fin n)) • (S 0 1) ^ n = (n.factorial : ℝ) * (S 0 1) ^ n
    rw [Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · exact Finset.sum_eq_zero fun e _ ↦ absurd (by simpa using Fintype.card_congr e) hnm

/-- Covariance-integral form of `lemma:expectation` (`L1893`):
`\mathbb{E}[H_n(X; S_{00}) H_m(Y; S_{11})] = \delta_n^m n! (\mathbb{E}[X Y])^n`. -/
theorem lemma_expectation_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hXY : HasLaw (fun ω ↦ WithLp.toLp 2 ![X ω, Y ω]) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (n m : ℕ) :
    ∫ ω, (scaledHermite n (S 0 0)).eval (X ω) * (scaledHermite m (S 1 1)).eval (Y ω) ∂P =
      if n = m then (n.factorial : ℝ) * (∫ ω, X ω * Y ω ∂P) ^ n else 0 := by
  have hlaw : HasLaw (fun ω ↦ WithLp.toLp 2 fun i : Fin 2 ↦ (![X, Y] i) ω)
      (multivariateGaussian 0 S) P := by
    convert hXY using 2; exact PiLp.ext fun i ↦ by fin_cases i <;> rfl
  have hcov : ∫ ω, X ω * Y ω ∂P = S 0 1 := by
    simpa using integral_mul_of_hasLaw_multivariateGaussian_zero hlaw hS 0 1
  rw [hcov]; exact lemma_expectation hXY hS n m

end

end Papers.arxiv_2501_08151
