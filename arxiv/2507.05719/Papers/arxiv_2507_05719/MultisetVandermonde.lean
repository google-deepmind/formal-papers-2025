module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bart Jacobs, "Discrete Boltzmann distributions via multisets and their coefficients",
arXiv:2507.05719 (2025), https://arxiv.org/abs/2507.05719. Original paper copyright (c) 2025
Bart Jacobs, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2507_05719.BoltzmannDist
public import Papers.arxiv_2507_05719.Multichoose

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Pointwise Multiset Coefficients, Multivariate Vandermonde Identities, and Draw PMFs

This module formalizes the pointwise multiset binomial, multichoose, and $N$-nomial coefficients,
proves their multivariate Vandermonde summation identities, and constructs the multivariate
hypergeometric, Pólya, and nomial probability mass functions on `Sym X K` from Subsection 8.3 of
Bart Jacobs (`arXiv:2507.05719`).

## Main declarations

* `Papers.arxiv_2507_05719.multisetChoose`, `Papers.arxiv_2507_05719.multisetMultichoose`,
  `Papers.arxiv_2507_05719.multisetNomial`: Pointwise multiset binomial, multichoose, and
  $N$-nomial coefficients over a finite type `X`.
* `Papers.arxiv_2507_05719.sum_multisetChoose_eq_choose`,
  `Papers.arxiv_2507_05719.sum_multisetMultichoose_eq_multichoose`,
  `Papers.arxiv_2507_05719.sum_multisetNomial_eq_nnomial`: Multivariate Vandermonde identities.
* `Papers.arxiv_2507_05719.hypergeometricPMF`, `Papers.arxiv_2507_05719.polyaPMF`,
  `Papers.arxiv_2507_05719.nomialPMF`, `Papers.arxiv_2507_05719.nomialCardPMF`: Multivariate
  hypergeometric, Pólya, and nomial probability mass functions, together with support
  characterizations.

## Source correspondence

Formalizes the multiset coefficient definitions, Vandermonde identities, and draw distributions
of Subsection 8.3 of Bart Jacobs, *"Discrete Boltzmann distributions
via multisets and their coefficients"*, `arXiv:2507.05719` (`boltzmann-coefficients.tex`):

* Pointwise multiset coefficients:
  `Papers.arxiv_2507_05719.multisetChoose`, `Papers.arxiv_2507_05719.multisetMultichoose`,
  `Papers.arxiv_2507_05719.multisetNomial`.
* Multivariate Vandermonde identities (`\label{VDMEqns}` and the $N$-nomial display):
  `Papers.arxiv_2507_05719.sum_multisetChoose_eq_choose`,
  `Papers.arxiv_2507_05719.sum_multisetMultichoose_eq_multichoose`,
  `Papers.arxiv_2507_05719.sum_multisetNomial_eq_nnomial`.
* Multivariate draw distributions:
  `Papers.arxiv_2507_05719.hypergeometricPMF`, `Papers.arxiv_2507_05719.polyaPMF`,
  `Papers.arxiv_2507_05719.nomialPMF`, `Papers.arxiv_2507_05719.nomialCardPMF`.

## Formalization Notes

* Subsection `\label{NomialDstSubsec}` assumes `\one \le \psi` when defining the multichoose
  multiset coefficient and `\polya[K](\psi)`, whereas `sum_multisetMultichoose_eq_multichoose`
  holds unconditionally for all `ψ : Sym X L` and `polyaPMF` only requires `1 ≤ L`.
* In the $N$-nomial Vandermonde display, the text introduces `ψ ∈ \natMlt[K](X)` and writes
  `C_N(K, i)` before switching to `ψ ∈ \natMlt[L](X)` and `C_N(L, i)` in `\label{NomialDstEqn}`.
-/

public section

namespace Papers.arxiv_2507_05719

open scoped ENNReal

/-! ### Pointwise multiset coefficients -/

/-- Pointwise multiset binomial coefficient `∏ x : X, (ψ.val.count x).choose (φ.val.count x)`. -/
def multisetChoose {X : Type*} [Fintype X] [DecidableEq X] {L K : ℕ}
    (ψ : Sym X L) (φ : Sym X K) : ℕ :=
  ∏ x : X, (ψ.val.count x).choose (φ.val.count x)

/-- Definitional unfolding of `multisetChoose`. -/
theorem multisetChoose_def {X : Type*} [Fintype X] [DecidableEq X] {L K : ℕ}
    (ψ : Sym X L) (φ : Sym X K) :
    multisetChoose ψ φ = ∏ x : X, (ψ.val.count x).choose (φ.val.count x) := by
  rfl

/-- Pointwise multiset multichoose coefficient
`∏ x : X, Nat.multichoose (ψ.val.count x) (φ.val.count x)`. -/
def multisetMultichoose {X : Type*} [Fintype X] [DecidableEq X] {L K : ℕ}
    (ψ : Sym X L) (φ : Sym X K) : ℕ :=
  ∏ x : X, Nat.multichoose (ψ.val.count x) (φ.val.count x)

/-- Definitional unfolding of `multisetMultichoose`. -/
theorem multisetMultichoose_def {X : Type*} [Fintype X] [DecidableEq X] {L K : ℕ}
    (ψ : Sym X L) (φ : Sym X K) :
    multisetMultichoose ψ φ = ∏ x : X, Nat.multichoose (ψ.val.count x) (φ.val.count x) := by
  rfl

/-- Pointwise multiset $N$-nomial coefficient
`∏ x : X, nnomial N (ψ.val.count x) (φ.val.count x)`. -/
def multisetNomial {X : Type*} [Fintype X] [DecidableEq X] (N : ℕ) {L i : ℕ}
    (ψ : Sym X L) (φ : Sym X i) : ℕ :=
  ∏ x : X, nnomial N (ψ.val.count x) (φ.val.count x)

/-- Definitional unfolding of `multisetNomial`. -/
theorem multisetNomial_def {X : Type*} [Fintype X] [DecidableEq X] (N : ℕ) {L i : ℕ}
    (ψ : Sym X L) (φ : Sym X i) :
    multisetNomial N ψ φ = ∏ x : X, nnomial N (ψ.val.count x) (φ.val.count x) := by
  rfl

/-- `multisetChoose ψ φ` vanishes whenever `¬ φ.val ≤ ψ.val`. -/
theorem multisetChoose_eq_zero_of_not_le {X : Type*} [Fintype X] [DecidableEq X] {L K : ℕ}
    {ψ : Sym X L} {φ : Sym X K} (h : ¬ φ.val ≤ ψ.val) :
    multisetChoose ψ φ = 0 := by
  rw [Multiset.le_iff_count] at h
  push Not at h
  obtain ⟨x, hx⟩ := h
  rw [multisetChoose_def]
  exact Finset.prod_eq_zero (Finset.mem_univ x) (Nat.choose_eq_zero_of_lt hx)

/-- `multisetChoose ψ φ` is strictly positive whenever `φ.val ≤ ψ.val`. -/
theorem multisetChoose_pos {X : Type*} [Fintype X] [DecidableEq X] {L K : ℕ}
    {ψ : Sym X L} {φ : Sym X K} (h : φ.val ≤ ψ.val) :
    0 < multisetChoose ψ φ := by
  rw [multisetChoose_def]
  exact Finset.prod_pos fun x _ ↦ Nat.choose_pos (Multiset.le_iff_count.mp h x)

/-- For `1 ≤ N`, `multisetNomial N ψ φ` vanishes whenever `¬ φ.val ≤ (N - 1) • ψ.val`. -/
theorem multisetNomial_eq_zero_of_not_le {X : Type*} [Fintype X] [DecidableEq X] {N L i : ℕ}
    (hN : 1 ≤ N) {ψ : Sym X L} {φ : Sym X i} (h : ¬ φ.val ≤ (N - 1) • ψ.val) :
    multisetNomial N ψ φ = 0 := by
  rw [Multiset.le_iff_count] at h
  push Not at h
  obtain ⟨x, hx⟩ := h
  rw [Multiset.count_nsmul] at hx
  rw [multisetNomial_def]
  exact Finset.prod_eq_zero (Finset.mem_univ x) (nnomial_eq_zero_of_gt hN hx)

/-- For `1 ≤ N`, `multisetNomial N ψ φ` is strictly positive whenever `φ.val ≤ (N - 1) • ψ.val`. -/
theorem multisetNomial_pos {X : Type*} [Fintype X] [DecidableEq X] {N L i : ℕ}
    (hN : 1 ≤ N) {ψ : Sym X L} {φ : Sym X i} (h : φ.val ≤ (N - 1) • ψ.val) :
    0 < multisetNomial N ψ φ := by
  rw [multisetNomial_def]
  refine Finset.prod_pos fun x _ ↦ nnomial_pos hN ?_
  have hx := Multiset.le_iff_count.mp h x
  rwa [Multiset.count_nsmul] at hx

/-- Binary (`N = 2`) specialization of `multisetNomial` to `multisetChoose`. -/
theorem multisetNomial_two {X : Type*} [Fintype X] [DecidableEq X] {L K : ℕ}
    (ψ : Sym X L) (φ : Sym X K) :
    multisetNomial 2 ψ φ = multisetChoose ψ φ := by
  rw [multisetNomial_def, multisetChoose_def]
  refine Finset.prod_congr rfl fun x _ ↦ nnomial_two_left _ _

/-! ### Multivariate Vandermonde identities -/

/-- Binary Vandermonde convolution for `Nat.multichoose`. -/
theorem multichoose_add_eq_sum_antidiagonal (a b k : ℕ) :
    Nat.multichoose (a + b) k =
      ∑ p ∈ Finset.antidiagonal k, Nat.multichoose a p.1 * Nat.multichoose b p.2 := by
  induction a generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.zero_add, Finset.Nat.sum_antidiagonal_succ]
      simp [Nat.multichoose_zero_succ]
  | succ a iha =>
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp only [Nat.multichoose_zero_right, Nat.one_mul, Nat.multichoose_succ_succ,
        Nat.add_mul, Finset.sum_add_distrib]
      have hleft :
          Nat.multichoose b (k + 1) +
              ∑ p ∈ Finset.antidiagonal k,
                Nat.multichoose a (p.1 + 1) * Nat.multichoose b p.2 =
            Nat.multichoose (a + b) (k + 1) := by
        rw [iha (k + 1), Finset.Nat.sum_antidiagonal_succ]
        simp only [Nat.multichoose_zero_right, Nat.one_mul]
      have hadd : a + 1 + b = (a + b) + 1 := by omega
      rw [hadd, Nat.multichoose_succ_succ, ← hadd, ← ihk]
      linarith

/-- Generic multivariate Vandermonde identity over `Finset.piAntidiag s k` for any binary
convolution family `f : ℕ → ℕ → ℕ`. -/
theorem sum_piAntidiag_prod_eq {X : Type*} [DecidableEq X] (f : ℕ → ℕ → ℕ)
    (hf0 : ∀ k, f 0 k = if k = 0 then 1 else 0)
    (hfadd : ∀ a b k, f (a + b) k = ∑ p ∈ Finset.antidiagonal k, f a p.1 * f b p.2)
    (s : Finset X) (g : X → ℕ) (k : ℕ) :
    ∑ χ ∈ Finset.piAntidiag s k, ∏ x ∈ s, f (g x) (χ x) = f (∑ x ∈ s, g x) k := by
  induction s using Finset.cons_induction generalizing k with
  | empty =>
    rw [Finset.piAntidiag_empty, Finset.sum_empty, hf0 k]
    split_ifs <;> simp
  | cons a s ha ih =>
    rw [Finset.piAntidiag_cons ha k, Finset.sum_disjiUnion, Finset.sum_cons, hfadd]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_map]
    have hterm :
        ∀ χ ∈ s.piAntidiag p.2,
          ∏ x ∈ Finset.cons a s ha, f (g x) (addRightEmbedding
              (fun t ↦ if t = a then p.1 else 0) χ x) =
            f (g a) p.1 * ∏ x ∈ s, f (g x) (χ x) := by
      intro χ hχ
      rw [Finset.mem_piAntidiag] at hχ
      have hχa : χ a = 0 := by
        by_contra hne
        exact ha (hχ.2 a hne)
      rw [Finset.prod_cons, addRightEmbedding_apply, Pi.add_apply, ite_eq_left rfl, hχa,
        Nat.zero_add]
      congr 1
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hne : x ≠ a := fun h ↦ ha (h ▸ hx)
      rw [Pi.add_apply, ite_eq_right hne, Nat.add_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih p.2]

/-- Re-indexing a sum over `Sym X k` along multiplicity profiles in `Finset.piAntidiag`. -/
theorem sum_sym_eq_sum_piAntidiag {X : Type*} [Fintype X] [DecidableEq X] (k : ℕ)
    (F : (X → ℕ) → ℕ) :
    ∑ φ : Sym X k, F (fun x ↦ φ.val.count x) =
      ∑ χ ∈ Finset.piAntidiag (Finset.univ : Finset X) k, F χ := by
  rw [← Finset.sym_univ k, ← Finset.map_sym_eq_piAntidiag Finset.univ k, Finset.sum_map]
  rfl

/-- Multivariate Vandermonde identity for `multisetChoose`. -/
theorem sum_multisetChoose_eq_choose {X : Type*} [Fintype X] [DecidableEq X] {L : ℕ}
    (ψ : Sym X L) (K : ℕ) :
    ∑ φ ∈ Finset.univ.filter (fun φ : Sym X K ↦ φ.val ≤ ψ.val), multisetChoose ψ φ =
      L.choose K := by
  have huniv :
      ∑ φ ∈ Finset.univ.filter (fun φ : Sym X K ↦ φ.val ≤ ψ.val), multisetChoose ψ φ =
        ∑ φ : Sym X K, multisetChoose ψ φ := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun φ _ hφ ↦ ?_
    rw [Finset.mem_filter] at hφ
    exact multisetChoose_eq_zero_of_not_le fun hle ↦ hφ ⟨Finset.mem_univ φ, hle⟩
  rw [huniv]
  simp_rw [multisetChoose_def]
  rw [sum_sym_eq_sum_piAntidiag K (fun χ ↦ ∏ x : X, (ψ.val.count x).choose (χ x)),
    sum_piAntidiag_prod_eq Nat.choose (fun k ↦ by cases k <;> simp) Nat.add_choose_eq,
    sum_count_eq_size]

/-- Multivariate Vandermonde identity for `multisetMultichoose`. -/
theorem sum_multisetMultichoose_eq_multichoose {X : Type*} [Fintype X] [DecidableEq X] {L : ℕ}
    (ψ : Sym X L) (K : ℕ) :
    ∑ φ : Sym X K, multisetMultichoose ψ φ = Nat.multichoose L K := by
  simp_rw [multisetMultichoose_def]
  rw [sum_sym_eq_sum_piAntidiag K (fun χ ↦ ∏ x : X, Nat.multichoose (ψ.val.count x) (χ x)),
    sum_piAntidiag_prod_eq Nat.multichoose (fun k ↦ by cases k <;> simp)
      multichoose_add_eq_sum_antidiagonal,
    sum_count_eq_size]

/-- Multivariate Vandermonde identity for `multisetNomial`. -/
theorem sum_multisetNomial_eq_nnomial {X : Type*} [Fintype X] [DecidableEq X] {N L : ℕ}
    (hN : 1 ≤ N) (ψ : Sym X L) (i : ℕ) :
    ∑ φ ∈ Finset.univ.filter (fun φ : Sym X i ↦ φ.val ≤ (N - 1) • ψ.val),
        multisetNomial N ψ φ = nnomial N L i := by
  have huniv :
      ∑ φ ∈ Finset.univ.filter (fun φ : Sym X i ↦ φ.val ≤ (N - 1) • ψ.val),
          multisetNomial N ψ φ =
        ∑ φ : Sym X i, multisetNomial N ψ φ := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun φ _ hφ ↦ ?_
    rw [Finset.mem_filter] at hφ
    exact multisetNomial_eq_zero_of_not_le hN fun hle ↦ hφ ⟨Finset.mem_univ φ, hle⟩
  rw [huniv]
  simp_rw [multisetNomial_def]
  rw [sum_sym_eq_sum_piAntidiag i (fun χ ↦ ∏ x : X, nnomial N (ψ.val.count x) (χ x)),
    sum_piAntidiag_prod_eq (nnomial N) (nnomial_zero_mid N)
      (nnomial_add_eq_sum_antidiagonal N),
    sum_count_eq_size]

/-! ### Hypergeometric, Pólya, and nomial distributions -/

/-- Multivariate hypergeometric distribution on `Sym X K` drawn without replacement from
`ψ : Sym X L` with `K ≤ L`. -/
noncomputable def hypergeometricPMF {X : Type*} [Fintype X] [DecidableEq X] {L K : ℕ}
    (hKL : K ≤ L) (ψ : Sym X L) : PMF (Sym X K) :=
  PMF.ofFintype
    (fun φ : Sym X K ↦ (multisetChoose ψ φ : ℝ≥0∞) / (L.choose K : ℝ≥0∞))
    (by
      have hsum : ∑ φ : Sym X K, multisetChoose ψ φ = L.choose K := by
        rw [← sum_multisetChoose_eq_choose ψ K]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun φ _ hφ ↦ ?_
        rw [Finset.mem_filter] at hφ
        exact multisetChoose_eq_zero_of_not_le fun hle ↦ hφ ⟨Finset.mem_univ φ, hle⟩
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum, hsum, ← div_eq_mul_inv]
      exact ENNReal.div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hKL).ne')
        (ENNReal.natCast_ne_top _))

/-- Pointwise evaluation of `hypergeometricPMF`. -/
@[simp]
theorem hypergeometricPMF_apply {X : Type*} [Fintype X] [DecidableEq X] {L K : ℕ}
    (hKL : K ≤ L) (ψ : Sym X L) (φ : Sym X K) :
    hypergeometricPMF hKL ψ φ = (multisetChoose ψ φ : ℝ≥0∞) / (L.choose K : ℝ≥0∞) := by
  rfl

/-- `hypergeometricPMF hKL ψ` vanishes off `{φ | φ.val ≤ ψ.val}`. -/
theorem hypergeometricPMF_apply_of_not_le {X : Type*} [Fintype X] [DecidableEq X] {L K : ℕ}
    (hKL : K ≤ L) (ψ : Sym X L) {φ : Sym X K} (h : ¬ φ.val ≤ ψ.val) :
    hypergeometricPMF hKL ψ φ = 0 := by
  rw [hypergeometricPMF_apply, multisetChoose_eq_zero_of_not_le h, Nat.cast_zero, ENNReal.zero_div]

/-- The support of `hypergeometricPMF hKL ψ` is `{φ : Sym X K | φ.val ≤ ψ.val}`. -/
theorem support_hypergeometricPMF {X : Type*} [Fintype X] [DecidableEq X] {L K : ℕ}
    (hKL : K ≤ L) (ψ : Sym X L) :
    (hypergeometricPMF hKL ψ).support = {φ : Sym X K | φ.val ≤ ψ.val} := by
  ext φ
  rw [PMF.mem_support_iff, Set.mem_ofPred_eq]
  by_cases h : φ.val ≤ ψ.val
  · simp only [h, iff_true]
    rw [hypergeometricPMF_apply, ne_eq, ENNReal.div_eq_zero_iff]
    push Not
    exact ⟨Nat.cast_ne_zero.mpr (multisetChoose_pos h).ne', ENNReal.natCast_ne_top _⟩
  · rw [hypergeometricPMF_apply_of_not_le hKL ψ h]
    simpa using h

/-- Multivariate Pólya distribution on `Sym X K` drawn with replacement-and-duplication from
a nonempty urn `ψ : Sym X L` (`1 ≤ L`). -/
noncomputable def polyaPMF {X : Type*} [Fintype X] [DecidableEq X] {L : ℕ} (hL : 1 ≤ L)
    (ψ : Sym X L) (K : ℕ) : PMF (Sym X K) :=
  PMF.ofFintype
    (fun φ : Sym X K ↦ (multisetMultichoose ψ φ : ℝ≥0∞) / (Nat.multichoose L K : ℝ≥0∞))
    (by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum, sum_multisetMultichoose_eq_multichoose,
        ← div_eq_mul_inv]
      exact ENNReal.div_self (Nat.cast_ne_zero.mpr (multichoose_pos hL K).ne')
        (ENNReal.natCast_ne_top _))

/-- Pointwise evaluation of `polyaPMF`. -/
@[simp]
theorem polyaPMF_apply {X : Type*} [Fintype X] [DecidableEq X] {L : ℕ} (hL : 1 ≤ L)
    (ψ : Sym X L) (K : ℕ) (φ : Sym X K) :
    polyaPMF hL ψ K φ = (multisetMultichoose ψ φ : ℝ≥0∞) / (Nat.multichoose L K : ℝ≥0∞) := by
  rfl

/-- Multivariate nomial distribution on `Sym X i` parameterized by `ψ : Sym X L` for `1 ≤ N`
and `i ≤ (N - 1) * L`. -/
noncomputable def nomialPMF {X : Type*} [Fintype X] [DecidableEq X] {N L i : ℕ}
    (hN : 1 ≤ N) (hi : i ≤ (N - 1) * L) (ψ : Sym X L) : PMF (Sym X i) :=
  PMF.ofFintype
    (fun φ : Sym X i ↦ (multisetNomial N ψ φ : ℝ≥0∞) / (nnomial N L i : ℝ≥0∞))
    (by
      have hsum : ∑ φ : Sym X i, multisetNomial N ψ φ = nnomial N L i := by
        rw [← sum_multisetNomial_eq_nnomial hN ψ i]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun φ _ hφ ↦ ?_
        rw [Finset.mem_filter] at hφ
        exact multisetNomial_eq_zero_of_not_le hN fun hle ↦ hφ ⟨Finset.mem_univ φ, hle⟩
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum, hsum, ← div_eq_mul_inv]
      exact ENNReal.div_self (Nat.cast_ne_zero.mpr (nnomial_pos hN hi).ne')
        (ENNReal.natCast_ne_top _))

/-- Pointwise evaluation of `nomialPMF`. -/
@[simp]
theorem nomialPMF_apply {X : Type*} [Fintype X] [DecidableEq X] {N L i : ℕ}
    (hN : 1 ≤ N) (hi : i ≤ (N - 1) * L) (ψ : Sym X L) (φ : Sym X i) :
    nomialPMF hN hi ψ φ = (multisetNomial N ψ φ : ℝ≥0∞) / (nnomial N L i : ℝ≥0∞) := by
  rfl

/-- `nomialPMF hN hi ψ` vanishes off `{φ | φ.val ≤ (N - 1) • ψ.val}`. -/
theorem nomialPMF_apply_of_not_le {X : Type*} [Fintype X] [DecidableEq X] {N L i : ℕ}
    (hN : 1 ≤ N) (hi : i ≤ (N - 1) * L) (ψ : Sym X L) {φ : Sym X i}
    (h : ¬ φ.val ≤ (N - 1) • ψ.val) :
    nomialPMF hN hi ψ φ = 0 := by
  rw [nomialPMF_apply, multisetNomial_eq_zero_of_not_le hN h, Nat.cast_zero, ENNReal.zero_div]

/-- The support of `nomialPMF hN hi ψ` is `{φ : Sym X i | φ.val ≤ (N - 1) • ψ.val}`. -/
theorem support_nomialPMF {X : Type*} [Fintype X] [DecidableEq X] {N L i : ℕ}
    (hN : 1 ≤ N) (hi : i ≤ (N - 1) * L) (ψ : Sym X L) :
    (nomialPMF hN hi ψ).support = {φ : Sym X i | φ.val ≤ (N - 1) • ψ.val} := by
  ext φ
  rw [PMF.mem_support_iff, Set.mem_ofPred_eq]
  by_cases h : φ.val ≤ (N - 1) • ψ.val
  · simp only [h, iff_true]
    rw [nomialPMF_apply, ne_eq, ENNReal.div_eq_zero_iff]
    push Not
    exact ⟨Nat.cast_ne_zero.mpr (multisetNomial_pos hN h).ne', ENNReal.natCast_ne_top _⟩
  · rw [nomialPMF_apply_of_not_le hN hi ψ h]
    simpa using h

/-- Canonical specialization of `nomialPMF` to `N = Fintype.card X` for a nonempty finite
type `X`. -/
noncomputable def nomialCardPMF {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {L i : ℕ}
    (hi : i ≤ (Fintype.card X - 1) * L) (ψ : Sym X L) : PMF (Sym X i) :=
  nomialPMF Fintype.card_pos hi ψ

/-- Definitional unfolding of `nomialCardPMF`. -/
theorem nomialCardPMF_def {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {L i : ℕ}
    (hi : i ≤ (Fintype.card X - 1) * L) (ψ : Sym X L) :
    nomialCardPMF hi ψ = nomialPMF Fintype.card_pos hi ψ := by
  rfl

/-- Pointwise evaluation of `nomialCardPMF`. -/
@[simp]
theorem nomialCardPMF_apply {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {L i : ℕ}
    (hi : i ≤ (Fintype.card X - 1) * L) (ψ : Sym X L) (φ : Sym X i) :
    nomialCardPMF hi ψ φ =
      (multisetNomial (Fintype.card X) ψ φ : ℝ≥0∞) / (nnomial (Fintype.card X) L i : ℝ≥0∞) := by
  rfl

end Papers.arxiv_2507_05719
