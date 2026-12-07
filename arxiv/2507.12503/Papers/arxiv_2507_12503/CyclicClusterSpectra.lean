module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keishi Sando, Hideitsu Hino, "Complex
   non-backtracking matrix for directed graphs", arXiv:2507.12503 (v2),
   https://arxiv.org/abs/2507.12503, DOI: https://doi.org/10.1093/comnet/cnaf012. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12503.BeliefPropagation
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Cyclic Cluster Spectra, Lemma 3 Parity Analysis, and Belief-Propagation Eigenvector Substitution

Circulant spectral theory for the cyclic cluster interaction matrices $T_1, T_2 \in
\mathbb{R}^{K \times K}$ from Section 4.4 and Appendix C, concrete `K = 4` and general `Even K`
disproofs of the unqualified single-real-eigenvalue claim in Lemma 3, sharp `Odd K`
if-and-only-if repairs, and the belief-propagation Eq. (8) substitution bridge to the complex
non-backtracking matrix $B_\alpha$ under standard Lean axioms.

## Main declarations

- **Cyclic cluster matrices and row-circulant form**: `cyclicImbalanceMatrix`,
  `cyclicShiftAffinityMatrix`, `t1FirstRow`, `t2FirstRow`,
  `cyclicImbalanceMatrix_eq_rowCirculant`, `cyclicShiftAffinityMatrix_eq_rowCirculant`,
  `sum_cyclicImbalanceMatrix_row`, `sum_cyclicImbalanceMatrix_col`,
  `sum_cyclicShiftAffinityMatrix_row`, `sum_cyclicShiftAffinityMatrix_col`.
- **Fourier eigenvectors, characteristic polynomials, and full spectra**: `cyclicRoot`,
  `fourierMode`, `t1Eigenvalue`, `t2Eigenvalue`, `cyclicImbalanceMatrix_mulVec_fourierMode`,
  `cyclicShiftAffinityMatrix_mulVec_fourierMode`, `charpoly_map_cyclicImbalanceMatrix`,
  `charpoly_map_cyclicShiftAffinityMatrix`, `exists_mulVec_eq_smul_cyclicImbalanceMatrix_iff`,
  `exists_mulVec_eq_smul_cyclicShiftAffinityMatrix_iff`.
- **Lemma 3 counterexamples and sharp `Odd K` iff repairs**:
  `cyclicImbalanceMatrix_four_counterexample`, `cyclicShiftAffinityMatrix_four_counterexample`,
  `cyclicImbalanceMatrix_even_two_real_eigenvalues`,
  `cyclicShiftAffinityMatrix_even_two_real_eigenvalues`, `t1Eigenvalue_im_ne_zero_iff_odd`,
  `t2Eigenvalue_im_ne_zero_iff_odd`,
  `existsUnique_real_eigenvalue_cyclicImbalanceMatrix_iff_odd`,
  `existsUnique_real_eigenvalue_cyclicShiftAffinityMatrix_iff_odd`.
- **BP Eq. (8) and $B_\alpha$ bridges**: `cyclicBPEigenMessage`, `orientedCyclicMode`,
  `t1_bpMat_mul_transpose_eq_mul_diagonal`, `t2_bpMat_mul_transpose_eq_mul_diagonal`,
  `isOriented_t1_kronecker_iff_bpMat_eq_smul_complexNonBacktrackingMatrix`,
  `isOriented_t2_kronecker_iff_bpMat_eq_smul_complexNonBacktrackingMatrix`,
  `isOriented_t1_four_kronecker_iff_bpMat_eq_smul_complexNonBacktrackingMatrix`,
  `isOriented_t2_four_kronecker_iff_bpMat_eq_smul_complexNonBacktrackingMatrix`.

## Source correspondence

- Keishi Sando and Hideitsu Hino, *Complex non-backtracking matrix for directed graphs*,
  `arXiv:2507.12503v2`, `main.tex`
  (Section 4.4, Lemma 3, and Appendix C, lines 823–855 and 1068–1086).

## Formalization Notes

- **Lemma 3 (Section 4.4, `main.tex`, lines 844–846, `arXiv:2507.12503v2`)**:
  The compiled statement asserts for all cluster counts `K` that $T_1$ has a single real
  eigenvalue with all remaining eigenvalues purely imaginary, and that $T_2$ has a single real
  eigenvalue with the remaining eigenvalues $(f - g)\exp(2\pi i k / K)$ ($k = 1, \dots, K - 1$).
  Whenever `K` is even (`K ≥ 4` for $T_1$, `K ≥ 2` for $T_2$), the mode `k = K / 2` yields a
  second real eigenvalue `λ_{K/2} = 0 ≠ K / 2` for $T_1$ and `μ_{K/2} = g - f ≠ f + (K - 1) g`
  for $T_2$ (e.g., at `K = 4`, $T_1(4, 3/4)$ has real eigenvalues `2` and `0`, and $T_2(4, 2, 1)$
  has real eigenvalues `5` and `-1`). Under the standing parameter assumptions `e ∈ (1/2, 1)`
  and `0 ≤ g < f`, uniqueness of the real eigenvalue (and nonvanishing imaginary part of all
  remaining eigenvalues) holds if and only if `Odd K`.
-/

public section

namespace Papers.arxiv_2507_12503

open Finset Function
open scoped BigOperators Matrix Polynomial

/-! ### 1. Cyclic Cluster Interaction Matrices and Row-Circulant Representation -/

section CyclicMatrices

/-- Cyclic directional-imbalance cluster affinity matrix $T_1 \in \mathbb{R}^{K \times K}$ with
entries $e$ on $a + 1 \equiv b \pmod K$, $1 - e$ on $b + 1 \equiv a \pmod K$, and $1/2$
otherwise. -/
noncomputable def cyclicImbalanceMatrix (K : ℕ) (e : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun a b ↦
    if (a.val + 1) % K = b.val then e
    else if (b.val + 1) % K = a.val then 1 - e
    else (1 / 2 : ℝ)

/-- Unapplied definitional formula for `cyclicImbalanceMatrix`. -/
theorem cyclicImbalanceMatrix_def (K : ℕ) (e : ℝ) :
    cyclicImbalanceMatrix K e = Matrix.of fun a b ↦
      if (a.val + 1) % K = b.val then e
      else if (b.val + 1) % K = a.val then 1 - e
      else (1 / 2 : ℝ) := by rfl

@[simp, grind =]
theorem cyclicImbalanceMatrix_apply (K : ℕ) (e : ℝ) (a b : Fin K) :
    cyclicImbalanceMatrix K e a b =
      if (a.val + 1) % K = b.val then e
      else if (b.val + 1) % K = a.val then 1 - e
      else (1 / 2 : ℝ) := by rfl

/-- Cyclic shift cluster affinity matrix $T_2 \in \mathbb{R}^{K \times K}$ with entries $f$ on
$a + 1 \equiv b \pmod K$ and $g$ otherwise. -/
noncomputable def cyclicShiftAffinityMatrix (K : ℕ) (f g : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun a b ↦ if (a.val + 1) % K = b.val then f else g

/-- Unapplied definitional formula for `cyclicShiftAffinityMatrix`. -/
theorem cyclicShiftAffinityMatrix_def (K : ℕ) (f g : ℝ) :
    cyclicShiftAffinityMatrix K f g = Matrix.of fun a b ↦
      if (a.val + 1) % K = b.val then f else g := by rfl

@[simp, grind =]
theorem cyclicShiftAffinityMatrix_apply (K : ℕ) (f g : ℝ) (a b : Fin K) :
    cyclicShiftAffinityMatrix K f g a b = if (a.val + 1) % K = b.val then f else g := by rfl

/-- First-row profile $p \in \mathbb{R}^K$ of `cyclicImbalanceMatrix K e` (`K ≥ 3`): $p_1 = e$,
$p_{K-1} = 1 - e$, and $p_l = 1/2$ otherwise. -/
noncomputable def t1FirstRow (K : ℕ) (e : ℝ) (l : Fin K) : ℝ :=
  if l.val = 1 then e else if l.val = K - 1 then 1 - e else (1 / 2 : ℝ)

/-- Unapplied definitional formula for `t1FirstRow`. -/
theorem t1FirstRow_def (K : ℕ) (e : ℝ) :
    t1FirstRow K e = fun l : Fin K ↦
      if l.val = 1 then e else if l.val = K - 1 then 1 - e else (1 / 2 : ℝ) := by rfl

@[simp, grind =]
theorem t1FirstRow_apply (K : ℕ) (e : ℝ) (l : Fin K) :
    t1FirstRow K e l =
      if l.val = 1 then e else if l.val = K - 1 then 1 - e else (1 / 2 : ℝ) := by rfl

/-- First-row profile $q \in \mathbb{R}^K$ of `cyclicShiftAffinityMatrix K f g` (`K ≥ 2`):
$q_1 = f$ and $q_l = g$ for $l \neq 1$. -/
noncomputable def t2FirstRow (K : ℕ) (f g : ℝ) (l : Fin K) : ℝ :=
  if l.val = 1 then f else g

/-- Unapplied definitional formula for `t2FirstRow`. -/
theorem t2FirstRow_def (K : ℕ) (f g : ℝ) :
    t2FirstRow K f g = fun l : Fin K ↦ if l.val = 1 then f else g := by rfl

@[simp, grind =]
theorem t2FirstRow_apply (K : ℕ) (f g : ℝ) (l : Fin K) :
    t2FirstRow K f g l = if l.val = 1 then f else g := by rfl

private lemma fin_sub_val_eq_one_iff {K : ℕ} (hK : 2 ≤ K) (a b : Fin K) :
    (b - a).val = 1 ↔ (a.val + 1) % K = b.val := by
  have : NeZero K := ⟨by omega⟩
  have h1 : (1 : Fin K).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < K)]
  have hsub : (b - a).val = 1 ↔ b - a = 1 := by rw [Fin.ext_iff, h1]
  rw [hsub, sub_eq_iff_eq_add, Fin.ext_iff, Fin.val_add, h1, add_comm 1 (a : ℕ)]
  exact eq_comm

private lemma fin_sub_val_eq_sub_one_iff {K : ℕ} (hK : 2 ≤ K) (a b : Fin K) :
    (b - a).val = K - 1 ↔ (b.val + 1) % K = a.val := by
  have : NeZero K := ⟨by omega⟩
  have hsub : b - a = -(a - b) := (neg_sub a b).symm
  have hneg : ∀ x : Fin K, (-x).val = K - 1 ↔ x.val = 1 := fun x ↦ by
    rw [Fin.val_neg]
    split_ifs with hx0
    · have : x.val = 0 := by simp [hx0]
      omega
    · have : x.val ≠ 0 := fun h ↦ hx0 (Fin.ext h)
      omega
  rw [hsub, hneg]
  exact fin_sub_val_eq_one_iff hK b a

/-- For `K ≥ 3`, `cyclicImbalanceMatrix K e` equals `Matrix.rowCirculant (t1FirstRow K e)`. -/
theorem cyclicImbalanceMatrix_eq_rowCirculant {K : ℕ} (hK : 3 ≤ K) (e : ℝ) :
    cyclicImbalanceMatrix K e = Matrix.rowCirculant (t1FirstRow K e) := by
  ext a b
  rw [cyclicImbalanceMatrix_apply, Matrix.rowCirculant_apply, t1FirstRow_apply]
  simp_rw [fin_sub_val_eq_one_iff (by omega) a b, fin_sub_val_eq_sub_one_iff (by omega) a b]

/-- Complex lift of `cyclicImbalanceMatrix K e` as a `Matrix.rowCirculant` for `K ≥ 3`. -/
theorem map_cyclicImbalanceMatrix_eq_rowCirculant {K : ℕ} (hK : 3 ≤ K) (e : ℝ) :
    (cyclicImbalanceMatrix K e).map Complex.ofReal =
      Matrix.rowCirculant (fun l ↦ (t1FirstRow K e l : ℂ)) := by
  rw [cyclicImbalanceMatrix_eq_rowCirculant hK e, Matrix.map_rowCirculant]

/-- For `K ≥ 2`, `cyclicShiftAffinityMatrix K f g` equals
`Matrix.rowCirculant (t2FirstRow K f g)`. -/
theorem cyclicShiftAffinityMatrix_eq_rowCirculant {K : ℕ} (hK : 2 ≤ K) (f g : ℝ) :
    cyclicShiftAffinityMatrix K f g = Matrix.rowCirculant (t2FirstRow K f g) := by
  ext a b
  rw [cyclicShiftAffinityMatrix_apply, Matrix.rowCirculant_apply, t2FirstRow_apply]
  simp_rw [fin_sub_val_eq_one_iff hK a b]

/-- Complex lift of `cyclicShiftAffinityMatrix K f g` as a `Matrix.rowCirculant` for `K ≥ 2`. -/
theorem map_cyclicShiftAffinityMatrix_eq_rowCirculant {K : ℕ} (hK : 2 ≤ K) (f g : ℝ) :
    (cyclicShiftAffinityMatrix K f g).map Complex.ofReal =
      Matrix.rowCirculant (fun l ↦ (t2FirstRow K f g l : ℂ)) := by
  rw [cyclicShiftAffinityMatrix_eq_rowCirculant hK f g, Matrix.map_rowCirculant]

private lemma t1FirstRow_eq_decomp {K : ℕ} (hK : 3 ≤ K) (e : ℝ) (l : Fin K) :
    t1FirstRow K e l =
      (1 / 2 : ℝ) + (if l = ⟨1, by omega⟩ then e - 1 / 2 else 0) -
        (if l = ⟨K - 1, by omega⟩ then e - 1 / 2 else 0) := by
  rw [t1FirstRow_apply]
  by_cases h1 : l.val = 1
  · have h1_ne : (1 : ℕ) ≠ K - 1 := by omega
    simp [h1, h1_ne, Fin.ext_iff]
  · by_cases h2 : l.val = K - 1
    · have h2_ne : K - 1 ≠ 1 := by omega
      simp [h2, h2_ne, Fin.ext_iff]
      ring
    · simp [h1, h2, Fin.ext_iff]

private lemma t2FirstRow_eq_decomp {K : ℕ} (hK : 2 ≤ K) (f g : ℝ) (l : Fin K) :
    t2FirstRow K f g l = g + (if l = ⟨1, by omega⟩ then f - g else 0) := by
  rw [t2FirstRow_apply]
  by_cases h1 : l.val = 1 <;> simp [h1, Fin.ext_iff]

private lemma sum_t1FirstRow {K : ℕ} (hK : 3 ≤ K) (e : ℝ) :
    (∑ l : Fin K, t1FirstRow K e l) = (K : ℝ) / 2 := by
  simp_rw [t1FirstRow_eq_decomp hK e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq', nsmul_eq_mul]
  ring

private lemma sum_t2FirstRow {K : ℕ} (hK : 2 ≤ K) (f g : ℝ) :
    (∑ l : Fin K, t2FirstRow K f g l) = f + (K - 1 : ℕ) * g := by
  simp_rw [t2FirstRow_eq_decomp hK f g, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq', nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ K)]
  ring

/-- Constant row sum `K / 2` for `cyclicImbalanceMatrix K e` (`K ≥ 3`). -/
theorem sum_cyclicImbalanceMatrix_row {K : ℕ} (hK : 3 ≤ K) (e : ℝ) (a : Fin K) :
    (∑ b : Fin K, cyclicImbalanceMatrix K e a b) = (K : ℝ) / 2 := by
  have : NeZero K := ⟨by omega⟩
  rw [cyclicImbalanceMatrix_eq_rowCirculant hK e]
  simp_rw [Matrix.rowCirculant_apply]
  exact (Fintype.sum_equiv (Equiv.subRight a) _ (t1FirstRow K e) fun _ ↦ rfl).trans
    (sum_t1FirstRow hK e)

/-- Constant column sum `K / 2` for `cyclicImbalanceMatrix K e` (`K ≥ 3`). -/
theorem sum_cyclicImbalanceMatrix_col {K : ℕ} (hK : 3 ≤ K) (e : ℝ) (b : Fin K) :
    (∑ a : Fin K, cyclicImbalanceMatrix K e a b) = (K : ℝ) / 2 := by
  have : NeZero K := ⟨by omega⟩
  rw [cyclicImbalanceMatrix_eq_rowCirculant hK e]
  simp_rw [Matrix.rowCirculant_apply]
  exact (Fintype.sum_equiv (Equiv.subLeft b) _ (t1FirstRow K e) fun _ ↦ rfl).trans
    (sum_t1FirstRow hK e)

/-- Constant row sum `f + (K - 1) * g` for `cyclicShiftAffinityMatrix K f g` (`K ≥ 2`). -/
theorem sum_cyclicShiftAffinityMatrix_row {K : ℕ} (hK : 2 ≤ K) (f g : ℝ) (a : Fin K) :
    (∑ b : Fin K, cyclicShiftAffinityMatrix K f g a b) = f + (K - 1 : ℕ) * g := by
  have : NeZero K := ⟨by omega⟩
  rw [cyclicShiftAffinityMatrix_eq_rowCirculant hK f g]
  simp_rw [Matrix.rowCirculant_apply]
  exact (Fintype.sum_equiv (Equiv.subRight a) _ (t2FirstRow K f g) fun _ ↦ rfl).trans
    (sum_t2FirstRow hK f g)

/-- Constant column sum `f + (K - 1) * g` for `cyclicShiftAffinityMatrix K f g` (`K ≥ 2`). -/
theorem sum_cyclicShiftAffinityMatrix_col {K : ℕ} (hK : 2 ≤ K) (f g : ℝ) (b : Fin K) :
    (∑ a : Fin K, cyclicShiftAffinityMatrix K f g a b) = f + (K - 1 : ℕ) * g := by
  have : NeZero K := ⟨by omega⟩
  rw [cyclicShiftAffinityMatrix_eq_rowCirculant hK f g]
  simp_rw [Matrix.rowCirculant_apply]
  exact (Fintype.sum_equiv (Equiv.subLeft b) _ (t2FirstRow K f g) fun _ ↦ rfl).trans
    (sum_t2FirstRow hK f g)

end CyclicMatrices

/-! ### 2. Fourier Modes, General Circulant Spectrum, and Exact Eigenvalues of $T_1, T_2$ -/

section CirculantFourierSpectra

/-- Standard primitive `K`-th root of unity $\zeta_K = \exp(2\pi i / K)$. -/
noncomputable def cyclicRoot (K : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / K)

/-- Unapplied definitional formula for `cyclicRoot`. -/
theorem cyclicRoot_def (K : ℕ) :
    cyclicRoot K = Complex.exp (2 * Real.pi * Complex.I / K) := by rfl

/-- `cyclicRoot K` is a primitive `K`-th root of unity whenever `K ≠ 0`. -/
theorem isPrimitiveRoot_cyclicRoot {K : ℕ} (hK : K ≠ 0) :
    IsPrimitiveRoot (cyclicRoot K) K :=
  Complex.isPrimitiveRoot_exp K hK

/-- `(cyclicRoot K) ^ K = 1` for `K ≠ 0`. -/
theorem cyclicRoot_pow_eq_one {K : ℕ} (hK : K ≠ 0) : (cyclicRoot K) ^ K = 1 :=
  (isPrimitiveRoot_cyclicRoot hK).pow_eq_one

/-- Unit modulus `‖cyclicRoot K‖ = 1` for every `K : ℕ`. -/
@[simp]
theorem norm_cyclicRoot (K : ℕ) : ‖cyclicRoot K‖ = 1 := by
  rw [cyclicRoot_def]
  have h : (2 * Real.pi * Complex.I / K) = (((2 * Real.pi / K : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi / K)

/-- At `K = 4`, `cyclicRoot 4 = Complex.I`. -/
@[simp]
theorem cyclicRoot_four : cyclicRoot 4 = Complex.I := by
  rw [cyclicRoot_def]
  have h : (2 * Real.pi * Complex.I / (4 : ℕ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I]
  simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]

/-- `k`-th discrete Fourier eigenvector `fun j ↦ (cyclicRoot K ^ k) ^ j` in `ℂ ^ K`. -/
noncomputable def fourierMode (K : ℕ) (k : Fin K) : Fin K → ℂ :=
  fun j ↦ (cyclicRoot K ^ (k : ℕ)) ^ (j : ℕ)

/-- Unapplied definitional formula for `fourierMode`. -/
theorem fourierMode_def (K : ℕ) (k : Fin K) :
    fourierMode K k = fun j : Fin K ↦ (cyclicRoot K ^ (k : ℕ)) ^ (j : ℕ) := by rfl

@[simp, grind =]
theorem fourierMode_apply (K : ℕ) (k j : Fin K) :
    fourierMode K k j = (cyclicRoot K ^ (k : ℕ)) ^ (j : ℕ) := by rfl

/-- Every Fourier mode `fourierMode K k` is nonzero whenever `0 < K` (its `0`-entry is `1`). -/
theorem fourierMode_ne_zero {K : ℕ} (hK : 0 < K) (k : Fin K) : fourierMode K k ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, hK⟩
  simp [fourierMode_apply] at h0

/-- Circulant eigenvector evaluation from `Matrix.rowCirculant_mulVec_pow`. -/
theorem rowCirculant_mulVec_fourierMode {K : ℕ} (hK : K ≠ 0) (a : Fin K → ℂ) (k : Fin K) :
    Matrix.rowCirculant a *ᵥ fourierMode K k =
      (Matrix.circulantPoly a).eval (cyclicRoot K ^ (k : ℕ)) • fourierMode K k := by
  have hr : (cyclicRoot K ^ (k : ℕ)) ^ K = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, cyclicRoot_pow_eq_one hK, one_pow]
  exact Matrix.rowCirculant_mulVec_pow hr a

/-- Determinant factorization of `μ • 1 - Matrix.rowCirculant a` via
`Matrix.det_rowCirculant_eq_prod_eval`. -/
theorem det_smul_one_sub_rowCirculant {K : ℕ} (hK : K ≠ 0) (a : Fin K → ℂ) (μ : ℂ) :
    (μ • (1 : Matrix (Fin K) (Fin K) ℂ) - Matrix.rowCirculant a).det =
      ∏ k : Fin K, (μ - (Matrix.circulantPoly a).eval (cyclicRoot K ^ (k : ℕ))) := by
  have : NeZero K := ⟨hK⟩
  have hmat : μ • (1 : Matrix (Fin K) (Fin K) ℂ) - Matrix.rowCirculant a =
      Matrix.rowCirculant (μ • Pi.single 0 (1 : ℂ) - a) := by
    rw [Matrix.rowCirculant_sub, Matrix.rowCirculant_smul, Matrix.rowCirculant_single_one]
  rw [hmat, Matrix.det_rowCirculant_eq_prod_eval (isPrimitiveRoot_cyclicRoot hK)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Matrix.circulantPoly_sub, Matrix.circulantPoly_smul, Polynomial.eval_sub,
    Polynomial.eval_smul, smul_eq_mul, Matrix.eval_circulantPoly]
  simp [Pi.single_apply, Finset.sum_ite_eq']

/-- Characteristic polynomial factorization of `Matrix.rowCirculant a` over `ℂ`. -/
theorem charpoly_rowCirculant {K : ℕ} (hK : K ≠ 0) (a : Fin K → ℂ) :
    (Matrix.rowCirculant a).charpoly =
      ∏ k : Fin K,
        (Polynomial.X - Polynomial.C ((Matrix.circulantPoly a).eval (cyclicRoot K ^ (k : ℕ)))) := by
  refine Polynomial.funext fun μ ↦ ?_
  have hsc : Matrix.scalar (Fin K) μ = μ • (1 : Matrix (Fin K) (Fin K) ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [Matrix.eval_charpoly, hsc, det_smul_one_sub_rowCirculant hK a μ]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- Exact complex spectrum characterization for `Matrix.rowCirculant a`. -/
theorem exists_mulVec_eq_smul_rowCirculant_iff {K : ℕ} (hK : K ≠ 0) (a : Fin K → ℂ) (μ : ℂ) :
    (∃ v : Fin K → ℂ, v ≠ 0 ∧ Matrix.rowCirculant a *ᵥ v = μ • v) ↔
      ∃ k : Fin K, μ = (Matrix.circulantPoly a).eval (cyclicRoot K ^ (k : ℕ)) := by
  have hsub : ∀ v : Fin K → ℂ,
      Matrix.rowCirculant a *ᵥ v = μ • v ↔
        (μ • (1 : Matrix (Fin K) (Fin K) ℂ) - Matrix.rowCirculant a) *ᵥ v = 0 := fun v ↦ by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]
  simp_rw [hsub]
  rw [Matrix.exists_mulVec_eq_zero_iff, det_smul_one_sub_rowCirculant hK a μ,
    Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- A real number `μ` is an eigenvalue of `M : Matrix (Fin K) (Fin K) ℝ` over `ℝ` if and only if
`(μ : ℂ)` is an eigenvalue of `M.map Complex.ofReal` over `ℂ`. -/
theorem exists_mulVec_eq_smul_real_iff_map_complex {K : ℕ} (M : Matrix (Fin K) (Fin K) ℝ) (μ : ℝ) :
    (∃ v : Fin K → ℝ, v ≠ 0 ∧ M *ᵥ v = μ • v) ↔
      (∃ v : Fin K → ℂ, v ≠ 0 ∧ M.map Complex.ofReal *ᵥ v = (μ : ℂ) • v) := by
  have hreal : ∀ v : Fin K → ℝ,
      M *ᵥ v = μ • v ↔ (μ • (1 : Matrix (Fin K) (Fin K) ℝ) - M) *ᵥ v = 0 := fun v ↦ by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]
  have hcomp : ∀ v : Fin K → ℂ,
      M.map Complex.ofReal *ᵥ v = (μ : ℂ) • v ↔
        ((μ : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) - M.map Complex.ofReal) *ᵥ v = 0 := fun v ↦ by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]
  simp_rw [hreal, hcomp, Matrix.exists_mulVec_eq_zero_iff]
  have hmap : ((μ • (1 : Matrix (Fin K) (Fin K) ℝ) - M).map Complex.ofRealHom) =
      (μ : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) - M.map Complex.ofReal := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [← hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Complex.ofRealHom_eq_coe,
    Complex.ofReal_eq_zero]

/-- Appendix C formula for the `k`-th eigenvalue $\lambda_k$ of $T_1$:
$\lambda_0 = K / 2$ and $\lambda_k = i(2e - 1)\sin(2\pi k / K)$ for $1 \le k < K$. -/
noncomputable def t1Eigenvalue (K : ℕ) (e : ℝ) (k : Fin K) : ℂ :=
  if (k : ℕ) = 0 then (K : ℂ) / 2
  else Complex.I * ((2 * e - 1 : ℝ) : ℂ) * Complex.sin (2 * Real.pi * (k : ℕ) / K)

/-- Unapplied definitional formula for `t1Eigenvalue`. -/
theorem t1Eigenvalue_def (K : ℕ) (e : ℝ) :
    t1Eigenvalue K e = fun k : Fin K ↦
      if (k : ℕ) = 0 then (K : ℂ) / 2
      else Complex.I * ((2 * e - 1 : ℝ) : ℂ) * Complex.sin (2 * Real.pi * (k : ℕ) / K) := by rfl

@[simp]
theorem t1Eigenvalue_zero {K : ℕ} [NeZero K] (e : ℝ) :
    t1Eigenvalue K e 0 = (K : ℂ) / 2 := by
  simp [t1Eigenvalue]

@[simp]
theorem t1Eigenvalue_of_ne_zero {K : ℕ} (e : ℝ) {k : Fin K} (hk : (k : ℕ) ≠ 0) :
    t1Eigenvalue K e k =
      Complex.I * ((2 * e - 1 : ℝ) : ℂ) * Complex.sin (2 * Real.pi * (k : ℕ) / K) := by
  simp [t1Eigenvalue, hk]

theorem t1Eigenvalue_of_ne_zero_eq_ofReal_mul_I {K : ℕ} (e : ℝ) {k : Fin K} (hk : (k : ℕ) ≠ 0) :
    t1Eigenvalue K e k =
      (((2 * e - 1) * Real.sin (2 * Real.pi * (k : ℕ) / K) : ℝ) : ℂ) * Complex.I := by
  rw [t1Eigenvalue_of_ne_zero e hk]
  have hcast : (2 * (Real.pi : ℂ) * ((k : ℕ) : ℂ) / (K : ℂ)) =
      ((2 * Real.pi * (k : ℕ) / K : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, ← Complex.ofReal_sin]
  push_cast
  ring

/-- Appendix C formula for the `k`-th eigenvalue $\mu_k$ of $T_2$:
$\mu_0 = f + (K - 1)g$ and $\mu_k = (f - g)\exp(2\pi i k / K)$ for $1 \le k < K$. -/
noncomputable def t2Eigenvalue (K : ℕ) (f g : ℝ) (k : Fin K) : ℂ :=
  if (k : ℕ) = 0 then ((f + (K - 1 : ℕ) * g : ℝ) : ℂ)
  else ((f - g : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / K)

/-- Unapplied definitional formula for `t2Eigenvalue`. -/
theorem t2Eigenvalue_def (K : ℕ) (f g : ℝ) :
    t2Eigenvalue K f g = fun k : Fin K ↦
      if (k : ℕ) = 0 then ((f + (K - 1 : ℕ) * g : ℝ) : ℂ)
      else ((f - g : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / K) := by rfl

@[simp]
theorem t2Eigenvalue_zero {K : ℕ} [NeZero K] (f g : ℝ) :
    t2Eigenvalue K f g 0 = ((f + (K - 1 : ℕ) * g : ℝ) : ℂ) := by
  simp [t2Eigenvalue]

@[simp]
theorem t2Eigenvalue_of_ne_zero {K : ℕ} (f g : ℝ) {k : Fin K} (hk : (k : ℕ) ≠ 0) :
    t2Eigenvalue K f g k =
      ((f - g : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / K) := by
  simp [t2Eigenvalue, hk]

private lemma cyclicRoot_pow_eq_exp {K : ℕ} (k : ℕ) :
    cyclicRoot K ^ k = Complex.exp (2 * Real.pi * Complex.I * k / K) := by
  rw [cyclicRoot_def, ← Complex.exp_nat_mul]
  congr 1
  ring

private lemma geom_sum_cyclicRoot_pow_eq_zero {K : ℕ} (hK : 0 < K) {k : Fin K}
    (hk : (k : ℕ) ≠ 0) :
    (∑ l : Fin K, (cyclicRoot K ^ (k : ℕ)) ^ (l : ℕ)) = 0 := by
  let r : ℂ := cyclicRoot K ^ (k : ℕ)
  have hr_ne : r ≠ 1 :=
    (isPrimitiveRoot_cyclicRoot (by omega)).pow_ne_one_of_pos_of_lt hk k.isLt
  have hrK : r ^ K = 1 := by
    dsimp [r]
    rw [← pow_mul, mul_comm, pow_mul, cyclicRoot_pow_eq_one (by omega), one_pow]
  have hmul : (r - 1) * ∑ l : Fin K, r ^ (l : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range, mul_comm, geom_sum_mul, hrK, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hr_ne)

private lemma eval_circulantPoly_t1FirstRow {K : ℕ} (hK : 3 ≤ K) (e : ℝ) (k : Fin K) :
    (Matrix.circulantPoly (fun l ↦ (t1FirstRow K e l : ℂ))).eval (cyclicRoot K ^ (k : ℕ)) =
      t1Eigenvalue K e k := by
  rw [Matrix.eval_circulantPoly]
  set r : ℂ := cyclicRoot K ^ (k : ℕ)
  have hsplit : ∀ l : Fin K, (t1FirstRow K e l : ℂ) * r ^ (l : ℕ) =
      (1 / 2 : ℂ) * r ^ (l : ℕ) +
        (if l = ⟨1, by omega⟩ then ((e - 1 / 2 : ℝ) : ℂ) * r ^ (l : ℕ) else 0) -
        (if l = ⟨K - 1, by omega⟩ then ((e - 1 / 2 : ℝ) : ℂ) * r ^ (l : ℕ) else 0) := fun l ↦ by
    rw [t1FirstRow_eq_decomp hK e l]
    split_ifs <;> push_cast <;> ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hk0 : (k : ℕ) = 0
  · have hr1 : r = 1 := by simp [r, hk0]
    simp [t1Eigenvalue, hk0, hr1]
    ring
  · have hsum0 : (∑ l : Fin K, r ^ (l : ℕ)) = 0 := geom_sum_cyclicRoot_pow_eq_zero (by omega) hk0
    have hrK : r ^ K = 1 := by
      dsimp [r]
      rw [← pow_mul, mul_comm, pow_mul, cyclicRoot_pow_eq_one (by omega), one_pow]
    have hinv : r ^ (K - 1) = r⁻¹ := by
      have hr0 : r ≠ 0 := by intro h0; rw [h0, zero_pow (by omega)] at hrK; norm_num at hrK
      apply mul_right_cancel₀ hr0
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ K), hrK, inv_mul_cancel₀ hr0]
    have hexp : r = Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / K) :=
      cyclicRoot_pow_eq_exp (k : ℕ)
    have hsub : r - r⁻¹ = 2 * Complex.sin (2 * Real.pi * (k : ℕ) / K) * Complex.I := by
      have harg : (2 * Real.pi * Complex.I * (k : ℕ) / K : ℂ) =
          (2 * Real.pi * (k : ℕ) / K : ℂ) * Complex.I := by ring
      rw [hexp, harg, ← Complex.exp_neg, Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg]
      ring
    rw [hsum0, mul_zero, zero_add, hinv, pow_one, ← mul_sub, hsub, t1Eigenvalue_of_ne_zero e hk0]
    push_cast
    ring

private lemma eval_circulantPoly_t2FirstRow {K : ℕ} (hK : 2 ≤ K) (f g : ℝ) (k : Fin K) :
    (Matrix.circulantPoly (fun l ↦ (t2FirstRow K f g l : ℂ))).eval (cyclicRoot K ^ (k : ℕ)) =
      t2Eigenvalue K f g k := by
  rw [Matrix.eval_circulantPoly]
  set r : ℂ := cyclicRoot K ^ (k : ℕ)
  have hsplit : ∀ l : Fin K, (t2FirstRow K f g l : ℂ) * r ^ (l : ℕ) =
      (g : ℂ) * r ^ (l : ℕ) +
        (if l = ⟨1, by omega⟩ then ((f - g : ℝ) : ℂ) * r ^ (l : ℕ) else 0) := fun l ↦ by
    rw [t2FirstRow_eq_decomp hK f g l]
    split_ifs <;> push_cast <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hk0 : (k : ℕ) = 0
  · have hr1 : r = 1 := by simp [r, hk0]
    simp [t2Eigenvalue, hk0, hr1, Nat.cast_sub (by omega : 1 ≤ K)]
    ring
  · have hsum0 : (∑ l : Fin K, r ^ (l : ℕ)) = 0 := geom_sum_cyclicRoot_pow_eq_zero (by omega) hk0
    rw [hsum0, mul_zero, zero_add, pow_one, show r = cyclicRoot K ^ (k : ℕ) from rfl,
      cyclicRoot_pow_eq_exp (k : ℕ), t2Eigenvalue_of_ne_zero f g hk0]

/-- Exact eigenvector formula `(T₁.map ofReal) *ᵥ fourierMode K k = λ_k • fourierMode K k`
(`K ≥ 3`). -/
theorem cyclicImbalanceMatrix_mulVec_fourierMode {K : ℕ} (hK : 3 ≤ K) (e : ℝ) (k : Fin K) :
    (cyclicImbalanceMatrix K e).map Complex.ofReal *ᵥ fourierMode K k =
      t1Eigenvalue K e k • fourierMode K k := by
  rw [map_cyclicImbalanceMatrix_eq_rowCirculant hK e,
    rowCirculant_mulVec_fourierMode (by omega), eval_circulantPoly_t1FirstRow hK e k]

/-- Exact eigenvector formula `(T₂.map ofReal) *ᵥ fourierMode K k = μ_k • fourierMode K k`
(`K ≥ 2`). -/
theorem cyclicShiftAffinityMatrix_mulVec_fourierMode {K : ℕ} (hK : 2 ≤ K) (f g : ℝ)
    (k : Fin K) :
    (cyclicShiftAffinityMatrix K f g).map Complex.ofReal *ᵥ fourierMode K k =
      t2Eigenvalue K f g k • fourierMode K k := by
  rw [map_cyclicShiftAffinityMatrix_eq_rowCirculant hK f g,
    rowCirculant_mulVec_fourierMode (by omega), eval_circulantPoly_t2FirstRow hK f g k]

/-- Characteristic polynomial factorization of `T₁.map Complex.ofReal` for `K ≥ 3`. -/
theorem charpoly_map_cyclicImbalanceMatrix {K : ℕ} (hK : 3 ≤ K) (e : ℝ) :
    ((cyclicImbalanceMatrix K e).map Complex.ofReal).charpoly =
      ∏ k : Fin K, (Polynomial.X - Polynomial.C (t1Eigenvalue K e k)) := by
  rw [map_cyclicImbalanceMatrix_eq_rowCirculant hK e, charpoly_rowCirculant (by omega)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [eval_circulantPoly_t1FirstRow hK e k]

/-- Characteristic polynomial factorization of `T₂.map Complex.ofReal` for `K ≥ 2`. -/
theorem charpoly_map_cyclicShiftAffinityMatrix {K : ℕ} (hK : 2 ≤ K) (f g : ℝ) :
    ((cyclicShiftAffinityMatrix K f g).map Complex.ofReal).charpoly =
      ∏ k : Fin K, (Polynomial.X - Polynomial.C (t2Eigenvalue K f g k)) := by
  rw [map_cyclicShiftAffinityMatrix_eq_rowCirculant hK f g, charpoly_rowCirculant (by omega)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [eval_circulantPoly_t2FirstRow hK f g k]

/-- Full complex spectrum characterization of `(cyclicImbalanceMatrix K e).map Complex.ofReal`
(`K ≥ 3`). -/
theorem exists_mulVec_eq_smul_cyclicImbalanceMatrix_iff {K : ℕ} (hK : 3 ≤ K) (e : ℝ) (μ : ℂ) :
    (∃ v : Fin K → ℂ, v ≠ 0 ∧
        (cyclicImbalanceMatrix K e).map Complex.ofReal *ᵥ v = μ • v) ↔
      ∃ k : Fin K, μ = t1Eigenvalue K e k := by
  rw [map_cyclicImbalanceMatrix_eq_rowCirculant hK e,
    exists_mulVec_eq_smul_rowCirculant_iff (by omega)]
  refine exists_congr fun k ↦ ?_
  rw [eval_circulantPoly_t1FirstRow hK e k]

/-- Full complex spectrum characterization of `(cyclicShiftAffinityMatrix K f g).map
Complex.ofReal` (`K ≥ 2`). -/
theorem exists_mulVec_eq_smul_cyclicShiftAffinityMatrix_iff {K : ℕ} (hK : 2 ≤ K) (f g : ℝ)
    (μ : ℂ) :
    (∃ v : Fin K → ℂ, v ≠ 0 ∧
        (cyclicShiftAffinityMatrix K f g).map Complex.ofReal *ᵥ v = μ • v) ↔
      ∃ k : Fin K, μ = t2Eigenvalue K f g k := by
  rw [map_cyclicShiftAffinityMatrix_eq_rowCirculant hK f g,
    exists_mulVec_eq_smul_rowCirculant_iff (by omega)]
  refine exists_congr fun k ↦ ?_
  rw [eval_circulantPoly_t2FirstRow hK f g k]

end CirculantFourierSpectra

/-! ### 3. Lemma 3 Counterexamples (`Even K`) and Sharp `Odd K` Iff Repairs -/

section Lemma3ParityRepairs

private lemma sin_two_pi_mul_div_eq_zero_iff {K k : ℕ} (hk0 : 0 < k) (hkK : k < K) :
    Real.sin (2 * Real.pi * k / K) = 0 ↔ 2 * k = K := by
  rw [Real.sin_eq_zero_iff]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_trans hk0 hkK)
  constructor
  · rintro ⟨n, hn⟩
    have hdiv : (n : ℝ) = (2 * (k : ℝ)) / K := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      linear_combination hn
    have hpos : (0 : ℝ) < (n : ℝ) := by rw [hdiv]; positivity
    have hlt2 : (n : ℝ) < 2 := by
      rw [hdiv, div_lt_iff₀ hKpos]
      have hk_lt : (k : ℝ) < K := Nat.cast_lt.mpr hkK
      linarith
    have hn_int : n = 1 := by
      have h0n : (0 : ℤ) < n := Int.cast_pos.mp hpos
      have hn2 : n < 2 := Int.cast_lt.mp hlt2
      omega
    subst hn_int
    have hreal : (2 * k : ℝ) = K := by
      have hdiv' : (2 * (k : ℝ)) / K = 1 := by simpa using hdiv.symm
      rw [div_eq_one_iff_eq hKpos.ne'] at hdiv'
      exact hdiv'
    exact_mod_cast hreal
  · intro heq
    refine ⟨1, ?_⟩
    have hreal : (2 * k : ℝ) = K := by exact_mod_cast heq
    rw [Int.cast_one, one_mul]
    field_simp [hKpos.ne']
    linarith

private lemma t2Eigenvalue_im_of_ne_zero {K : ℕ} (f g : ℝ) {k : Fin K} (hk : (k : ℕ) ≠ 0) :
    (t2Eigenvalue K f g k).im = (f - g) * Real.sin (2 * Real.pi * (k : ℕ) / K) := by
  rw [t2Eigenvalue_of_ne_zero f g hk]
  set θ : ℝ := 2 * Real.pi * (k : ℕ) / K
  have harg : (2 * Real.pi * Complex.I * (k : ℕ) / K : ℂ) = (θ : ℂ) * Complex.I := by
    dsimp [θ]; push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero, zero_add]

private lemma t1Eigenvalue_re_im_of_ne_zero {K : ℕ} (e : ℝ) {k : Fin K} (hk : (k : ℕ) ≠ 0) :
    (t1Eigenvalue K e k).re = 0 ∧
      (t1Eigenvalue K e k).im = (2 * e - 1) * Real.sin (2 * Real.pi * (k : ℕ) / K) := by
  rw [t1Eigenvalue_of_ne_zero_eq_ofReal_mul_I e hk]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero, true_and]

/-- General `Even K` (`K ≥ 4`) failure of Lemma 3 for $T_1$: both `(K : ℝ) / 2` and `0` are
distinct real eigenvalues of `cyclicImbalanceMatrix K e` (and its complex lift). -/
theorem cyclicImbalanceMatrix_even_two_real_eigenvalues {K : ℕ} (hK : 4 ≤ K) (heven : Even K)
    (e : ℝ) :
    ((K : ℝ) / 2 ≠ 0) ∧
      (∃ v : Fin K → ℝ, v ≠ 0 ∧ cyclicImbalanceMatrix K e *ᵥ v = ((K : ℝ) / 2) • v) ∧
      (∃ w : Fin K → ℝ, w ≠ 0 ∧ cyclicImbalanceMatrix K e *ᵥ w = (0 : ℝ) • w) := by
  have hKne : (K : ℝ) / 2 ≠ 0 := by
    have : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    linarith
  have hv0 : ∃ v : Fin K → ℂ, v ≠ 0 ∧
      (cyclicImbalanceMatrix K e).map Complex.ofReal *ᵥ v = (((K : ℝ) / 2 : ℝ) : ℂ) • v := by
    refine ⟨fourierMode K ⟨0, by omega⟩, fourierMode_ne_zero (by omega) _, ?_⟩
    rw [cyclicImbalanceMatrix_mulVec_fourierMode (by omega) e ⟨0, by omega⟩]
    simp [t1Eigenvalue]
  obtain ⟨m, hm⟩ := heven
  let kHalf : Fin K := ⟨m, by omega⟩
  have hkHalf_ne : (kHalf : ℕ) ≠ 0 := by dsimp [kHalf]; omega
  have hw_comp : ∃ w : Fin K → ℂ, w ≠ 0 ∧
      (cyclicImbalanceMatrix K e).map Complex.ofReal *ᵥ w = ((0 : ℝ) : ℂ) • w := by
    refine ⟨fourierMode K kHalf, fourierMode_ne_zero (by omega) kHalf, ?_⟩
    rw [cyclicImbalanceMatrix_mulVec_fourierMode (by omega) e kHalf,
      t1Eigenvalue_of_ne_zero_eq_ofReal_mul_I e hkHalf_ne]
    have hsin0 : Real.sin (2 * Real.pi * (kHalf : ℕ) / K) = 0 :=
      (sin_two_pi_mul_div_eq_zero_iff (by dsimp [kHalf]; omega) kHalf.isLt).mpr
        (by dsimp [kHalf]; omega)
    simp [hsin0]
  exact ⟨hKne,
    (exists_mulVec_eq_smul_real_iff_map_complex (cyclicImbalanceMatrix K e) ((K : ℝ) / 2)).mpr hv0,
    (exists_mulVec_eq_smul_real_iff_map_complex (cyclicImbalanceMatrix K e) 0).mpr hw_comp⟩

/-- General `Even K` (`K ≥ 2`) failure of Lemma 3 for $T_2$: both `f + (K - 1) * g` and `g - f`
are distinct real eigenvalues of `cyclicShiftAffinityMatrix K f g` whenever `0 ≤ g < f`. -/
theorem cyclicShiftAffinityMatrix_even_two_real_eigenvalues {K : ℕ} (hK : 2 ≤ K) (heven : Even K)
    {f g : ℝ} (hg : 0 ≤ g) (hgf : g < f) :
    (f + (K - 1 : ℕ) * g ≠ g - f) ∧
      (∃ v : Fin K → ℝ, v ≠ 0 ∧
        cyclicShiftAffinityMatrix K f g *ᵥ v = (f + (K - 1 : ℕ) * g) • v) ∧
      (∃ w : Fin K → ℝ, w ≠ 0 ∧
        cyclicShiftAffinityMatrix K f g *ᵥ w = (g - f) • w) := by
  have hne : f + (K - 1 : ℕ) * g ≠ g - f := by
    have hfpos : 0 < f := lt_of_le_of_lt hg hgf
    have hKm2 : (0 : ℝ) ≤ (K - 2 : ℕ) := Nat.cast_nonneg _
    have h1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ K)]; simp
    have h2 : ((K - 2 : ℕ) : ℝ) = (K : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ K)]; simp
    intro heq
    rw [h1] at heq
    have hzero : 2 * f + (K - 2 : ℕ) * g = 0 := by rw [h2]; linarith
    nlinarith [mul_nonneg hKm2 hg]
  have hv0 : ∃ v : Fin K → ℂ, v ≠ 0 ∧
      (cyclicShiftAffinityMatrix K f g).map Complex.ofReal *ᵥ v =
        ((f + (K - 1 : ℕ) * g : ℝ) : ℂ) • v := by
    refine ⟨fourierMode K ⟨0, by omega⟩, fourierMode_ne_zero (by omega) _, ?_⟩
    rw [cyclicShiftAffinityMatrix_mulVec_fourierMode hK f g ⟨0, by omega⟩]
    simp [t2Eigenvalue]
  obtain ⟨m, hm⟩ := heven
  let kHalf : Fin K := ⟨m, by omega⟩
  have hkHalf_ne : (kHalf : ℕ) ≠ 0 := by dsimp [kHalf]; omega
  have hw_comp : ∃ w : Fin K → ℂ, w ≠ 0 ∧
      (cyclicShiftAffinityMatrix K f g).map Complex.ofReal *ᵥ w = ((g - f : ℝ) : ℂ) • w := by
    refine ⟨fourierMode K kHalf, fourierMode_ne_zero (by omega) kHalf, ?_⟩
    rw [cyclicShiftAffinityMatrix_mulVec_fourierMode hK f g kHalf,
      t2Eigenvalue_of_ne_zero f g hkHalf_ne]
    have harg : (2 * Real.pi * Complex.I * (kHalf : ℕ) / K : ℂ) = Real.pi * Complex.I := by
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk2c : (K : ℂ) = 2 * (m : ℂ) := by exact_mod_cast (by omega : K = 2 * m)
      dsimp [kHalf]
      rw [hk2c]
      field_simp [hm0]
    rw [harg, Complex.exp_pi_mul_I]
    push_cast
    ring_nf
  exact ⟨hne,
    (exists_mulVec_eq_smul_real_iff_map_complex (cyclicShiftAffinityMatrix K f g) _).mpr hv0,
    (exists_mulVec_eq_smul_real_iff_map_complex (cyclicShiftAffinityMatrix K f g) _).mpr hw_comp⟩

/-- Concrete `K = 4`, `e = 3 / 4` counterexample to Lemma 3 for $T_1$: $T_1(4, 3/4)$ has two
distinct real eigenvalues `2` and `0`. -/
theorem cyclicImbalanceMatrix_four_counterexample :
    (3 / 4 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
      (∃ v : Fin 4 → ℝ, v ≠ 0 ∧ cyclicImbalanceMatrix 4 (3 / 4) *ᵥ v = (2 : ℝ) • v) ∧
      (∃ w : Fin 4 → ℝ, w ≠ 0 ∧ cyclicImbalanceMatrix 4 (3 / 4) *ᵥ w = (0 : ℝ) • w) ∧
      ¬ (∃! μ : ℝ, ∃ v : Fin 4 → ℂ, v ≠ 0 ∧
        (cyclicImbalanceMatrix 4 (3 / 4)).map Complex.ofReal *ᵥ v = (μ : ℂ) • v) := by
  obtain ⟨_, hv, hw⟩ :=
    cyclicImbalanceMatrix_even_two_real_eigenvalues (K := 4) (by omega) ⟨2, rfl⟩ (3 / 4)
  rw [show ((4 : ℕ) : ℝ) / 2 = 2 by norm_num] at hv
  refine ⟨⟨by norm_num, by norm_num⟩, hv, hw, ?_⟩
  rintro ⟨μ, _, huniq⟩
  have h2 := huniq 2 ((exists_mulVec_eq_smul_real_iff_map_complex _ 2).mp hv)
  have h0 := huniq 0 ((exists_mulVec_eq_smul_real_iff_map_complex _ 0).mp hw)
  linarith

/-- Concrete `K = 4`, `f = 2`, `g = 1` counterexample to Lemma 3 for $T_2$: $T_2(4, 2, 1)$ has
two distinct real eigenvalues `5` and `-1`. -/
theorem cyclicShiftAffinityMatrix_four_counterexample :
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧
      (∃ v : Fin 4 → ℝ, v ≠ 0 ∧ cyclicShiftAffinityMatrix 4 2 1 *ᵥ v = (5 : ℝ) • v) ∧
      (∃ w : Fin 4 → ℝ, w ≠ 0 ∧ cyclicShiftAffinityMatrix 4 2 1 *ᵥ w = (-1 : ℝ) • w) ∧
      ¬ (∃! μ : ℝ, ∃ v : Fin 4 → ℂ, v ≠ 0 ∧
        (cyclicShiftAffinityMatrix 4 2 1).map Complex.ofReal *ᵥ v = (μ : ℂ) • v) := by
  obtain ⟨_, hv, hw⟩ := cyclicShiftAffinityMatrix_even_two_real_eigenvalues (K := 4) (by omega)
    ⟨2, rfl⟩ (f := 2) (g := 1) (by norm_num) (by norm_num)
  rw [show (2 + ((4 - 1 : ℕ) : ℝ) * 1 : ℝ) = 5 by norm_num] at hv
  rw [show (1 - 2 : ℝ) = -1 by norm_num] at hw
  refine ⟨by norm_num, by norm_num, hv, hw, ?_⟩
  rintro ⟨μ, _, huniq⟩
  have h5 := huniq 5 ((exists_mulVec_eq_smul_real_iff_map_complex _ 5).mp hv)
  have hm1 := huniq (-1) ((exists_mulVec_eq_smul_real_iff_map_complex _ (-1)).mp hw)
  linarith

/-- Sharp `Odd K` characterization for the non-zeroth eigenvalues of $T_1$ (`K ≥ 3`,
`e ∈ (1/2, 1)`): all `K - 1` remaining eigenvalues are strictly purely imaginary
(`re = 0 ∧ im ≠ 0`) if and only if `Odd K`. -/
theorem t1Eigenvalue_im_ne_zero_iff_odd {K : ℕ} (hK : 3 ≤ K) {e : ℝ}
    (he : e ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    (∀ k : Fin K, (k : ℕ) ≠ 0 →
        (t1Eigenvalue K e k).re = 0 ∧ (t1Eigenvalue K e k).im ≠ 0) ↔
      Odd K := by
  have he_ne : 2 * e - 1 ≠ 0 := by linarith [he.1]
  constructor
  · intro hall
    by_contra hnot
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hnot
    let kHalf : Fin K := ⟨m, by omega⟩
    have hk_ne : (kHalf : ℕ) ≠ 0 := by dsimp [kHalf]; omega
    have him := (hall kHalf hk_ne).2
    rw [(t1Eigenvalue_re_im_of_ne_zero e hk_ne).2] at him
    have hsin : Real.sin (2 * Real.pi * (kHalf : ℕ) / K) = 0 :=
      (sin_two_pi_mul_div_eq_zero_iff (by dsimp [kHalf]; omega) kHalf.isLt).mpr
        (by dsimp [kHalf]; omega)
    exact him (by rw [hsin, mul_zero])
  · intro hodd k hk_ne
    rw [(t1Eigenvalue_re_im_of_ne_zero e hk_ne).1, (t1Eigenvalue_re_im_of_ne_zero e hk_ne).2]
    refine ⟨rfl, mul_ne_zero he_ne ?_⟩
    intro hsin
    have h2k := (sin_two_pi_mul_div_eq_zero_iff (Nat.pos_of_ne_zero hk_ne) k.isLt).mp hsin
    exact Nat.not_odd_iff_even.mpr ⟨k, by omega⟩ hodd

/-- Sharp `Odd K` characterization for the non-zeroth eigenvalues of $T_2$ (`K ≥ 2`, `g < f`):
all `K - 1` remaining eigenvalues have nonzero imaginary part if and only if `Odd K`. -/
theorem t2Eigenvalue_im_ne_zero_iff_odd {K : ℕ} (hK : 2 ≤ K) {f g : ℝ} (hgf : g < f) :
    (∀ k : Fin K, (k : ℕ) ≠ 0 → (t2Eigenvalue K f g k).im ≠ 0) ↔ Odd K := by
  have hfg_ne : f - g ≠ 0 := sub_ne_zero.mpr hgf.ne'
  constructor
  · intro hall
    by_contra hnot
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hnot
    let kHalf : Fin K := ⟨m, by omega⟩
    have hk_ne : (kHalf : ℕ) ≠ 0 := by dsimp [kHalf]; omega
    have him := hall kHalf hk_ne
    rw [t2Eigenvalue_im_of_ne_zero f g hk_ne] at him
    have hsin : Real.sin (2 * Real.pi * (kHalf : ℕ) / K) = 0 :=
      (sin_two_pi_mul_div_eq_zero_iff (by dsimp [kHalf]; omega) kHalf.isLt).mpr
        (by dsimp [kHalf]; omega)
    exact him (by rw [hsin, mul_zero])
  · intro hodd k hk_ne
    rw [t2Eigenvalue_im_of_ne_zero f g hk_ne]
    refine mul_ne_zero hfg_ne ?_
    intro hsin
    have h2k := (sin_two_pi_mul_div_eq_zero_iff (Nat.pos_of_ne_zero hk_ne) k.isLt).mp hsin
    exact Nat.not_odd_iff_even.mpr ⟨k, by omega⟩ hodd

/-- Sharp Lemma 3 repair for $T_1$: for `K ≥ 3` and `e ∈ (1/2, 1)`, `(cyclicImbalanceMatrix K
e).map Complex.ofReal` has a unique real eigenvalue (namely `K / 2`, with all remaining
eigenvalues strictly purely imaginary) if and only if `Odd K`. -/
theorem existsUnique_real_eigenvalue_cyclicImbalanceMatrix_iff_odd {K : ℕ} (hK : 3 ≤ K) {e : ℝ}
    (he : e ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    (∃! μ : ℝ, ∃ v : Fin K → ℂ, v ≠ 0 ∧
        (cyclicImbalanceMatrix K e).map Complex.ofReal *ᵥ v = (μ : ℂ) • v) ↔
      Odd K := by
  constructor
  · intro huniq
    by_contra hnot
    have heven : Even K := Nat.not_odd_iff_even.mp hnot
    obtain ⟨m, hm⟩ := heven
    have htwo := cyclicImbalanceMatrix_even_two_real_eigenvalues (by omega) ⟨m, hm⟩ e
    rcases huniq with ⟨μ, _, hμ⟩
    have h1 := hμ ((K : ℝ) / 2) ((exists_mulVec_eq_smul_real_iff_map_complex _ _).mp htwo.2.1)
    have h2 := hμ 0 ((exists_mulVec_eq_smul_real_iff_map_complex _ _).mp htwo.2.2)
    exact htwo.1 (h1.trans h2.symm)
  · intro hodd
    refine ⟨(K : ℝ) / 2, ?_, ?_⟩
    · refine ⟨fourierMode K ⟨0, by omega⟩, fourierMode_ne_zero (by omega) _, ?_⟩
      rw [cyclicImbalanceMatrix_mulVec_fourierMode hK e ⟨0, by omega⟩]
      simp [t1Eigenvalue]
    · intro μ hμ
      obtain ⟨k, hk⟩ := (exists_mulVec_eq_smul_cyclicImbalanceMatrix_iff hK e (μ : ℂ)).mp hμ
      by_cases hk0 : (k : ℕ) = 0
      · have hval : t1Eigenvalue K e k = ((K : ℝ) / 2 : ℂ) := by simp [t1Eigenvalue, hk0]
        rw [hval] at hk
        exact_mod_cast hk
      · have him := ((t1Eigenvalue_im_ne_zero_iff_odd hK he).mpr hodd k hk0).2
        have hzero : (t1Eigenvalue K e k).im = 0 := by rw [← hk]; simp
        exact (him hzero).elim

/-- Sharp Lemma 3 repair for $T_2$: for `K ≥ 2` and `0 ≤ g < f`, `(cyclicShiftAffinityMatrix K
f g).map Complex.ofReal` has a unique real eigenvalue (namely `f + (K - 1) * g`, with all
remaining eigenvalues `(f - g) * exp(2πik/K)` non-real) if and only if `Odd K`. -/
theorem existsUnique_real_eigenvalue_cyclicShiftAffinityMatrix_iff_odd {K : ℕ} (hK : 2 ≤ K)
    {f g : ℝ} (hg : 0 ≤ g) (hgf : g < f) :
    (∃! μ : ℝ, ∃ v : Fin K → ℂ, v ≠ 0 ∧
        (cyclicShiftAffinityMatrix K f g).map Complex.ofReal *ᵥ v = (μ : ℂ) • v) ↔
      Odd K := by
  constructor
  · intro huniq
    by_contra hnot
    have heven : Even K := Nat.not_odd_iff_even.mp hnot
    have htwo := cyclicShiftAffinityMatrix_even_two_real_eigenvalues hK heven hg hgf
    rcases huniq with ⟨μ, _, hμ⟩
    have h1 := hμ (f + (K - 1 : ℕ) * g)
      ((exists_mulVec_eq_smul_real_iff_map_complex _ _).mp htwo.2.1)
    have h2 := hμ (g - f)
      ((exists_mulVec_eq_smul_real_iff_map_complex _ _).mp htwo.2.2)
    exact htwo.1 (h1.trans h2.symm)
  · intro hodd
    refine ⟨f + (K - 1 : ℕ) * g, ?_, ?_⟩
    · refine ⟨fourierMode K ⟨0, by omega⟩, fourierMode_ne_zero (by omega) _, ?_⟩
      rw [cyclicShiftAffinityMatrix_mulVec_fourierMode hK f g ⟨0, by omega⟩]
      simp [t2Eigenvalue]
    · intro μ hμ
      obtain ⟨k, hk⟩ :=
        (exists_mulVec_eq_smul_cyclicShiftAffinityMatrix_iff hK f g (μ : ℂ)).mp hμ
      by_cases hk0 : (k : ℕ) = 0
      · have hval : t2Eigenvalue K f g k = ((f + (K - 1 : ℕ) * g : ℝ) : ℂ) := by
          simp [t2Eigenvalue, hk0]
        rw [hval] at hk
        exact_mod_cast hk
      · have him := (t2Eigenvalue_im_ne_zero_iff_odd hK hgf).mpr hodd k hk0
        have hzero : (t2Eigenvalue K f g k).im = 0 := by rw [← hk]; simp
        exact (him hzero).elim

end Lemma3ParityRepairs

/-! ### 4. Belief-Propagation Eq. (8) Eigenvector Substitution and CNBT Bridges -/

section BPEigenvectorBridge

/-- Stacked BP message vector $\bm{\delta} \in \mathbb{C}^{K \times 2m}$ whose `d`-th row equals
`w d • fourierMode K (k d)`. -/
noncomputable def cyclicBPEigenMessage {V : Type*} (G : Digraph V) (K : ℕ)
    (k : G.toSimpleGraphInclusive.Dart → Fin K) (w : G.toSimpleGraphInclusive.Dart → ℂ) :
    Fin K × G.toSimpleGraphInclusive.Dart → ℂ :=
  fun p ↦ w p.2 * fourierMode K (k p.2) p.1

/-- Unapplied definitional formula for `cyclicBPEigenMessage`. -/
theorem cyclicBPEigenMessage_def {V : Type*} (G : Digraph V) (K : ℕ)
    (k : G.toSimpleGraphInclusive.Dart → Fin K) (w : G.toSimpleGraphInclusive.Dart → ℂ) :
    cyclicBPEigenMessage G K k w = fun p ↦ w p.2 * fourierMode K (k p.2) p.1 := by rfl

@[simp, grind =]
theorem cyclicBPEigenMessage_apply {V : Type*} (G : Digraph V) (K : ℕ)
    (k : G.toSimpleGraphInclusive.Dart → Fin K) (w : G.toSimpleGraphInclusive.Dart → ℂ)
    (a : Fin K) (d : G.toSimpleGraphInclusive.Dart) :
    cyclicBPEigenMessage G K k w (a, d) = w d * fourierMode K (k d) a := by rfl

/-- Orientation-adapted Fourier mode assigning `1` on strict outgoing darts and `-1` (`K - 1`) on
all other darts (`K ≥ 2`). -/
noncomputable def orientedCyclicMode {V : Type*} (G : Digraph V) (K : ℕ) [NeZero K]
    (d : G.toSimpleGraphInclusive.Dart) : Fin K := by
  classical exact if StrictOutAdj G d.fst d.snd then 1 else -1

@[simp]
theorem orientedCyclicMode_of_strictOutAdj {V : Type*} {G : Digraph V} {K : ℕ} [NeZero K]
    {d : G.toSimpleGraphInclusive.Dart} (hd : StrictOutAdj G d.fst d.snd) :
    orientedCyclicMode G K d = 1 := by
  classical simp [orientedCyclicMode, hd]

@[simp]
theorem orientedCyclicMode_of_not_strictOutAdj {V : Type*} {G : Digraph V} {K : ℕ} [NeZero K]
    {d : G.toSimpleGraphInclusive.Dart} (hd : ¬ StrictOutAdj G d.fst d.snd) :
    orientedCyclicMode G K d = -1 := by
  classical simp [orientedCyclicMode, hd]

private lemma fin_one_val_eq {K : ℕ} (hK : 2 ≤ K) [NeZero K] : ((1 : Fin K) : ℕ) = 1 := by
  simp [Nat.mod_eq_of_lt (by omega : 1 < K)]

private lemma fin_neg_one_val_eq {K : ℕ} (hK : 2 ≤ K) [NeZero K] :
    ((-1 : Fin K) : ℕ) = K - 1 := by
  rw [Fin.val_neg, fin_one_val_eq hK]
  simp [show K ≠ 1 by omega]

private lemma bpMat_row_cyclicBPEigenMessage {V : Type*} (G : Digraph V) (K : ℕ)
    (k : G.toSimpleGraphInclusive.Dart → Fin K) (w : G.toSimpleGraphInclusive.Dart → ℂ)
    (d : G.toSimpleGraphInclusive.Dart) :
    (fun a : Fin K ↦ bpMat (cyclicBPEigenMessage G K k w) d a) = w d • fourierMode K (k d) := by
  ext a
  simp [bpMat_apply, cyclicBPEigenMessage_apply]

/-- General BP Eq. (8) Sylvester diagonalization for $T_1$ (`K ≥ 3`) under arbitrary Fourier mode
assignment `k : Dart → Fin K`. -/
theorem t1_bpMat_mul_transpose_eq_mul_diagonal {V : Type*} (G : Digraph V)
    [Fintype G.toSimpleGraphInclusive.Dart] [DecidableEq G.toSimpleGraphInclusive.Dart]
    {K : ℕ} (hK : 3 ≤ K) (e : ℝ)
    (k : G.toSimpleGraphInclusive.Dart → Fin K) (w : G.toSimpleGraphInclusive.Dart → ℂ) :
    nonBacktrackingMatrix G.toSimpleGraphInclusive ℂ * bpMat (cyclicBPEigenMessage G K k w) *
        ((cyclicImbalanceMatrix K e).map Complex.ofReal)ᵀ =
      nonBacktrackingMatrix G.toSimpleGraphInclusive ℂ *
        Matrix.diagonal (fun d ↦ t1Eigenvalue K e (k d)) *
        bpMat (cyclicBPEigenMessage G K k w) := by
  refine mul_bpMat_mul_transpose_eq_mul_diagonal_mul _ _ _ _ fun d ↦ ?_
  rw [bpMat_row_cyclicBPEigenMessage, Matrix.mulVec_smul,
    cyclicImbalanceMatrix_mulVec_fourierMode hK e (k d), smul_comm]

/-- General BP Eq. (8) Sylvester diagonalization for $T_2$ (`K ≥ 2`) under arbitrary Fourier mode
assignment `k : Dart → Fin K`. -/
theorem t2_bpMat_mul_transpose_eq_mul_diagonal {V : Type*} (G : Digraph V)
    [Fintype G.toSimpleGraphInclusive.Dart] [DecidableEq G.toSimpleGraphInclusive.Dart]
    {K : ℕ} (hK : 2 ≤ K) (f g : ℝ)
    (k : G.toSimpleGraphInclusive.Dart → Fin K) (w : G.toSimpleGraphInclusive.Dart → ℂ) :
    nonBacktrackingMatrix G.toSimpleGraphInclusive ℂ * bpMat (cyclicBPEigenMessage G K k w) *
        ((cyclicShiftAffinityMatrix K f g).map Complex.ofReal)ᵀ =
      nonBacktrackingMatrix G.toSimpleGraphInclusive ℂ *
        Matrix.diagonal (fun d ↦ t2Eigenvalue K f g (k d)) *
        bpMat (cyclicBPEigenMessage G K k w) := by
  refine mul_bpMat_mul_transpose_eq_mul_diagonal_mul _ _ _ _ fun d ↦ ?_
  rw [bpMat_row_cyclicBPEigenMessage, Matrix.mulVec_smul,
    cyclicShiftAffinityMatrix_mulVec_fourierMode hK f g (k d), smul_comm]

private lemma t1Eigenvalue_orientedCyclicMode_eq {V : Type*} (G : Digraph V)
    (hG : G.IsOriented) {K : ℕ} [NeZero K] (hK : 3 ≤ K) (e : ℝ)
    (d : G.toSimpleGraphInclusive.Dart) :
    t1Eigenvalue K e (orientedCyclicMode G K d) =
      (((2 * e - 1) * Real.sin (2 * Real.pi / K) : ℝ) : ℂ) * dartWeight G Complex.I d := by
  have h1v : ((1 : Fin K) : ℕ) = 1 := fin_one_val_eq (by omega)
  have hm1v : ((-1 : Fin K) : ℕ) = K - 1 := fin_neg_one_val_eq (by omega)
  have hk_ne_one : ((1 : Fin K) : ℕ) ≠ 0 := by rw [h1v]; omega
  have hk_ne_sub : ((-1 : Fin K) : ℕ) ≠ 0 := by rw [hm1v]; omega
  have hsin_sub : Real.sin (2 * Real.pi * ((K - 1 : ℕ) : ℝ) / K) =
      -Real.sin (2 * Real.pi / K) := by
    have hKpos : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ K)]; simp
    have h2 : 2 * Real.pi * ((K : ℝ) - 1) / K = 2 * Real.pi - 2 * Real.pi / K := by
      field_simp [hKpos]
    rw [h1, h2, Real.sin_two_pi_sub]
  rcases dart_trichotomy G d with hd | hd | hd
  · rw [orientedCyclicMode_of_strictOutAdj hd, t1Eigenvalue_of_ne_zero_eq_ofReal_mul_I e hk_ne_one,
      h1v, dartWeight_of_strictOutAdj Complex.I hd]
    simp
  · rw [orientedCyclicMode_of_not_strictOutAdj hd.not_strictOutAdj,
      t1Eigenvalue_of_ne_zero_eq_ofReal_mul_I e hk_ne_sub, hm1v, hsin_sub,
      dartWeight_of_strictInAdj Complex.I hd]
    simp
  · exact absurd (biAdj_iff.mp hd).2 (hG.not_adj_symm (biAdj_iff.mp hd).1)

private lemma t2Eigenvalue_orientedCyclicMode_eq {V : Type*} (G : Digraph V)
    (hG : G.IsOriented) {K : ℕ} [NeZero K] (hK : 2 ≤ K) (f g : ℝ)
    (d : G.toSimpleGraphInclusive.Dart) :
    t2Eigenvalue K f g (orientedCyclicMode G K d) =
      ((f - g : ℝ) : ℂ) * dartWeight G (cyclicRoot K) d := by
  have h1v : ((1 : Fin K) : ℕ) = 1 := fin_one_val_eq hK
  have hm1v : ((-1 : Fin K) : ℕ) = K - 1 := fin_neg_one_val_eq hK
  have hk_ne_one : ((1 : Fin K) : ℕ) ≠ 0 := by rw [h1v]; omega
  have hk_ne_sub : ((-1 : Fin K) : ℕ) ≠ 0 := by rw [hm1v]; omega
  have hstar : star (cyclicRoot K) =
      Complex.exp (2 * Real.pi * Complex.I * ((K - 1 : ℕ) : ℂ) / K) := by
    have hroot : cyclicRoot K ≠ 0 := by
      intro h0
      have hn := norm_cyclicRoot K
      rw [h0, norm_zero] at hn
      norm_num at hn
    have hpow : cyclicRoot K ^ (K - 1) = (cyclicRoot K)⁻¹ := by
      apply mul_right_cancel₀ hroot
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ K), cyclicRoot_pow_eq_one (by omega),
        inv_mul_cancel₀ hroot]
    have hm : cyclicRoot K * star (cyclicRoot K) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_cyclicRoot]
      norm_num
    have hst : star (cyclicRoot K) = (cyclicRoot K)⁻¹ := (inv_eq_of_mul_eq_one_right hm).symm
    rw [hst, ← hpow, cyclicRoot_pow_eq_exp]
  rcases dart_trichotomy G d with hd | hd | hd
  · rw [orientedCyclicMode_of_strictOutAdj hd, t2Eigenvalue_of_ne_zero f g hk_ne_one, h1v,
      dartWeight_of_strictOutAdj _ hd, cyclicRoot_def]
    simp
  · rw [orientedCyclicMode_of_not_strictOutAdj hd.not_strictOutAdj,
      t2Eigenvalue_of_ne_zero f g hk_ne_sub, hm1v, dartWeight_of_strictInAdj _ hd, hstar]
  · exact absurd (biAdj_iff.mp hd).2 (hG.not_adj_symm (biAdj_iff.mp hd).1)

/-- Exact BP Eq. (8) bridge to $B_i$ for $T_1$ (`K ≥ 3`) on any oriented finite digraph `G`:
with `α = i` and scaling `c = (2e - 1) sin(2π/K)`, the Kronecker fixed-point equation
`δ = (T₁ ⊗ B) *ᵥ δ` is equivalent to `bpMat δ = c • (complexNonBacktrackingMatrix G i * bpMat δ)`.
-/
theorem isOriented_t1_kronecker_iff_bpMat_eq_smul_complexNonBacktrackingMatrix {V : Type*}
    (G : Digraph V) [Fintype G.toSimpleGraphInclusive.Dart] (hG : G.IsOriented)
    {K : ℕ} [NeZero K] (hK : 3 ≤ K) (e : ℝ) (w : G.toSimpleGraphInclusive.Dart → ℂ) :
    let δ := cyclicBPEigenMessage G K (orientedCyclicMode G K) w
    let c : ℂ := (((2 * e - 1) * Real.sin (2 * Real.pi / K) : ℝ) : ℂ)
    δ = Matrix.kroneckerMap (· * ·) ((cyclicImbalanceMatrix K e).map Complex.ofReal)
        (nonBacktrackingMatrix G.toSimpleGraphInclusive ℂ) *ᵥ δ ↔
      bpMat δ = c • (complexNonBacktrackingMatrix G Complex.I * bpMat δ) := by
  intro δ c
  refine eq_kroneckerMap_nonBacktrackingMatrix_iff_bpMat_eq_smul_complexNonBacktrackingMatrix_mul
    G Complex.I c ((cyclicImbalanceMatrix K e).map Complex.ofReal) δ fun d ↦ ?_
  rw [bpMat_row_cyclicBPEigenMessage, Matrix.mulVec_smul,
    cyclicImbalanceMatrix_mulVec_fourierMode hK e (orientedCyclicMode G K d),
    t1Eigenvalue_orientedCyclicMode_eq G hG hK e d, smul_comm]

/-- `K = 4` specialization of
`isOriented_t1_kronecker_iff_bpMat_eq_smul_complexNonBacktrackingMatrix` with scaling
`c = 2 * e - 1` and `α = Complex.I`. -/
theorem isOriented_t1_four_kronecker_iff_bpMat_eq_smul_complexNonBacktrackingMatrix {V : Type*}
    (G : Digraph V) [Fintype G.toSimpleGraphInclusive.Dart] (hG : G.IsOriented)
    (e : ℝ) (w : G.toSimpleGraphInclusive.Dart → ℂ) :
    let δ := cyclicBPEigenMessage G 4 (orientedCyclicMode G 4) w
    δ = Matrix.kroneckerMap (· * ·) ((cyclicImbalanceMatrix 4 e).map Complex.ofReal)
        (nonBacktrackingMatrix G.toSimpleGraphInclusive ℂ) *ᵥ δ ↔
      bpMat δ = ((2 * e - 1 : ℝ) : ℂ) •
        (complexNonBacktrackingMatrix G Complex.I * bpMat δ) := by
  have h := isOriented_t1_kronecker_iff_bpMat_eq_smul_complexNonBacktrackingMatrix G hG
    (K := 4) (by omega) e w
  have hsin : Real.sin (2 * Real.pi / ((4 : ℕ) : ℝ)) = 1 := by
    have : (2 * Real.pi / ((4 : ℕ) : ℝ)) = Real.pi / 2 := by norm_num; ring
    rw [this, Real.sin_pi_div_two]
  have hc : (((2 * e - 1) * Real.sin (2 * Real.pi / ((4 : ℕ) : ℝ)) : ℝ) : ℂ) =
      ((2 * e - 1 : ℝ) : ℂ) := by
    rw [hsin, mul_one]
  dsimp only at h ⊢
  rw [hc] at h
  exact h

/-- Exact BP Eq. (8) bridge to $B_{\zeta_K}$ for $T_2$ (`K ≥ 2`) on any oriented finite digraph
`G`: with `α = exp(2πi/K)` and scaling `c = f - g`, `δ = (T₂ ⊗ B) *ᵥ δ` is equivalent to
`bpMat δ = (f - g) • (complexNonBacktrackingMatrix G (cyclicRoot K) * bpMat δ)`. -/
theorem isOriented_t2_kronecker_iff_bpMat_eq_smul_complexNonBacktrackingMatrix {V : Type*}
    (G : Digraph V) [Fintype G.toSimpleGraphInclusive.Dart] (hG : G.IsOriented)
    {K : ℕ} [NeZero K] (hK : 2 ≤ K) (f g : ℝ) (w : G.toSimpleGraphInclusive.Dart → ℂ) :
    let δ := cyclicBPEigenMessage G K (orientedCyclicMode G K) w
    δ = Matrix.kroneckerMap (· * ·) ((cyclicShiftAffinityMatrix K f g).map Complex.ofReal)
        (nonBacktrackingMatrix G.toSimpleGraphInclusive ℂ) *ᵥ δ ↔
      bpMat δ = ((f - g : ℝ) : ℂ) •
        (complexNonBacktrackingMatrix G (cyclicRoot K) * bpMat δ) := by
  intro δ
  refine eq_kroneckerMap_nonBacktrackingMatrix_iff_bpMat_eq_smul_complexNonBacktrackingMatrix_mul
    G (cyclicRoot K) ((f - g : ℝ) : ℂ)
    ((cyclicShiftAffinityMatrix K f g).map Complex.ofReal) δ fun d ↦ ?_
  rw [bpMat_row_cyclicBPEigenMessage, Matrix.mulVec_smul,
    cyclicShiftAffinityMatrix_mulVec_fourierMode hK f g (orientedCyclicMode G K d),
    t2Eigenvalue_orientedCyclicMode_eq G hG hK f g d, smul_comm]

/-- `K = 4` specialization of
`isOriented_t2_kronecker_iff_bpMat_eq_smul_complexNonBacktrackingMatrix` identifying
`cyclicRoot 4 = Complex.I` with scaling `c = f - g`. -/
theorem isOriented_t2_four_kronecker_iff_bpMat_eq_smul_complexNonBacktrackingMatrix {V : Type*}
    (G : Digraph V) [Fintype G.toSimpleGraphInclusive.Dart] (hG : G.IsOriented)
    (f g : ℝ) (w : G.toSimpleGraphInclusive.Dart → ℂ) :
    let δ := cyclicBPEigenMessage G 4 (orientedCyclicMode G 4) w
    δ = Matrix.kroneckerMap (· * ·) ((cyclicShiftAffinityMatrix 4 f g).map Complex.ofReal)
        (nonBacktrackingMatrix G.toSimpleGraphInclusive ℂ) *ᵥ δ ↔
      bpMat δ = ((f - g : ℝ) : ℂ) • (complexNonBacktrackingMatrix G Complex.I * bpMat δ) := by
  have h := isOriented_t2_kronecker_iff_bpMat_eq_smul_complexNonBacktrackingMatrix G hG
    (K := 4) (by omega) f g w
  dsimp only at h ⊢
  rw [cyclicRoot_four] at h
  exact h

end BPEigenvectorBridge

end Papers.arxiv_2507_12503
