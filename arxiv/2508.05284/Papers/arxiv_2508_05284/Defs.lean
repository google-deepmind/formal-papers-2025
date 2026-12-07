module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Abbondati, Eleonora Guerrini, Romain
   Lebreton, "Simultaneous Rational Function Codes: Improved Analysis Beyond Half the Minimum
   Distance with Multiplicities and Poles", arXiv:2508.05284 (v1),
   https://arxiv.org/abs/2508.05284v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.RationalFunction.PolynomialQuotient
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Polynomial.Content

/-!
# Simultaneous Multiplicity Rational Function Codes: Distance, Problem, and Minimum Distance

This module formalizes the foundational definitions, reconstruction problem, code construction,
injective encoding, and minimum-distance lower bound for simultaneous multiplicity rational
function codes over a field `F` under standard Lean axioms:

1. **Nodal modulus and minimal-error-index distance (`nodalModulus`, `SrfWord`, `srfErrorSupport`,
   `srfErrorVal`, `srfErrorLocator`, `srfTruthLocator`, `srfDist`)**: the product modulus
   `M(X) = ∏ j, (X - α_j)^{λ_j}`, the ambient matrix word space of modular reductions, the error
   support `ξ`, minimal error indices `μ_j`, monic error locator `Λ`, complementary truth locator
   `Y = M / Λ`, and metric `d(R₁, R₂) = ∂(Λ)`.
2. **Simultaneous rational function codes and SRFRwE (`srfEval`, `IsReducedTuple`, `srfCode`,
   `IsSrfrweSolution`, `isSrfrweSolution_iff_mem_srfCode_and_dist_le`)**: modular evaluation of
   rational function tuples sharing a common denominator coprime to `M`, reducedness equivalence
   with polynomial `gcd`, injective encoding up to scalar units when `d_f + d_g ≤ L + 1`, and the
   equivalence between simultaneous rational function reconstruction with errors and bounded
   distance decoding of `SRF_ℓ(M; d_f, d_g)`.
3. **Minimum distance bound (`lt_srfDist_of_mem_srfCode`, `le_srfDist_add_of_mem_srfCode`)**: any
   two distinct codewords `C₁, C₂ ∈ SRF_ℓ(M; d_f, d_g)` satisfy `d(C₁, C₂) > L - d_f - d_g + 1`.

## Main declarations

* `Papers.arxiv_2508_05284.nodalModulus`, `Papers.arxiv_2508_05284.monic_nodalModulus`,
  `Papers.arxiv_2508_05284.ne_zero_nodalModulus`,
  `Papers.arxiv_2508_05284.natDegree_nodalModulus`.
* `Papers.arxiv_2508_05284.SrfWord`, `Papers.arxiv_2508_05284.srfErrorSupport`,
  `Papers.arxiv_2508_05284.srfErrorVal`, `Papers.arxiv_2508_05284.srfErrorLocator`,
  `Papers.arxiv_2508_05284.srfTruthLocator`, `Papers.arxiv_2508_05284.srfDist`,
  `Papers.arxiv_2508_05284.srfDist_triangle`.
* `Papers.arxiv_2508_05284.srfEval`, `Papers.arxiv_2508_05284.IsReducedTuple`,
  `Papers.arxiv_2508_05284.isReducedTuple_iff_gcd`, `Papers.arxiv_2508_05284.srfCode`,
  `Papers.arxiv_2508_05284.ratFunc_eq_of_srfEval_eq`,
  `Papers.arxiv_2508_05284.unit_smul_of_srfEval_eq`.
* `Papers.arxiv_2508_05284.IsSrfrweSolution`,
  `Papers.arxiv_2508_05284.isSrfrweSolution_iff_mem_srfCode_and_dist_le`.
* `Papers.arxiv_2508_05284.lt_srfDist_of_mem_srfCode`,
  `Papers.arxiv_2508_05284.le_srfDist_add_of_mem_srfCode`.

## Source correspondence

* `arXiv:2508.05284v1` (`main.tex`):
  - Section 1.1 (lines 367–400): `nodalModulus`,
    `IsReducedTuple`, `isReducedTuple_iff_gcd`.
  - Definition 1.1 (lines 415–426): `SrfWord`, `srfErrorSupport`,
    `srfErrorVal`, `srfErrorLocator`, `srfTruthLocator`, `srfDist`.
  - Problem 1.2 (lines 430–441): `IsSrfrweSolution`.
  - Definition 2.1 (lines 501–523): `srfEval`, `srfCode`,
    `ratFunc_eq_of_srfEval_eq`, `unit_smul_of_srfEval_eq`.
  - Remark 2.2 (lines 534–538): `isSrfrweSolution_iff_mem_srfCode_and_dist_le`.
  - Lemma 2.4 (lines 609–622): `lt_srfDist_of_mem_srfCode`,
    `le_srfDist_add_of_mem_srfCode`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_05284

open Polynomial

/-! ### 1. Nodal Modulus, Minimal-Error-Index Distance, and Error Locator -/

section DistanceAndLocator

/-- Ambient quotient word space `(j : ι) → Fin ℓ → F[X] ⧸ Ideal.span {(X - C (α j)) ^ lam j}`
modeling `ℓ × n` matrices of modular reductions around evaluation points `α j` with precision
`lam j`. -/
abbrev SrfWord (F : Type*) {ι : Type*} [Field F] (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ) : Type _ :=
  (j : ι) → Fin ℓ → F[X] ⧸ Ideal.span {(X - C (α j)) ^ lam j}

variable {F ι : Type*} [Field F]

private theorem natDegree_prod_X_sub_C_pow [Fintype ι] (α : ι → F) (e : ι → ℕ) :
    (∏ j : ι, (X - C (α j)) ^ e j).natDegree = ∑ j : ι, e j := by
  rw [natDegree_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (α j)).pow _]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Product modulus `M(X) = ∏ j : ι, (X - C (α j)) ^ lam j` associated with evaluation points `α`
and multiplicities `lam`. -/
@[expose]
def nodalModulus [Fintype ι] (α : ι → F) (lam : ι → ℕ) : F[X] :=
  ∏ j : ι, (X - C (α j)) ^ lam j

/-- Product expansion of `nodalModulus`. -/
theorem nodalModulus_def [Fintype ι] (α : ι → F) (lam : ι → ℕ) :
    nodalModulus α lam = ∏ j : ι, (X - C (α j)) ^ lam j :=
  rfl

/-- `nodalModulus α lam` is monic. -/
theorem monic_nodalModulus [Fintype ι] (α : ι → F) (lam : ι → ℕ) :
    (nodalModulus α lam).Monic :=
  monic_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (α j)).pow _

/-- `nodalModulus α lam` is nonzero. -/
theorem ne_zero_nodalModulus [Fintype ι] (α : ι → F) (lam : ι → ℕ) :
    nodalModulus α lam ≠ 0 :=
  (monic_nodalModulus α lam).ne_zero

/-- The degree `natDegree (nodalModulus α lam)` equals `∑ j : ι, lam j`. -/
@[simp, grind =]
theorem natDegree_nodalModulus [Fintype ι] (α : ι → F) (lam : ι → ℕ) :
    (nodalModulus α lam).natDegree = ∑ j : ι, lam j :=
  natDegree_prod_X_sub_C_pow α lam

/-- Each local power `(X - C (α j)) ^ lam j` divides `nodalModulus α lam`. -/
theorem pow_X_sub_C_dvd_nodalModulus [Fintype ι] (α : ι → F) (lam : ι → ℕ) (j : ι) :
    (X - C (α j)) ^ lam j ∣ nodalModulus α lam :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ j)

/-- Error support `ξ_{R₁, R₂} = {j : ι | R₁ j ≠ R₂ j}` of two words `R₁, R₂`. -/
def srfErrorSupport [Fintype ι] (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ)
    (R₁ R₂ : SrfWord F α lam ℓ) : Finset ι := by
  classical exact Finset.univ.filter fun j ↦ R₁ j ≠ R₂ j

/-- Definitional expansion of `srfErrorSupport`. -/
theorem srfErrorSupport_def [Fintype ι] (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ)
    (R₁ R₂ : SrfWord F α lam ℓ) :
    srfErrorSupport α lam ℓ R₁ R₂ = by
      classical exact Finset.univ.filter fun j ↦ R₁ j ≠ R₂ j := by
  rfl

/-- Membership in `srfErrorSupport` holds if and only if the `j`-th columns differ. -/
@[simp, grind =]
theorem mem_srfErrorSupport_iff [Fintype ι] {α : ι → F} {lam : ι → ℕ} {ℓ : ℕ}
    {R₁ R₂ : SrfWord F α lam ℓ} {j : ι} :
    j ∈ srfErrorSupport α lam ℓ R₁ R₂ ↔ R₁ j ≠ R₂ j := by
  classical simp [srfErrorSupport]

/-- The error support of a word with itself is empty. -/
@[simp]
theorem srfErrorSupport_self [Fintype ι] (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ)
    (R : SrfWord F α lam ℓ) : srfErrorSupport α lam ℓ R R = ∅ := by
  ext j; simp

/-- Symmetry of `srfErrorSupport`. -/
theorem srfErrorSupport_comm [Fintype ι] (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ)
    (R₁ R₂ : SrfWord F α lam ℓ) :
    srfErrorSupport α lam ℓ R₁ R₂ = srfErrorSupport α lam ℓ R₂ R₁ := by
  ext j; simp [ne_comm]

/-- `srfErrorSupport α lam ℓ R₁ R₂` is empty if and only if `R₁ = R₂`. -/
@[simp]
theorem srfErrorSupport_eq_empty_iff [Fintype ι] {α : ι → F} {lam : ι → ℕ} {ℓ : ℕ}
    {R₁ R₂ : SrfWord F α lam ℓ} :
    srfErrorSupport α lam ℓ R₁ R₂ = ∅ ↔ R₁ = R₂ := by
  simp [Finset.ext_iff, funext_iff]

/-- Minimal error index `μ_j = ν_{α_j}(R₁_j - R₂_j)` at evaluation index `j`. -/
def srfErrorVal {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (R₁ R₂ : SrfWord F α lam ℓ) (j : ι) : ℕ :=
  Polynomial.vecTruncVal hℓ (α j) (lam j) fun i ↦ R₁ j i - R₂ j i

/-- Definitional expansion of `srfErrorVal`. -/
theorem srfErrorVal_def {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (R₁ R₂ : SrfWord F α lam ℓ) (j : ι) :
    srfErrorVal hℓ α lam R₁ R₂ j =
      Polynomial.vecTruncVal hℓ (α j) (lam j) fun i ↦ R₁ j i - R₂ j i := by
  rfl

/-- At identical columns, `srfErrorVal hℓ α lam R R j` equals `lam j`. -/
@[simp, grind =]
theorem srfErrorVal_self {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (R : SrfWord F α lam ℓ) (j : ι) : srfErrorVal hℓ α lam R R j = lam j := by
  have hzero : (fun i ↦ R j i - R j i) = 0 := funext fun _ ↦ sub_self _
  rw [srfErrorVal_def, hzero, Polynomial.vecTruncVal_zero]

/-- Symmetry of `srfErrorVal`. -/
theorem srfErrorVal_comm {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (R₁ R₂ : SrfWord F α lam ℓ) (j : ι) :
    srfErrorVal hℓ α lam R₁ R₂ j = srfErrorVal hℓ α lam R₂ R₁ j := by
  have hneg : (fun i ↦ R₁ j i - R₂ j i) = -fun i ↦ R₂ j i - R₁ j i :=
    funext fun i ↦ (neg_sub (R₂ j i) (R₁ j i)).symm
  rw [srfErrorVal_def, hneg, Polynomial.vecTruncVal_neg]; rfl

/-- Translation invariance `srfErrorVal hℓ α lam (W + E) W j = srfErrorVal hℓ α lam E 0 j`. -/
@[simp]
theorem srfErrorVal_add_left {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (W E : SrfWord F α lam ℓ) (j : ι) :
    srfErrorVal hℓ α lam (W + E) W j = srfErrorVal hℓ α lam E 0 j := by
  simp [srfErrorVal_def]

/-- `srfErrorVal hℓ α lam R₁ R₂ j` never exceeds `lam j`. -/
theorem srfErrorVal_le {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (R₁ R₂ : SrfWord F α lam ℓ) (j : ι) : srfErrorVal hℓ α lam R₁ R₂ j ≤ lam j :=
  Polynomial.vecTruncVal_le hℓ (α j) (lam j) _

/-- `srfErrorVal hℓ α lam R₁ R₂ j` equals `lam j` if and only if `R₁ j = R₂ j`. -/
theorem srfErrorVal_eq_lam_iff {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (R₁ R₂ : SrfWord F α lam ℓ) (j : ι) :
    srfErrorVal hℓ α lam R₁ R₂ j = lam j ↔ R₁ j = R₂ j := by
  simp only [srfErrorVal_def, Polynomial.vecTruncVal_eq_self_iff, funext_iff, Pi.zero_apply,
    sub_eq_zero]

/-- Lower bound characterization of `srfErrorVal` across all row coordinates `i : Fin ℓ`. -/
theorem le_srfErrorVal_iff {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (R₁ R₂ : SrfWord F α lam ℓ) (j : ι) (k : ℕ) :
    k ≤ srfErrorVal hℓ α lam R₁ R₂ j ↔
      ∀ i : Fin ℓ, k ≤ Polynomial.quotTruncVal (α j) (lam j) (R₁ j i - R₂ j i) :=
  Polynomial.le_vecTruncVal_iff hℓ (α j) k (lam j) _

/-- Ultrametric inequality for `srfErrorVal`. -/
theorem srfErrorVal_triangle {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (R₁ R₂ R₃ : SrfWord F α lam ℓ) (j : ι) :
    min (srfErrorVal hℓ α lam R₁ R₂ j) (srfErrorVal hℓ α lam R₂ R₃ j) ≤
      srfErrorVal hℓ α lam R₁ R₃ j := by
  have hadd : (fun i ↦ R₁ j i - R₃ j i) =
      (fun i ↦ R₁ j i - R₂ j i) + fun i ↦ R₂ j i - R₃ j i :=
    funext fun i ↦ (sub_add_sub_cancel (R₁ j i) (R₂ j i) (R₃ j i)).symm
  simp only [srfErrorVal_def]; rw [hadd]; exact Polynomial.vecTruncVal_add hℓ (α j) (lam j) _ _

section LocatorMetric

variable [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)

/-- Monic error locator polynomial `Λ_{R₁, R₂} = ∏ j : ι, (X - C (α j)) ^ (lam j - μ_j)`. -/
def srfErrorLocator (R₁ R₂ : SrfWord F α lam ℓ) : F[X] :=
  ∏ j : ι, (X - C (α j)) ^ (lam j - srfErrorVal hℓ α lam R₁ R₂ j)

/-- Definitional expansion of `srfErrorLocator`. -/
theorem srfErrorLocator_def (R₁ R₂ : SrfWord F α lam ℓ) :
    srfErrorLocator hℓ α lam R₁ R₂ =
      ∏ j : ι, (X - C (α j)) ^ (lam j - srfErrorVal hℓ α lam R₁ R₂ j) := by
  rfl

/-- `srfErrorLocator` equals the product restricted to `srfErrorSupport`. -/
theorem srfErrorLocator_eq_prod_support (R₁ R₂ : SrfWord F α lam ℓ) :
    srfErrorLocator hℓ α lam R₁ R₂ =
      ∏ j ∈ srfErrorSupport α lam ℓ R₁ R₂,
        (X - C (α j)) ^ (lam j - srfErrorVal hℓ α lam R₁ R₂ j) := by
  rw [srfErrorLocator_def]
  refine (Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
  rw [mem_srfErrorSupport_iff, not_not, ← srfErrorVal_eq_lam_iff hℓ α lam R₁ R₂ j] at hj
  simp [hj]

/-- The error locator between a word and itself is `1`. -/
@[simp]
theorem srfErrorLocator_self (R : SrfWord F α lam ℓ) :
    srfErrorLocator hℓ α lam R R = 1 := by
  simp [srfErrorLocator_def]

/-- Symmetry of `srfErrorLocator`. -/
theorem srfErrorLocator_comm (R₁ R₂ : SrfWord F α lam ℓ) :
    srfErrorLocator hℓ α lam R₁ R₂ = srfErrorLocator hℓ α lam R₂ R₁ := by
  simp only [srfErrorLocator_def, srfErrorVal_comm hℓ α lam R₁ R₂]

/-- Translation invariance `srfErrorLocator hℓ α lam (W + E) W = srfErrorLocator hℓ α lam E 0`. -/
@[simp]
theorem srfErrorLocator_add_left (W E : SrfWord F α lam ℓ) :
    srfErrorLocator hℓ α lam (W + E) W = srfErrorLocator hℓ α lam E 0 := by
  simp [srfErrorLocator_def]

/-- `srfErrorLocator hℓ α lam R₁ R₂` is monic. -/
theorem monic_srfErrorLocator (R₁ R₂ : SrfWord F α lam ℓ) :
    (srfErrorLocator hℓ α lam R₁ R₂).Monic :=
  monic_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (α j)).pow _

/-- `srfErrorLocator hℓ α lam R₁ R₂` is nonzero. -/
theorem ne_zero_srfErrorLocator (R₁ R₂ : SrfWord F α lam ℓ) :
    srfErrorLocator hℓ α lam R₁ R₂ ≠ 0 :=
  (monic_srfErrorLocator hℓ α lam R₁ R₂).ne_zero

/-- `srfErrorLocator hℓ α lam R₁ R₂` divides `nodalModulus α lam`. -/
theorem srfErrorLocator_dvd_nodal (R₁ R₂ : SrfWord F α lam ℓ) :
    srfErrorLocator hℓ α lam R₁ R₂ ∣ nodalModulus α lam :=
  Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦ pow_dvd_pow _ (Nat.sub_le (lam j) _)

/-- Multiplying `R₁ j i - R₂ j i` by the residue class of `srfErrorLocator` gives `0`. -/
theorem srfErrorLocator_mul_sub_eq_zero (R₁ R₂ : SrfWord F α lam ℓ) (j : ι) (i : Fin ℓ) :
    Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) (srfErrorLocator hℓ α lam R₁ R₂) *
        (R₁ j i - R₂ j i) = 0 := by
  set v := srfErrorVal hℓ α lam R₁ R₂ j
  have hv_le : v ≤ lam j := srfErrorVal_le hℓ α lam R₁ R₂ j
  obtain ⟨_, y, hy⟩ := (Polynomial.le_quotTruncVal_iff (α j) v (lam j) (R₁ j i - R₂ j i)).mp
    ((le_srfErrorVal_iff hℓ α lam R₁ R₂ j v).mp le_rfl i)
  obtain ⟨q, hq⟩ : (X - C (α j)) ^ (lam j - v) ∣ srfErrorLocator hℓ α lam R₁ R₂ :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have hzero :
      Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) ((X - C (α j)) ^ lam j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  calc Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) (srfErrorLocator hℓ α lam R₁ R₂) *
        (R₁ j i - R₂ j i)
      = Ideal.Quotient.mk _ ((X - C (α j)) ^ (lam j - v) * (X - C (α j)) ^ v) *
          (Ideal.Quotient.mk _ q * y) := by rw [hq, hy]; simp only [map_mul]; ring
    _ = 0 := by rw [← pow_add, Nat.sub_add_cancel hv_le, hzero, zero_mul]

/-- Complementary truth locator `Y = ∏ j : ι, (X - C (α j)) ^ srfErrorVal hℓ α lam R₁ R₂ j`. -/
def srfTruthLocator (R₁ R₂ : SrfWord F α lam ℓ) : F[X] :=
  ∏ j : ι, (X - C (α j)) ^ srfErrorVal hℓ α lam R₁ R₂ j

/-- Definitional expansion of `srfTruthLocator`. -/
theorem srfTruthLocator_def (R₁ R₂ : SrfWord F α lam ℓ) :
    srfTruthLocator hℓ α lam R₁ R₂ =
      ∏ j : ι, (X - C (α j)) ^ srfErrorVal hℓ α lam R₁ R₂ j := by
  rfl

/-- Translation invariance `srfTruthLocator hℓ α lam (W + E) W = srfTruthLocator hℓ α lam E 0`. -/
@[simp]
theorem srfTruthLocator_add_left (W E : SrfWord F α lam ℓ) :
    srfTruthLocator hℓ α lam (W + E) W = srfTruthLocator hℓ α lam E 0 := by
  simp [srfTruthLocator_def]

/-- `srfTruthLocator hℓ α lam R₁ R₂` is monic. -/
theorem monic_srfTruthLocator (R₁ R₂ : SrfWord F α lam ℓ) :
    (srfTruthLocator hℓ α lam R₁ R₂).Monic :=
  monic_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (α j)).pow _

/-- `srfTruthLocator hℓ α lam R₁ R₂` is nonzero. -/
theorem ne_zero_srfTruthLocator (R₁ R₂ : SrfWord F α lam ℓ) :
    srfTruthLocator hℓ α lam R₁ R₂ ≠ 0 :=
  (monic_srfTruthLocator hℓ α lam R₁ R₂).ne_zero

/-- The product of `srfErrorLocator` and `srfTruthLocator` equals `nodalModulus α lam`. -/
theorem srfErrorLocator_mul_srfTruthLocator (R₁ R₂ : SrfWord F α lam ℓ) :
    srfErrorLocator hℓ α lam R₁ R₂ * srfTruthLocator hℓ α lam R₁ R₂ = nodalModulus α lam := by
  rw [srfErrorLocator_def, srfTruthLocator_def, nodalModulus_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [← pow_add, Nat.sub_add_cancel (srfErrorVal_le hℓ α lam R₁ R₂ j)]

/-- Exact polynomial quotient `nodalModulus α lam / srfErrorLocator = srfTruthLocator`. -/
theorem nodal_div_srfErrorLocator (R₁ R₂ : SrfWord F α lam ℓ) :
    nodalModulus α lam / srfErrorLocator hℓ α lam R₁ R₂ = srfTruthLocator hℓ α lam R₁ R₂ := by
  rw [← srfErrorLocator_mul_srfTruthLocator hℓ α lam R₁ R₂]
  exact mul_div_cancel_left₀ _ (ne_zero_srfErrorLocator hℓ α lam R₁ R₂)

/-- The degree of `srfTruthLocator hℓ α lam R₁ R₂` equals `∑ j : ι, srfErrorVal hℓ α lam R₁ R₂ j`.
-/
theorem natDegree_srfTruthLocator (R₁ R₂ : SrfWord F α lam ℓ) :
    (srfTruthLocator hℓ α lam R₁ R₂).natDegree = ∑ j : ι, srfErrorVal hℓ α lam R₁ R₂ j :=
  natDegree_prod_X_sub_C_pow α _

/-- Minimal-error-index distance `d(R₁, R₂) = ∂(Λ_{R₁, R₂})` between two words. -/
def srfDist (R₁ R₂ : SrfWord F α lam ℓ) : ℕ :=
  (srfErrorLocator hℓ α lam R₁ R₂).natDegree

/-- Definitional expansion of `srfDist`. -/
theorem srfDist_def (R₁ R₂ : SrfWord F α lam ℓ) :
    srfDist hℓ α lam R₁ R₂ = (srfErrorLocator hℓ α lam R₁ R₂).natDegree := by
  rfl

/-- Sum formula `srfDist hℓ α lam R₁ R₂ = ∑ j : ι, (lam j - srfErrorVal hℓ α lam R₁ R₂ j)`. -/
theorem srfDist_eq_sum (R₁ R₂ : SrfWord F α lam ℓ) :
    srfDist hℓ α lam R₁ R₂ = ∑ j : ι, (lam j - srfErrorVal hℓ α lam R₁ R₂ j) :=
  natDegree_prod_X_sub_C_pow α _

/-- Support sum formula for `srfDist`. -/
theorem srfDist_eq_sum_support (R₁ R₂ : SrfWord F α lam ℓ) :
    srfDist hℓ α lam R₁ R₂ =
      ∑ j ∈ srfErrorSupport α lam ℓ R₁ R₂, (lam j - srfErrorVal hℓ α lam R₁ R₂ j) := by
  rw [srfDist_def, srfErrorLocator_eq_prod_support,
    natDegree_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (α j)).pow _]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Distance from a word to itself is zero. -/
@[simp]
theorem srfDist_self (R : SrfWord F α lam ℓ) : srfDist hℓ α lam R R = 0 := by
  simp [srfDist_def]

/-- Symmetry of `srfDist`. -/
theorem srfDist_comm (R₁ R₂ : SrfWord F α lam ℓ) :
    srfDist hℓ α lam R₁ R₂ = srfDist hℓ α lam R₂ R₁ := by
  rw [srfDist_def, srfErrorLocator_comm, srfDist_def]

/-- Translation invariance `srfDist hℓ α lam (W + E) W = srfDist hℓ α lam E 0`. -/
@[simp]
theorem srfDist_add_left (W E : SrfWord F α lam ℓ) :
    srfDist hℓ α lam (W + E) W = srfDist hℓ α lam E 0 := by
  simp [srfDist_def]

/-- `srfDist hℓ α lam R₁ R₂ = 0` holds if and only if `R₁ = R₂`. -/
@[simp]
theorem srfDist_eq_zero_iff (R₁ R₂ : SrfWord F α lam ℓ) :
    srfDist hℓ α lam R₁ R₂ = 0 ↔ R₁ = R₂ := by
  rw [srfDist_eq_sum, Finset.sum_eq_zero_iff, funext_iff]
  refine forall_congr' fun j ↦ ?_
  have hle := srfErrorVal_le hℓ α lam R₁ R₂ j
  simp only [Finset.mem_univ, forall_true_left, ← srfErrorVal_eq_lam_iff hℓ α lam R₁ R₂ j]
  omega

/-- Triangle inequality for `srfDist`. -/
theorem srfDist_triangle (R₁ R₂ R₃ : SrfWord F α lam ℓ) :
    srfDist hℓ α lam R₁ R₃ ≤ srfDist hℓ α lam R₁ R₂ + srfDist hℓ α lam R₂ R₃ := by
  rw [srfDist_eq_sum, srfDist_eq_sum, srfDist_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ by
    have htri := srfErrorVal_triangle hℓ α lam R₁ R₂ R₃ j; omega

/-- `srfDist hℓ α lam R₁ R₂` never exceeds `∑ j : ι, lam j`. -/
theorem srfDist_le_sum (R₁ R₂ : SrfWord F α lam ℓ) :
    srfDist hℓ α lam R₁ R₂ ≤ ∑ j : ι, lam j := by
  rw [srfDist_eq_sum]; exact Finset.sum_le_sum fun j _ ↦ Nat.sub_le _ _

/-- `srfDist` and `natDegree srfTruthLocator` sum to `∑ j : ι, lam j`. -/
theorem srfDist_add_natDegree_srfTruthLocator (R₁ R₂ : SrfWord F α lam ℓ) :
    srfDist hℓ α lam R₁ R₂ + (srfTruthLocator hℓ α lam R₁ R₂).natDegree = ∑ j : ι, lam j := by
  rw [srfDist_eq_sum, natDegree_srfTruthLocator, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (srfErrorVal_le hℓ α lam R₁ R₂ j)

end LocatorMetric

end DistanceAndLocator

/-! ### 2. Simultaneous Multiplicity Rational Function Codes, SRFRwE, and Minimum Distance -/

section CodeAndMinDist

variable {F ι : Type*} [Field F]

/-- Modular evaluation of `(f, g)` at `(α j, lam j)` via `Ring.inverse` in each local quotient
ring `F[X] ⧸ Ideal.span {(X - C (α j)) ^ lam j}`. -/
def srfEval (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ)
    (f : Fin ℓ → F[X]) (g : F[X]) : SrfWord F α lam ℓ :=
  fun j i ↦
    Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) (f i) *
      Ring.inverse (Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) g)

/-- Definitional expansion of `srfEval`. -/
theorem srfEval_def (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ) (f : Fin ℓ → F[X]) (g : F[X]) :
    srfEval α lam ℓ f g = fun j i ↦
      Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) (f i) *
        Ring.inverse (Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) g) := by
  rfl

/-- Coordinatewise evaluation of `srfEval`. -/
@[simp, grind =]
theorem srfEval_apply (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ) (f : Fin ℓ → F[X]) (g : F[X])
    (j : ι) (i : Fin ℓ) :
    srfEval α lam ℓ f g j i =
      Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) (f i) *
        Ring.inverse (Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) g) := by
  rfl

/-- Coprimality of `g` with `nodalModulus α lam` makes the residue class of `g` a unit at every
index `j : ι`. -/
theorem isUnit_mk_of_isCoprime_prod [Fintype ι] {α : ι → F} {lam : ι → ℕ} {g : F[X]}
    (hcop : IsCoprime g (nodalModulus α lam)) (j : ι) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) g) := by
  obtain ⟨k, hk⟩ := pow_X_sub_C_dvd_nodalModulus α lam j
  rw [hk] at hcop
  obtain ⟨a, b, hab⟩ := hcop.of_mul_right_left
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ a) ?_
  have hzero :
      Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) ((X - C (α j)) ^ lam j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  calc Ideal.Quotient.mk _ g * Ideal.Quotient.mk _ a
      = Ideal.Quotient.mk _ (a * g + b * (X - C (α j)) ^ lam j) := by
        simp only [map_add, map_mul, hzero, mul_zero, add_zero]; ring
    _ = 1 := by rw [hab, map_one]

/-- Clearing the denominator of `srfEval α lam ℓ f g j i` when `IsCoprime g (nodalModulus α lam)`.
-/
theorem mk_mul_srfEval [Fintype ι] {α : ι → F} {lam : ι → ℕ} {ℓ : ℕ}
    {f : Fin ℓ → F[X]} {g : F[X]}
    (hcop : IsCoprime g (nodalModulus α lam)) (j : ι) (i : Fin ℓ) :
    Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) g * srfEval α lam ℓ f g j i =
      Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) (f i) := by
  rw [srfEval_apply, mul_left_comm,
    Ring.mul_inverse_cancel _ (isUnit_mk_of_isCoprime_prod hcop j), mul_one]

/-- Scaling numerator and denominator by a nonzero scalar `u : Fˣ` preserves `srfEval`. -/
theorem srfEval_C_mul (α : ι → F) (lam : ι → ℕ) (ℓ : ℕ)
    (u : Fˣ) (f : Fin ℓ → F[X]) (g : F[X]) :
    srfEval α lam ℓ (fun i ↦ C (u : F) * f i) (C (u : F) * g) = srfEval α lam ℓ f g := by
  ext j i
  simp only [srfEval_apply, map_mul]
  set c := Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) (C (u : F))
  set x := Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) g
  have hc : IsUnit c := IsUnit.of_mul_eq_one
    (Ideal.Quotient.mk _ (C ((u⁻¹ : Fˣ) : F))) (by simp [c, ← map_mul])
  have hinv : Ring.inverse (c * x) = Ring.inverse x * Ring.inverse c := by
    by_cases hx : IsUnit x
    · refine (hc.mul hx).mul_right_injective ?_
      calc (c * x) * Ring.inverse (c * x) = 1 := Ring.mul_inverse_cancel _ (hc.mul hx)
        _ = (c * Ring.inverse c) * (x * Ring.inverse x) := by
          rw [Ring.mul_inverse_cancel _ hc, Ring.mul_inverse_cancel _ hx, one_mul]
        _ = (c * x) * (Ring.inverse x * Ring.inverse c) := by ring
    · have hcx : ¬ IsUnit (c * x) := fun h ↦ hx (isUnit_of_mul_isUnit_right h)
      rw [Ring.inverse_non_unit _ hx, Ring.inverse_non_unit _ hcx, zero_mul]
  rw [hinv]
  calc (c * Ideal.Quotient.mk _ (f i)) * (Ring.inverse x * Ring.inverse c)
      = (Ideal.Quotient.mk _ (f i) * Ring.inverse x) * (c * Ring.inverse c) := by ring
    _ = Ideal.Quotient.mk _ (f i) * Ring.inverse x := by rw [Ring.mul_inverse_cancel _ hc, mul_one]

/-- Predicate asserting that `g ≠ 0` and `f₁, ..., f_ℓ, g` share no non-unit common polynomial
divisor. -/
def IsReducedTuple {ℓ : ℕ} (f : Fin ℓ → F[X]) (g : F[X]) : Prop :=
  g ≠ 0 ∧ ∀ d : F[X], d ∣ g → (∀ i : Fin ℓ, d ∣ f i) → IsUnit d

/-- Definitional expansion of `IsReducedTuple`. -/
theorem isReducedTuple_def {ℓ : ℕ} (f : Fin ℓ → F[X]) (g : F[X]) :
    IsReducedTuple f g ↔ g ≠ 0 ∧ ∀ d : F[X], d ∣ g → (∀ i : Fin ℓ, d ∣ f i) → IsUnit d :=
  Iff.rfl

/-- Characterization of `IsReducedTuple f g` via `gcd g (Finset.univ.gcd f) = 1`. -/
theorem isReducedTuple_iff_gcd [DecidableEq F] {ℓ : ℕ} (f : Fin ℓ → F[X]) (g : F[X]) :
    IsReducedTuple f g ↔ g ≠ 0 ∧ gcd g (Finset.univ.gcd f) = 1 := by
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h d hdg hdf ↦ ?_⟩
  · have hu : IsUnit (gcd g (Finset.univ.gcd f)) :=
      h _ (gcd_dvd_left _ _) fun i ↦ (gcd_dvd_right _ _).trans (Finset.gcd_dvd (Finset.mem_univ i))
    exact normalize_gcd g (Finset.univ.gcd f) ▸ normalize_eq_one.mpr hu
  · have hd : d ∣ gcd g (Finset.univ.gcd f) := dvd_gcd hdg (Finset.dvd_gcd fun i _ ↦ hdf i)
    rw [h] at hd; exact isUnit_of_dvd_one hd

/-- Divisibility extraction from `IsReducedTuple f g`: if `∀ i, φ * f i = g * ψ i`, then `g ∣ φ`.
-/
theorem dvd_of_isReducedTuple_of_mul_eq {ℓ : ℕ} {f : Fin ℓ → F[X]} {g φ : F[X]}
    {ψ : Fin ℓ → F[X]} (hred : IsReducedTuple f g) (hmul : ∀ i : Fin ℓ, φ * f i = g * ψ i) :
    g ∣ φ := by
  classical
  set d := gcd φ g
  have hd_ne : d ≠ 0 := fun h ↦ hred.1 (zero_dvd_iff.mp (h ▸ gcd_dvd_right φ g))
  obtain ⟨φ₀, hφ⟩ := gcd_dvd_left φ g
  obtain ⟨g₀, hg⟩ := gcd_dvd_right φ g
  have hcop : IsCoprime g₀ φ₀ := by
    have hg₁_unit : IsUnit (EuclideanDomain.gcd g₀ φ₀) := by
      have hdk : d * EuclideanDomain.gcd g₀ φ₀ ∣ d * 1 := by
        rw [mul_one]
        exact dvd_gcd (hφ ▸ mul_dvd_mul_left d (EuclideanDomain.gcd_dvd_right g₀ φ₀))
          (hg ▸ mul_dvd_mul_left d (EuclideanDomain.gcd_dvd_left g₀ φ₀))
      exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hd_ne).mp hdk)
    obtain ⟨u₁, hu₁⟩ := hg₁_unit
    refine ⟨EuclideanDomain.gcdA g₀ φ₀ * (u₁⁻¹ : F[X]ˣ),
      EuclideanDomain.gcdB g₀ φ₀ * (u₁⁻¹ : F[X]ˣ), ?_⟩
    calc EuclideanDomain.gcdA g₀ φ₀ * (u₁⁻¹ : F[X]ˣ) * g₀ +
          EuclideanDomain.gcdB g₀ φ₀ * (u₁⁻¹ : F[X]ˣ) * φ₀
        = (g₀ * EuclideanDomain.gcdA g₀ φ₀ + φ₀ * EuclideanDomain.gcdB g₀ φ₀) *
            (u₁⁻¹ : F[X]ˣ) := by ring
      _ = 1 := by rw [← EuclideanDomain.gcd_eq_gcd_ab, ← hu₁, Units.mul_inv]
  have hg₀_dvd_f : ∀ i : Fin ℓ, g₀ ∣ f i := fun i ↦ by
    have h1 : d * (φ₀ * f i) = d * (g₀ * ψ i) := by
      calc d * (φ₀ * f i) = (d * φ₀) * f i := by ring
        _ = g * ψ i := by rw [← hφ, hmul i]
        _ = d * (g₀ * ψ i) := by rw [hg]; ring
    exact hcop.dvd_of_dvd_mul_left ⟨ψ i, mul_left_cancel₀ hd_ne h1⟩
  obtain ⟨u, hu⟩ := hred.2 g₀ ⟨d, by rw [hg, mul_comm]⟩ hg₀_dvd_f
  refine ⟨u⁻¹ * φ₀, ?_⟩
  calc φ = d * φ₀ := hφ
    _ = g * ((u⁻¹ : F[X]ˣ) * φ₀) := by rw [hg, ← hu]; simp [d, mul_assoc]

/-- Polynomial-multiple extraction from `IsReducedTuple f g`: if `∀ i, φ * f i = g * ψ i`, then
`(φ, ψ) = (p * g, p * f)` for some `p : F[X]`. -/
theorem exists_mul_eq_of_isReducedTuple {ℓ : ℕ} {f : Fin ℓ → F[X]} {g φ : F[X]}
    {ψ : Fin ℓ → F[X]} (hred : IsReducedTuple f g) (hmul : ∀ i : Fin ℓ, φ * f i = g * ψ i) :
    ∃ p : F[X], φ = p * g ∧ ∀ i : Fin ℓ, ψ i = p * f i := by
  obtain ⟨p, rfl⟩ := dvd_of_isReducedTuple_of_mul_eq hred hmul
  refine ⟨p, mul_comm g p, fun i ↦ mul_left_cancel₀ hred.1 ?_⟩
  calc g * ψ i = (g * p) * f i := (hmul i).symm
    _ = g * (p * f i) := by ring

/-- Scaling `(f, g)` by a nonzero constant `u : Fˣ` preserves `IsReducedTuple`. -/
theorem isReducedTuple_C_mul {ℓ : ℕ} (u : Fˣ) (f : Fin ℓ → F[X]) (g : F[X]) :
    IsReducedTuple (fun i ↦ C (u : F) * f i) (C (u : F) * g) ↔ IsReducedTuple f g := by
  have hc : IsUnit (C (u : F)) := isUnit_C.mpr u.isUnit
  simp only [isReducedTuple_def, ne_eq, mul_eq_zero, C_eq_zero, Units.ne_zero, false_or]
  refine and_congr_right fun _ ↦ ⟨fun h d hdg hdf ↦ ?_, fun h d hdg hdf ↦ ?_⟩
  · exact h d (hdg.trans (dvd_mul_left _ _)) fun i ↦ (hdf i).trans (dvd_mul_left _ _)
  · exact h d (hc.dvd_mul_left.mp hdg) fun i ↦ hc.dvd_mul_left.mp (hdf i)

/-- Simultaneous multiplicity rational function code `SRF_ℓ(M; d_f, d_g)`. -/
def srfCode [Fintype ι] (α : ι → F) (lam : ι → ℕ) (ℓ d_f d_g : ℕ) :
    Set (SrfWord F α lam ℓ) :=
  {W | ∃ (f : Fin ℓ → F[X]) (g : F[X]),
    (∀ i, (f i).degree < (d_f : WithBot ℕ)) ∧ g.degree < (d_g : WithBot ℕ) ∧
    IsReducedTuple f g ∧ IsCoprime g (nodalModulus α lam) ∧
    srfEval α lam ℓ f g = W}

/-- Definitional expansion of `srfCode`. -/
theorem srfCode_def [Fintype ι] (α : ι → F) (lam : ι → ℕ) (ℓ d_f d_g : ℕ) :
    srfCode α lam ℓ d_f d_g =
      {W : SrfWord F α lam ℓ | ∃ (f : Fin ℓ → F[X]) (g : F[X]),
        (∀ i, (f i).degree < (d_f : WithBot ℕ)) ∧ g.degree < (d_g : WithBot ℕ) ∧
        IsReducedTuple f g ∧ IsCoprime g (nodalModulus α lam) ∧
        srfEval α lam ℓ f g = W} := by
  rfl

/-- Membership characterization for `srfCode`. -/
@[simp, grind =]
theorem mem_srfCode_iff [Fintype ι] (α : ι → F) (lam : ι → ℕ) (ℓ d_f d_g : ℕ)
    (W : SrfWord F α lam ℓ) :
    W ∈ srfCode α lam ℓ d_f d_g ↔
      ∃ (f : Fin ℓ → F[X]) (g : F[X]),
        (∀ i, (f i).degree < (d_f : WithBot ℕ)) ∧ g.degree < (d_g : WithBot ℕ) ∧
        IsReducedTuple f g ∧ IsCoprime g (nodalModulus α lam) ∧
        srfEval α lam ℓ f g = W :=
  Iff.rfl

/-- Solution predicate for Simultaneous Rational Function Reconstruction with Errors (`SRFRwE`):
`(f, g)` is a reduced rational tuple with `d(srfEval f g, R) ≤ t`, `∂(f_i) < d_f`, `∂(g) < d_g`,
and `IsCoprime g (nodalModulus α lam)`. -/
def IsSrfrweSolution [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (R : SrfWord F α lam ℓ) (d_f d_g t : ℕ) (f : Fin ℓ → F[X]) (g : F[X]) : Prop :=
  IsReducedTuple f g ∧
    srfDist hℓ α lam (srfEval α lam ℓ f g) R ≤ t ∧
    (∀ i, (f i).degree < (d_f : WithBot ℕ)) ∧
    g.degree < (d_g : WithBot ℕ) ∧
    IsCoprime g (nodalModulus α lam)

/-- Definitional expansion of `IsSrfrweSolution`. -/
theorem isSrfrweSolution_def [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ι → F) (lam : ι → ℕ)
    (R : SrfWord F α lam ℓ) (d_f d_g t : ℕ) (f : Fin ℓ → F[X]) (g : F[X]) :
    IsSrfrweSolution hℓ α lam R d_f d_g t f g ↔
      IsReducedTuple f g ∧
        srfDist hℓ α lam (srfEval α lam ℓ f g) R ≤ t ∧
        (∀ i, (f i).degree < (d_f : WithBot ℕ)) ∧
        g.degree < (d_g : WithBot ℕ) ∧
        IsCoprime g (nodalModulus α lam) :=
  Iff.rfl

/-- Equivalence between solving the `SRFRwE` problem for received word `R` with error bound `t`
and bounded-distance decoding of `srfCode α lam ℓ d_f d_g` within distance `t` of `R`. -/
theorem isSrfrweSolution_iff_mem_srfCode_and_dist_le [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    (α : ι → F) (lam : ι → ℕ) (R C : SrfWord F α lam ℓ) (d_f d_g t : ℕ) :
    (∃ (f : Fin ℓ → F[X]) (g : F[X]),
      IsSrfrweSolution hℓ α lam R d_f d_g t f g ∧ C = srfEval α lam ℓ f g) ↔
      C ∈ srfCode α lam ℓ d_f d_g ∧ srfDist hℓ α lam C R ≤ t := by
  constructor
  · rintro ⟨f, g, ⟨hred, hdist, hdf, hdg, hcop⟩, rfl⟩
    exact ⟨⟨f, g, hdf, hdg, hred, hcop, rfl⟩, hdist⟩
  · rintro ⟨⟨f, g, hdf, hdg, hred, hcop, rfl⟩, hdist⟩
    exact ⟨f, g, ⟨hred, hdist, hdf, hdg, hcop⟩, rfl⟩

private theorem degree_mul_lt_of_lt_of_lt {p q : F[X]} {a b : ℕ}
    (hp : p.degree < (a : WithBot ℕ)) (hq : q.degree < (b : WithBot ℕ)) :
    (p * q).degree < ((a + b - 1 : ℕ) : WithBot ℕ) := by
  rcases eq_or_ne p 0 with rfl | hp0; · simp
  rcases eq_or_ne q 0 with rfl | hq0; · simp
  have ha : p.natDegree < a := (natDegree_lt_iff_degree_lt hp0).mpr hp
  have hb : q.natDegree < b := (natDegree_lt_iff_degree_lt hq0).mpr hq
  rw [degree_eq_natDegree (mul_ne_zero hp0 hq0), natDegree_mul hp0 hq0, Nat.cast_lt]; omega

private theorem prod_X_sub_C_pow_dvd_of_forall_dvd [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (e : ι → ℕ) {p : F[X]}
    (hdvd : ∀ j : ι, (X - C (α j)) ^ e j ∣ p) :
    (∏ j : ι, (X - C (α j)) ^ e j) ∣ p :=
  Finset.prod_dvd_of_coprime (fun _ _ _ _ hij ↦ (pairwise_coprime_X_sub_C hα hij).pow)
    fun j _ ↦ hdvd j

private theorem mk_mul_sub_mul_eq_of_srfEval [Fintype ι] {α : ι → F} {lam : ι → ℕ} {ℓ : ℕ}
    {f₁ f₂ : Fin ℓ → F[X]} {g₁ g₂ : F[X]}
    (hg₁ : IsCoprime g₁ (nodalModulus α lam))
    (hg₂ : IsCoprime g₂ (nodalModulus α lam)) (j : ι) (i : Fin ℓ) :
    Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) (f₁ i * g₂ - f₂ i * g₁) =
      (srfEval α lam ℓ f₁ g₁ j i - srfEval α lam ℓ f₂ g₂ j i) *
        (Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) g₁ *
          Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) g₂) := by
  have h1 := mk_mul_srfEval (f := f₁) hg₁ j i
  have h2 := mk_mul_srfEval (f := f₂) hg₂ j i
  simp only [map_sub, map_mul]
  calc Ideal.Quotient.mk _ (f₁ i) * Ideal.Quotient.mk _ g₂ -
        Ideal.Quotient.mk _ (f₂ i) * Ideal.Quotient.mk _ g₁
      = (Ideal.Quotient.mk _ g₁ * srfEval α lam ℓ f₁ g₁ j i) * Ideal.Quotient.mk _ g₂ -
          (Ideal.Quotient.mk _ g₂ * srfEval α lam ℓ f₂ g₂ j i) * Ideal.Quotient.mk _ g₁ := by
        rw [h1, h2]
    _ = (srfEval α lam ℓ f₁ g₁ j i - srfEval α lam ℓ f₂ g₂ j i) *
          (Ideal.Quotient.mk _ g₁ * Ideal.Quotient.mk _ g₂) := by ring

/-- Cross-multiplication identity for equal `srfEval` images when `d_f + d_g ≤ ∑ j, lam j + 1`. -/
theorem mul_eq_mul_of_srfEval_eq [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {ℓ d_f d_g : ℕ} (hL : d_f + d_g ≤ (∑ j : ι, lam j) + 1)
    {f₁ f₂ : Fin ℓ → F[X]} {g₁ g₂ : F[X]}
    (hf₁ : ∀ i, (f₁ i).degree < (d_f : WithBot ℕ)) (hg₁_deg : g₁.degree < (d_g : WithBot ℕ))
    (hg₁_cop : IsCoprime g₁ (nodalModulus α lam))
    (hf₂ : ∀ i, (f₂ i).degree < (d_f : WithBot ℕ)) (hg₂_deg : g₂.degree < (d_g : WithBot ℕ))
    (hg₂_cop : IsCoprime g₂ (nodalModulus α lam))
    (heq : srfEval α lam ℓ f₁ g₁ = srfEval α lam ℓ f₂ g₂) :
    ∀ i : Fin ℓ, f₁ i * g₂ = f₂ i * g₁ := by
  intro i; rw [← sub_eq_zero]
  have hM_dvd : nodalModulus α lam ∣ f₁ i * g₂ - f₂ i * g₁ := by
    refine prod_X_sub_C_pow_dvd_of_forall_dvd hα lam fun j ↦ ?_
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
      mk_mul_sub_mul_eq_of_srfEval hg₁_cop hg₂_cop j i, heq, sub_self, zero_mul]
  have hdeg_lt : (f₁ i * g₂ - f₂ i * g₁).degree < (nodalModulus α lam).degree := by
    have hsub := (degree_sub_le (f₁ i * g₂) (f₂ i * g₁)).trans_lt
      (max_lt (degree_mul_lt_of_lt_of_lt (hf₁ i) hg₂_deg)
        (degree_mul_lt_of_lt_of_lt (hf₂ i) hg₁_deg))
    rw [degree_eq_natDegree (ne_zero_nodalModulus α lam), natDegree_nodalModulus]
    exact hsub.trans_le (Nat.cast_le.mpr (Nat.sub_le_of_le_add hL))
  exact eq_zero_of_dvd_of_degree_lt hM_dvd hdeg_lt

/-- Rational-function injectivity of `srfEval` when `d_f + d_g ≤ ∑ j, lam j + 1`. -/
theorem ratFunc_eq_of_srfEval_eq [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {ℓ d_f d_g : ℕ} (hL : d_f + d_g ≤ (∑ j : ι, lam j) + 1)
    {f₁ f₂ : Fin ℓ → F[X]} {g₁ g₂ : F[X]}
    (hf₁ : ∀ i, (f₁ i).degree < (d_f : WithBot ℕ)) (hg₁_deg : g₁.degree < (d_g : WithBot ℕ))
    (hg₁_ne : g₁ ≠ 0) (hg₁_cop : IsCoprime g₁ (nodalModulus α lam))
    (hf₂ : ∀ i, (f₂ i).degree < (d_f : WithBot ℕ)) (hg₂_deg : g₂.degree < (d_g : WithBot ℕ))
    (hg₂_ne : g₂ ≠ 0) (hg₂_cop : IsCoprime g₂ (nodalModulus α lam))
    (heq : srfEval α lam ℓ f₁ g₁ = srfEval α lam ℓ f₂ g₂) :
    ∀ i : Fin ℓ,
      algebraMap F[X] (RatFunc F) (f₁ i) / algebraMap F[X] (RatFunc F) g₁ =
        algebraMap F[X] (RatFunc F) (f₂ i) / algebraMap F[X] (RatFunc F) g₂ := by
  have hmul := mul_eq_mul_of_srfEval_eq hα lam hL hf₁ hg₁_deg hg₁_cop hf₂ hg₂_deg hg₂_cop heq
  intro i
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hg₁_ne) (RatFunc.algebraMap_ne_zero hg₂_ne),
    ← map_mul, ← map_mul, hmul i]

/-- Uniqueness up to a scalar unit `u : Fˣ` for reduced tuples with equal `srfEval`. -/
theorem unit_smul_of_srfEval_eq [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (lam : ι → ℕ) {ℓ d_f d_g : ℕ} (hL : d_f + d_g ≤ (∑ j : ι, lam j) + 1)
    {f₁ f₂ : Fin ℓ → F[X]} {g₁ g₂ : F[X]}
    (hf₁ : ∀ i, (f₁ i).degree < (d_f : WithBot ℕ)) (hg₁_deg : g₁.degree < (d_g : WithBot ℕ))
    (hg₁_red : IsReducedTuple f₁ g₁) (hg₁_cop : IsCoprime g₁ (nodalModulus α lam))
    (hf₂ : ∀ i, (f₂ i).degree < (d_f : WithBot ℕ)) (hg₂_deg : g₂.degree < (d_g : WithBot ℕ))
    (hg₂_red : IsReducedTuple f₂ g₂) (hg₂_cop : IsCoprime g₂ (nodalModulus α lam))
    (heq : srfEval α lam ℓ f₁ g₁ = srfEval α lam ℓ f₂ g₂) :
    ∃ u : Fˣ, g₂ = C (u : F) * g₁ ∧ ∀ i : Fin ℓ, f₂ i = C (u : F) * f₁ i := by
  have hmul := mul_eq_mul_of_srfEval_eq hα lam hL hf₁ hg₁_deg hg₁_cop hf₂ hg₂_deg hg₂_cop heq
  obtain ⟨p, hp_g, hp_f⟩ := exists_mul_eq_of_isReducedTuple hg₁_red (f := f₁) (g := g₁)
    (φ := g₂) (ψ := f₂) fun i ↦ by rw [mul_comm g₂, mul_comm g₁, hmul i]
  obtain ⟨q, hq_g, _⟩ := exists_mul_eq_of_isReducedTuple hg₂_red (f := f₂) (g := g₂)
    (φ := g₁) (ψ := f₁) fun i ↦ by rw [mul_comm g₁, mul_comm g₂, hmul i]
  have hunit : IsUnit p := by
    have h1 : g₁ * 1 = g₁ * (p * q) := by
      calc g₁ * 1 = g₁ := mul_one g₁
        _ = q * g₂ := hq_g
        _ = g₁ * (p * q) := by rw [hp_g]; ring
    exact IsUnit.of_mul_eq_one q (mul_left_cancel₀ hg₁_red.1 h1).symm
  obtain ⟨u, hu, hcu⟩ := Polynomial.isUnit_iff.mp hunit
  exact ⟨hu.unit, hcu.symm ▸ hp_g, fun i ↦ hcu.symm ▸ hp_f i⟩

/-- Divisibility of cross-differences `f₁ i * g₂ - f₂ i * g₁` by `srfTruthLocator`. -/
theorem srfTruthLocator_dvd_mul_sub_of_srfEval [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ)
    {f₁ f₂ : Fin ℓ → F[X]} {g₁ g₂ : F[X]}
    (hg₁_cop : IsCoprime g₁ (nodalModulus α lam))
    (hg₂_cop : IsCoprime g₂ (nodalModulus α lam)) :
    ∀ i : Fin ℓ,
      srfTruthLocator hℓ α lam (srfEval α lam ℓ f₁ g₁) (srfEval α lam ℓ f₂ g₂) ∣
        f₁ i * g₂ - f₂ i * g₁ := by
  intro i; rw [srfTruthLocator_def]
  refine prod_X_sub_C_pow_dvd_of_forall_dvd hα _ fun j ↦ ?_
  set W₁ := srfEval α lam ℓ f₁ g₁
  set W₂ := srfEval α lam ℓ f₂ g₂
  set μ := srfErrorVal hℓ α lam W₁ W₂ j
  have hμ_le : μ ≤ lam j := srfErrorVal_le hℓ α lam W₁ W₂ j
  obtain ⟨_, y, hy⟩ := (Polynomial.le_quotTruncVal_iff (α j) μ (lam j) (W₁ j i - W₂ j i)).mp
    ((le_srfErrorVal_iff hℓ α lam W₁ W₂ j μ).mp le_rfl i)
  have hmk : Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) (f₁ i * g₂ - f₂ i * g₁) =
      Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) ((X - C (α j)) ^ μ) *
        (y * (Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) g₁ *
          Ideal.Quotient.mk (Ideal.span {(X - C (α j)) ^ lam j}) g₂)) := by
    rw [mk_mul_sub_mul_eq_of_srfEval hg₁_cop hg₂_cop j i, hy, mul_assoc]
  have hquot := (Polynomial.le_quotTruncVal_iff (α j) μ (lam j) _).mpr ⟨hμ_le, _, hmk⟩
  rw [Polynomial.quotTruncVal_mk] at hquot
  exact (Polynomial.le_truncVal_iff_of_le (α j) hμ_le _).mp hquot

/-- Minimum distance lower bound for simultaneous multiplicity rational function codes: any two
distinct codewords `C₁, C₂ ∈ srfCode α lam ℓ d_f d_g` satisfy
`(∑ j : ι, lam j : ℤ) - d_f - d_g + 1 < (srfDist hℓ α lam C₁ C₂ : ℤ)`. -/
theorem lt_srfDist_of_mem_srfCode [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) {d_f d_g : ℕ}
    {C₁ C₂ : SrfWord F α lam ℓ}
    (hC₁ : C₁ ∈ srfCode α lam ℓ d_f d_g) (hC₂ : C₂ ∈ srfCode α lam ℓ d_f d_g)
    (hne : C₁ ≠ C₂) :
    (∑ j : ι, lam j : ℤ) - d_f - d_g + 1 < (srfDist hℓ α lam C₁ C₂ : ℤ) := by
  obtain ⟨f₁, g₁, hf₁, hg₁_deg, hg₁_red, hg₁_cop, rfl⟩ := hC₁
  obtain ⟨f₂, g₂, hf₂, hg₂_deg, _, hg₂_cop, rfl⟩ := hC₂
  have hne_ji : ∃ (j : ι) (i : Fin ℓ),
      srfEval α lam ℓ f₁ g₁ j i ≠ srfEval α lam ℓ f₂ g₂ j i := by
    by_contra h; push Not at h; exact hne (funext fun j ↦ funext fun i ↦ h j i)
  obtain ⟨j₀, i₀, hne_eval⟩ := hne_ji
  have hsub_ne : f₁ i₀ * g₂ - f₂ i₀ * g₁ ≠ 0 := by
    intro hzero
    have hmk : Ideal.Quotient.mk (Ideal.span {(X - C (α j₀)) ^ lam j₀})
        (f₁ i₀ * g₂ - f₂ i₀ * g₁) = 0 := by rw [hzero, map_zero]
    rw [mk_mul_sub_mul_eq_of_srfEval hg₁_cop hg₂_cop j₀ i₀] at hmk
    have hu := (isUnit_mk_of_isCoprime_prod hg₁_cop j₀).mul
      (isUnit_mk_of_isCoprime_prod hg₂_cop j₀)
    exact hne_eval (sub_eq_zero.mp (hu.mul_left_eq_zero.mp hmk))
  set W₁ := srfEval α lam ℓ f₁ g₁
  set W₂ := srfEval α lam ℓ f₂ g₂
  have hdvd := srfTruthLocator_dvd_mul_sub_of_srfEval hℓ hα lam (f₁ := f₁) (f₂ := f₂)
    hg₁_cop hg₂_cop i₀
  have hdeg_lt : (f₁ i₀ * g₂ - f₂ i₀ * g₁).degree < ((d_f + d_g - 1 : ℕ) : WithBot ℕ) :=
    (degree_sub_le (f₁ i₀ * g₂) (f₂ i₀ * g₁)).trans_lt
      (max_lt (degree_mul_lt_of_lt_of_lt (hf₁ i₀) hg₂_deg)
        (degree_mul_lt_of_lt_of_lt (hf₂ i₀) hg₁_deg))
  rw [degree_eq_natDegree hsub_ne, Nat.cast_lt] at hdeg_lt
  have hdf_pos : 0 < d_f := by
    by_contra h; have hdf0 : d_f = 0 := by omega
    exact hsub_ne (by simp [show f₁ i₀ = 0 by simpa [hdf0] using hf₁ i₀,
      show f₂ i₀ = 0 by simpa [hdf0] using hf₂ i₀])
  have hdg_pos : 0 < d_g := by
    by_contra h; have hdg0 : d_g = 0 := by omega
    exact hg₁_red.1 (by simpa [hdg0] using hg₁_deg)
  set L := ∑ j : ι, lam j
  set D := srfDist hℓ α lam W₁ W₂
  set Ydeg := (srfTruthLocator hℓ α lam W₁ W₂).natDegree
  have hY_lt : Ydeg < d_f + d_g - 1 :=
    (Polynomial.natDegree_le_of_dvd hdvd hsub_ne).trans_lt hdeg_lt
  have hsum : D + Ydeg = L := srfDist_add_natDegree_srfTruthLocator hℓ α lam W₁ W₂
  have hL_cast : (∑ j : ι, (lam j : ℤ)) = (L : ℤ) := (Nat.cast_sum Finset.univ lam).symm
  omega

/-- Natural-number minimum distance bound `∑ j : ι, lam j + 2 ≤ srfDist hℓ α lam C₁ C₂ + d_f + d_g`
for distinct codewords `C₁, C₂ ∈ srfCode α lam ℓ d_f d_g`. -/
theorem le_srfDist_add_of_mem_srfCode [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ)
    {α : ι → F} (hα : Function.Injective α) (lam : ι → ℕ) {d_f d_g : ℕ}
    {C₁ C₂ : SrfWord F α lam ℓ}
    (hC₁ : C₁ ∈ srfCode α lam ℓ d_f d_g) (hC₂ : C₂ ∈ srfCode α lam ℓ d_f d_g)
    (hne : C₁ ≠ C₂) :
    ∑ j : ι, lam j + 2 ≤ srfDist hℓ α lam C₁ C₂ + d_f + d_g := by
  have hint := lt_srfDist_of_mem_srfCode hℓ hα lam hC₁ hC₂ hne
  have hL_cast : (∑ j : ι, (lam j : ℤ)) = ((∑ j : ι, lam j : ℕ) : ℤ) :=
    (Nat.cast_sum Finset.univ lam).symm
  omega

end CodeAndMinDist

end Papers.arxiv_2508_05284
