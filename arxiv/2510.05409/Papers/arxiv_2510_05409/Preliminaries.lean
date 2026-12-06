module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo L. Dattori da Silva, André Pedroso
   Kowacs, "Directional Poincaré inequality on compact Lie groups", arXiv:2510.05409v1,
   https://arxiv.org/abs/2510.05409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.RepresentationTheory.Compact.PeterWeyl

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Preliminaries: Singular Values, Matrix Fourier Coefficients, and Sobolev Spaces on Compact Groups

This module formalizes Section 2 of Dattori da Silva and Pedroso Kowacs
(`arXiv:2510.05409`):

1. **Hilbert--Schmidt norm and inner product on complex matrices**:
   `hsInner`, `hsNorm`, trace identity `hsNorm_sq_eq_trace`, column decomposition
   `hsNorm_sq_eq_sum_cols`, and operator-norm submultiplicativity `hsNorm_mul_le_opNorm_mul`.
2. **Smallest and smallest non-zero singular values**:
   `smallestSingularValue` ($\lambda_{\min}[A]$) and `smallestPosSingularValue`
   ($\lambda_{\min}^{>0}[A]$) defined via Mathlib's `LinearMap.singularValues`, positivity for
   nonzero matrices (`smallestPosSingularValue_pos`), restriction lower bound on $(\ker A)^\perp$
   (`smallestPosSingularValue_mul_norm_le_of_mem_orthKer`), and the Hilbert--Schmidt column bound
   `smallestPosSingularValue_mul_hsNorm_le` (`\|AB\|_{\mathrm{HS}} \ge \lambda_{\min}^{>0}[A]
   \|B\|_{\mathrm{HS}}`).
3. **Matrix-valued Fourier coefficients and Plancherel's theorem**:
   `fourierCoeff` on a compact Hausdorff group `G` relative to an irreducible unitary skeleton
   `TauCeti.IsIrrepSkeleton models`, and `plancherel_norm_sq` / `parseval_inner` derived from
   `TauCeti.peterWeylCoeff`.
4. **Sobolev spaces $H^s(G)$, smooth functions $C^\infty(G)$, and distributions $\mathcal{D}'(G)$**:
   `laplacianWeight` ($\langle \xi \rangle = \sqrt{1 + \nu_\xi}$), spectral gap inequality
   `weight_sq_le_mul_laplacianEigenvalue`, `MemSobolev`, `sobolevNorm`, `MemSmooth`,
   `MemDistribution`, and the rapid-decay / polynomial-growth characterizations
   `memSmooth_iff_rapid_decay` and `memDistribution_iff_poly_growth`.

## Main declarations

* `Papers.arxiv_2510_05409.hsInner`, `Papers.arxiv_2510_05409.hsNorm`
* `Papers.arxiv_2510_05409.smallestSingularValue`,
  `Papers.arxiv_2510_05409.smallestPosSingularValue`
* `Papers.arxiv_2510_05409.fourierCoeff`, `Papers.arxiv_2510_05409.plancherel_norm_sq`
* `Papers.arxiv_2510_05409.laplacianWeight`, `Papers.arxiv_2510_05409.MemSobolev`,
  `Papers.arxiv_2510_05409.sobolevNorm`, `Papers.arxiv_2510_05409.MemSmooth`,
  `Papers.arxiv_2510_05409.MemDistribution`
* `Papers.arxiv_2510_05409.memSmooth_iff_rapid_decay`,
  `Papers.arxiv_2510_05409.memDistribution_iff_poly_growth`

## Source correspondence

* `main.tex`:
  * Eq. (2.1): `plancherel_norm_sq`, `parseval_inner`.
  * Eq. (2.3): `laplacianEigenvalue_le_weight_sq`,
    `weight_sq_le_mul_laplacianEigenvalue`.
  * Proposition 2.1: `memSmooth_iff_rapid_decay`,
    `memDistribution_iff_poly_growth`.
  * Section 2 singular-value inequality: `smallestPosSingularValue_mul_hsNorm_le`.
-/

public section

open MeasureTheory Filter Matrix
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2510_05409

/-! ### 1. Hilbert--Schmidt inner product and norm -/

/-- The Hilbert--Schmidt inner product `\langle A, B \rangle_{\mathrm{HS}} = \mathrm{Tr}(A^* B)`
on complex `m × n` matrices, conjugate-linear in the first argument. -/
def hsInner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) : ℂ :=
  ∑ i : Fin m, ∑ j : Fin n, star (A i j) * B i j

/-- Definitional unfolding of `hsInner`. -/
theorem hsInner_def {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    hsInner A B = ∑ i : Fin m, ∑ j : Fin n, star (A i j) * B i j := (rfl)

/-- The Hilbert--Schmidt inner product equals `\mathrm{Tr}(A^* B)`. -/
theorem hsInner_eq_trace {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    hsInner A B = Matrix.trace (Aᴴ * B) := by
  simp only [hsInner_def, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

/-- The Hilbert--Schmidt inner product expressed column-by-column in `EuclideanSpace ℂ (Fin m)`. -/
theorem hsInner_eq_sum_cols {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    hsInner A B = ∑ j : Fin n,
      ⟪(WithLp.toLp 2 (fun i : Fin m => A i j) : EuclideanSpace ℂ (Fin m)),
        (WithLp.toLp 2 (fun i : Fin m => B i j) : EuclideanSpace ℂ (Fin m))⟫_ℂ := by
  rw [hsInner_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Self-inner product is non-negative and real. -/
theorem hsInner_self_re {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    (hsInner A A).re = ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
  rw [hsInner_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The Hilbert--Schmidt norm `\|A\|_{\mathrm{HS}} = \sqrt{\sum_{i,j} |A_{ij}|^2}`. -/
noncomputable def hsNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  Real.sqrt (∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2)

/-- Definitional unfolding of `hsNorm`. -/
theorem hsNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    hsNorm A = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2) := (rfl)

/-- The Hilbert--Schmidt norm is non-negative. -/
theorem hsNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : 0 ≤ hsNorm A :=
  Real.sqrt_nonneg _

/-- The square of the Hilbert--Schmidt norm equals the sum of squared entry norms. -/
theorem hsNorm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    hsNorm A ^ 2 = ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The square of the Hilbert--Schmidt norm equals the sum of squared column Euclidean norms. -/
theorem hsNorm_sq_eq_sum_cols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    hsNorm A ^ 2 =
      ∑ j : Fin n, ‖(WithLp.toLp 2 (fun i : Fin m => A i j) : EuclideanSpace ℂ (Fin m))‖ ^ 2 := by
  rw [hsNorm_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.norm_sq_eq]

@[simp]
theorem hsNorm_zero (m n : ℕ) : hsNorm (0 : Matrix (Fin m) (Fin n) ℂ) = 0 := by
  simp [hsNorm_def]

@[simp]
theorem hsNorm_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    hsNorm A = 0 ↔ A = 0 := by
  rw [hsNorm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
  constructor
  · intro h
    ext i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
      (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · rintro rfl
    simp

theorem hsNorm_pos_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    0 < hsNorm A ↔ A ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, hsNorm_eq_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨hsNorm_nonneg A, h⟩⟩

/-- Entrywise evaluation of `Matrix.toEuclideanLin`. -/
private theorem toEuclideanLin_apply_entry {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) (i : Fin m) :
    (Matrix.toEuclideanLin A v).ofLp i = ∑ k : Fin n, A i k * v.ofLp k := by
  simp [Matrix.toEuclideanLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

/-- Submultiplicativity of the Hilbert--Schmidt norm under left multiplication by a linear map. -/
theorem hsNorm_mul_le_opNorm_mul {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin d) ℂ) :
    hsNorm (A * B) ≤ ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ * hsNorm B := by
  have hcol : ∀ j : Fin d,
      (WithLp.toLp 2 (fun i : Fin m => (A * B) i j) : EuclideanSpace ℂ (Fin m)) =
        Matrix.toEuclideanLin A
          (WithLp.toLp 2 (fun k : Fin n => B k j) : EuclideanSpace ℂ (Fin n)) := by
    intro j
    ext i
    rw [toEuclideanLin_apply_entry]
    simp [Matrix.mul_apply]
  have hsq : hsNorm (A * B) ^ 2 ≤
      (‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ * hsNorm B) ^ 2 := by
    rw [hsNorm_sq_eq_sum_cols, mul_pow, hsNorm_sq_eq_sum_cols, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hcol j, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm _) 2
  nlinarith [hsNorm_nonneg (A * B),
    mul_nonneg (norm_nonneg (Matrix.toEuclideanLin A).toContinuousLinearMap) (hsNorm_nonneg B)]

/-! ### 2. Smallest and smallest non-zero singular values -/

/-- The smallest singular value `\lambda_{\min}[A]` of a complex `m × n` matrix `A`, defined as the
`(n - 1)`-st singular value of `Matrix.toEuclideanLin A` when `0 < n` and `0` when `n = 0`. -/
noncomputable def smallestSingularValue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  if 0 < n then (Matrix.toEuclideanLin A).singularValues (n - 1) else 0

/-- Definitional unfolding of `smallestSingularValue`. -/
theorem smallestSingularValue_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    smallestSingularValue A =
      if 0 < n then (Matrix.toEuclideanLin A).singularValues (n - 1) else 0 := (rfl)

/-- The smallest singular value is non-negative. -/
theorem smallestSingularValue_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    0 ≤ smallestSingularValue A := by
  rw [smallestSingularValue_def]
  split_ifs
  · exact LinearMap.singularValues_nonneg _ _
  · exact le_rfl

/-- Lower bound `\lambda_{\min}[A] \|v\|_2 \le \|A v\|_2` for every vector `v`. -/
theorem smallestSingularValue_mul_norm_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) :
    smallestSingularValue A * ‖v‖ ≤ ‖Matrix.toEuclideanLin A v‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [smallestSingularValue_def]
  · simp only [smallestSingularValue_def, hn, ↓reduceIte]
    have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by simp
    have hsp : (Matrix.toEuclideanLin A).rightSingularBasis.spanIndices {i | (i : ℕ) ≤ n - 1} =
        ⊤ := by
      rw [eq_top_iff]
      intro x _
      rw [← (Matrix.toEuclideanLin A).rightSingularBasis.sum_repr x]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      exact (Matrix.toEuclideanLin A).rightSingularBasis.mem_spanIndices_of_mem (by
        have hi : (i : ℕ) < n := lt_of_lt_of_eq i.isLt hfin
        change (i : ℕ) ≤ n - 1
        omega)
    exact LinearMap.singularValues_mul_norm_le_norm_apply (A := Matrix.toEuclideanLin A)
      (n := n - 1) (hsp ▸ Submodule.mem_top)

/-- The smallest non-zero singular value `\lambda_{\min}^{>0}[A]` of a complex `m × n` matrix `A`,
defined as the `(r - 1)`-st singular value of `Matrix.toEuclideanLin A` where
`r = \mathrm{rank}(A)`. When `A = 0`, `r = 0` and this evaluates to `0`. -/
noncomputable def smallestPosSingularValue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues
    (Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin A)) - 1)

/-- Definitional unfolding of `smallestPosSingularValue`. -/
theorem smallestPosSingularValue_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    smallestPosSingularValue A =
      (Matrix.toEuclideanLin A).singularValues
        (Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin A)) - 1) := (rfl)

/-- The smallest non-zero singular value is non-negative. -/
theorem smallestPosSingularValue_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    0 ≤ smallestPosSingularValue A :=
  LinearMap.singularValues_nonneg _ _

/-- Helper: `A ≠ 0` implies `0 < finrank ℂ (range (Matrix.toEuclideanLin A))`. -/
private theorem finrank_range_toEuclideanLin_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : A ≠ 0) :
    0 < Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin A)) := by
  rw [Module.finrank_pos_iff]
  have hT : Matrix.toEuclideanLin A ≠ 0 := by
    intro h
    apply hA
    apply Matrix.toEuclideanLin.injective
    rw [h, map_zero]
  obtain ⟨w, hw⟩ : ∃ w, Matrix.toEuclideanLin A w ≠ 0 := by
    by_contra! hall
    exact hT (LinearMap.ext hall)
  exact ⟨⟨⟨Matrix.toEuclideanLin A w, LinearMap.mem_range_self _ w⟩, 0,
    fun h0 => hw (congrArg Subtype.val h0)⟩⟩

/-- For every nonzero matrix `A ≠ 0`, `\lambda_{\min}^{>0}[A] > 0`. -/
theorem smallestPosSingularValue_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} (hA : A ≠ 0) :
    0 < smallestPosSingularValue A := by
  rw [smallestPosSingularValue_def, LinearMap.singularValues_pos_iff_lt_finrank_range]
  have hr := finrank_range_toEuclideanLin_pos hA
  omega

/-- On the orthogonal complement `(\ker A)^\perp`,
`\lambda_{\min}^{>0}[A] \|v\|_2 \le \|A v\|_2`. -/
theorem smallestPosSingularValue_mul_norm_le_of_mem_orthKer {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℂ} (hA : A ≠ 0) {v : EuclideanSpace ℂ (Fin n)}
    (hv : v ∈ (LinearMap.ker (Matrix.toEuclideanLin A))ᗮ) :
    smallestPosSingularValue A * ‖v‖ ≤ ‖Matrix.toEuclideanLin A v‖ := by
  set T := Matrix.toEuclideanLin A
  set r := Module.finrank ℂ (LinearMap.range T)
  have hr : 0 < r := finrank_range_toEuclideanLin_pos hA
  have hv_span : v ∈ T.rightSingularBasis.spanIndices {i | (i : ℕ) ≤ r - 1} := by
    rw [← T.rightSingularBasis.sum_repr v]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : (i : ℕ) ≤ r - 1
    · refine Submodule.smul_mem _ _ ?_
      exact T.rightSingularBasis.mem_spanIndices_of_mem hi
    · have hge : r ≤ (i : ℕ) := by omega
      have hsv0 : T.singularValues (i : ℕ) = 0 :=
        T.singularValues_eq_zero_iff_le_finrank_range.mpr hge
      have hker : T.rightSingularBasis i ∈ LinearMap.ker T := by
        rw [LinearMap.mem_ker, ← norm_eq_zero]
        have hle := T.norm_apply_le_singularValues_mul_norm (n := (i : ℕ))
          (T.rightSingularBasis.mem_spanIndices_of_mem (le_rfl : (i : ℕ) ≤ (i : ℕ)))
        rw [hsv0, zero_mul] at hle
        exact le_antisymm hle (norm_nonneg _)
      have hcoeff0 : T.rightSingularBasis.repr v i = 0 := by
        rw [OrthonormalBasis.repr_apply_apply]
        exact Submodule.inner_right_of_mem_orthogonal hker hv
      simp [hcoeff0]
  rw [smallestPosSingularValue_def]
  exact T.singularValues_mul_norm_le_norm_apply hv_span

/-- **Section 2 Hilbert--Schmidt singular-value lower bound** (`main.tex:256–259`):
if `A ≠ 0` and every column of `B` lies in `(\ker A)^\perp`, then
`\lambda_{\min}^{>0}[A] \|B\|_{\mathrm{HS}} \le \|AB\|_{\mathrm{HS}}`. -/
theorem smallestPosSingularValue_mul_hsNorm_le {m n d : ℕ}
    {A : Matrix (Fin m) (Fin n) ℂ} (hA : A ≠ 0) (B : Matrix (Fin n) (Fin d) ℂ)
    (hcols : ∀ j : Fin d,
      (WithLp.toLp 2 (fun i : Fin n => B i j) : EuclideanSpace ℂ (Fin n)) ∈
        (LinearMap.ker (Matrix.toEuclideanLin A))ᗮ) :
    smallestPosSingularValue A * hsNorm B ≤ hsNorm (A * B) := by
  have hcol : ∀ j : Fin d,
      (WithLp.toLp 2 (fun i : Fin m => (A * B) i j) : EuclideanSpace ℂ (Fin m)) =
        Matrix.toEuclideanLin A
          (WithLp.toLp 2 (fun k : Fin n => B k j) : EuclideanSpace ℂ (Fin n)) := by
    intro j
    ext i
    rw [toEuclideanLin_apply_entry]
    simp [Matrix.mul_apply]
  have hsq : (smallestPosSingularValue A * hsNorm B) ^ 2 ≤ hsNorm (A * B) ^ 2 := by
    rw [mul_pow, hsNorm_sq_eq_sum_cols, hsNorm_sq_eq_sum_cols, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_pow, hcol j]
    exact pow_le_pow_left₀
      (mul_nonneg (smallestPosSingularValue_nonneg A) (norm_nonneg _))
      (smallestPosSingularValue_mul_norm_le_of_mem_orthKer hA (hcols j)) 2
  nlinarith [hsNorm_nonneg (A * B),
    mul_nonneg (smallestPosSingularValue_nonneg A) (hsNorm_nonneg B)]

/-- Realization of `\lambda_{\min}^{>0}[A]` by a unit vector in `(\ker A)^\perp` when `A ≠ 0`. -/
theorem exists_unit_mem_orthKer_norm_apply_eq_smallestPosSingularValue {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℂ} (hA : A ≠ 0) :
    ∃ v ∈ (LinearMap.ker (Matrix.toEuclideanLin A))ᗮ,
      ‖v‖ = 1 ∧ ‖Matrix.toEuclideanLin A v‖ = smallestPosSingularValue A := by
  set T := Matrix.toEuclideanLin A
  set r := Module.finrank ℂ (LinearMap.range T)
  have hr : 0 < r := finrank_range_toEuclideanLin_pos hA
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by simp
  have hrn : r ≤ n := hfin ▸ LinearMap.finrank_range_le T
  let idx : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))) := ⟨r - 1, by omega⟩
  have hidx_val : (idx : ℕ) = r - 1 := rfl
  refine ⟨T.rightSingularBasis idx, ?_, T.rightSingularBasis.norm_eq_one idx, ?_⟩
  · rw [Submodule.mem_orthogonal]
    intro u hu
    have hGram := T.adjoint_comp_self_rightSingularBasis idx
    rw [hidx_val] at hGram
    have hsv_pos : 0 < T.singularValues (r - 1) := by
      simpa [smallestPosSingularValue_def] using smallestPosSingularValue_pos hA
    have hsq_ne : ((T.singularValues (r - 1) ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (pow_pos hsv_pos 2).ne'
    have hinner0 : ⟪u, (LinearMap.adjoint T ∘ₗ T) (T.rightSingularBasis idx)⟫_ℂ = 0 := by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.adjoint_inner_right]
      rw [LinearMap.mem_ker.mp hu, inner_zero_left]
    rw [hGram, inner_smul_right] at hinner0
    exact (mul_eq_zero.mp hinner0).resolve_left hsq_ne
  · rw [smallestPosSingularValue_def, T.norm_apply_rightSingularBasis idx, hidx_val]

/-- Realization of `\lambda_{\min}[A]` by a unit vector when `0 < n`. -/
theorem exists_unit_norm_apply_eq_smallestSingularValue {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (hn : 0 < n) :
    ∃ v : EuclideanSpace ℂ (Fin n),
      ‖v‖ = 1 ∧ ‖Matrix.toEuclideanLin A v‖ = smallestSingularValue A := by
  set T := Matrix.toEuclideanLin A
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by simp
  let idx : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))) := ⟨n - 1, by omega⟩
  have hidx_val : (idx : ℕ) = n - 1 := rfl
  refine ⟨T.rightSingularBasis idx, T.rightSingularBasis.norm_eq_one idx, ?_⟩
  simp only [smallestSingularValue_def, hn, ↓reduceIte, T.norm_apply_rightSingularBasis idx,
    hidx_val]
  rfl

/-! ### 3. Matrix-valued Fourier coefficients and Plancherel's theorem -/

section CompactGroupFourier

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The matrix-valued Fourier coefficient `\widehat{f}(\xi) = \int_G f(x)\xi(x)^* dx` of
`f \in L^2(G)` at an irreducible unitary model `m : TauCeti.IrrepModel ℂ G`, where
`(\xi(x)^*)_{j, k} = \overline{\xi(x)_{k, j}} = \langle \xi(x) e_j, e_k \rangle_{\mathbb{C}}`. -/
noncomputable def fourierCoeff (m : TauCeti.IrrepModel ℂ G)
    (f : Lp ℂ 2 (TauCeti.haarProb G)) : Matrix (Fin m.dim) (Fin m.dim) ℂ :=
  fun j k => ∫ x : G, f x * ⟪m.rep x (m.basis j), m.basis k⟫_ℂ ∂(TauCeti.haarProb G)

/-- Definitional unfolding of `fourierCoeff`. -/
theorem fourierCoeff_apply (m : TauCeti.IrrepModel ℂ G) (f : Lp ℂ 2 (TauCeti.haarProb G))
    (j k : Fin m.dim) :
    fourierCoeff m f j k =
      ∫ x : G, f x * ⟪m.rep x (m.basis j), m.basis k⟫_ℂ ∂(TauCeti.haarProb G) := (rfl)

/-- Relation between `fourierCoeff` and `TauCeti.peterWeylCoeff` under `L^2` complex conjugation. -/
theorem peterWeylCoeff_eq_sqrt_dim_mul_fourierCoeff (models : ι → TauCeti.IrrepModel ℂ G)
    (f : Lp ℂ 2 (TauCeti.haarProb G)) (i : ι) (j k : Fin (models i).dim) :
    TauCeti.peterWeylCoeff models ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp f) ⟨i, (j, k)⟩ =
      (Real.sqrt (models i).dim : ℂ) * star (fourierCoeff (models i) f j k) := by
  rw [TauCeti.peterWeylCoeff_eq_inner, MeasureTheory.L2.inner_def, fourierCoeff_apply,
    Complex.star_def, ← integral_conj, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.coeFn_peterWeylFamily models ⟨i, (j, k)⟩,
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLp f] with x hx hfx
  rw [hx, hfx, RCLike.inner_apply, map_mul, map_mul, RCLike.conj_ofReal]
  simp [mul_left_comm]

private lemma inner_conjLp (f g : Lp ℂ 2 (TauCeti.haarProb G)) :
    ⟪(Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp f,
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp g⟫_ℂ = ⟪g, f⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLp f,
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLp g] with x hfx hgx
  rw [hfx, hgx, RCLike.inner_apply, RCLike.inner_apply]
  simp [mul_comm]

/-- **Plancherel's theorem (Eq. (2.1))**:
`\|f\|_{L^2(G)}^2 = \sum_{[\xi] \in \widehat{G}} d_\xi \|\widehat{f}(\xi)\|_{\mathrm{HS}}^2`. -/
theorem plancherel_norm_sq {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) (f : Lp ℂ 2 (TauCeti.haarProb G)) :
    (∑' i : ι, ((models i).dim : ℝ) * hsNorm (fourierCoeff (models i) f) ^ 2) = ‖f‖ ^ 2 := by
  let cf := (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp f
  have hnorm_cf : ‖cf‖ ^ 2 = ‖f‖ ^ 2 := by
    have hin := inner_conjLp f f
    simp only [inner_self_eq_norm_sq_to_K] at hin
    exact_mod_cast hin
  have htsum := TauCeti.tsum_norm_sq_peterWeylCoeff h cf
  rw [hnorm_cf] at htsum
  rw [← htsum, Summable.tsum_sigma (TauCeti.summable_norm_sq_peterWeylCoeff h cf)]
  refine tsum_congr fun i => ?_
  rw [hsNorm_sq, Finset.mul_sum, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [peterWeylCoeff_eq_sqrt_dim_mul_fourierCoeff models f i j k, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_star, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

/-- **Parseval's formula (Eq. (2.1))**:
`\langle f, g \rangle_{L^2(G)} =
\sum_{[\xi] \in \widehat{G}} d_\xi \mathrm{Tr}(\widehat{f}(\xi)\widehat{g}(\xi)^*)`. -/
theorem parseval_inner {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) (f g : Lp ℂ 2 (TauCeti.haarProb G)) :
    (∑' i : ι, ((models i).dim : ℂ) *
      hsInner (fourierCoeff (models i) g) (fourierCoeff (models i) f)) = ⟪g, f⟫_ℂ := by
  let cf := (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp f
  let cg := (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp g
  have htsum := TauCeti.tsum_conj_peterWeylCoeff_mul_peterWeylCoeff h cf cg
  rw [inner_conjLp f g] at htsum
  rw [← htsum,
    Summable.tsum_sigma (TauCeti.summable_conj_peterWeylCoeff_mul_peterWeylCoeff h cf cg)]
  refine tsum_congr fun i => ?_
  rw [hsInner_def, Finset.mul_sum, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [peterWeylCoeff_eq_sqrt_dim_mul_fourierCoeff models f i j k,
    peterWeylCoeff_eq_sqrt_dim_mul_fourierCoeff models g i j k,
    starRingEnd_apply, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
  have hsq : ((Real.sqrt (models i).dim : ℝ) : ℂ) * ((Real.sqrt (models i).dim : ℝ) : ℂ) =
      ((models i).dim : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  calc ((models i).dim : ℂ) *
          (star (fourierCoeff (models i) g j k) * fourierCoeff (models i) f j k)
      = (((Real.sqrt (models i).dim : ℝ) : ℂ) * ((Real.sqrt (models i).dim : ℝ) : ℂ)) *
          (star (fourierCoeff (models i) g j k) * fourierCoeff (models i) f j k) := by rw [hsq]
    _ = fourierCoeff (models i) f j k * ((Real.sqrt (models i).dim : ℝ) : ℂ) *
          (((Real.sqrt (models i).dim : ℝ) : ℂ) *
            (starRingEnd ℂ) (fourierCoeff (models i) g j k)) := by
        rw [Complex.star_def]; ring

end CompactGroupFourier

/-! ### 4. Laplacian weight, Sobolev spaces, smooth functions, and distributions -/

/-- The Japanese bracket weight `\langle \xi \rangle = \sqrt{1 + \nu_\xi}` associated to a
non-negative Laplacian eigenvalue `\nu_\xi \ge 0`. -/
noncomputable def laplacianWeight (ν : ℝ) : ℝ :=
  Real.sqrt (1 + ν)

/-- Definitional unfolding of `laplacianWeight`. -/
theorem laplacianWeight_def (ν : ℝ) : laplacianWeight ν = Real.sqrt (1 + ν) := (rfl)

/-- For `\nu \ge 0`, `\langle \xi \rangle \ge 1`. -/
theorem one_le_laplacianWeight {ν : ℝ} (hν : 0 ≤ ν) : 1 ≤ laplacianWeight ν := by
  rw [laplacianWeight_def]
  exact Real.one_le_sqrt.mpr (by linarith)

/-- For `\nu \ge 0`, `0 < \langle \xi \rangle`. -/
theorem laplacianWeight_pos {ν : ℝ} (hν : 0 ≤ ν) : 0 < laplacianWeight ν :=
  zero_lt_one.trans_le (one_le_laplacianWeight hν)

/-- Lower bound `\nu_\xi \le \langle \xi \rangle^2` (Eq. (2.3)). -/
theorem laplacianEigenvalue_le_weight_sq {ν : ℝ} (hν : 0 ≤ ν) :
    ν ≤ laplacianWeight ν ^ 2 := by
  rw [laplacianWeight_def, Real.sq_sqrt (by linarith)]
  linarith

/-- Spectral gap upper bound `\langle \xi \rangle^2 \le (1 + \nu_{\min}^{-1}) \nu_\xi` for all
`\nu_\xi \ge \nu_{\min} > 0` (Eq. (2.3)). -/
theorem weight_sq_le_mul_laplacianEigenvalue {νMin ν : ℝ} (hMin : 0 < νMin) (hν : νMin ≤ ν) :
    laplacianWeight ν ^ 2 ≤ (1 + νMin⁻¹) * ν := by
  have hν0 : 0 < ν := hMin.trans_le hν
  rw [laplacianWeight_def, Real.sq_sqrt (by linarith)]
  have hinv : 1 ≤ νMin⁻¹ * ν := by
    rw [inv_mul_eq_div, one_le_div hMin]
    exact hν
  nlinarith

/-- A family of matrix-valued Fourier coefficients indexed by the unitary dual skeleton `models`. -/
abbrev FourierSeq {G ι : Type*} [Group G] [TopologicalSpace G]
    (models : ι → TauCeti.IrrepModel ℂ G) :=
  ∀ i : ι, Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ

section Sobolev

variable {G ι : Type*} [Group G] [TopologicalSpace G]
  {models : ι → TauCeti.IrrepModel ℂ G}

/-- Membership in the Sobolev space `H^s(G)`: finiteness of
`\sum_{[\xi] \in \widehat{G}} d_\xi \langle \xi \rangle^{2s}
\|\widehat{u}(\xi)\|_{\mathrm{HS}}^2`. -/
@[expose] def MemSobolev (ν : ι → ℝ) (s : ℝ) (u : FourierSeq models) : Prop :=
  Summable fun i : ι => ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (2 * s) * hsNorm (u i) ^ 2

/-- Definitional unfolding of `MemSobolev`. -/
theorem memSobolev_def (ν : ι → ℝ) (s : ℝ) (u : FourierSeq models) :
    MemSobolev ν s u =
      Summable fun i : ι =>
        ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (2 * s) * hsNorm (u i) ^ 2 := (rfl)

/-- The Sobolev norm `\|u\|_{H^s(G)} = \left(\sum_{[\xi] \in \widehat{G}} d_\xi
\langle \xi \rangle^{2s} \|\widehat{u}(\xi)\|_{\mathrm{HS}}^2\right)^{1/2}`. -/
noncomputable def sobolevNorm (ν : ι → ℝ) (s : ℝ) (u : FourierSeq models) : ℝ :=
  Real.sqrt
    (∑' i : ι, ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (2 * s) * hsNorm (u i) ^ 2)

/-- Definitional unfolding of `sobolevNorm`. -/
theorem sobolevNorm_def (ν : ι → ℝ) (s : ℝ) (u : FourierSeq models) :
    sobolevNorm ν s u =
      Real.sqrt
        (∑' i : ι, ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (2 * s) * hsNorm (u i) ^ 2) :=
  (rfl)

/-- The Sobolev norm is non-negative. -/
theorem sobolevNorm_nonneg (ν : ι → ℝ) (s : ℝ) (u : FourierSeq models) :
    0 ≤ sobolevNorm ν s u :=
  Real.sqrt_nonneg _

/-- Squared Sobolev norm when `MemSobolev ν s u` holds. -/
theorem sobolevNorm_sq {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i) {s : ℝ} {u : FourierSeq models} :
    sobolevNorm ν s u ^ 2 =
      ∑' i : ι, ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (2 * s) * hsNorm (u i) ^ 2 := by
  rw [sobolevNorm_def]
  exact Real.sq_sqrt (tsum_nonneg fun i => by
    have := laplacianWeight_pos (hν i)
    positivity)

/-- The Sobolev inner product `\langle u, v \rangle_{H^s(G)} = \sum_{[\xi] \in \widehat{G}}
d_\xi \langle \xi \rangle^{2s} \mathrm{Tr}(\widehat{u}(\xi)^* \widehat{v}(\xi))`. -/
noncomputable def sobolevInner (ν : ι → ℝ) (s : ℝ) (u v : FourierSeq models) : ℂ :=
  ∑' i : ι, ((models i).dim : ℂ) * (laplacianWeight (ν i) ^ (2 * s) : ℝ) * hsInner (u i) (v i)

/-- Definitional unfolding of `sobolevInner`. -/
theorem sobolevInner_def (ν : ι → ℝ) (s : ℝ) (u v : FourierSeq models) :
    sobolevInner ν s u v =
      ∑' i : ι, ((models i).dim : ℂ) * (laplacianWeight (ν i) ^ (2 * s) : ℝ) *
        hsInner (u i) (v i) := (rfl)

/-- Smooth functions `C^\infty(G) = \bigcap_{s \in \mathbb{R}} H^s(G)`. -/
@[expose] def MemSmooth (ν : ι → ℝ) (u : FourierSeq models) : Prop :=
  ∀ s : ℝ, MemSobolev ν s u

/-- Definitional unfolding of `MemSmooth`. -/
theorem memSmooth_def (ν : ι → ℝ) (u : FourierSeq models) :
    MemSmooth ν u = ∀ s : ℝ, MemSobolev ν s u := (rfl)

/-- Distributions `\mathcal{D}'(G) = \bigcup_{s \in \mathbb{R}} H^s(G)`. -/
@[expose] def MemDistribution (ν : ι → ℝ) (u : FourierSeq models) : Prop :=
  ∃ s : ℝ, MemSobolev ν s u

/-- Definitional unfolding of `MemDistribution`. -/
theorem memDistribution_def (ν : ι → ℝ) (u : FourierSeq models) :
    MemDistribution ν u = ∃ s : ℝ, MemSobolev ν s u := (rfl)

/-- Every smooth function is a distribution. -/
theorem MemSmooth.memDistribution {ν : ι → ℝ} {u : FourierSeq models} (hu : MemSmooth ν u) :
    MemDistribution ν u :=
  ⟨0, hu 0⟩

/-- **Proposition 2.1, smooth characterization**:
Under the Weyl summability bound `\sum_{[\xi]} d_\xi \langle \xi \rangle^{-M} < \infty`,
`u \in C^\infty(G)` if and only if for every `N > 0` there exists `C > 0` such that
`\|\widehat{u}(\xi)\|_{\mathrm{HS}} \le C \langle \xi \rangle^{-N}` for all `[\xi]`. -/
theorem memSmooth_iff_rapid_decay {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (hWeyl : ∃ M : ℝ, Summable fun i : ι => ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (-M))
    (u : FourierSeq models) :
    MemSmooth ν u ↔
      ∀ N : ℝ, 0 < N → ∃ C > 0, ∀ i : ι, hsNorm (u i) ≤ C * laplacianWeight (ν i) ^ (-N) := by
  constructor
  · intro hu N _
    have hsum := hu N
    set S := ∑' i : ι, ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (2 * N) * hsNorm (u i) ^ 2
    have hS_nonneg : 0 ≤ S := tsum_nonneg fun i => by
      have := laplacianWeight_pos (hν i); positivity
    refine ⟨Real.sqrt (S + 1), Real.sqrt_pos.mpr (by linarith), fun i => ?_⟩
    have hterm : ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (2 * N) * hsNorm (u i) ^ 2 ≤ S :=
      Summable.le_tsum hsum i fun j _ => by
        have := laplacianWeight_pos (hν j); positivity
    have hdim : (1 : ℝ) ≤ (models i).dim := by
      exact_mod_cast (models i).dim_pos
    have hw : 0 < laplacianWeight (ν i) := laplacianWeight_pos (hν i)
    have hsq : hsNorm (u i) ^ 2 ≤ (Real.sqrt (S + 1) * laplacianWeight (ν i) ^ (-N)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith), ← Real.rpow_natCast (laplacianWeight (ν i) ^ (-N)) 2,
        ← Real.rpow_mul hw.le]
      have h1 : laplacianWeight (ν i) ^ (2 * N) * hsNorm (u i) ^ 2 ≤ S + 1 := by
        nlinarith [sq_nonneg (hsNorm (u i)), Real.rpow_pos_of_pos hw (2 * N)]
      calc hsNorm (u i) ^ 2
          = laplacianWeight (ν i) ^ (-N * 2) *
              (laplacianWeight (ν i) ^ (2 * N) * hsNorm (u i) ^ 2) := by
            rw [← mul_assoc, ← Real.rpow_add hw, show -N * 2 + 2 * N = 0 by ring,
              Real.rpow_zero, one_mul]
        _ ≤ laplacianWeight (ν i) ^ (-N * 2) * (S + 1) := by gcongr
        _ = (S + 1) * laplacianWeight (ν i) ^ (-N * 2) := mul_comm _ _
    nlinarith [hsNorm_nonneg (u i),
      mul_nonneg (Real.sqrt_nonneg (S + 1)) (Real.rpow_nonneg hw.le (-N))]
  · intro hdec s
    obtain ⟨M, hWM⟩ := hWeyl
    set N := max 1 (|s| + M / 2)
    obtain ⟨C, hC, hCu⟩ := hdec N (by positivity)
    refine Summable.of_nonneg_of_le (fun i => by
      have := laplacianWeight_pos (hν i); positivity) (fun i => ?_)
      (hWM.mul_left (C ^ 2))
    have hw : 0 < laplacianWeight (ν i) := laplacianWeight_pos (hν i)
    have h1 : hsNorm (u i) ^ 2 ≤ C ^ 2 * laplacianWeight (ν i) ^ (-2 * N) := by
      calc hsNorm (u i) ^ 2 ≤ (C * laplacianWeight (ν i) ^ (-N)) ^ 2 :=
            pow_le_pow_left₀ (hsNorm_nonneg _) (hCu i) 2
        _ = C ^ 2 * laplacianWeight (ν i) ^ (-2 * N) := by
            rw [mul_pow, ← Real.rpow_natCast (laplacianWeight (ν i) ^ (-N)) 2,
              ← Real.rpow_mul hw.le]
            ring_nf
    have hexp : 2 * s + -2 * N ≤ -M := by
      have hsN : s ≤ |s| := le_abs_self s
      have hmax : |s| + M / 2 ≤ N := le_max_right _ _
      linarith
    calc ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (2 * s) * hsNorm (u i) ^ 2
        ≤ ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (2 * s) *
            (C ^ 2 * laplacianWeight (ν i) ^ (-2 * N)) := by gcongr
      _ = C ^ 2 * (((models i).dim : ℝ) *
            (laplacianWeight (ν i) ^ (2 * s) * laplacianWeight (ν i) ^ (-2 * N))) := by ring
      _ = C ^ 2 * (((models i).dim : ℝ) * laplacianWeight (ν i) ^ (2 * s + -2 * N)) := by
            rw [← Real.rpow_add hw]
      _ ≤ C ^ 2 * (((models i).dim : ℝ) * laplacianWeight (ν i) ^ (-M)) := by
            gcongr
            exact one_le_laplacianWeight (hν i)

/-- **Proposition 2.1, distribution characterization**:
Under the Weyl summability bound `\sum_{[\xi]} d_\xi \langle \xi \rangle^{-M} < \infty`,
`u \in \mathcal{D}'(G)` if and only if there exist `C, N > 0` such that
`\|\widehat{u}(\xi)\|_{\mathrm{HS}} \le C \langle \xi \rangle^{N}` for all `[\xi]`. -/
theorem memDistribution_iff_poly_growth {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (hWeyl : ∃ M : ℝ, Summable fun i : ι => ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (-M))
    (u : FourierSeq models) :
    MemDistribution ν u ↔
      ∃ C > 0, ∃ N : ℝ, 0 < N ∧ ∀ i : ι, hsNorm (u i) ≤ C * laplacianWeight (ν i) ^ N := by
  constructor
  · rintro ⟨s, hs⟩
    set S := ∑' i : ι, ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (2 * s) * hsNorm (u i) ^ 2
    have hS_nonneg : 0 ≤ S := tsum_nonneg fun i => by
      have := laplacianWeight_pos (hν i); positivity
    set N := max 1 (-s)
    refine ⟨Real.sqrt (S + 1), Real.sqrt_pos.mpr (by linarith), N, by positivity, fun i => ?_⟩
    have hterm : ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (2 * s) * hsNorm (u i) ^ 2 ≤ S :=
      Summable.le_tsum hs i fun j _ => by
        have := laplacianWeight_pos (hν j); positivity
    have hdim : (1 : ℝ) ≤ (models i).dim := by
      exact_mod_cast (models i).dim_pos
    have hw : 0 < laplacianWeight (ν i) := laplacianWeight_pos (hν i)
    have h1 : laplacianWeight (ν i) ^ (2 * s) * hsNorm (u i) ^ 2 ≤ S + 1 := by
      nlinarith [sq_nonneg (hsNorm (u i)), Real.rpow_pos_of_pos hw (2 * s)]
    have hexp : -(2 * s) ≤ N * 2 := by
      have := le_max_right (1 : ℝ) (-s)
      linarith
    have hsq : hsNorm (u i) ^ 2 ≤ (Real.sqrt (S + 1) * laplacianWeight (ν i) ^ N) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith), ← Real.rpow_natCast (laplacianWeight (ν i) ^ N) 2,
        ← Real.rpow_mul hw.le]
      calc hsNorm (u i) ^ 2
          = laplacianWeight (ν i) ^ (-(2 * s)) *
              (laplacianWeight (ν i) ^ (2 * s) * hsNorm (u i) ^ 2) := by
            rw [← mul_assoc, ← Real.rpow_add hw, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ laplacianWeight (ν i) ^ (-(2 * s)) * (S + 1) := by gcongr
        _ ≤ laplacianWeight (ν i) ^ (N * 2) * (S + 1) := by
            gcongr
            exact one_le_laplacianWeight (hν i)
        _ = (S + 1) * laplacianWeight (ν i) ^ (N * 2) := mul_comm _ _
    nlinarith [hsNorm_nonneg (u i),
      mul_nonneg (Real.sqrt_nonneg (S + 1)) (Real.rpow_nonneg hw.le N)]
  · rintro ⟨C, hC, N, _, hCu⟩
    obtain ⟨M, hWM⟩ := hWeyl
    refine ⟨-(N + M / 2), Summable.of_nonneg_of_le (fun i => by
      have := laplacianWeight_pos (hν i); positivity) (fun i => ?_) (hWM.mul_left (C ^ 2))⟩
    have hw : 0 < laplacianWeight (ν i) := laplacianWeight_pos (hν i)
    have h1 : hsNorm (u i) ^ 2 ≤ C ^ 2 * laplacianWeight (ν i) ^ (2 * N) := by
      calc hsNorm (u i) ^ 2 ≤ (C * laplacianWeight (ν i) ^ N) ^ 2 :=
            pow_le_pow_left₀ (hsNorm_nonneg _) (hCu i) 2
        _ = C ^ 2 * laplacianWeight (ν i) ^ (2 * N) := by
            rw [mul_pow, ← Real.rpow_natCast (laplacianWeight (ν i) ^ N) 2,
              ← Real.rpow_mul hw.le]
            ring_nf
    calc ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (2 * -(N + M / 2)) * hsNorm (u i) ^ 2
        ≤ ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (2 * -(N + M / 2)) *
            (C ^ 2 * laplacianWeight (ν i) ^ (2 * N)) := by gcongr
      _ = C ^ 2 * (((models i).dim : ℝ) *
            (laplacianWeight (ν i) ^ (2 * -(N + M / 2)) * laplacianWeight (ν i) ^ (2 * N))) := by
            ring
      _ = C ^ 2 * (((models i).dim : ℝ) * laplacianWeight (ν i) ^ (-M)) := by
            rw [← Real.rpow_add hw]
            congr 3
            ring

/-! ### 5. Fourier multipliers and gradient norm -/

/-- A left-invariant Fourier multiplier symbol of order `m ∈ ℝ` on `G`. -/
structure FourierMultiplierSymbol (models : ι → TauCeti.IrrepModel ℂ G) (ν : ι → ℝ) (m : ℝ) where
  /-- Matrix-valued global symbol `\sigma_P(\xi) \in \mathbb{C}^{d_\xi \times d_\xi}`. -/
  symbol : ∀ i : ι, Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ
  /-- Polynomial symbol bound `\|\sigma_P(\xi)\|_{\mathrm{op}} \le C \langle \xi \rangle^m`. -/
  bound : ∃ C > 0, ∀ i : ι,
    ‖(Matrix.toEuclideanLin (symbol i)).toContinuousLinearMap‖ ≤ C * laplacianWeight (ν i) ^ m

/-- Action of a Fourier multiplier symbol on a Fourier-coefficient sequence:
`\widehat{Pu}(\xi) = \sigma_P(\xi)\widehat{u}(\xi)`. -/
def multiplierApply {models : ι → TauCeti.IrrepModel ℂ G}
    (σ : ∀ i : ι, Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ)
    (u : FourierSeq models) : FourierSeq models :=
  fun i => σ i * u i

@[simp]
theorem multiplierApply_apply {models : ι → TauCeti.IrrepModel ℂ G}
    (σ : ∀ i : ι, Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ)
    (u : FourierSeq models) (i : ι) :
    multiplierApply σ u i = σ i * u i := (rfl)

/-- A Fourier multiplier of order `m` maps `H^{m + s}(G)` boundedly into `H^s(G)`. -/
theorem FourierMultiplierSymbol.memSobolev_apply {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i) {m s : ℝ}
    (P : FourierMultiplierSymbol models ν m) {u : FourierSeq models}
    (hu : MemSobolev ν (m + s) u) :
    MemSobolev ν s (multiplierApply P.symbol u) := by
  obtain ⟨C, hC, hCb⟩ := P.bound
  refine Summable.of_nonneg_of_le (fun i => by
    have := laplacianWeight_pos (hν i); positivity) (fun i => ?_) (hu.mul_left (C ^ 2))
  have hw : 0 < laplacianWeight (ν i) := laplacianWeight_pos (hν i)
  have h1 : hsNorm (P.symbol i * u i) ^ 2 ≤
      C ^ 2 * laplacianWeight (ν i) ^ (2 * m) * hsNorm (u i) ^ 2 := by
    calc hsNorm (P.symbol i * u i) ^ 2
        ≤ (‖(Matrix.toEuclideanLin (P.symbol i)).toContinuousLinearMap‖ * hsNorm (u i)) ^ 2 :=
          pow_le_pow_left₀ (hsNorm_nonneg _) (hsNorm_mul_le_opNorm_mul _ _) 2
      _ ≤ ((C * laplacianWeight (ν i) ^ m) * hsNorm (u i)) ^ 2 := by
          refine pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (hsNorm_nonneg _)) ?_ 2
          exact mul_le_mul_of_nonneg_right (hCb i) (hsNorm_nonneg _)
      _ = C ^ 2 * laplacianWeight (ν i) ^ (2 * m) * hsNorm (u i) ^ 2 := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast (laplacianWeight (ν i) ^ m) 2,
            ← Real.rpow_mul hw.le]
          ring_nf
  calc ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (2 * s) *
          hsNorm (multiplierApply P.symbol u i) ^ 2
      ≤ ((models i).dim : ℝ) * laplacianWeight (ν i) ^ (2 * s) *
          (C ^ 2 * laplacianWeight (ν i) ^ (2 * m) * hsNorm (u i) ^ 2) := by
        rw [multiplierApply_apply]; gcongr
    _ = C ^ 2 * (((models i).dim : ℝ) *
          (laplacianWeight (ν i) ^ (2 * s) * laplacianWeight (ν i) ^ (2 * m)) *
          hsNorm (u i) ^ 2) := by ring
    _ = C ^ 2 * (((models i).dim : ℝ) * laplacianWeight (ν i) ^ (2 * (m + s)) *
          hsNorm (u i) ^ 2) := by
        rw [← Real.rpow_add hw]
        congr 3
        ring_nf

/-- A Fourier multiplier of order `m` maps `C^\infty(G)` into `C^\infty(G)`. -/
theorem FourierMultiplierSymbol.memSmooth_apply {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i) {m : ℝ}
    (P : FourierMultiplierSymbol models ν m) {u : FourierSeq models} (hu : MemSmooth ν u) :
    MemSmooth ν (multiplierApply P.symbol u) :=
  fun s => P.memSobolev_apply hν (hu (m + s))

/-- The squared gradient norm `\|\nabla_G f\|_{L^2(G)}^2 = \sum_{[\xi] \in \widehat{G}}
d_\xi \nu_\xi \|\widehat{f}(\xi)\|_{\mathrm{HS}}^2`. -/
noncomputable def gradientNormSq (ν : ι → ℝ) (u : FourierSeq models) : ℝ :=
  ∑' i : ι, ((models i).dim : ℝ) * ν i * hsNorm (u i) ^ 2

/-- Definitional unfolding of `gradientNormSq`. -/
theorem gradientNormSq_def (ν : ι → ℝ) (u : FourierSeq models) :
    gradientNormSq ν u = ∑' i : ι, ((models i).dim : ℝ) * ν i * hsNorm (u i) ^ 2 := (rfl)

/-- The gradient `L^2` norm `\|\nabla_G f\|_{L^2(G)} = \sqrt{\|\nabla_G f\|_{L^2(G)}^2}`. -/
noncomputable def gradientNorm (ν : ι → ℝ) (u : FourierSeq models) : ℝ :=
  Real.sqrt (gradientNormSq ν u)

/-- Definitional unfolding of `gradientNorm`. -/
theorem gradientNorm_def (ν : ι → ℝ) (u : FourierSeq models) :
    gradientNorm ν u = Real.sqrt (gradientNormSq ν u) := (rfl)

/-- `0 ≤ gradientNorm ν u`. -/
theorem gradientNorm_nonneg (ν : ι → ℝ) (u : FourierSeq models) :
    0 ≤ gradientNorm ν u :=
  Real.sqrt_nonneg _

/-- Squared gradient norm when `ν i ≥ 0`. -/
theorem gradientNorm_sq {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i) (u : FourierSeq models) :
    gradientNorm ν u ^ 2 = gradientNormSq ν u := by
  rw [gradientNorm_def]
  exact Real.sq_sqrt (tsum_nonneg fun i => by have := hν i; positivity)

end Sobolev

end Papers.arxiv_2510_05409
