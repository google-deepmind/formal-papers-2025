module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Chen, Deliang Wei, Jiale Yao, Fang Li,
   "Tensor Completion via Monotone Inclusion: Generalized Low-Rank Priors Meet Deep Denoisers",
   arXiv:2510.12425 (v2), https://arxiv.org/abs/2510.12425v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12425.TensorAlgebra
public import Papers.arxiv_2510_12425.Operators
public import TauCeti.Analysis.InnerProductSpace.KyFan
public import TauCeti.Analysis.Convex.Majorization

import Mathlib.Analysis.Convex.Continuous

/-!
# Generalized Tensor Correlated Total Variation (GTCTV) and Slice-Wise Denoisers

Formalizes Section 3.1, Section 3.2 (Cases 1–2), and the Abs-TCTV and SCAD penalties of
Section 4.2 of `arXiv:2510.12425v2`:
* Spectral $f$-penalty `matrixFPenalty`, singular-value Frobenius identity, symmetric convexity
  via weak majorization, and spectral convexity on complex matrices.
* Tensor $f$-penalty (Definition 8), Generalized Tensor Correlated Total Variation
  (Definition 9, Eq. (8)), weak convexity (Lemma 3), and
  continuity, proper closed convexity, and maximal monotonicity of the shifted GTCTV potential
  $\|\cdot\|_{\mathrm{GTCTV}} + 2\mu\|\cdot\|_F^2$ (Eq. (9)).
* Concrete Abs-TCTV ($f(x) = |x|$, $\mu = 0$) and SCAD ($f_{\varphi, \omega}$,
  $\mu = (\omega - 1)^{-1}$, giving $4/(\omega - 1)$-weak convexity) penalties.
* Slice-wise extension of 3D $k$-PC / $k$-SPC denoisers to order-$N$ tensors in Case 1 (direct
  3D slicing) and Case 2 (singleton mode-3 expansion followed by 3D slicing).

## Main declarations

* `matrixFPenalty`, `sum_sq_singularValues_eq_sum_norm_sq`,
  `isSymmetricConvex_setOf_sum_apply_abs`, `convexOn_matrixFPenalty`,
  `convexOn_matrixFPenalty_add_half_sq`: spectral convexity and Frobenius identity.
* `tensorFPenaltyC`, `tensorFPenalty`, `isWeaklyConvex_tensorFPenalty`, `gtctv`,
  `convexOn_gtctv_add_two_mul_norm_sq`, `isWeaklyConvex_gtctv`: Definitions 8–9 and Lemma 3.
* `gtctvShifted`, `continuous_gtctv_add_two_mul_norm_sq`,
  `isProperClosedConvex_gtctvShifted`, `isMaximalMonotone_subdifferential_gtctvShifted`:
  regularity and maximal monotonicity for Eq. (9).
* `convexOn_abs_add_zero_Ici`, `monotoneOn_abs_add_zero_Ici`, `isWeaklyConvex_gtctv_abs`,
  `convexOn_gtctv_abs`, `scadPenalty`, `scadPenalty_nonneg`,
  `scadPenalty_add_half_inv_convexOn_Ici`, `scadPenalty_add_half_inv_monotoneOn_Ici`,
  `isWeaklyConvex_gtctv_scad`: Abs-TCTV and SCAD penalties.
* `front3Dims`, `Tail3Idx`, `mkTensorIdx3`, `tensorIdx3Equiv`, `slice3`, `ofSlices3`,
  `applySlicewise3`, `norm_sq_eq_sum_slice3`, `isPseudoContractive_applySlicewise3`,
  `isStrictlyPseudoContractive_applySlicewise3`, `expandMode3Dims`, `expandMode3Equiv`,
  `applyExpandedSlicewise`, `isPseudoContractive_applyExpandedSlicewise`,
  `isStrictlyPseudoContractive_applyExpandedSlicewise`: Cases 1 and 2 slice-wise denoiser
  extensions.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.12425v2`):
* Section 3.1 (L324–350): Definitions 8 and 9 (Eq. (8)), Lemma 3.
* Section 3.2 (L356–376): Cases 1 & 2 slice-wise $k$-SPC extension.
* Section 4.2 (L608–627): Abs-TCTV and SCAD penalties.

## Formalization Notes

In `arXiv:2510.12425v2` (L347–349), Lemma 3 states that GTCTV is
$4\mu$-weakly convex whenever $f$ is $\mu$-weakly convex, without explicitly requiring that
$x \mapsto f(x) + \frac{\mu}{2} x^2$ be non-decreasing on $[0, \infty)$ (needed for convexity of
the singular-value sum; fails e.g. for $f(x) = \max(1 - x, 0)$ with $\mu = 0$). We include
`hf_mono : MonotoneOn (fun x ↦ f x + (μ / 2) * x ^ 2) (Set.Ici 0)` together with `0 ≤ μ` and
`Γ.Nonempty`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_12425

open scoped BigOperators Matrix InnerProductSpace
open NonsmoothOptimization MonotoneOperator VariationalAnalysis

/-! ### 1. Spectral convexity and singular-value Frobenius identity -/

section SpectralConvexity

/-- Spectral $f$-penalty $\|M\|_f = \sum_{j=1}^{\min(m, n)} f(\sigma_j(M))$ of a complex
$m \times n$ matrix $M$. -/
noncomputable def matrixFPenalty (f : ℝ → ℝ) {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ∑ j : Fin (min m n), f ((Matrix.toEuclideanLin M).singularValues j)

theorem matrixFPenalty_def (f : ℝ → ℝ) {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    matrixFPenalty f M = ∑ j : Fin (min m n), f ((Matrix.toEuclideanLin M).singularValues j) := by
  rfl

private lemma sum_sq_norm_apply_orthonormalBasis {ι : Type*} [Fintype ι] {m n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin m))
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ (Fin n))) :
    ∑ k : ι, ‖T (b k)‖ ^ 2 =
      ∑ i : Fin m, ‖LinearMap.adjoint T (EuclideanSpace.basisFun (Fin m) ℂ i)‖ ^ 2 := by
  let c := EuclideanSpace.basisFun (Fin m) ℂ
  have h1 : ∀ k, ‖T (b k)‖ ^ 2 = ∑ i : Fin m, ‖⟪c i, T (b k)⟫_ℂ‖ ^ 2 :=
    fun k ↦ (c.sum_sq_norm_inner_right (T (b k))).symm
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2 : ∀ k, ‖⟪c i, T (b k)⟫_ℂ‖ ^ 2 = ‖⟪b k, LinearMap.adjoint T (c i)⟫_ℂ‖ ^ 2 :=
    fun k ↦ by rw [← LinearMap.adjoint_inner_left, norm_inner_symm]
  simp_rw [h2]; exact b.sum_sq_norm_inner_right (LinearMap.adjoint T (c i))

/-- Singular-value Frobenius identity: the sum of squared singular values of a complex
$m \times n$ matrix equals the squared Frobenius norm $\sum_{i, j} \|M_{i,j}\|^2$. -/
theorem sum_sq_singularValues_eq_sum_norm_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    ∑ j : Fin (min m n), (Matrix.toEuclideanLin M).singularValues j ^ 2 =
      ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ 2 := by
  let T := Matrix.toEuclideanLin M
  have hfin_n : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by simp
  have hfin_m : Module.finrank ℂ (EuclideanSpace ℂ (Fin m)) = m := by simp
  have hbasis :
      ∑ k : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))),
          ‖T (T.rightSingularBasis k)‖ ^ 2 =
        ∑ j : Fin n, ‖T (EuclideanSpace.basisFun (Fin n) ℂ j)‖ ^ 2 := by
    rw [sum_sq_norm_apply_orthonormalBasis T T.rightSingularBasis,
      sum_sq_norm_apply_orthonormalBasis T (EuclideanSpace.basisFun (Fin n) ℂ)]
  have hlhs :
      ∑ k : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))),
          ‖T (T.rightSingularBasis k)‖ ^ 2 =
        ∑ j : Fin (min m n), T.singularValues j ^ 2 := by
    simp_rw [LinearMap.norm_apply_rightSingularBasis]
    have hle : min m n ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
      rw [hfin_n]; exact Nat.min_le_right m n
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ T.singularValues k ^ 2),
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ T.singularValues k ^ 2)]
    refine (Finset.sum_subset (Finset.range_mono hle) fun k hk hnot ↦ ?_).symm
    rw [Finset.mem_range] at hk hnot
    rcases le_or_gt m n with hmn | hmn
    · rw [T.singularValues_of_finrank_le_right (by rw [hfin_m]; omega)]; ring
    · rw [T.singularValues_of_finrank_le (by rw [hfin_n]; omega)]; ring
  have hrhs :
      ∑ j : Fin n, ‖T (EuclideanSpace.basisFun (Fin n) ℂ j)‖ ^ 2 =
        ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ 2 := by
    have hcol : ∀ j : Fin n,
        ‖T (EuclideanSpace.basisFun (Fin n) ℂ j)‖ ^ 2 = ∑ i : Fin m, ‖M i j‖ ^ 2 := fun j ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖(M *ᵥ WithLp.ofLp (EuclideanSpace.basisFun (Fin n) ℂ j)) i‖ ^ 2 = ‖M i j‖ ^ 2
      simp [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]
    simp_rw [hcol]; exact Finset.sum_comm
  rw [← hlhs, hbasis, hrhs]

/-- Sublevel sets $\{x \in \mathbb{R}^r \mid \sum_i g(|x_i|) \le c\}$ are symmetric convex
whenever $g$ is convex and non-decreasing on $[0, \infty)$. -/
theorem isSymmetricConvex_setOf_sum_apply_abs {r : ℕ} {g : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ici 0) g) (hmono : MonotoneOn g (Set.Ici 0)) (c : ℝ) :
    TauCeti.IsSymmetricConvex {x : Fin r → ℝ | ∑ i : Fin r, g |x i| ≤ c} where
  convex := by
    intro x hx y hy a b ha hb hab
    change ∑ i : Fin r, g |x i| ≤ c at hx
    change ∑ i : Fin r, g |y i| ≤ c at hy
    change ∑ i : Fin r, g |(a • x + b • y) i| ≤ c
    have hterm : ∀ i : Fin r, g |(a • x + b • y) i| ≤ a * g |x i| + b * g |y i| := fun i ↦ by
      have habs : |(a • x + b • y) i| ≤ a * |x i| + b * |y i| := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
          _ = a * |x i| + b * |y i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      calc g |(a • x + b • y) i|
          ≤ g (a * |x i| + b * |y i|) :=
            hmono (abs_nonneg _)
              (add_nonneg (mul_nonneg ha (abs_nonneg _)) (mul_nonneg hb (abs_nonneg _))) habs
        _ ≤ a * g |x i| + b * g |y i| :=
            hconv.2 (abs_nonneg (x i)) (abs_nonneg (y i)) ha hb hab
    calc ∑ i : Fin r, g |(a • x + b • y) i|
        ≤ ∑ i : Fin r, (a * g |x i| + b * g |y i|) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = a * (∑ i : Fin r, g |x i|) + b * (∑ i : Fin r, g |y i|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ a * c + b * c :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = c := by rw [← add_mul, hab, one_mul]
  comp_perm_mem := fun σ x hx ↦ by
    change ∑ i : Fin r, g |x i| ≤ c at hx
    change ∑ i : Fin r, g |(x ∘ σ) i| ≤ c
    simpa only [Function.comp_apply, Equiv.sum_comp σ (fun i ↦ g |x i|)] using hx
  update_neg_mem := fun x hx i ↦ by
    change ∑ j : Fin r, g |x j| ≤ c at hx
    change ∑ j : Fin r, g |Function.update x i (-x i) j| ≤ c
    have heq : ∑ j : Fin r, g |Function.update x i (-x i) j| = ∑ j : Fin r, g |x j| :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
    rw [heq]; exact hx

/-- Spectral convexity theorem: if $g$ is convex and non-decreasing on $[0, \infty)$, then
$M \mapsto \sum_{j=1}^{\min(m, n)} g(\sigma_j(M))$ is convex on $\mathbb{C}^{m \times n}$. -/
theorem convexOn_matrixFPenalty {m n : ℕ} {g : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ici 0) g) (hmono : MonotoneOn g (Set.Ici 0)) :
    ConvexOn ℝ Set.univ (matrixFPenalty g : Matrix (Fin m) (Fin n) ℂ → ℝ) := by
  refine ⟨convex_univ, fun A _ B _ a b ha hb hab ↦ ?_⟩
  let T₁ := (a : ℂ) • Matrix.toEuclideanLin A
  let T₂ := (b : ℂ) • Matrix.toEuclideanLin B
  have hlin : Matrix.toEuclideanLin (a • A + b • B) = T₁ + T₂ := by
    ext x i
    change ((a • A + b • B) *ᵥ WithLp.ofLp x) i =
      (a : ℂ) * (A *ᵥ WithLp.ofLp x) i + (b : ℂ) * (B *ᵥ WithLp.ofLp x) i
    simp [Matrix.mulVec, dotProduct, Complex.real_smul, add_mul, mul_assoc, Finset.sum_add_distrib,
      Finset.mul_sum]
  have hT₁ : ∀ j : Fin (min m n),
      T₁.singularValues j = a * (Matrix.toEuclideanLin A).singularValues j := fun j ↦ by
    simp only [T₁, LinearMap.singularValues_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Complex.norm_real, Real.norm_of_nonneg ha]
  have hT₂ : ∀ j : Fin (min m n),
      T₂.singularValues j = b * (Matrix.toEuclideanLin B).singularValues j := fun j ↦ by
    simp only [T₂, LinearMap.singularValues_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Complex.norm_real, Real.norm_of_nonneg hb]
  let y : Fin (min m n) → ℝ := fun j ↦ T₁.singularValues j + T₂.singularValues j
  let c : ℝ := ∑ j : Fin (min m n), g (y j)
  have hy_mem : y ∈ {x : Fin (min m n) → ℝ | ∑ j : Fin (min m n), g |x j| ≤ c} := by
    change ∑ j : Fin (min m n), g |y j| ≤ c
    exact (Finset.sum_congr rfl fun j _ ↦ by
      rw [abs_of_nonneg (add_nonneg (T₁.singularValues_nonneg j) (T₂.singularValues_nonneg j))]).le
  have hmem := (LinearMap.isWeaklyMajorizedBy_singularValues_add T₁ T₂ (min m n)).mem
    (isSymmetricConvex_setOf_sum_apply_abs hconv hmono c) hy_mem
  change ∑ j : Fin (min m n), g |(T₁ + T₂).singularValues j| ≤ c at hmem
  have hlhs : matrixFPenalty g (a • A + b • B) =
      ∑ j : Fin (min m n), g |(T₁ + T₂).singularValues j| := by
    rw [matrixFPenalty_def, hlin]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [abs_of_nonneg ((T₁ + T₂).singularValues_nonneg j)]
  have hc_le : c ≤ a * matrixFPenalty g A + b * matrixFPenalty g B := by
    calc c = ∑ j : Fin (min m n),
            g (a * (Matrix.toEuclideanLin A).singularValues j +
              b * (Matrix.toEuclideanLin B).singularValues j) :=
          Finset.sum_congr rfl fun j _ ↦ by simp only [y, hT₁, hT₂]
      _ ≤ ∑ j : Fin (min m n),
            (a * g ((Matrix.toEuclideanLin A).singularValues j) +
              b * g ((Matrix.toEuclideanLin B).singularValues j)) :=
          Finset.sum_le_sum fun j _ ↦
            hconv.2 ((Matrix.toEuclideanLin A).singularValues_nonneg j)
              ((Matrix.toEuclideanLin B).singularValues_nonneg j) ha hb hab
      _ = a * matrixFPenalty g A + b * matrixFPenalty g B := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            matrixFPenalty_def, matrixFPenalty_def]
  simpa only [smul_eq_mul, hlhs] using hmem.trans hc_le

/-- Weak spectral convexity on matrices: if $x \mapsto f(x) + \frac{\mu}{2} x^2$ is convex and
non-decreasing on $[0, \infty)$, then $M \mapsto \|M\|_f + \frac{\mu}{2} \|M\|_F^2$ is convex
on $\mathbb{C}^{m \times n}$. -/
theorem convexOn_matrixFPenalty_add_half_sq {m n : ℕ} {f : ℝ → ℝ} {μ : ℝ}
    (hconv : ConvexOn ℝ (Set.Ici 0) (fun x ↦ f x + (μ / 2) * x ^ 2))
    (hmono : MonotoneOn (fun x ↦ f x + (μ / 2) * x ^ 2) (Set.Ici 0)) :
    ConvexOn ℝ Set.univ
      (fun M : Matrix (Fin m) (Fin n) ℂ ↦
        matrixFPenalty f M + (μ / 2) * ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ 2) := by
  have heq :
      (fun M : Matrix (Fin m) (Fin n) ℂ ↦
        matrixFPenalty f M + (μ / 2) * ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ 2) =
      matrixFPenalty (fun x ↦ f x + (μ / 2) * x ^ 2) := by
    funext M
    rw [matrixFPenalty_def, matrixFPenalty_def, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_sq_singularValues_eq_sum_norm_sq]
  rw [heq]; exact convexOn_matrixFPenalty hconv hmono

end SpectralConvexity

/-! ### 2. Tensor $f$-penalty, GTCTV, Lemma 3 (`main.tex` L347–349), and subdifferential -/

section TensorFPenaltyAndGTCTV

variable {N : ℕ} {dims : Fin N → ℕ}

/-- Complex tensor $f$-penalty (Definition 8, `main.tex` L327–336):
$\|\mathcal{A}\|_{f, \mathfrak{L}} = l^{-2} \sum_{i_3 \dots i_N}
\|\mathcal{A}_{\mathfrak{L}}^{(i_3 \dots i_N)}\|_f$. -/
noncomputable def tensorFPenaltyC (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) (f : ℝ → ℝ)
    (A : ComplexTensorSpace dims) : ℝ :=
  (L.compositeScale ^ 2)⁻¹ *
    ∑ k : FaceIdx dims, matrixFPenalty f (faceSlice hN (WithLp.ofLp (transformC L A)) k)

theorem tensorFPenaltyC_def (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) (f : ℝ → ℝ)
    (A : ComplexTensorSpace dims) :
    tensorFPenaltyC hN L f A =
      (L.compositeScale ^ 2)⁻¹ *
        ∑ k : FaceIdx dims, matrixFPenalty f (faceSlice hN (WithLp.ofLp (transformC L A)) k) :=
  by rfl

/-- Real tensor $f$-penalty (Definition 8, `main.tex` L327–336):
$\|\mathcal{A}\|_{f, \mathfrak{L}}$ for $\mathcal{A} \in \mathbb{V}$. -/
noncomputable def tensorFPenalty (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) (f : ℝ → ℝ)
    (A : TensorSpace dims) : ℝ :=
  tensorFPenaltyC hN L f (realToComplexTensor A)

theorem tensorFPenalty_def (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) (f : ℝ → ℝ)
    (A : TensorSpace dims) :
    tensorFPenalty hN L f A = tensorFPenaltyC hN L f (realToComplexTensor A) := by rfl

/-- Explicit face-slice formula for `tensorFPenalty` in terms of `transformR`. -/
theorem tensorFPenalty_eq (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) (f : ℝ → ℝ)
    (A : TensorSpace dims) :
    tensorFPenalty hN L f A =
      (L.compositeScale ^ 2)⁻¹ *
        ∑ k : FaceIdx dims, matrixFPenalty f (faceSlice hN (WithLp.ofLp (transformR L A)) k) := by
  rw [tensorFPenalty_def, tensorFPenaltyC_def, ← transformR_def L]

private noncomputable def faceSliceTransformRLin (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    (k : FaceIdx dims) :
    TensorSpace dims →ₗ[ℝ]
      Matrix (Fin (dims ⟨0, by omega⟩)) (Fin (dims ⟨1, by omega⟩)) ℂ where
  toFun A := faceSlice hN (WithLp.ofLp (transformR L A)) k
  map_add' A B := by ext i j; simp [faceSlice_apply, transformR_add]
  map_smul' c A := by ext i j; simp [faceSlice_apply, transformR_smul, Complex.real_smul]

/-- Weak convexity of the tensor $f$-penalty: if $x \mapsto f(x) + \frac{\mu}{2} x^2$ is convex
and non-decreasing on $[0, \infty)$, then $\|\cdot\|_{f, \mathfrak{L}}$ is $\mu$-weakly convex
on $\mathbb{V}$. -/
theorem isWeaklyConvex_tensorFPenalty (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    {f : ℝ → ℝ} {μ : ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ici 0) (fun x ↦ f x + (μ / 2) * x ^ 2))
    (hf_mono : MonotoneOn (fun x ↦ f x + (μ / 2) * x ^ 2) (Set.Ici 0)) :
    IsWeaklyConvex μ (tensorFPenalty hN L f) := by
  rw [isWeaklyConvex_iff]
  have hmat := convexOn_matrixFPenalty_add_half_sq
    (m := dims ⟨0, by omega⟩) (n := dims ⟨1, by omega⟩) hf_conv hf_mono
  have hscale_ne : L.compositeScale ^ 2 ≠ 0 := pow_ne_zero 2 L.compositeScale_ne_zero
  have heq :
      (fun A : TensorSpace dims ↦ tensorFPenalty hN L f A + (μ / 2) * ‖A‖ ^ 2) =
      fun A : TensorSpace dims ↦ (L.compositeScale ^ 2)⁻¹ * ∑ k : FaceIdx dims,
        (matrixFPenalty f (faceSliceTransformRLin hN L k A) +
          (μ / 2) * ∑ i : Fin (dims ⟨0, by omega⟩), ∑ j : Fin (dims ⟨1, by omega⟩),
            ‖faceSliceTransformRLin hN L k A i j‖ ^ 2) := by
    funext A
    have hnorm : ‖A‖ ^ 2 = (L.compositeScale ^ 2)⁻¹ *
        ∑ k : FaceIdx dims, ∑ i : Fin (dims ⟨0, by omega⟩), ∑ j : Fin (dims ⟨1, by omega⟩),
          ‖faceSlice hN (WithLp.ofLp (transformR L A)) k i j‖ ^ 2 := by
      rw [← norm_sq_transformR_eq_sum_faceSlice hN L A, inv_mul_cancel_left₀ hscale_ne]
    rw [tensorFPenalty_eq, hnorm, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    simp only [faceSliceTransformRLin, LinearMap.coe_mk, AddHom.coe_mk]; ring
  rw [heq]
  refine ConvexOn.smul (inv_nonneg.mpr (sq_nonneg _)) ⟨convex_univ, fun A _ B _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [map_add, map_smul, map_smul]
  simpa only [smul_eq_mul] using hmat.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Generalized Tensor Correlated Total Variation (Definition 9, Eq. (8), `main.tex` L339–344):
$\|\mathcal{A}\|_{\mathrm{GTCTV}} := \frac{1}{|\Gamma|} \sum_{d \in \Gamma}
\|\nabla_d \mathcal{A}\|_{f, \mathfrak{L}}$. -/
noncomputable def gtctv (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) (f : ℝ → ℝ)
    (Γ : Finset (Fin N)) (A : TensorSpace dims) : ℝ :=
  (Γ.card : ℝ)⁻¹ * ∑ d ∈ Γ, tensorFPenalty hN L f (modeGrad d A)

theorem gtctv_def (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) (f : ℝ → ℝ)
    (Γ : Finset (Fin N)) (A : TensorSpace dims) :
    gtctv hN L f Γ A = (Γ.card : ℝ)⁻¹ * ∑ d ∈ Γ, tensorFPenalty hN L f (modeGrad d A) := by rfl

private lemma convexOn_quad_sub_modeGrad (d : Fin N) :
    ConvexOn ℝ Set.univ (fun A : TensorSpace dims ↦ 4 * ‖A‖ ^ 2 - ‖modeGrad d A‖ ^ 2) := by
  refine ⟨convex_univ, fun A _ B _ a b ha hb hab ↦ ?_⟩
  have hnorm_id : ∀ (x y : TensorSpace dims),
      a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := fun x y ↦ by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      real_inner_smul_left, real_inner_smul_right]
    have ha' : a - a ^ 2 = a * b := by nlinarith
    have hb' : b - b ^ 2 = a * b := by nlinarith
    nlinarith
  have h1 := hnorm_id A B
  have h2 := hnorm_id (modeGrad d A) (modeGrad d B)
  have hnonneg : 0 ≤ a * b * (4 * ‖A - B‖ ^ 2 - ‖modeGrad d A - modeGrad d B‖ ^ 2) := by
    rw [← map_sub]
    exact mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr (norm_sq_modeGrad_le d (A - B)))
  simp only [smul_eq_mul]; rw [map_add, map_smul, map_smul]; linarith

/-- Convexity of the shifted GTCTV prior
$\mathcal{A} \mapsto \|\mathcal{A}\|_{\mathrm{GTCTV}} + 2\mu \|\mathcal{A}\|_F^2$
(Lemma 3, `main.tex` L347–349). -/
theorem convexOn_gtctv_add_two_mul_norm_sq (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    {Γ : Finset (Fin N)} (hΓ : Γ.Nonempty) {μ : ℝ} (hμ : 0 ≤ μ) {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ici 0) (fun x ↦ f x + (μ / 2) * x ^ 2))
    (hf_mono : MonotoneOn (fun x ↦ f x + (μ / 2) * x ^ 2) (Set.Ici 0)) :
    ConvexOn ℝ Set.univ
      (fun A : TensorSpace dims ↦ gtctv hN L f Γ A + 2 * μ * ‖A‖ ^ 2) := by
  have hfp := isWeaklyConvex_iff.mp (isWeaklyConvex_tensorFPenalty hN L hf_conv hf_mono)
  have hcard_pos : (0 : ℝ) < (Γ.card : ℝ) := Nat.cast_pos.mpr hΓ.card_pos
  have heq :
      (fun A : TensorSpace dims ↦ gtctv hN L f Γ A + 2 * μ * ‖A‖ ^ 2) =
      fun A : TensorSpace dims ↦ (Γ.card : ℝ)⁻¹ * ∑ d ∈ Γ,
        ((tensorFPenalty hN L f (modeGrad d A) + (μ / 2) * ‖modeGrad d A‖ ^ 2) +
          (μ / 2) * (4 * ‖A‖ ^ 2 - ‖modeGrad d A‖ ^ 2)) := by
    funext A
    have hsum :
        ∑ d ∈ Γ, ((tensorFPenalty hN L f (modeGrad d A) + (μ / 2) * ‖modeGrad d A‖ ^ 2) +
            (μ / 2) * (4 * ‖A‖ ^ 2 - ‖modeGrad d A‖ ^ 2)) =
          (∑ d ∈ Γ, tensorFPenalty hN L f (modeGrad d A)) +
            (Γ.card : ℝ) * (2 * μ * ‖A‖ ^ 2) := by
      rw [Finset.sum_congr rfl
        (g := fun d ↦ tensorFPenalty hN L f (modeGrad d A) + 2 * μ * ‖A‖ ^ 2) fun _ _ ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, mul_add, inv_mul_cancel_left₀ hcard_pos.ne', gtctv_def]
  rw [heq]
  refine ConvexOn.smul (inv_nonneg.mpr hcard_pos.le) ⟨convex_univ, fun A _ B _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  have h1 := hfp.2 (Set.mem_univ (modeGrad d A)) (Set.mem_univ (modeGrad d B)) ha hb hab
  have h2 := ((convexOn_quad_sub_modeGrad (dims := dims) d).smul
    (by linarith : 0 ≤ μ / 2)).2 (Set.mem_univ A) (Set.mem_univ B) ha hb hab
  have hlin : modeGrad d (a • A + b • B) = a • modeGrad d A + b • modeGrad d B := by
    rw [map_add, map_smul, map_smul]
  simp only [smul_eq_mul] at h1 h2; rw [hlin] at h2 ⊢; linarith

/-- **Lemma 3** (`main.tex` L347–349): if $x \mapsto f(x) + \frac{\mu}{2} x^2$ is convex and
non-decreasing on $[0, \infty)$ with $\mu \ge 0$ and $\Gamma \neq \emptyset$, then the GTCTV
prior $\|\cdot\|_{\mathrm{GTCTV}}$ is $4\mu$-weakly convex on $\mathbb{V}$. -/
theorem isWeaklyConvex_gtctv (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    {Γ : Finset (Fin N)} (hΓ : Γ.Nonempty) {μ : ℝ} (hμ : 0 ≤ μ) {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ici 0) (fun x ↦ f x + (μ / 2) * x ^ 2))
    (hf_mono : MonotoneOn (fun x ↦ f x + (μ / 2) * x ^ 2) (Set.Ici 0)) :
    IsWeaklyConvex (4 * μ) (gtctv hN L f Γ) := by
  rw [isWeaklyConvex_iff]
  have heq :
      (fun A : TensorSpace dims ↦ gtctv hN L f Γ A + (4 * μ / 2) * ‖A‖ ^ 2) =
      fun A : TensorSpace dims ↦ gtctv hN L f Γ A + 2 * μ * ‖A‖ ^ 2 := by funext A; ring
  rw [heq]; exact convexOn_gtctv_add_two_mul_norm_sq hN L hΓ hμ hf_conv hf_mono

/-- Shifted GTCTV potential $\mathcal{A} \mapsto \|\mathcal{A}\|_{\mathrm{GTCTV}} +
2 \mu \|\mathcal{A}\|_F^2$ as an extended-real function $\mathbb{V} \to (-\infty, \infty]$. -/
noncomputable def gtctvShifted (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) (f : ℝ → ℝ)
    (Γ : Finset (Fin N)) (μ : ℝ) (A : TensorSpace dims) : EReal :=
  ((gtctv hN L f Γ A + 2 * μ * ‖A‖ ^ 2 : ℝ) : EReal)

theorem gtctvShifted_def (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims) (f : ℝ → ℝ)
    (Γ : Finset (Fin N)) (μ : ℝ) (A : TensorSpace dims) :
    gtctvShifted hN L f Γ μ A = ((gtctv hN L f Γ A + 2 * μ * ‖A‖ ^ 2 : ℝ) : EReal) := by rfl

/-- Continuity of the shifted GTCTV prior on the finite-dimensional tensor space $\mathbb{V}$. -/
theorem continuous_gtctv_add_two_mul_norm_sq (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    {Γ : Finset (Fin N)} (hΓ : Γ.Nonempty) {μ : ℝ} (hμ : 0 ≤ μ) {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ici 0) (fun x ↦ f x + (μ / 2) * x ^ 2))
    (hf_mono : MonotoneOn (fun x ↦ f x + (μ / 2) * x ^ 2) (Set.Ici 0)) :
    Continuous (fun A : TensorSpace dims ↦ gtctv hN L f Γ A + 2 * μ * ‖A‖ ^ 2) :=
  continuousOn_univ.mp
    ((convexOn_gtctv_add_two_mul_norm_sq hN L hΓ hμ hf_conv hf_mono).continuousOn isOpen_univ)

/-- The shifted GTCTV potential `gtctvShifted` is proper, closed, and convex on $\mathbb{V}$. -/
theorem isProperClosedConvex_gtctvShifted (hN : 3 ≤ N) (L : ScaledUnitaryTransform dims)
    {Γ : Finset (Fin N)} (hΓ : Γ.Nonempty) {μ : ℝ} (hμ : 0 ≤ μ) {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ici 0) (fun x ↦ f x + (μ / 2) * x ^ 2))
    (hf_mono : MonotoneOn (fun x ↦ f x + (μ / 2) * x ^ 2) (Set.Ici 0)) :
    IsProperClosedConvex (gtctvShifted hN L f Γ μ) := by
  have hconv := convexOn_gtctv_add_two_mul_norm_sq hN L hΓ hμ hf_conv hf_mono
  have hcont := continuous_gtctv_add_two_mul_norm_sq hN L hΓ hμ hf_conv hf_mono
  have hepi :
      {p : TensorSpace dims × ℝ | gtctvShifted hN L f Γ μ p.1 ≤ (p.2 : EReal)} =
      {p : TensorSpace dims × ℝ | gtctv hN L f Γ p.1 + 2 * μ * ‖p.1‖ ^ 2 ≤ p.2} := by
    ext p; simp only [Set.mem_ofPred_eq, gtctvShifted_def, EReal.coe_le_coe_iff]
  rw [isProperClosedConvex_iff, isProperPotential_iff, hepi]
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
    isClosed_le (hcont.comp continuous_fst) continuous_snd, ?_⟩
  rintro ⟨x, r⟩ hxr ⟨y, s⟩ hys a b ha hb hab
  change gtctv hN L f Γ (a • x + b • y) + 2 * μ * ‖a • x + b • y‖ ^ 2 ≤ a * r + b * s
  have hle := hconv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hle
  exact hle.trans (add_le_add (mul_le_mul_of_nonneg_left hxr ha)
    (mul_le_mul_of_nonneg_left hys hb))

/-- Maximal monotonicity of $\partial (\|\cdot\|_{\mathrm{GTCTV}} + 2\mu \|\cdot\|_F^2)$
(operator $B$ in Eq. (9)). -/
theorem isMaximalMonotone_subdifferential_gtctvShifted (hN : 3 ≤ N)
    (L : ScaledUnitaryTransform dims) {Γ : Finset (Fin N)} (hΓ : Γ.Nonempty)
    {μ : ℝ} (hμ : 0 ≤ μ) {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ici 0) (fun x ↦ f x + (μ / 2) * x ^ 2))
    (hf_mono : MonotoneOn (fun x ↦ f x + (μ / 2) * x ^ 2) (Set.Ici 0)) :
    IsMaximalMonotone
      (TauCeti.subdifferential (innerₗ (TensorSpace dims)) (gtctvShifted hN L f Γ μ)) :=
  (subdifferential_maximalMonotone_and_resolvent_eq_proximalOp
    (isProperClosedConvex_gtctvShifted hN L hΓ hμ hf_conv hf_mono)).1

end TensorFPenaltyAndGTCTV

/-! ### 3. Concrete penalties: Abs-TCTV and SCAD -/

section ConcretePenalties

/-- Convexity of $x \mapsto |x| + \frac{0}{2} x^2$ on $[0, \infty)$ (Abs-TCTV base penalty). -/
theorem convexOn_abs_add_zero_Ici :
    ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ |x| + (0 / 2) * x ^ 2) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb _ ↦ ?_⟩
  rw [Set.mem_Ici] at hx hy; simp only [zero_div, zero_mul, add_zero, smul_eq_mul]
  rw [abs_of_nonneg hx, abs_of_nonneg hy,
    abs_of_nonneg (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))]

/-- Monotonicity of $x \mapsto |x| + \frac{0}{2} x^2$ on $[0, \infty)$ (Abs-TCTV base penalty). -/
theorem monotoneOn_abs_add_zero_Ici :
    MonotoneOn (fun x : ℝ ↦ |x| + (0 / 2) * x ^ 2) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [zero_div, zero_mul, add_zero]; rwa [abs_of_nonneg hx, abs_of_nonneg hy]

/-- Abs-TCTV ($f(x) = |x|$) is $0$-weakly convex on $\mathbb{V}$. -/
theorem isWeaklyConvex_gtctv_abs {N : ℕ} {dims : Fin N → ℕ} (hN : 3 ≤ N)
    (L : ScaledUnitaryTransform dims) {Γ : Finset (Fin N)} (hΓ : Γ.Nonempty) :
    IsWeaklyConvex 0 (gtctv hN L abs Γ) := by
  simpa only [mul_zero] using
    isWeaklyConvex_gtctv hN L hΓ le_rfl convexOn_abs_add_zero_Ici monotoneOn_abs_add_zero_Ici

/-- Abs-TCTV ($f(x) = |x|$) is convex on $\mathbb{V}$. -/
theorem convexOn_gtctv_abs {N : ℕ} {dims : Fin N → ℕ} (hN : 3 ≤ N)
    (L : ScaledUnitaryTransform dims) {Γ : Finset (Fin N)} (hΓ : Γ.Nonempty) :
    ConvexOn ℝ Set.univ (gtctv hN L abs Γ) := by
  simpa only [zero_div, zero_mul, add_zero] using
    isWeaklyConvex_iff.mp (isWeaklyConvex_gtctv_abs hN L hΓ)

/-- The SCAD penalty function $f_{\varphi, \omega}$ (`main.tex` L615–621) with parameters
$\varphi > 0$ and $\omega > 1$. -/
noncomputable def scadPenalty (φ ω x : ℝ) : ℝ :=
  if x < φ then φ * x
  else if x < ω * φ then (-x ^ 2 + 2 * ω * φ * x - φ ^ 2) / (2 * (ω - 1))
  else (ω + 1) / 2 * φ ^ 2

theorem scadPenalty_def (φ ω x : ℝ) :
    scadPenalty φ ω x =
      if x < φ then φ * x
      else if x < ω * φ then (-x ^ 2 + 2 * ω * φ * x - φ ^ 2) / (2 * (ω - 1))
      else (ω + 1) / 2 * φ ^ 2 := by rfl

theorem scadPenalty_of_lt {φ ω x : ℝ} (h : x < φ) : scadPenalty φ ω x = φ * x := by
  simp [scadPenalty_def, h]

theorem scadPenalty_of_mem {φ ω x : ℝ} (h1 : φ ≤ x) (h2 : x < ω * φ) :
    scadPenalty φ ω x = (-x ^ 2 + 2 * ω * φ * x - φ ^ 2) / (2 * (ω - 1)) := by
  simp [scadPenalty_def, not_lt.mpr h1, h2]

theorem scadPenalty_of_ge {φ ω x : ℝ} (hφ : 0 < φ) (hω : 1 < ω) (h : ω * φ ≤ x) :
    scadPenalty φ ω x = (ω + 1) / 2 * φ ^ 2 := by
  have hlt : φ < ω * φ := by nlinarith
  simp [scadPenalty_def, not_lt.mpr (hlt.le.trans h), not_lt.mpr h]

/-- Non-negativity of the SCAD penalty on $[0, \infty)$ for $\varphi > 0$ and $\omega > 1$. -/
theorem scadPenalty_nonneg {φ ω x : ℝ} (hφ : 0 < φ) (hω : 1 < ω) (hx : 0 ≤ x) :
    0 ≤ scadPenalty φ ω x := by
  rcases lt_or_ge x φ with h1 | h1
  · rw [scadPenalty_of_lt h1]; exact mul_nonneg hφ.le hx
  · rcases lt_or_ge x (ω * φ) with h2 | h2
    · rw [scadPenalty_of_mem h1 h2]
      refine div_nonneg ?_ (by linarith)
      have hid : -x ^ 2 + 2 * ω * φ * x - φ ^ 2 =
          (x - φ) * (ω * φ - x) + (ω - 1) * φ * x + (ω - 1) * φ ^ 2 := by ring
      rw [hid]; nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2.le)]
    · rw [scadPenalty_of_ge hφ hω h2]; positivity

private lemma scadShifted_eq_hinge {φ ω : ℝ} (hφ : 0 < φ) (hω : 1 < ω) (x : ℝ) :
    scadPenalty φ ω x + ((ω - 1)⁻¹ / 2) * x ^ 2 =
      (2 * ω * φ * x - φ ^ 2) / (2 * (ω - 1)) +
        (2 * (ω - 1))⁻¹ * (max (φ - x) 0) ^ 2 +
        (2 * (ω - 1))⁻¹ * (max (x - ω * φ) 0) ^ 2 := by
  have hne : ω - 1 ≠ 0 := by linarith
  have hlt : φ < ω * φ := by nlinarith
  rcases lt_or_ge x φ with h1 | h1
  · rw [scadPenalty_of_lt h1, max_eq_left (by linarith), max_eq_right (by linarith)]
    field_simp [hne]; ring
  · rcases lt_or_ge x (ω * φ) with h2 | h2
    · rw [scadPenalty_of_mem h1 h2, max_eq_right (by linarith), max_eq_right (by linarith)]
      field_simp [hne]; ring
    · rw [scadPenalty_of_ge hφ hω h2, max_eq_right (by linarith), max_eq_left (by linarith)]
      field_simp [hne]; ring

private lemma convexOn_sq_max_zero {h : ℝ → ℝ} (hh : ConvexOn ℝ Set.univ h) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ (max (h x) 0) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hmax : max (h (a • x + b • y)) 0 ≤ a * max (h x) 0 + b * max (h y) 0 :=
    max_le ((hh.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))) (by positivity)
  have hsq := pow_le_pow_left₀ (le_max_right _ _) hmax 2
  have ha' : a - a ^ 2 = a * b := by nlinarith
  have hb' : b - b ^ 2 = a * b := by nlinarith
  have hnonneg : 0 ≤ a * b * (max (h x) 0 - max (h y) 0) ^ 2 := by positivity
  simp only [smul_eq_mul] at hsq ⊢; nlinarith

/-- Convexity of $x \mapsto f_{\varphi, \omega}(x) + \frac{1}{2(\omega - 1)} x^2$ on
$[0, \infty)$ for $\varphi > 0$ and $\omega > 1$. -/
theorem scadPenalty_add_half_inv_convexOn_Ici {φ ω : ℝ} (hφ : 0 < φ) (hω : 1 < ω) :
    ConvexOn ℝ (Set.Ici 0) (fun x ↦ scadPenalty φ ω x + ((ω - 1)⁻¹ / 2) * x ^ 2) := by
  have hc_nonneg : 0 ≤ (2 * (ω - 1))⁻¹ := inv_nonneg.mpr (by linarith)
  have h1 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ (2 * ω * φ * x - φ ^ 2) / (2 * (ω - 1))) :=
    ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
      simp only [smul_eq_mul]
      have hφ2 : a * φ ^ 2 + b * φ ^ 2 = φ ^ 2 := by rw [← add_mul, hab, one_mul]
      exact (show _ = _ by rw [mul_div_assoc', mul_div_assoc', ← add_div]; congr 1; linarith).le⟩
  have haff1 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ φ - x) :=
    ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
      simp only [smul_eq_mul]; exact le_of_eq (by linear_combination -φ * hab)⟩
  have haff2 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x - ω * φ) :=
    ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
      simp only [smul_eq_mul]; exact le_of_eq (by linear_combination (ω * φ) * hab)⟩
  have huniv : ConvexOn ℝ Set.univ
      (fun x ↦ scadPenalty φ ω x + ((ω - 1)⁻¹ / 2) * x ^ 2) := by
    have heq : (fun x ↦ scadPenalty φ ω x + ((ω - 1)⁻¹ / 2) * x ^ 2) =
        fun x ↦ ((2 * ω * φ * x - φ ^ 2) / (2 * (ω - 1)) +
            (2 * (ω - 1))⁻¹ * (max (φ - x) 0) ^ 2) +
          (2 * (ω - 1))⁻¹ * (max (x - ω * φ) 0) ^ 2 := funext (scadShifted_eq_hinge hφ hω)
    rw [heq]
    exact (h1.add ((convexOn_sq_max_zero haff1).smul hc_nonneg)).add
      ((convexOn_sq_max_zero haff2).smul hc_nonneg)
  exact huniv.subset (Set.subset_univ _) (convex_Ici 0)

/-- Monotonicity of $x \mapsto f_{\varphi, \omega}(x) + \frac{1}{2(\omega - 1)} x^2$ on
$[0, \infty)$ for $\varphi > 0$ and $\omega > 1$. -/
theorem scadPenalty_add_half_inv_monotoneOn_Ici {φ ω : ℝ} (hφ : 0 < φ) (hω : 1 < ω) :
    MonotoneOn (fun x ↦ scadPenalty φ ω x + ((ω - 1)⁻¹ / 2) * x ^ 2) (Set.Ici 0) := by
  let g : ℝ → ℝ := fun x ↦ scadPenalty φ ω x + ((ω - 1)⁻¹ / 2) * x ^ 2
  have hne : ω - 1 ≠ 0 := by linarith
  have hc : 0 < (2 * (ω - 1))⁻¹ := inv_pos.mpr (by linarith)
  have hlt : φ < ω * φ := by nlinarith
  have hp1 : ∀ {u : ℝ}, u ≤ φ → g u = φ * u + (2 * (ω - 1))⁻¹ * u ^ 2 := fun {u} hu ↦ by
    change scadPenalty φ ω u + ((ω - 1)⁻¹ / 2) * u ^ 2 = _
    rw [scadShifted_eq_hinge hφ hω u, max_eq_left (by linarith), max_eq_right (by nlinarith)]
    field_simp [hne]; ring
  have hp2 : ∀ {u : ℝ}, φ ≤ u → u ≤ ω * φ →
      g u = (2 * ω * φ * u - φ ^ 2) / (2 * (ω - 1)) := fun {u} h1 h2 ↦ by
    change scadPenalty φ ω u + ((ω - 1)⁻¹ / 2) * u ^ 2 = _
    rw [scadShifted_eq_hinge hφ hω u, max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  have hp3 : ∀ {u : ℝ}, ω * φ ≤ u →
      g u = (ω + 1) / 2 * φ ^ 2 + (2 * (ω - 1))⁻¹ * u ^ 2 := fun {u} hu ↦ by
    change scadPenalty φ ω u + ((ω - 1)⁻¹ / 2) * u ^ 2 = _
    rw [scadShifted_eq_hinge hφ hω u, max_eq_right (by nlinarith), max_eq_left (by linarith)]
    field_simp [hne]; ring
  have hm1 : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ φ → g u ≤ g v := fun {u v} hu huv hv ↦ by
    rw [hp1 (huv.trans hv), hp1 hv]; nlinarith [pow_le_pow_left₀ hu huv 2]
  have hm2 : ∀ {u v : ℝ}, φ ≤ u → u ≤ v → v ≤ ω * φ → g u ≤ g v := fun {u v} hu huv hv ↦ by
    rw [hp2 hu (huv.trans hv), hp2 (hu.trans huv) hv]
    exact div_le_div_of_nonneg_right (by nlinarith) (by linarith)
  have hm3 : ∀ {u v : ℝ}, ω * φ ≤ u → u ≤ v → g u ≤ g v := fun {u v} hu huv ↦ by
    rw [hp3 hu, hp3 (hu.trans huv)]; nlinarith [pow_le_pow_left₀ (by nlinarith) huv 2]
  intro x hx y _ hxy
  rcases le_or_gt x φ with hx1 | hx1
  · rcases le_or_gt y φ with hy1 | hy1
    · exact hm1 hx hxy hy1
    · rcases le_or_gt y (ω * φ) with hy2 | hy2
      · exact (hm1 hx hx1 le_rfl).trans (hm2 le_rfl hy1.le hy2)
      · exact ((hm1 hx hx1 le_rfl).trans (hm2 le_rfl hlt.le le_rfl)).trans (hm3 le_rfl hy2.le)
  · rcases le_or_gt x (ω * φ) with hx2 | hx2
    · rcases le_or_gt y (ω * φ) with hy2 | hy2
      · exact hm2 hx1.le hxy hy2
      · exact (hm2 hx1.le hx2 le_rfl).trans (hm3 le_rfl hy2.le)
    · exact hm3 hx2.le hxy

/-- SCAD-TCTV weak convexity (`main.tex` L622): for $\varphi > 0$, $\omega > 1$, and
$\Gamma \neq \emptyset$, the SCAD-GTCTV prior is $\frac{4}{\omega - 1}$-weakly convex on
$\mathbb{V}$. -/
theorem isWeaklyConvex_gtctv_scad {N : ℕ} {dims : Fin N → ℕ} (hN : 3 ≤ N)
    (L : ScaledUnitaryTransform dims) {Γ : Finset (Fin N)} (hΓ : Γ.Nonempty)
    {φ ω : ℝ} (hφ : 0 < φ) (hω : 1 < ω) :
    IsWeaklyConvex (4 / (ω - 1)) (gtctv hN L (scadPenalty φ ω) Γ) := by
  simpa only [div_eq_mul_inv] using
    isWeaklyConvex_gtctv hN L hΓ (inv_nonneg.mpr (by linarith))
      (scadPenalty_add_half_inv_convexOn_Ici hφ hω)
      (scadPenalty_add_half_inv_monotoneOn_Ici hφ hω)

end ConcretePenalties

/-! ### 4. Slice-wise $k$-SPC denoiser extension (Cases 1 and 2) -/

section SlicewiseDenoiser

variable {N : ℕ} {dims : Fin N → ℕ}

/-- First three mode dimensions $(n_1, n_2, n_3)$ of an order-$N$ ($N \ge 3$) tensor. -/
def front3Dims (hN : 3 ≤ N) (dims : Fin N → ℕ) : Fin 3 → ℕ :=
  fun i ↦ dims ⟨i.1, by omega⟩

theorem front3Dims_def (hN : 3 ≤ N) (dims : Fin N → ℕ) (i : Fin 3) :
    front3Dims hN dims i = dims ⟨i.1, by omega⟩ := by rfl

/-- Multi-index over trailing modes $4, \dots, N$ (0-based indices $d \ge 3$). -/
abbrev Tail3Idx {N : ℕ} (dims : Fin N → ℕ) := (d : {d : Fin N // 3 ≤ d.1}) → Fin (dims d.1)

/-- Assemble a full `TensorIdx dims` from a 3-mode front index and a trailing index `r`. -/
def mkTensorIdx3 (hN : 3 ≤ N) (p : TensorIdx (front3Dims hN dims)) (r : Tail3Idx dims) :
    TensorIdx dims := fun d ↦
  if h : d.1 < 3 then
    Fin.cast ((front3Dims_def hN dims ⟨d.1, h⟩).trans (congrArg dims (Fin.ext rfl))) (p ⟨d.1, h⟩)
  else r ⟨d, by omega⟩

theorem mkTensorIdx3_def (hN : 3 ≤ N) (p : TensorIdx (front3Dims hN dims)) (r : Tail3Idx dims)
    (d : Fin N) :
    mkTensorIdx3 hN p r d =
      if h : d.1 < 3 then
        Fin.cast ((front3Dims_def hN dims ⟨d.1, h⟩).trans (congrArg dims (Fin.ext rfl)))
          (p ⟨d.1, h⟩)
      else r ⟨d, by omega⟩ := by rfl

/-- Equivalence splitting `TensorIdx dims` into 3D front indices and trailing mode indices. -/
def tensorIdx3Equiv (hN : 3 ≤ N) :
    (TensorIdx (front3Dims hN dims) × Tail3Idx dims) ≃ TensorIdx dims where
  toFun pr := mkTensorIdx3 hN pr.1 pr.2
  invFun idx :=
    (fun i ↦ Fin.cast (front3Dims_def hN dims i).symm (idx ⟨i.1, by omega⟩), fun d ↦ idx d.1)
  left_inv pr := by
    rcases pr with ⟨p, r⟩; ext d
    · simp only [mkTensorIdx3_def, d.2, ↓reduceDIte, Fin.val_cast]
    · simp [mkTensorIdx3_def, show ¬ (d.1.1 < 3) by omega]
  right_inv idx := by
    funext d; by_cases h : d.1 < 3
    · apply Fin.ext; simp [mkTensorIdx3_def, h]
    · simp [mkTensorIdx3_def, h]

/-- Extract the 3D slice $\mathcal{A}^{(:, i_4 \dots i_N)} \in
\mathbb{R}^{n_1 \times n_2 \times n_3}$ at trailing index `r`. -/
noncomputable def slice3 (hN : 3 ≤ N) (A : TensorSpace dims) (r : Tail3Idx dims) :
    TensorSpace (front3Dims hN dims) :=
  WithLp.toLp 2 fun p ↦ A (mkTensorIdx3 hN p r)

theorem slice3_def (hN : 3 ≤ N) (A : TensorSpace dims) (r : Tail3Idx dims) :
    slice3 hN A r = WithLp.toLp 2 fun p ↦ A (mkTensorIdx3 hN p r) := by rfl

@[simp]
theorem slice3_apply (hN : 3 ≤ N) (A : TensorSpace dims) (r : Tail3Idx dims)
    (p : TensorIdx (front3Dims hN dims)) :
    slice3 hN A r p = A (mkTensorIdx3 hN p r) := by rfl

@[simp]
theorem slice3_sub (hN : 3 ≤ N) (A B : TensorSpace dims) (r : Tail3Idx dims) :
    slice3 hN (A - B) r = slice3 hN A r - slice3 hN B r := by ext p; simp [slice3_apply]

/-- Reconstruct an order-$N$ tensor from its family of 3D slices indexed by `Tail3Idx dims`. -/
noncomputable def ofSlices3 (hN : 3 ≤ N)
    (S : Tail3Idx dims → TensorSpace (front3Dims hN dims)) : TensorSpace dims :=
  WithLp.toLp 2 fun idx ↦
    let pr := (tensorIdx3Equiv hN).symm idx
    S pr.2 pr.1

theorem ofSlices3_def (hN : 3 ≤ N) (S : Tail3Idx dims → TensorSpace (front3Dims hN dims)) :
    ofSlices3 hN S = WithLp.toLp 2 fun idx ↦
      S ((tensorIdx3Equiv hN).symm idx).2 ((tensorIdx3Equiv hN).symm idx).1 := by rfl

@[simp]
theorem ofSlices3_apply (hN : 3 ≤ N) (S : Tail3Idx dims → TensorSpace (front3Dims hN dims))
    (idx : TensorIdx dims) :
    ofSlices3 hN S idx =
      S ((tensorIdx3Equiv hN).symm idx).2 ((tensorIdx3Equiv hN).symm idx).1 := by rfl

@[simp]
theorem slice3_ofSlices3 (hN : 3 ≤ N) (S : Tail3Idx dims → TensorSpace (front3Dims hN dims))
    (r : Tail3Idx dims) : slice3 hN (ofSlices3 hN S) r = S r := by
  ext p
  change S ((tensorIdx3Equiv hN).symm (tensorIdx3Equiv hN (p, r))).2
    ((tensorIdx3Equiv hN).symm (tensorIdx3Equiv hN (p, r))).1 = S r p
  rw [Equiv.symm_apply_apply]

@[simp]
theorem ofSlices3_slice3 (hN : 3 ≤ N) (A : TensorSpace dims) :
    ofSlices3 hN (slice3 hN A) = A := by
  ext idx
  change A (tensorIdx3Equiv hN ((tensorIdx3Equiv hN).symm idx)) = A idx
  rw [Equiv.apply_symm_apply]

/-- Case 1 slice-wise extension of a 3D denoiser $\mathrm{D}_\sigma$ to order-$N$ tensors
(`main.tex` L358–362): $[\mathrm{D}_\sigma(\mathcal{A})]^{(:, i_4 \dots i_N)} =
\mathrm{D}_\sigma(\mathcal{A}^{(:, i_4 \dots i_N)})$. -/
noncomputable def applySlicewise3 (hN : 3 ≤ N)
    (D₃ : TensorSpace (front3Dims hN dims) → TensorSpace (front3Dims hN dims))
    (A : TensorSpace dims) : TensorSpace dims :=
  ofSlices3 hN fun r ↦ D₃ (slice3 hN A r)

theorem applySlicewise3_def (hN : 3 ≤ N)
    (D₃ : TensorSpace (front3Dims hN dims) → TensorSpace (front3Dims hN dims))
    (A : TensorSpace dims) :
    applySlicewise3 hN D₃ A = ofSlices3 hN fun r ↦ D₃ (slice3 hN A r) := by rfl

@[simp]
theorem slice3_applySlicewise3 (hN : 3 ≤ N)
    (D₃ : TensorSpace (front3Dims hN dims) → TensorSpace (front3Dims hN dims))
    (A : TensorSpace dims) (r : Tail3Idx dims) :
    slice3 hN (applySlicewise3 hN D₃ A) r = D₃ (slice3 hN A r) := by
  rw [applySlicewise3_def, slice3_ofSlices3]

/-- Frobenius norm squared of an order-$N$ tensor equals the sum of squared Frobenius norms
across its 3D slices `slice3`. -/
theorem norm_sq_eq_sum_slice3 (hN : 3 ≤ N) (A : TensorSpace dims) :
    ‖A‖ ^ 2 = ∑ r : Tail3Idx dims, ‖slice3 hN A r‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (tensorIdx3Equiv hN), Fintype.sum_prod_type,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [EuclideanSpace.norm_sq_eq]; rfl

/-- Case 1 slice-wise extension preserves $k$-pseudo-contractivity (`main.tex` L366–376). -/
theorem isPseudoContractive_applySlicewise3 (hN : 3 ≤ N) {k : ℝ}
    {D₃ : TensorSpace (front3Dims hN dims) → TensorSpace (front3Dims hN dims)}
    (hD : IsPseudoContractive k D₃) :
    IsPseudoContractive k (applySlicewise3 hN D₃) := by
  rw [isPseudoContractive_iff] at hD ⊢
  refine ⟨hD.1, fun X Y ↦ ?_⟩
  rw [norm_sq_eq_sum_slice3 hN, norm_sq_eq_sum_slice3 hN, norm_sq_eq_sum_slice3 hN,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  simp only [slice3_sub, slice3_applySlicewise3]
  exact hD.2 (slice3 hN X r) (slice3 hN Y r)

/-- Case 1 slice-wise extension preserves $k$-strict pseudo-contractivity
(`main.tex` L366–376). -/
theorem isStrictlyPseudoContractive_applySlicewise3 (hN : 3 ≤ N) {k : ℝ}
    {D₃ : TensorSpace (front3Dims hN dims) → TensorSpace (front3Dims hN dims)}
    (hD : IsStrictlyPseudoContractive k D₃) :
    IsStrictlyPseudoContractive k (applySlicewise3 hN D₃) := by
  rw [isStrictlyPseudoContractive_iff]
  exact ⟨(isStrictlyPseudoContractive_iff.mp hD).1,
    (isPseudoContractive_iff.mp (isPseudoContractive_applySlicewise3 hN hD.isPseudoContractive)).2⟩

/-- Mode dimensions obtained by inserting a singleton mode of size `1` at 0-based index `min 2 N`
(the 3rd mode whenever $N \ge 2$), mapping $(n_1, n_2, n_3, \dots, n_N)$ to
$(n_1, n_2, 1, n_3, \dots, n_N)$ (`main.tex` L363). -/
def expandMode3Dims (dims : Fin N → ℕ) : Fin (N + 1) → ℕ := fun d ↦
  if h1 : d.1 < min 2 N then dims ⟨d.1, by omega⟩
  else if h2 : d.1 = min 2 N then 1
  else dims ⟨d.1 - 1, by omega⟩

theorem expandMode3Dims_def (dims : Fin N → ℕ) (d : Fin (N + 1)) :
    expandMode3Dims dims d =
      if h1 : d.1 < min 2 N then dims ⟨d.1, by omega⟩
      else if h2 : d.1 = min 2 N then 1
      else dims ⟨d.1 - 1, by omega⟩ := by rfl

theorem expandMode3Dims_of_lt (dims : Fin N → ℕ) {d : Fin (N + 1)} (hd : d.1 < 2)
    (hdN : d.1 < N) : expandMode3Dims dims d = dims ⟨d.1, hdN⟩ := by
  have h1 : d.1 < min 2 N := lt_min hd hdN
  simp only [expandMode3Dims_def, h1, ↓reduceDIte]

theorem expandMode3Dims_two (dims : Fin N → ℕ) (hN : 2 ≤ N) :
    expandMode3Dims dims ⟨2, by omega⟩ = 1 := by
  simp [expandMode3Dims_def, min_eq_left hN]

theorem expandMode3Dims_of_gt (dims : Fin N → ℕ) {d : Fin (N + 1)} (hd : 2 < d.1) :
    expandMode3Dims dims d = dims ⟨d.1 - 1, by omega⟩ := by
  have h1 : ¬ (d.1 < min 2 N) := by omega
  have h2 : ¬ (d.1 = min 2 N) := by omega
  simp only [expandMode3Dims_def, h1, ↓reduceDIte, h2]

/-- The 3rd mode of `front3Dims _ (expandMode3Dims dims)` has size `1` when $N \ge 3$. -/
theorem front3Dims_expandMode3Dims_two (hN : 3 ≤ N) (dims : Fin N → ℕ) :
    front3Dims (by omega : 3 ≤ N + 1) (expandMode3Dims dims) ⟨2, by omega⟩ = 1 :=
  expandMode3Dims_two dims (by omega)

private def expandMode3IdxEquiv (dims : Fin N → ℕ) :
    TensorIdx dims ≃ TensorIdx (expandMode3Dims dims) where
  toFun idx d :=
    if h1 : d.1 < min 2 N then
      have hdN : d.1 < N := by omega
      Fin.cast (by simp only [expandMode3Dims_def, h1, ↓reduceDIte]) (idx ⟨d.1, hdN⟩)
    else if h2 : d.1 = min 2 N then
      Fin.cast (by simp only [expandMode3Dims_def, h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte])
        (0 : Fin 1)
    else
      have hdsub : d.1 - 1 < N := by omega
      Fin.cast (by simp only [expandMode3Dims_def, h1, ↓reduceDIte, h2]) (idx ⟨d.1 - 1, hdsub⟩)
  invFun idx d :=
    if h : d.1 < 2 then Fin.cast (expandMode3Dims_of_lt dims h d.2) (idx ⟨d.1, by omega⟩)
    else Fin.cast
      ((expandMode3Dims_of_gt dims (d := ⟨d.1 + 1, by omega⟩) (by dsimp; omega)).trans
        (congrArg dims (Fin.ext (Nat.add_sub_cancel d.1 1))))
      (idx ⟨d.1 + 1, by omega⟩)
  left_inv idx := by
    funext d; apply Fin.ext
    by_cases h : d.1 < 2
    · have h1 : d.1 < min 2 N := lt_min h d.2
      simp only [h, h1, ↓reduceDIte, Fin.val_cast]
    · have h1 : ¬ (d.1 + 1 < min 2 N) := by omega
      have h2 : ¬ (d.1 + 1 = min 2 N) := by omega
      have hdsub : (⟨d.1 + 1 - 1, by omega⟩ : Fin N) = d := Fin.ext (Nat.add_sub_cancel d.1 1)
      simp only [h, h1, h2, ↓reduceDIte, Fin.val_cast]; rw [hdsub]
  right_inv idx := by
    funext d; apply Fin.ext
    by_cases h1 : d.1 < min 2 N
    · have h : d.1 < 2 := by omega
      simp only [h1, h, ↓reduceDIte, Fin.val_cast]
    · by_cases h2 : d.1 = min 2 N
      · simp only [h1, ↓reduceDIte]
        simp only [h2, ↓reduceDIte, Fin.val_cast, Fin.val_zero]
        have hone : expandMode3Dims dims d = 1 := by
          simp only [expandMode3Dims_def, h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte]
        have hlt : (idx d).1 < 1 := lt_of_lt_of_eq (idx d).2 hone
        omega
      · have hnot : ¬ (d.1 - 1 < 2) := by omega
        have hdsub : (⟨d.1 - 1 + 1, by omega⟩ : Fin (N + 1)) = d := Fin.ext (by dsimp; omega)
        simp only [h1, h2, hnot, ↓reduceDIte, Fin.val_cast]; rw [hdsub]

/-- Linear isometry equivalence reshaping an order-$N$ tensor into an order-$(N + 1)$ tensor
with a singleton 3rd mode (`main.tex` L363, Case 2), preserving the Frobenius norm. -/
noncomputable def expandMode3Equiv (dims : Fin N → ℕ) :
    TensorSpace dims ≃ₗᵢ[ℝ] TensorSpace (expandMode3Dims dims) where
  toFun A := WithLp.toLp 2 fun j ↦ A ((expandMode3IdxEquiv dims).symm j)
  invFun B := WithLp.toLp 2 fun i ↦ B (expandMode3IdxEquiv dims i)
  left_inv A := by ext i; simp
  right_inv B := by ext j; simp
  map_add' A B := by ext j; rfl
  map_smul' c A := by ext j; rfl
  norm_map' A := by
    change ‖WithLp.toLp 2 fun j ↦ A ((expandMode3IdxEquiv dims).symm j)‖ = ‖A‖
    have hsq :
        ‖WithLp.toLp 2 fun j ↦ A ((expandMode3IdxEquiv dims).symm j)‖ ^ 2 = ‖A‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp (expandMode3IdxEquiv dims).symm (fun i ↦ ‖A i‖ ^ 2)
    nlinarith [norm_nonneg (WithLp.toLp 2 fun j ↦ A ((expandMode3IdxEquiv dims).symm j)),
      norm_nonneg A]

/-- Case 2 slice-wise extension (`main.tex` L363): expand an order-$N$ tensor by inserting a
singleton 3rd mode via `expandMode3Equiv`, apply a grayscale 3D denoiser slice-wise, and
reshape back. -/
noncomputable def applyExpandedSlicewise (hN : 3 ≤ N)
    (D₁ : TensorSpace (front3Dims (by omega : 3 ≤ N + 1) (expandMode3Dims dims)) →
      TensorSpace (front3Dims (by omega : 3 ≤ N + 1) (expandMode3Dims dims)))
    (A : TensorSpace dims) : TensorSpace dims :=
  (expandMode3Equiv dims).symm (applySlicewise3 (by omega) D₁ (expandMode3Equiv dims A))

theorem applyExpandedSlicewise_def (hN : 3 ≤ N)
    (D₁ : TensorSpace (front3Dims (by omega : 3 ≤ N + 1) (expandMode3Dims dims)) →
      TensorSpace (front3Dims (by omega : 3 ≤ N + 1) (expandMode3Dims dims)))
    (A : TensorSpace dims) :
    applyExpandedSlicewise hN D₁ A =
      (expandMode3Equiv dims).symm (applySlicewise3 (by omega) D₁ (expandMode3Equiv dims A)) := by
  rfl

/-- Case 2 expanded slice-wise extension preserves $k$-pseudo-contractivity
(`main.tex` L363–376). -/
theorem isPseudoContractive_applyExpandedSlicewise (hN : 3 ≤ N) {k : ℝ}
    {D₁ : TensorSpace (front3Dims (by omega : 3 ≤ N + 1) (expandMode3Dims dims)) →
      TensorSpace (front3Dims (by omega : 3 ≤ N + 1) (expandMode3Dims dims))}
    (hD : IsPseudoContractive k D₁) :
    IsPseudoContractive k (applyExpandedSlicewise hN D₁) := by
  let E := expandMode3Equiv dims
  have hT := isPseudoContractive_iff.mp
    (isPseudoContractive_applySlicewise3 (by omega : 3 ≤ N + 1) hD)
  rw [isPseudoContractive_iff]
  refine ⟨hT.1, fun X Y ↦ ?_⟩
  have h1 : ‖applyExpandedSlicewise hN D₁ X - applyExpandedSlicewise hN D₁ Y‖ =
      ‖applySlicewise3 (by omega) D₁ (E X) - applySlicewise3 (by omega) D₁ (E Y)‖ := by
    rw [applyExpandedSlicewise_def, applyExpandedSlicewise_def, ← map_sub, E.symm.norm_map]
  have h2 : ‖X - Y‖ = ‖E X - E Y‖ := by rw [← map_sub, E.norm_map]
  have h3 :
      ‖(X - applyExpandedSlicewise hN D₁ X) - (Y - applyExpandedSlicewise hN D₁ Y)‖ =
      ‖(E X - applySlicewise3 (by omega) D₁ (E X)) -
        (E Y - applySlicewise3 (by omega) D₁ (E Y))‖ := by
    have hrew :
        (X - applyExpandedSlicewise hN D₁ X) - (Y - applyExpandedSlicewise hN D₁ Y) =
        E.symm ((E X - applySlicewise3 (by omega) D₁ (E X)) -
          (E Y - applySlicewise3 (by omega) D₁ (E Y))) := by
      simp [applyExpandedSlicewise_def, E]
    rw [hrew, E.symm.norm_map]
  rw [h1, h2, h3]; exact hT.2 (E X) (E Y)

/-- Case 2 expanded slice-wise extension preserves $k$-strict pseudo-contractivity
(`main.tex` L363–376). -/
theorem isStrictlyPseudoContractive_applyExpandedSlicewise (hN : 3 ≤ N) {k : ℝ}
    {D₁ : TensorSpace (front3Dims (by omega : 3 ≤ N + 1) (expandMode3Dims dims)) →
      TensorSpace (front3Dims (by omega : 3 ≤ N + 1) (expandMode3Dims dims))}
    (hD : IsStrictlyPseudoContractive k D₁) :
    IsStrictlyPseudoContractive k (applyExpandedSlicewise hN D₁) := by
  rw [isStrictlyPseudoContractive_iff]
  exact ⟨(isStrictlyPseudoContractive_iff.mp hD).1,
    (isPseudoContractive_iff.mp
      (isPseudoContractive_applyExpandedSlicewise hN hD.isPseudoContractive)).2⟩

end SlicewiseDenoiser

end Papers.arxiv_2510_12425
