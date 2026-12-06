module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arieh Iserles,
   "On semi-separability and differentiation matrices", arXiv:2512.07365,
   https://arxiv.org/abs/2512.07365 (2025-12-08). Original paper copyright (c) 2025
   Arieh Iserles, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Spectral Canonical Maps, Differentiation Matrices, and General W-Functions

Formalizes the Hilbert-space spectral expansion framework, general differentiation matrices on
compact intervals with zero Dirichlet boundary conditions, and weighted orthogonal-polynomial
W-functions and their skew-symmetric differentiation-matrix integral representation from
Sections 1.1 and 1.2 of Arieh Iserles, *On semi-separability and differentiation matrices*
(`arXiv:2512.07365v1`).

## Main declarations

* `Papers.arxiv_2512_07365.canonicalSpectralMap`,
  `Papers.arxiv_2512_07365.canonicalSpectralMap_def`,
  `Papers.arxiv_2512_07365.canonicalSpectralMap_apply`,
  `Papers.arxiv_2512_07365.norm_canonicalSpectralMap`,
  `Papers.arxiv_2512_07365.inner_canonicalSpectralMap`,
  `Papers.arxiv_2512_07365.hasSum_canonicalSpectralMap`,
  `Papers.arxiv_2512_07365.canonicalSpectralMap_symm_eq_adjoint`: the canonical isometric spectral
  map `𝒩 : H ≃ₗᵢ[𝕜] ℓ₂(ℕ, 𝕜)` associated with a Hilbert basis `Φ`, Plancherel norm and inner-product
  preservation, Hilbert-series expansion, and the unitary adjoint identity `𝒩⁻¹ = 𝒩*`.
* `Papers.arxiv_2512_07365.diffMatrixOn`, `Papers.arxiv_2512_07365.diffMatrixOn_def`,
  `Papers.arxiv_2512_07365.diffMatrixOn_apply`,
  `Papers.arxiv_2512_07365.integral_deriv_mul_add_integral_mul_deriv_eq_zero`,
  `Papers.arxiv_2512_07365.diffMatrixOn_symm_of_dirichlet`,
  `Papers.arxiv_2512_07365.diffMatrixOn_transpose_of_dirichlet`: the differentiation matrix
  `𝒟_{m, n} = ∫ x in a..b, φ_m'(x) φ_n(x)` and integration-by-parts skew-symmetry under zero
  Dirichlet boundary conditions.
* `Papers.arxiv_2512_07365.canonicalSpectralMap_apply_eq_diffMatrixOn`,
  `Papers.arxiv_2512_07365.hasSum_diffMatrixOn_smul`,
  `Papers.arxiv_2512_07365.summable_diffMatrixOn_mul`,
  `Papers.arxiv_2512_07365.tsum_diffMatrixOn_mul_eq_inner`,
  `Papers.arxiv_2512_07365.tsum_diffMatrixOn_sq_eq_norm_sq`: Hilbert-space derivative
  expansion `φ_m' = ∑' n, 𝒟_{m, n} • φ_n` and Parseval inner-product and squared-norm identities
  for differentiation matrices on `(a, b)`.
* `Papers.arxiv_2512_07365.wFunction`, `Papers.arxiv_2512_07365.wFunction_def`,
  `Papers.arxiv_2512_07365.wFunction_apply`,
  `Papers.arxiv_2512_07365.wFunction_eq_zero_of_eq_zero`,
  `Papers.arxiv_2512_07365.integral_wFunction_mul_wFunction`,
  `Papers.arxiv_2512_07365.integral_wFunction_mul_wFunction_of_orthonormal`,
  `Papers.arxiv_2512_07365.deriv_wFunction_mul_wFunction`,
  `Papers.arxiv_2512_07365.intervalIntegrable_deriv_wFunction_mul_wFunction`,
  `Papers.arxiv_2512_07365.diffMatrixOn_wFunction_symm`,
  `Papers.arxiv_2512_07365.diffMatrixOn_wFunction_transpose`,
  `Papers.arxiv_2512_07365.diffMatrixOn_wFunction_diag`,
  `Papers.arxiv_2512_07365.diffMatrixOn_wFunction_eq`,
  `Papers.arxiv_2512_07365.diffMatrixOn_wFunction_of_contDiffOn`: general W-functions
  `φ_n(x) = √(w(x)) p_n(x)`, preservation of `L²(a, b)` orthonormality, pointwise
  product-derivative cancellation of endpoint `w^{-1/2}` singularities, skew-symmetry of `𝒟`, and
  the half-weight-derivative integral formula valid across both `C¹` weights and general
  endpoint-vanishing weights with integrable derivative.

## Source correspondence

* `SemiSeparability_paper.tex` (`arXiv:2512.07365v1`):
  - Section 1.1 (lines 74–83): `canonicalSpectralMap` through
    `canonicalSpectralMap_symm_eq_adjoint`.
  - Section 1.2 (lines 98–124):
    `diffMatrixOn`, `canonicalSpectralMap_apply_eq_diffMatrixOn` through
    `tsum_diffMatrixOn_sq_eq_norm_sq`, and `wFunction` through
    `diffMatrixOn_wFunction_of_contDiffOn`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_07365

open Filter MeasureTheory Polynomial Set
open scoped Matrix Topology

section CanonicalSpectralMap

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The canonical isometric spectral map `𝒩 : H ≃ₗᵢ[𝕜] ℓ₂(ℕ, 𝕜)` sending each vector `f ∈ H` to
its sequence of Fourier coefficients with respect to a Hilbert basis `Φ`. -/
@[nolint defsWithUnderscore]
def canonicalSpectralMap (Φ : HilbertBasis ℕ 𝕜 H) : H ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
  Φ.repr

/-- Definitional identification of `canonicalSpectralMap Φ` with `Φ.repr`. -/
theorem canonicalSpectralMap_def (Φ : HilbertBasis ℕ 𝕜 H) :
    canonicalSpectralMap Φ = Φ.repr :=
  (rfl)

/-- The `n`-th spectral coefficient `canonicalSpectralMap Φ f n` is the inner product
`⟪Φ n, f⟫_𝕜`. -/
@[simp, grind =]
theorem canonicalSpectralMap_apply (Φ : HilbertBasis ℕ 𝕜 H) (f : H) (n : ℕ) :
    canonicalSpectralMap Φ f n = inner 𝕜 (Φ n) f :=
  Φ.repr_apply_apply f n

/-- Plancherel norm identity `‖𝒩 f‖ = ‖f‖` for `canonicalSpectralMap`. -/
@[grind =]
theorem norm_canonicalSpectralMap (Φ : HilbertBasis ℕ 𝕜 H) (f : H) :
    ‖canonicalSpectralMap Φ f‖ = ‖f‖ :=
  (canonicalSpectralMap Φ).norm_map f

/-- Plancherel inner-product identity `⟪𝒩 f, 𝒩 g⟫_𝕜 = ⟪f, g⟫_𝕜` for `canonicalSpectralMap`. -/
@[grind =]
theorem inner_canonicalSpectralMap (Φ : HilbertBasis ℕ 𝕜 H) (f g : H) :
    inner 𝕜 (canonicalSpectralMap Φ f) (canonicalSpectralMap Φ g) = inner 𝕜 f g :=
  (canonicalSpectralMap Φ).inner_map_map f g

/-- Unconditional Hilbert-space expansion `f = ∑' n, (𝒩 f)_n • Φ n` of any `f ∈ H` in the basis
`Φ`. -/
theorem hasSum_canonicalSpectralMap (Φ : HilbertBasis ℕ 𝕜 H) (f : H) :
    HasSum (fun n : ℕ ↦ canonicalSpectralMap Φ f n • Φ n) f :=
  Φ.hasSum_repr f

/-- Unitary adjoint identity `𝒩⁻¹ = 𝒩*` for `canonicalSpectralMap` on a complete inner-product
space `H`. -/
theorem canonicalSpectralMap_symm_eq_adjoint [CompleteSpace H] (Φ : HilbertBasis ℕ 𝕜 H) :
    (canonicalSpectralMap Φ).symm.toLinearIsometry.toContinuousLinearMap =
      (canonicalSpectralMap Φ).toLinearIsometry.toContinuousLinearMap.adjoint := by
  refine ContinuousLinearMap.ext fun c ↦ ext_inner_left 𝕜 fun x ↦ ?_
  calc inner 𝕜 x ((canonicalSpectralMap Φ).symm.toLinearIsometry.toContinuousLinearMap c)
      = inner 𝕜 x ((canonicalSpectralMap Φ).symm c) := rfl
    _ = inner 𝕜 (canonicalSpectralMap Φ x)
          (canonicalSpectralMap Φ ((canonicalSpectralMap Φ).symm c)) :=
        ((canonicalSpectralMap Φ).inner_map_map x ((canonicalSpectralMap Φ).symm c)).symm
    _ = inner 𝕜 (canonicalSpectralMap Φ x) c := by
        rw [(canonicalSpectralMap Φ).apply_symm_apply]
    _ = inner 𝕜 x
          ((canonicalSpectralMap Φ).toLinearIsometry.toContinuousLinearMap.adjoint c) := by
        rw [ContinuousLinearMap.adjoint_inner_right]; rfl

end CanonicalSpectralMap

section DiffMatrixOn

/-- Infinite-dimensional differentiation matrix `𝒟_{m, n} = ∫ x in a..b, φ_m'(x) * φ_n(x)` of a
countable family of functions `φ : ℕ → ℝ → ℝ` on `(a, b)`. -/
@[nolint defsWithUnderscore]
def diffMatrixOn (a b : ℝ) (φ : ℕ → ℝ → ℝ) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun m n ↦ ∫ x in a..b, deriv (φ m) x * φ n x

/-- Definitional matrix representation of `diffMatrixOn`. -/
theorem diffMatrixOn_def (a b : ℝ) (φ : ℕ → ℝ → ℝ) :
    diffMatrixOn a b φ = Matrix.of fun m n ↦ ∫ x in a..b, deriv (φ m) x * φ n x :=
  (rfl)

/-- Entrywise evaluation of `diffMatrixOn a b φ`. -/
@[simp, grind =]
theorem diffMatrixOn_apply (a b : ℝ) (φ : ℕ → ℝ → ℝ) (m n : ℕ) :
    diffMatrixOn a b φ m n = ∫ x in a..b, deriv (φ m) x * φ n x :=
  (rfl)

/-- Integration-by-parts skew-symmetry of the first derivative on `[a, b]` (`a ≤ b`) under
vanishing boundary products `f a * g a = 0` and `f b * g b = 0`. -/
theorem integral_deriv_mul_add_integral_mul_deriv_eq_zero {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hf_diff : DifferentiableOn ℝ f (Ioo a b)) (hg_diff : DifferentiableOn ℝ g (Ioo a b))
    (hfg_int : IntervalIntegrable (fun x ↦ deriv f x * g x) volume a b)
    (hgf_int : IntervalIntegrable (fun x ↦ f x * deriv g x) volume a b)
    (ha : f a * g a = 0) (hb : f b * g b = 0) :
    (∫ x in a..b, deriv f x * g x) + ∫ x in a..b, f x * deriv g x = 0 := by
  have hderiv : ∀ x ∈ Ioo a b,
      HasDerivAt (fun t ↦ f t * g t) (deriv f x * g x + f x * deriv g x) x := fun x hx ↦ by
    have hfx : HasDerivAt f (deriv f x) x :=
      ((hf_diff x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
    have hgx : HasDerivAt g (deriv g x) x :=
      ((hg_diff x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
    exact hfx.mul hgx
  rw [← intervalIntegral.integral_add hfg_int hgf_int,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hf_cont.mul hg_cont) hderiv
      (hfg_int.add hgf_int), Pi.mul_apply, Pi.mul_apply, hb, ha, sub_zero]

/-- Entrywise skew-symmetry `𝒟_{m, n} + 𝒟_{n, m} = 0` of `diffMatrixOn a b φ` for a family `φ`
satisfying zero Dirichlet boundary conditions at `a` and `b`. -/
theorem diffMatrixOn_symm_of_dirichlet {a b : ℝ} (hab : a ≤ b) {φ : ℕ → ℝ → ℝ}
    (hcont : ∀ n, ContinuousOn (φ n) (Icc a b))
    (hdiff : ∀ n, DifferentiableOn ℝ (φ n) (Ioo a b))
    (hint : ∀ m n, IntervalIntegrable (fun x ↦ deriv (φ m) x * φ n x) volume a b)
    (ha : ∀ n, φ n a = 0) (hb : ∀ n, φ n b = 0) (m n : ℕ) :
    diffMatrixOn a b φ m n + diffMatrixOn a b φ n m = 0 := by
  simp only [diffMatrixOn_apply]
  have hcomm : (∫ x in a..b, deriv (φ n) x * φ m x) = ∫ x in a..b, φ m x * deriv (φ n) x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have hint' : IntervalIntegrable (fun x ↦ φ m x * deriv (φ n) x) volume a b :=
    (hint n m).congr fun x _ ↦ mul_comm _ _
  rw [hcomm]
  exact integral_deriv_mul_add_integral_mul_deriv_eq_zero hab (hcont m) (hcont n)
    (hdiff m) (hdiff n) (hint m n) hint' (by rw [ha m, zero_mul]) (by rw [hb m, zero_mul])

/-- Matrix skew-symmetry `𝒟ᵀ = -𝒟` of `diffMatrixOn a b φ` under zero Dirichlet boundary
conditions at `a` and `b`. -/
theorem diffMatrixOn_transpose_of_dirichlet {a b : ℝ} (hab : a ≤ b) {φ : ℕ → ℝ → ℝ}
    (hcont : ∀ n, ContinuousOn (φ n) (Icc a b))
    (hdiff : ∀ n, DifferentiableOn ℝ (φ n) (Ioo a b))
    (hint : ∀ m n, IntervalIntegrable (fun x ↦ deriv (φ m) x * φ n x) volume a b)
    (ha : ∀ n, φ n a = 0) (hb : ∀ n, φ n b = 0) :
    (diffMatrixOn a b φ)ᵀ = -diffMatrixOn a b φ := by
  ext m n
  have h := diffMatrixOn_symm_of_dirichlet hab hcont hdiff hint ha hb n m
  simp only [Matrix.transpose_apply, Matrix.neg_apply]
  linarith

end DiffMatrixOn

section SpectralDerivativeExpansion

/-- For an orthonormal Hilbert basis `Φ` of `L²(a, b)` (`a ≤ b`) almost-everywhere represented by
`φ : ℕ → ℝ → ℝ`, the `n`-th canonical spectral coefficient of `g ∈ L²(a, b)` representing
`deriv (φ m)` equals the differentiation-matrix entry `diffMatrixOn a b φ m n`. -/
theorem canonicalSpectralMap_apply_eq_diffMatrixOn {a b : ℝ} (hab : a ≤ b)
    (Φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo a b))))
    {φ : ℕ → ℝ → ℝ} (hΦ : ∀ n, ⇑(Φ n) =ᵐ[volume.restrict (Ioo a b)] φ n)
    {m : ℕ} {g : Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hg : ⇑g =ᵐ[volume.restrict (Ioo a b)] deriv (φ m)) (n : ℕ) :
    canonicalSpectralMap Φ g n = diffMatrixOn a b φ m n := by
  rw [canonicalSpectralMap_apply, diffMatrixOn_apply, MeasureTheory.L2.inner_def,
    intervalIntegral.integral_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [hΦ n, hg] with x hxn hxg
  rw [hxn, hxg, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

/-- Hilbert-space derivative expansion `φ_m' = ∑' n, 𝒟_{m, n} • Φ_n` in `L²(a, b)` (`a ≤ b`) when
`g ∈ L²(a, b)` represents `deriv (φ m)`. -/
theorem hasSum_diffMatrixOn_smul {a b : ℝ} (hab : a ≤ b)
    (Φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo a b))))
    {φ : ℕ → ℝ → ℝ} (hΦ : ∀ n, ⇑(Φ n) =ᵐ[volume.restrict (Ioo a b)] φ n)
    {m : ℕ} {g : Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hg : ⇑g =ᵐ[volume.restrict (Ioo a b)] deriv (φ m)) :
    HasSum (fun n : ℕ ↦ diffMatrixOn a b φ m n • Φ n) g := by
  have hsum := hasSum_canonicalSpectralMap Φ g
  refine hsum.congr_fun fun n ↦ ?_
  rw [canonicalSpectralMap_apply_eq_diffMatrixOn hab Φ hΦ hg n]

/-- Square-summability of row products `k ↦ 𝒟_{m, k} * 𝒟_{n, k}` when `deriv (φ m)` and
`deriv (φ n)` are represented in `L²(a, b)` (`a ≤ b`). -/
theorem summable_diffMatrixOn_mul {a b : ℝ} (hab : a ≤ b)
    (Φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo a b))))
    {φ : ℕ → ℝ → ℝ} (hΦ : ∀ k, ⇑(Φ k) =ᵐ[volume.restrict (Ioo a b)] φ k)
    {m n : ℕ} {g₁ g₂ : Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hg₁ : ⇑g₁ =ᵐ[volume.restrict (Ioo a b)] deriv (φ m))
    (hg₂ : ⇑g₂ =ᵐ[volume.restrict (Ioo a b)] deriv (φ n)) :
    Summable fun k : ℕ ↦ diffMatrixOn a b φ m k * diffMatrixOn a b φ n k := by
  have hs := lp.summable_inner (𝕜 := ℝ) (canonicalSpectralMap Φ g₁) (canonicalSpectralMap Φ g₂)
  refine hs.congr fun k ↦ ?_
  rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm,
    canonicalSpectralMap_apply_eq_diffMatrixOn hab Φ hΦ hg₁ k,
    canonicalSpectralMap_apply_eq_diffMatrixOn hab Φ hΦ hg₂ k]

/-- Parseval inner-product identity `∑' k, 𝒟_{m, k} * 𝒟_{n, k} = ⟪g₁, g₂⟫_ℝ` for `L²(a, b)`
representatives `g₁` of `deriv (φ m)` and `g₂` of `deriv (φ n)`. -/
theorem tsum_diffMatrixOn_mul_eq_inner {a b : ℝ} (hab : a ≤ b)
    (Φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo a b))))
    {φ : ℕ → ℝ → ℝ} (hΦ : ∀ k, ⇑(Φ k) =ᵐ[volume.restrict (Ioo a b)] φ k)
    {m n : ℕ} {g₁ g₂ : Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hg₁ : ⇑g₁ =ᵐ[volume.restrict (Ioo a b)] deriv (φ m))
    (hg₂ : ⇑g₂ =ᵐ[volume.restrict (Ioo a b)] deriv (φ n)) :
    (∑' k : ℕ, diffMatrixOn a b φ m k * diffMatrixOn a b φ n k) = inner ℝ g₁ g₂ := by
  have htsum :
      (∑' k : ℕ,
        inner ℝ (canonicalSpectralMap Φ g₁ k) (canonicalSpectralMap Φ g₂ k)) =
        inner ℝ (canonicalSpectralMap Φ g₁) (canonicalSpectralMap Φ g₂) :=
    (lp.inner_eq_tsum (𝕜 := ℝ) (canonicalSpectralMap Φ g₁) (canonicalSpectralMap Φ g₂)).symm
  rw [inner_canonicalSpectralMap] at htsum
  refine Eq.trans ?_ htsum
  refine tsum_congr fun k ↦ ?_
  rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm,
    canonicalSpectralMap_apply_eq_diffMatrixOn hab Φ hΦ hg₁ k,
    canonicalSpectralMap_apply_eq_diffMatrixOn hab Φ hΦ hg₂ k]

/-- Parseval squared-norm identity `∑' k, (𝒟_{m, k}) ^ 2 = ‖g‖ ^ 2` for an `L²(a, b)`
representative `g` of `deriv (φ m)`. -/
theorem tsum_diffMatrixOn_sq_eq_norm_sq {a b : ℝ} (hab : a ≤ b)
    (Φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo a b))))
    {φ : ℕ → ℝ → ℝ} (hΦ : ∀ k, ⇑(Φ k) =ᵐ[volume.restrict (Ioo a b)] φ k)
    {m : ℕ} {g : Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hg : ⇑g =ᵐ[volume.restrict (Ioo a b)] deriv (φ m)) :
    (∑' k : ℕ, diffMatrixOn a b φ m k ^ 2) = ‖g‖ ^ 2 := by
  have hmul := tsum_diffMatrixOn_mul_eq_inner hab Φ hΦ hg hg
  rw [real_inner_self_eq_norm_sq] at hmul
  simpa only [sq] using hmul

end SpectralDerivativeExpansion

section WFunction

/-- The `n`-th W-function `φ_n(x) = √(w(x)) * p_n(x)` associated with a weight function
`w : ℝ → ℝ` and a sequence of polynomials `p : ℕ → ℝ[X]`. -/
@[nolint defsWithUnderscore]
def wFunction (w : ℝ → ℝ) (p : ℕ → ℝ[X]) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (w x) * (p n).eval x

/-- Function-level definitional expansion of `wFunction`. -/
theorem wFunction_def (w : ℝ → ℝ) (p : ℕ → ℝ[X]) (n : ℕ) :
    wFunction w p n = fun x ↦ Real.sqrt (w x) * (p n).eval x :=
  (rfl)

/-- Pointwise evaluation of `wFunction w p n` at `x`. -/
@[simp, grind =]
theorem wFunction_apply (w : ℝ → ℝ) (p : ℕ → ℝ[X]) (n : ℕ) (x : ℝ) :
    wFunction w p n x = Real.sqrt (w x) * (p n).eval x :=
  (rfl)

/-- A W-function vanishes wherever its underlying weight function `w` vanishes. -/
theorem wFunction_eq_zero_of_eq_zero {w : ℝ → ℝ} (p : ℕ → ℝ[X]) (n : ℕ) {x : ℝ} (hw : w x = 0) :
    wFunction w p n x = 0 := by
  rw [wFunction_apply, hw, Real.sqrt_zero, zero_mul]

/-- The unweighted `L²(a, b)` inner product of two W-functions equals the `w`-weighted inner
product of the underlying polynomials whenever `0 ≤ w` on `(a, b)` and `a ≤ b`. -/
theorem integral_wFunction_mul_wFunction {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hw : ∀ x ∈ Ioo a b, 0 ≤ w x) (p : ℕ → ℝ[X]) (m n : ℕ) :
    (∫ x in a..b, wFunction w p m x * wFunction w p n x) =
      ∫ x in a..b, w x * (p m).eval x * (p n).eval x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  calc wFunction w p m x * wFunction w p n x
      = (Real.sqrt (w x) * Real.sqrt (w x)) * (p m).eval x * (p n).eval x := by
          simp only [wFunction_apply]; ring
    _ = w x * (p m).eval x * (p n).eval x := by
          rw [Real.mul_self_sqrt (hw x hx)]

/-- Orthonormality preservation: if `p` is orthonormal with respect to `w` on `[a, b]` (`a ≤ b`)
with `0 ≤ w` on `(a, b)`, then `wFunction w p` is orthonormal in unweighted `L²(a, b)`. -/
theorem integral_wFunction_mul_wFunction_of_orthonormal {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hw : ∀ x ∈ Ioo a b, 0 ≤ w x) {p : ℕ → ℝ[X]}
    (horth : ∀ m n, ∫ x in a..b, w x * (p m).eval x * (p n).eval x = if m = n then 1 else 0)
    (m n : ℕ) :
    (∫ x in a..b, wFunction w p m x * wFunction w p n x) = if m = n then 1 else 0 := by
  rw [integral_wFunction_mul_wFunction hab hw, horth]

/-- Pointwise product-derivative identity for W-functions wherever `0 < w x` and `w` is
differentiable at `x`: the `(w x) ^ (-1/2)` factor in `(√w)'` cancels against `√(w x)` in
`φ_n(x)`, yielding `(1 / 2) * w'(x) * p_m(x) * p_n(x) + w(x) * p_m'(x) * p_n(x)`. -/
theorem deriv_wFunction_mul_wFunction {w : ℝ → ℝ} (p : ℕ → ℝ[X]) (m n : ℕ) {x : ℝ}
    (hw_pos : 0 < w x) (hw_diff : DifferentiableAt ℝ w x) :
    deriv (wFunction w p m) x * wFunction w p n x =
      (1 / 2 : ℝ) * deriv w x * (p m).eval x * (p n).eval x +
        w x * (p m).derivative.eval x * (p n).eval x := by
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (w t)) (deriv w x / (2 * Real.sqrt (w x))) x :=
    HasDerivAt.sqrt hw_diff.hasDerivAt hw_pos.ne'
  have hφm : HasDerivAt (wFunction w p m)
      (deriv w x / (2 * Real.sqrt (w x)) * (p m).eval x +
        Real.sqrt (w x) * (p m).derivative.eval x) x :=
    hsqrt.mul ((p m).hasDerivAt x)
  have hsnz : Real.sqrt (w x) ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
  have hsq : Real.sqrt (w x) * Real.sqrt (w x) = w x := Real.mul_self_sqrt hw_pos.le
  rw [hφm.deriv, wFunction_apply, add_mul]
  have h1 : deriv w x / (2 * Real.sqrt (w x)) * (p m).eval x *
      (Real.sqrt (w x) * (p n).eval x) =
      (1 / 2 : ℝ) * deriv w x * (p m).eval x * (p n).eval x := by
    field_simp [hsnz]
  have h2 : Real.sqrt (w x) * (p m).derivative.eval x * (Real.sqrt (w x) * (p n).eval x) =
      w x * (p m).derivative.eval x * (p n).eval x := by
    calc Real.sqrt (w x) * (p m).derivative.eval x * (Real.sqrt (w x) * (p n).eval x)
        = (Real.sqrt (w x) * Real.sqrt (w x)) * (p m).derivative.eval x * (p n).eval x := by ring
      _ = w x * (p m).derivative.eval x * (p n).eval x := by rw [hsq]
  rw [h1, h2]

private lemma intervalIntegrable_half_deriv_add_weight_deriv {a b : ℝ} (hab : a ≤ b)
    {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Icc a b))
    (hdw_int : IntervalIntegrable (deriv w) volume a b) (p : ℕ → ℝ[X]) (m n : ℕ) :
    IntervalIntegrable
      (fun x ↦ (1 / 2 : ℝ) * deriv w x * (p m).eval x * (p n).eval x +
        w x * (p m).derivative.eval x * (p n).eval x) volume a b := by
  have h1 : IntervalIntegrable
      (fun x ↦ (1 / 2 : ℝ) * deriv w x * (p m).eval x * (p n).eval x) volume a b := by
    have hpoly : ContinuousOn (fun x ↦ (1 / 2 : ℝ) * ((p m).eval x * (p n).eval x))
        (uIcc a b) :=
      (continuous_const.mul ((p m).continuous.mul (p n).continuous)).continuousOn
    exact (hdw_int.mul_continuousOn hpoly).congr fun x _ ↦ by ring
  have h2 : IntervalIntegrable
      (fun x ↦ w x * (p m).derivative.eval x * (p n).eval x) volume a b :=
    ((hw_cont.mul (p m).derivative.continuous.continuousOn).mul
      (p n).continuous.continuousOn).intervalIntegrable_of_Icc hab
  exact h1.add h2

private lemma ae_deriv_wFunction_mul_eq {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hw_pos : ∀ x ∈ Ioo a b, 0 < w x) (hw_diff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ w x)
    (p : ℕ → ℝ[X]) (m n : ℕ) :
    (fun x ↦ deriv (wFunction w p m) x * wFunction w p n x) =ᵐ[volume.restrict (uIoc a b)]
      fun x ↦ (1 / 2 : ℝ) * deriv w x * (p m).eval x * (p n).eval x +
        w x * (p m).derivative.eval x * (p n).eval x := by
  rw [uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact deriv_wFunction_mul_wFunction p m n (hw_pos x hx) (hw_diff x hx)

/-- Interval integrability of `x ↦ deriv (wFunction w p m) x * wFunction w p n x` on `[a, b]` for
any weight `w` continuous on `[a, b]`, positive and differentiable on `(a, b)`, with integrable
derivative `deriv w` on `[a, b]`. -/
theorem intervalIntegrable_deriv_wFunction_mul_wFunction {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc a b)) (hw_pos : ∀ x ∈ Ioo a b, 0 < w x)
    (hw_diff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ w x)
    (hdw_int : IntervalIntegrable (deriv w) volume a b) (p : ℕ → ℝ[X]) (m n : ℕ) :
    IntervalIntegrable (fun x ↦ deriv (wFunction w p m) x * wFunction w p n x) volume a b :=
  (intervalIntegrable_half_deriv_add_weight_deriv hab hw_cont hdw_int p m n).congr_ae
    (ae_deriv_wFunction_mul_eq hab hw_pos hw_diff p m n).symm

/-- Entrywise skew-symmetry `𝒟_{m, n} + 𝒟_{n, m} = 0` of the W-function differentiation matrix
`diffMatrixOn a b (wFunction w p)` for any weight `w` continuous on `[a, b]`, positive and
differentiable on `(a, b)`, vanishing at `a` and `b`, with integrable `deriv w`. -/
theorem diffMatrixOn_wFunction_symm {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc a b)) (hw_pos : ∀ x ∈ Ioo a b, 0 < w x)
    (hwa : w a = 0) (hwb : w b = 0) (hw_diff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ w x)
    (hdw_int : IntervalIntegrable (deriv w) volume a b) (p : ℕ → ℝ[X]) (m n : ℕ) :
    diffMatrixOn a b (wFunction w p) m n + diffMatrixOn a b (wFunction w p) n m = 0 := by
  let G : ℕ → ℕ → ℝ → ℝ := fun i j x ↦
    (1 / 2 : ℝ) * deriv w x * (p i).eval x * (p j).eval x +
      w x * (p i).derivative.eval x * (p j).eval x
  have hG_int : ∀ i j, IntervalIntegrable (G i j) volume a b :=
    fun i j ↦ intervalIntegrable_half_deriv_add_weight_deriv hab.le hw_cont hdw_int p i j
  have hD_eq : ∀ i j, diffMatrixOn a b (wFunction w p) i j = ∫ x in a..b, G i j x := fun i j ↦
    intervalIntegral.integral_congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mp
        (ae_deriv_wFunction_mul_eq hab.le hw_pos hw_diff p i j))
  rw [hD_eq m n, hD_eq n m, ← intervalIntegral.integral_add (hG_int m n) (hG_int n m)]
  let F : ℝ → ℝ := fun x ↦ w x * (p m).eval x * (p n).eval x
  have hF_cont : ContinuousOn F (Icc a b) :=
    (hw_cont.mul (p m).continuous.continuousOn).mul (p n).continuous.continuousOn
  have hF_deriv : ∀ x ∈ Ioo a b, HasDerivAt F (G m n x + G n m x) x := fun x hx ↦ by
    have hd := (((hw_diff x hx).hasDerivAt.mul ((p m).hasDerivAt x)).mul ((p n).hasDerivAt x))
    refine hd.congr_deriv ?_
    dsimp only [G, Pi.mul_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hF_cont hF_deriv
    ((hG_int m n).add (hG_int n m))]
  simp [F, hwa, hwb]

/-- Matrix skew-symmetry `𝒟ᵀ = -𝒟` of `diffMatrixOn a b (wFunction w p)`. -/
theorem diffMatrixOn_wFunction_transpose {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc a b)) (hw_pos : ∀ x ∈ Ioo a b, 0 < w x)
    (hwa : w a = 0) (hwb : w b = 0) (hw_diff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ w x)
    (hdw_int : IntervalIntegrable (deriv w) volume a b) (p : ℕ → ℝ[X]) :
    (diffMatrixOn a b (wFunction w p))ᵀ = -diffMatrixOn a b (wFunction w p) := by
  ext m n
  have h := diffMatrixOn_wFunction_symm hab hw_cont hw_pos hwa hwb hw_diff hdw_int p n m
  simp only [Matrix.transpose_apply, Matrix.neg_apply]
  linarith

/-- Vanishing diagonal `𝒟_{m, m} = 0` of `diffMatrixOn a b (wFunction w p)`. -/
theorem diffMatrixOn_wFunction_diag {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc a b)) (hw_pos : ∀ x ∈ Ioo a b, 0 < w x)
    (hwa : w a = 0) (hwb : w b = 0) (hw_diff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ w x)
    (hdw_int : IntervalIntegrable (deriv w) volume a b) (p : ℕ → ℝ[X]) (m : ℕ) :
    diffMatrixOn a b (wFunction w p) m m = 0 := by
  have h := diffMatrixOn_wFunction_symm hab hw_cont hw_pos hwa hwb hw_diff hdw_int p m m
  linarith

/-- Explicit half-weight-derivative integral formula for every entry of the W-function
differentiation matrix `diffMatrixOn a b (wFunction w p)` when `p` is an orthogonal polynomial
sequence of degree `(p m).degree ≤ m` with respect to `w` on `[a, b]`. -/
theorem diffMatrixOn_wFunction_eq {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc a b)) (hw_pos : ∀ x ∈ Ioo a b, 0 < w x)
    (hwa : w a = 0) (hwb : w b = 0) (hw_diff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ w x)
    (hdw_int : IntervalIntegrable (deriv w) volume a b) {p : ℕ → ℝ[X]}
    (hdeg : ∀ m, (p m).degree ≤ (m : WithBot ℕ))
    (horth : ∀ (n : ℕ) (Q : ℝ[X]), Q.degree < (n : WithBot ℕ) →
      ∫ x in a..b, w x * Q.eval x * (p n).eval x = 0)
    (m n : ℕ) :
    diffMatrixOn a b (wFunction w p) m n =
      if m < n then (1 / 2 : ℝ) * ∫ x in a..b, deriv w x * (p m).eval x * (p n).eval x
      else if m = n then 0
      else -(1 / 2 : ℝ) * ∫ x in a..b, deriv w x * (p m).eval x * (p n).eval x := by
  have hupper : ∀ {i j : ℕ}, i < j →
      diffMatrixOn a b (wFunction w p) i j =
        (1 / 2 : ℝ) * ∫ x in a..b, deriv w x * (p i).eval x * (p j).eval x := by
    intro i j hij
    have hcongr := intervalIntegral.integral_congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mp
        (ae_deriv_wFunction_mul_eq hab.le hw_pos hw_diff p i j))
    have h1 : IntervalIntegrable
        (fun x ↦ (1 / 2 : ℝ) * deriv w x * (p i).eval x * (p j).eval x) volume a b := by
      have hpoly : ContinuousOn (fun x ↦ (1 / 2 : ℝ) * ((p i).eval x * (p j).eval x))
          (uIcc a b) :=
        (continuous_const.mul ((p i).continuous.mul (p j).continuous)).continuousOn
      exact (hdw_int.mul_continuousOn hpoly).congr fun x _ ↦ by ring
    have h2 : IntervalIntegrable
        (fun x ↦ w x * (p i).derivative.eval x * (p j).eval x) volume a b :=
      ((hw_cont.mul (p i).derivative.continuous.continuousOn).mul
        (p j).continuous.continuousOn).intervalIntegrable_of_Icc hab.le
    have hdeg_lt : (p i).derivative.degree < (j : WithBot ℕ) := by
      rcases eq_or_ne (p i) 0 with hpi | hpi
      · rw [hpi, derivative_zero, degree_zero]
        exact WithBot.bot_lt_coe j
      · exact (degree_derivative_lt hpi).trans_le
          ((hdeg i).trans (WithBot.coe_le_coe.mpr hij.le))
    rw [diffMatrixOn_apply, hcongr, intervalIntegral.integral_add h1 h2,
      horth j (p i).derivative hdeg_lt, add_zero, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  split_ifs with hlt heq
  · exact hupper hlt
  · subst heq
    exact diffMatrixOn_wFunction_diag hab hw_cont hw_pos hwa hwb hw_diff hdw_int p m
  · have hgt : n < m := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    have hsym := diffMatrixOn_wFunction_symm hab hw_cont hw_pos hwa hwb hw_diff hdw_int p m n
    have hnm := hupper hgt
    have hcomm : (∫ x in a..b, deriv w x * (p n).eval x * (p m).eval x) =
        ∫ x in a..b, deriv w x * (p m).eval x * (p n).eval x :=
      intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hcomm] at hnm
    linarith

/-- Specialization of the W-function differentiation-matrix skew-symmetry and integral formula to
`C¹` weights `ContDiffOn ℝ 1 w (Set.Icc a b)` vanishing at `a` and `b`. -/
theorem diffMatrixOn_wFunction_of_contDiffOn {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw_c1 : ContDiffOn ℝ 1 w (Icc a b)) (hw_pos : ∀ x ∈ Ioo a b, 0 < w x)
    (hwa : w a = 0) (hwb : w b = 0) {p : ℕ → ℝ[X]}
    (hdeg : ∀ m, (p m).degree ≤ (m : WithBot ℕ))
    (horth : ∀ (n : ℕ) (Q : ℝ[X]), Q.degree < (n : WithBot ℕ) →
      ∫ x in a..b, w x * Q.eval x * (p n).eval x = 0) :
    (diffMatrixOn a b (wFunction w p))ᵀ = -diffMatrixOn a b (wFunction w p) ∧
      ∀ m n, diffMatrixOn a b (wFunction w p) m n =
        if m < n then (1 / 2 : ℝ) * ∫ x in a..b, deriv w x * (p m).eval x * (p n).eval x
        else if m = n then 0
        else -(1 / 2 : ℝ) * ∫ x in a..b, deriv w x * (p m).eval x * (p n).eval x := by
  have hw_cont : ContinuousOn w (Icc a b) := hw_c1.continuousOn
  have hw_diff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ w x := fun x hx ↦
    (hw_c1.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero
  have hdw_int : IntervalIntegrable (deriv w) volume a b := by
    have hdw_within : IntervalIntegrable (derivWithin w (Icc a b)) volume a b :=
      (hw_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).intervalIntegrable_of_Icc
        hab.le
    refine hdw_within.congr_ae ?_
    rw [uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  exact ⟨diffMatrixOn_wFunction_transpose hab hw_cont hw_pos hwa hwb hw_diff hdw_int p,
    diffMatrixOn_wFunction_eq hab hw_cont hw_pos hwa hwb hw_diff hdw_int hdeg horth⟩

end WFunction

end Papers.arxiv_2512_07365
