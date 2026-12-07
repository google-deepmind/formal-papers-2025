module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Preeti Kumari, P. Muthukumar, Jaydeb
   Sarkar, "New norm estimate for composition operators", arXiv:2509.14655 (v2),
   https://arxiv.org/abs/2509.14655. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ReproducingKernel.NevanlinnaPick
public import PaperLib.Analysis.ReproducingKernel.Operators
public import PaperLib.Analysis.UnitBallSpace.Multiplier
public import Papers.arxiv_2509_14655.Defs
public import TauCeti.Analysis.Normed.Operator.Extend
public import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Reproducing Kernel Positivity, Composition Operator Bounds, and the New Norm Estimate

Formalizes Section 2 and Section 4 of `arXiv:2509.14655v2`:
1. **Positive semi-definite kernel functions (`IsPosSemidefKernel`)** on arbitrary sets $X$:
   closure under nonnegative scaling, addition, Schur (Hadamard) product and powers, pullbacks,
   rank-one outer products, conjugate rescaling, inner-product Gram kernels, and reproducing
   kernels of scalar RKHSs.
2. **Dense operator extension on scalar RKHSs and Paulsen–Raghupathi criteria**:
   - Master dense linear extension lemma `exists_clm_apply_scalarKerFun_eq_and_norm_le_iff`;
   - Paulsen–Raghupathi Theorem 3.11 (Equation (2.1), `bddCO.tex:216-223`):
     `exists_rkhs_eq_and_norm_le_iff_isPosSemidefKernel`;
   - Paulsen–Raghupathi Theorem 5.21 (Equations (2.2)–(2.3),
     `bddCO.tex:224-243`): two-RKHS multipliers `IsRKHSMultiplierBetween`, `rkhsMultiplierOp`,
     `isRKHSMultiplierBetween_and_norm_le_iff_isPosSemidefKernel`,
     `isRKHSMultiplierBetween_iff_exists_isPosSemidefKernel`, `norm_rkhsMultiplierOp_eq_sInf`, and
     single-RKHS specializations `isMultiplier_and_norm_le_iff_isPosSemidefKernel` and
     `norm_multiplierOp_eq_sInf`;
   - Paulsen–Raghupathi Theorem 5.10 (Equation (4.1), `bddCO.tex:607-615`):
     `IsRKHSCompositionBounded`, `rkhsCompositionOp`,
     `isRKHSCompositionBounded_and_norm_le_iff_isPosSemidefKernel`, and
     `norm_rkhsCompositionOp_eq_sInf`.
3. **General RKHS composition operator bound (Section 4, Theorem 4.1,
   `bddCO.tex:618-654`)**:
   quotient kernel `rkhsQuotientKernel`, intermediate kernel positivity inequalities `(E2)` and
   `(E3)`, and Theorem 4.1 `rkhsCompositionOp_bounded_and_norm_le_of_quotientKernel`.
4. **Hardy space $H^2(\mathbb{D})$ composition operator norm estimate (Section 2, Theorem 2.1
   & Section 1, Theorem 1.1, `bddCO.tex:130-135, 244-361`)**:
   identification of $H^\infty(\mathbb{D})$ analytic Toeplitz operators with RKHS multipliers on
   `TauCeti.HardySpace`, positivity of the de Branges–Rovnyak kernel `deBrangesRovnyakKernel`,
   intermediate kernel inequalities `(R1)` and `(R2)`, and the main norm estimates
   `norm_discCompositionOp_le_newNormEstimate` and
   `norm_discCompositionOp_le_newNormEstimate_le_classicalNormEstimate`.

## Source correspondence

- `bddCO.tex:198-214`: kernel functions `IsPosSemidefKernel` and totality of reproducing kernels.
- `bddCO.tex:216-223`:
  `exists_rkhs_eq_and_norm_le_iff_isPosSemidefKernel`.
- `bddCO.tex:224-243`: `IsRKHSMultiplierBetween`, `rkhsMultiplierOp`,
  `isRKHSMultiplierBetween_and_norm_le_iff_isPosSemidefKernel`,
  `isRKHSMultiplierBetween_iff_exists_isPosSemidefKernel`, `norm_rkhsMultiplierOp_eq_sInf`,
  `isMultiplier_and_norm_le_iff_isPosSemidefKernel`, `norm_multiplierOp_eq_sInf`.
- `bddCO.tex:244-259`: `isMultiplier_hardySpace_of_isBoundedHolomorphicOn`,
  `multiplierOp_hardySpace_eq_analyticToeplitz`, `norm_multiplierOp_hardySpace_eq_discSupNorm`,
  `isPosSemidefKernel_deBrangesRovnyakKernel`.
- `bddCO.tex:264-361` (Theorem 2.1 & Theorem 1.1):
  `isPosSemidefKernel_deBrangesRovnyak_eq_R1`, `isPosSemidefKernel_deBrangesRovnyak_eq_R2`,
  `norm_discCompositionOp_le_newNormEstimate`,
  `norm_discCompositionOp_le_newNormEstimate_le_classicalNormEstimate`.
- `bddCO.tex:607-654` (Equation (4.1),
  Theorem 4.1): `IsRKHSCompositionBounded`, `rkhsCompositionOp`,
  `isRKHSCompositionBounded_and_norm_le_iff_isPosSemidefKernel`,
  `norm_rkhsCompositionOp_eq_sInf`, `rkhsQuotientKernel`,
  `isPosSemidefKernel_quotientKernel_eq_E2`, `isPosSemidefKernel_quotientKernel_eq_E3`,
  `rkhsCompositionOp_bounded_and_norm_le_of_quotientKernel`.
-/

public section

open Filter Function Matrix MeasureTheory Metric Set Submodule Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2509_14655

/-! ### Section 1: Positive Semi-Definite Kernel Functions (`IsPosSemidefKernel`) -/

/-- A function `K : X → X → ℂ` is a positive semi-definite kernel (`K ⪰ 0`, written
`K(x, y) ≥ 0` in Section 2 of the paper, `bddCO.tex:198-205`) if for every finite family of
points `x : Fin n → X`, the Gram matrix `fun i j ↦ K (x i) (x j)` is positive semidefinite. -/
def IsPosSemidefKernel {X : Type*} (K : X → X → ℂ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).PosSemidef

/-- Definitional equation for `IsPosSemidefKernel`. -/
theorem isPosSemidefKernel_def {X : Type*} (K : X → X → ℂ) :
    IsPosSemidefKernel K =
      ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).PosSemidef := by
  rfl

/-- Characterization of `IsPosSemidefKernel`. -/
@[grind =]
theorem isPosSemidefKernel_iff {X : Type*} {K : X → X → ℂ} :
    IsPosSemidefKernel K ↔
      ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).PosSemidef := by
  rfl

/-- Pointwise equal kernels have the same positive semi-definiteness. -/
theorem IsPosSemidefKernel.congr {X : Type*} {K₁ K₂ : X → X → ℂ}
    (hK : IsPosSemidefKernel K₁) (h : ∀ x y : X, K₁ x y = K₂ x y) :
    IsPosSemidefKernel K₂ := by
  intro n x
  have heq : (Matrix.of fun i j : Fin n ↦ K₂ (x i) (x j)) =
      Matrix.of fun i j : Fin n ↦ K₁ (x i) (x j) := by
    ext i j
    exact (h (x i) (x j)).symm
  rw [heq]
  exact hK n x

/-- Pointwise equivalence for `IsPosSemidefKernel`. -/
theorem isPosSemidefKernel_congr {X : Type*} {K₁ K₂ : X → X → ℂ}
    (h : ∀ x y : X, K₁ x y = K₂ x y) :
    IsPosSemidefKernel K₁ ↔ IsPosSemidefKernel K₂ :=
  ⟨fun hK ↦ hK.congr h, fun hK ↦ hK.congr fun x y ↦ (h x y).symm⟩

/-- Every positive semi-definite kernel is conjugate-symmetric:
`star (K y x) = K x y`. -/
theorem IsPosSemidefKernel.conj_symm {X : Type*} {K : X → X → ℂ}
    (hK : IsPosSemidefKernel K) (x y : X) :
    star (K y x) = K x y := by
  have h2 := (hK 2 ![x, y]).isHermitian.apply 0 1
  simpa only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] using h2

/-- Every diagonal value `K x x` of a positive semi-definite kernel is nonnegative in the complex
order (`0 ≤ K x x`). -/
theorem IsPosSemidefKernel.diagonal_nonneg {X : Type*} {K : X → X → ℂ}
    (hK : IsPosSemidefKernel K) (x : X) :
    (0 : ℂ) ≤ K x x := by
  have h1 := (hK 1 (fun _ : Fin 1 ↦ x)).dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ (1 : ℂ))
  simpa only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Pi.star_apply, star_one, mul_one, one_mul] using h1

/-- Every diagonal entry `K x x` of a positive semi-definite kernel has nonnegative real part. -/
theorem IsPosSemidefKernel.diagonal_re_nonneg {X : Type*} {K : X → X → ℂ}
    (hK : IsPosSemidefKernel K) (x : X) :
    0 ≤ (K x x).re :=
  (Complex.nonneg_iff.mp (hK.diagonal_nonneg x)).1

/-- Every diagonal entry `K x x` of a positive semi-definite kernel has zero imaginary part. -/
theorem IsPosSemidefKernel.diagonal_im_eq_zero {X : Type*} {K : X → X → ℂ}
    (hK : IsPosSemidefKernel K) (x : X) :
    (K x x).im = 0 :=
  (Complex.nonneg_iff.mp (hK.diagonal_nonneg x)).2.symm

/-- Every diagonal entry `K x x` of a positive semi-definite kernel equals its real part cast to
`ℂ`. -/
theorem IsPosSemidefKernel.ofReal_diagonal_re {X : Type*} {K : X → X → ℂ}
    (hK : IsPosSemidefKernel K) (x : X) :
    ((K x x).re : ℂ) = K x x := by
  apply Complex.ext
  · rfl
  · exact (hK.diagonal_im_eq_zero x).symm

/-- The norm of a diagonal entry `K x x` of a positive semi-definite kernel equals its real
part. -/
theorem IsPosSemidefKernel.norm_diagonal_eq_re {X : Type*} {K : X → X → ℂ}
    (hK : IsPosSemidefKernel K) (x : X) :
    ‖K x x‖ = (K x x).re := by
  calc ‖K x x‖
      = ‖((K x x).re : ℂ)‖ := by rw [hK.ofReal_diagonal_re x]
    _ = (K x x).re := by
        rw [Complex.norm_real, Real.norm_of_nonneg (hK.diagonal_re_nonneg x)]

/-- `IsPosSemidefKernel K` is equivalent to `Matrix.PosSemidef (Matrix.of K)` on the full index
type `X`. -/
theorem isPosSemidefKernel_iff_posSemidef_matrix {X : Type*} (K : X → X → ℂ) :
    IsPosSemidefKernel K ↔ (Matrix.of K).PosSemidef := by
  constructor
  · intro hK
    refine TauCeti.posSemidef_of_support_posSemidef K ?_ fun v ↦ ?_
    · exact Matrix.IsHermitian.ext fun a b ↦ hK.conj_symm a b
    · classical
      let e : v.support ≃ Fin (Fintype.card v.support) := Fintype.equivFin v.support
      have hsub := (hK (Fintype.card v.support) (fun i ↦ (e.symm i : X))).submatrix e
      convert hsub using 1
      ext i j
      simp [Matrix.submatrix_apply]
  · intro hK n x
    exact hK.submatrix x

/-- `IsPosSemidefKernel K` is equivalent to `(PaperLib.RKHS.scalarKernelMatrix K).PosSemidef`. -/
theorem isPosSemidefKernel_iff_posSemidef_scalarKernelMatrix {X : Type*} (K : X → X → ℂ) :
    IsPosSemidefKernel K ↔ (PaperLib.RKHS.scalarKernelMatrix K).PosSemidef :=
  (isPosSemidefKernel_iff_posSemidef_matrix K).trans
    (PaperLib.RKHS.posSemidef_scalarKernelMatrix_iff K).symm

/-- The constant `1` kernel is positive semi-definite. -/
theorem IsPosSemidefKernel.const_one {X : Type*} :
    IsPosSemidefKernel (fun _ _ : X ↦ (1 : ℂ)) :=
  fun _ _ ↦ TauCeti.posSemidef_const_one

/-- The sum of two positive semi-definite kernels is positive semi-definite. -/
theorem IsPosSemidefKernel.add {X : Type*} {K₁ K₂ : X → X → ℂ}
    (hK₁ : IsPosSemidefKernel K₁) (hK₂ : IsPosSemidefKernel K₂) :
    IsPosSemidefKernel (fun x y : X ↦ K₁ x y + K₂ x y) :=
  fun n x ↦ (hK₁ n x).add (hK₂ n x)

/-- Scaling a positive semi-definite kernel by a nonnegative real scalar preserves positive
semi-definiteness. -/
theorem IsPosSemidefKernel.smul {X : Type*} {K : X → X → ℂ}
    {c : ℝ} (hc : 0 ≤ c) (hK : IsPosSemidefKernel K) :
    IsPosSemidefKernel (fun x y : X ↦ (c : ℂ) * K x y) := by
  intro n x
  have hsmul : (c : ℂ) • (Matrix.of fun i j : Fin n ↦ K (x i) (x j)) =
      Matrix.of fun i j : Fin n ↦ (c : ℂ) * K (x i) (x j) := by
    ext i j
    simp
  rw [← hsmul]
  have hc' : (0 : ℂ) ≤ (c : ℂ) := by exact_mod_cast hc
  exact (hK n x).smul hc'

/-- Pullback of a positive semi-definite kernel along any map `φ : Y → X` is positive
semi-definite. -/
theorem IsPosSemidefKernel.pullback {X Y : Type*} {K : X → X → ℂ}
    (hK : IsPosSemidefKernel K) (φ : Y → X) :
    IsPosSemidefKernel (fun x y : Y ↦ K (φ x) (φ y)) :=
  fun n x ↦ hK n (φ ∘ x)

/-- Every rank-one outer product `(x, y) ↦ f x * conj (f y)` is a positive semi-definite kernel. -/
theorem IsPosSemidefKernel.rankOne {X : Type*} (f : X → ℂ) :
    IsPosSemidefKernel (fun x y : X ↦ f x * starRingEnd ℂ (f y)) := by
  intro n x
  have h := TauCeti.posSemidef_rankOne (fun i : Fin n ↦ star (f (x i)))
  have heq : (Matrix.of fun i j : Fin n ↦ f (x i) * starRingEnd ℂ (f (x j))) =
      fun i j : Fin n ↦ star (star (f (x i))) * star (f (x j)) := by
    ext i j
    simp
  rwa [heq]

/-- Schur product theorem for kernel functions (`bddCO.tex:307`): the pointwise product of two
positive semi-definite kernels is positive semi-definite. -/
theorem IsPosSemidefKernel.mul {X : Type*} {K₁ K₂ : X → X → ℂ}
    (hK₁ : IsPosSemidefKernel K₁) (hK₂ : IsPosSemidefKernel K₂) :
    IsPosSemidefKernel (fun x y : X ↦ K₁ x y * K₂ x y) :=
  fun n x ↦ (hK₁ n x).hadamard (hK₂ n x)

/-- Pointwise natural powers of a positive semi-definite kernel are positive semi-definite. -/
theorem IsPosSemidefKernel.pow {X : Type*} {K : X → X → ℂ}
    (hK : IsPosSemidefKernel K) (m : ℕ) :
    IsPosSemidefKernel (fun x y : X ↦ K x y ^ m) :=
  fun n x ↦ (hK n x).hadamard_pow m

/-- Conjugate rescaling `(x, y) ↦ g x * conj (g y) * K x y` of a positive semi-definite kernel `K`
is positive semi-definite. -/
theorem IsPosSemidefKernel.conj_rescaling {X : Type*} {K : X → X → ℂ}
    (hK : IsPosSemidefKernel K) (g : X → ℂ) :
    IsPosSemidefKernel (fun x y : X ↦ g x * starRingEnd ℂ (g y) * K x y) :=
  (IsPosSemidefKernel.rankOne g).mul hK

private lemma dotProduct_mulVec_inner_eq_norm_sq
    {X K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (v : X → K) {n : ℕ} (x : Fin n → X) (c : Fin n → ℂ) :
    star c ⬝ᵥ (Matrix.of fun i j : Fin n ↦ ⟪v (x i), v (x j)⟫_ℂ) *ᵥ c =
      ((‖∑ i : Fin n, c i • v (x i)‖ ^ 2 : ℝ) : ℂ) := by
  have h : ((‖∑ i : Fin n, c i • v (x i)‖ ^ 2 : ℝ) : ℂ) =
      ⟪∑ i : Fin n, c i • v (x i), ∑ j : Fin n, c j • v (x j)⟫_ℂ := by
    simp
  rw [h, sum_inner]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [inner_smul_left, inner_smul_right]
  ring

/-- Any inner-product Gram kernel `(x, y) ↦ ⟪v x, v y⟫_ℂ` on a complex inner product space is
positive semi-definite. -/
theorem IsPosSemidefKernel.inner_left {X K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (v : X → K) :
    IsPosSemidefKernel (fun x y : X ↦ ⟪v x, v y⟫_ℂ) := by
  intro n x
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun c ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, inner_conj_symm]
  · rw [dotProduct_mulVec_inner_eq_norm_sq v x c]
    have hnn : 0 ≤ ‖∑ i : Fin n, c i • v (x i)‖ ^ 2 := sq_nonneg _
    exact_mod_cast hnn

/-- Any inner-product Gram kernel `(x, y) ↦ ⟪v y, v x⟫_ℂ` on a complex inner product space is
positive semi-definite. -/
theorem IsPosSemidefKernel.inner {X K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (v : X → K) :
    IsPosSemidefKernel (fun x y : X ↦ ⟪v y, v x⟫_ℂ) :=
  (isPosSemidefKernel_iff_posSemidef_scalarKernelMatrix _).mpr
    (PaperLib.RKHS.posSemidef_scalarKernelMatrix_of_inner v)

/-- The scalar reproducing kernel `(x, y) ↦ RKHS.kernel H x y 1` of any scalar RKHS `H` is
positive semi-definite (`bddCO.tex:206-214`). -/
theorem IsPosSemidefKernel.rkhs_kernel
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : Type*} [RKHS ℂ H X ℂ] :
    IsPosSemidefKernel (fun x y : X ↦ RKHS.kernel H x y 1) := by
  refine (IsPosSemidefKernel.inner_left (RKHS.scalarKerFun H)).congr fun x y ↦ ?_
  rw [RKHS.inner_scalarKerFun_left, RKHS.scalarKerFun_apply]

/-! ### Section 2: Dense Linear Extension on Scalar RKHSs & Paulsen–Raghupathi Theorems -/

/-- The linear span of the scalar reproducing kernel vectors `{RKHS.scalarKerFun H x | x : X}` is
dense in `H` (`bddCO.tex:214`). -/
theorem topologicalClosure_span_range_scalarKerFun
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : Type*} [RKHS ℂ H X ℂ] :
    (Submodule.span ℂ (Set.range (RKHS.scalarKerFun H))).topologicalClosure = ⊤ := by
  refine Submodule.orthogonal_eq_bot_iff.mp ((Submodule.eq_bot_iff _).mpr fun f hfin ↦ ?_)
  refine RKHS.ext fun x ↦ ?_
  rw [RKHS.coe_zero, Pi.zero_apply, ← RKHS.inner_scalarKerFun_left]
  exact Submodule.inner_right_of_mem_orthogonal
    (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self x))) hfin

/-- `Finsupp.linearCombination ℂ (RKHS.scalarKerFun H)` has dense range in `H`. -/
theorem denseRange_linearCombination_scalarKerFun
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : Type*} [RKHS ℂ H X ℂ] :
    DenseRange (Finsupp.linearCombination ℂ (RKHS.scalarKerFun H)) := by
  rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination,
    Submodule.dense_iff_topologicalClosure_eq_top]
  exact topologicalClosure_span_range_scalarKerFun H

private lemma isPosSemidefKernel_mul_inner_sub_inner_iff
    {X H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (v₁ : X → H₁) (v₂ : X → H₂) {M : ℝ} (hM : 0 ≤ M) :
    IsPosSemidefKernel (fun x y : X ↦ (M ^ 2 : ℂ) * ⟪v₁ x, v₁ y⟫_ℂ - ⟪v₂ x, v₂ y⟫_ℂ) ↔
      ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℂ),
        ‖∑ i : Fin n, c i • v₂ (x i)‖ ≤ M * ‖∑ i : Fin n, c i • v₁ (x i)‖ := by
  rw [isPosSemidefKernel_iff]
  have hHerm : ∀ (n : ℕ) (x : Fin n → X),
      (Matrix.of fun i j : Fin n ↦
        (M ^ 2 : ℂ) * ⟪v₁ (x i), v₁ (x j)⟫_ℂ - ⟪v₂ (x i), v₂ (x j)⟫_ℂ).IsHermitian := by
    intro n x
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_sub, star_mul, RCLike.star_def,
      inner_conj_symm, Complex.conj_ofReal, ← Complex.ofReal_pow]
    ring
  have hquad : ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℂ),
      star c ⬝ᵥ (Matrix.of fun i j : Fin n ↦
        (M ^ 2 : ℂ) * ⟪v₁ (x i), v₁ (x j)⟫_ℂ - ⟪v₂ (x i), v₂ (x j)⟫_ℂ) *ᵥ c =
        ((M ^ 2 * ‖∑ i : Fin n, c i • v₁ (x i)‖ ^ 2 -
          ‖∑ i : Fin n, c i • v₂ (x i)‖ ^ 2 : ℝ) : ℂ) := by
    intro n x c
    have h1 := dotProduct_mulVec_inner_eq_norm_sq v₁ x c
    have h2 := dotProduct_mulVec_inner_eq_norm_sq v₂ x c
    push_cast at h1 h2 ⊢
    rw [← h1, ← h2]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  constructor
  · intro hK n x c
    have hpos := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hK n x)).2 c
    rw [hquad n x c] at hpos
    have hpos' : 0 ≤ M ^ 2 * ‖∑ i : Fin n, c i • v₁ (x i)‖ ^ 2 -
        ‖∑ i : Fin n, c i • v₂ (x i)‖ ^ 2 := by
      exact_mod_cast hpos
    rw [sub_nonneg, ← mul_pow] at hpos'
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp hpos'
  · intro hbound n x
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm n x, fun c ↦ ?_⟩
    rw [hquad n x c]
    have hpos' : 0 ≤ M ^ 2 * ‖∑ i : Fin n, c i • v₁ (x i)‖ ^ 2 -
        ‖∑ i : Fin n, c i • v₂ (x i)‖ ^ 2 := by
      rw [sub_nonneg, ← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mpr (hbound n x c)
    exact_mod_cast hpos'

private lemma norm_linearCombination_le_of_fin_sum_le
    {X H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {v₁ : X → H₁} {v₂ : X → H₂} {M : ℝ}
    (h : ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℂ),
      ‖∑ i : Fin n, c i • v₂ (x i)‖ ≤ M * ‖∑ i : Fin n, c i • v₁ (x i)‖)
    (w : X →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ v₂ w‖ ≤ M * ‖Finsupp.linearCombination ℂ v₁ w‖ := by
  classical
  let e : Fin (Fintype.card w.support) ≃ w.support := (Fintype.equivFin w.support).symm
  have hsum₂ : Finsupp.linearCombination ℂ v₂ w =
      ∑ i : Fin (Fintype.card w.support), w (e i : X) • v₂ (e i : X) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum,
      ← Finset.sum_attach w.support (fun a ↦ w a • v₂ a)]
    exact (Equiv.sum_comp e (fun a : w.support ↦ w (a : X) • v₂ (a : X))).symm
  have hsum₁ : Finsupp.linearCombination ℂ v₁ w =
      ∑ i : Fin (Fintype.card w.support), w (e i : X) • v₁ (e i : X) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum,
      ← Finset.sum_attach w.support (fun a ↦ w a • v₁ a)]
    exact (Equiv.sum_comp e (fun a : w.support ↦ w (a : X) • v₁ (a : X))).symm
  rw [hsum₂, hsum₁]
  exact h (Fintype.card w.support) (fun i ↦ (e i : X)) (fun i ↦ w (e i : X))

/-- **Master Dense Extension Lemma on Scalar RKHS**:
Given a scalar RKHS `H₁` on `X₁`, a complex Hilbert space `H₂`, a target map `T_ker : X₁ → H₂`,
and `0 ≤ M`, there exists a bounded linear operator `A : H₁ →L[ℂ] H₂` with `‖A‖ ≤ M` mapping
each scalar kernel vector `RKHS.scalarKerFun H₁ x` to `T_ker x` if and only if
`(x, y) ↦ M^2 * k₁(x, y) - ⟪T_ker x, T_ker y⟫_ℂ` is a positive semi-definite kernel. -/
theorem exists_clm_apply_scalarKerFun_eq_and_norm_le_iff
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {X₁ : Type*} [RKHS ℂ H₁ X₁ ℂ] (T_ker : X₁ → H₂) {M : ℝ} (hM : 0 ≤ M) :
    (∃ A : H₁ →L[ℂ] H₂, (∀ x : X₁, A (RKHS.scalarKerFun H₁ x) = T_ker x) ∧ ‖A‖ ≤ M) ↔
      IsPosSemidefKernel (fun x y : X₁ ↦
        (M ^ 2 : ℂ) * RKHS.kernel H₁ x y 1 - ⟪T_ker x, T_ker y⟫_ℂ) := by
  have hker : ∀ x y : X₁,
      ⟪RKHS.scalarKerFun H₁ x, RKHS.scalarKerFun H₁ y⟫_ℂ = RKHS.kernel H₁ x y 1 := by
    intro x y
    rw [RKHS.inner_scalarKerFun_left, RKHS.scalarKerFun_apply]
  rw [isPosSemidefKernel_congr fun x y ↦ by rw [← hker x y],
    isPosSemidefKernel_mul_inner_sub_inner_iff (RKHS.scalarKerFun H₁) T_ker hM]
  constructor
  · rintro ⟨A, hA, hnorm⟩ n x c
    have hmap : ∑ i : Fin n, c i • T_ker (x i) =
        A (∑ i : Fin n, c i • RKHS.scalarKerFun H₁ (x i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hA (x i)]
    rw [hmap]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  · intro hbound
    let e : (X₁ →₀ ℂ) →ₗ[ℂ] H₁ := Finsupp.linearCombination ℂ (RKHS.scalarKerFun H₁)
    let f : (X₁ →₀ ℂ) →ₗ[ℂ] H₂ := Finsupp.linearCombination ℂ T_ker
    have hd : DenseRange e := denseRange_linearCombination_scalarKerFun H₁
    have hle : ∀ w : X₁ →₀ ℂ, ‖f w‖ ≤ M * ‖e w‖ :=
      norm_linearCombination_le_of_fin_sum_le hbound
    refine ⟨f.extendOfNorm e, fun x ↦ ?_, LinearMap.opNorm_extendOfNorm_le hd hM hle⟩
    have hsingle := LinearMap.extendOfNorm_eq hd ⟨M, hle⟩ (Finsupp.single x 1)
    simpa only [e, f, Finsupp.linearCombination_single, one_smul] using hsingle

/-- **Paulsen–Raghupathi Theorem 3.11** (Equation (2.1), `bddCO.tex:216-223`):
A function `f : X → ℂ` belongs to the scalar RKHS `H` with `‖g‖ ≤ M` if and only if
`(x, y) ↦ M^2 * k(x, y) - f(x)\overline{f(y)}` is a positive semi-definite kernel on `X`. -/
theorem exists_rkhs_eq_and_norm_le_iff_isPosSemidefKernel
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : Type*} [RKHS ℂ H X ℂ] (f : X → ℂ) {M : ℝ} (hM : 0 ≤ M) :
    (∃ g : H, (∀ x : X, g x = f x) ∧ ‖g‖ ≤ M) ↔
      IsPosSemidefKernel (fun x y : X ↦
        (M ^ 2 : ℂ) * RKHS.kernel H x y 1 - f x * starRingEnd ℂ (f y)) := by
  let T_ker : X → ℂ := fun x ↦ starRingEnd ℂ (f x)
  have hinner : ∀ x y : X, ⟪T_ker x, T_ker y⟫_ℂ = f x * starRingEnd ℂ (f y) := by
    intro x y
    simp [T_ker, RCLike.inner_apply, mul_comm]
  rw [isPosSemidefKernel_congr fun x y ↦ by rw [← hinner x y],
    ← exists_clm_apply_scalarKerFun_eq_and_norm_le_iff T_ker hM]
  constructor
  · rintro ⟨g, hg, hnorm⟩
    refine ⟨innerSL ℂ g, fun x ↦ ?_, ?_⟩
    · simp [T_ker, ← hg x]
    · rwa [innerSL_apply_norm]
  · rintro ⟨A, hA, hnorm⟩
    let g : H := (InnerProductSpace.toDual ℂ H).symm A
    refine ⟨g, fun x ↦ ?_, ?_⟩
    · have hx : ⟪g, RKHS.scalarKerFun H x⟫_ℂ = starRingEnd ℂ (f x) := by
        simpa only [g, InnerProductSpace.toDual_symm_apply] using hA x
      rw [RKHS.inner_scalarKerFun_right] at hx
      exact star_involutive (g x) ▸ (congrArg star hx).trans (star_involutive (f x))
    · simpa only [g, LinearIsometryEquiv.norm_map] using hnorm

/-- In any scalar RKHS `H`, for every vector `g : H`, the kernel
`(x, y) ↦ ‖g‖^2 * k(x, y) - g(x)\overline{g(y)}` is positive semi-definite
(`bddCO.tex:222, 326`). -/
theorem isPosSemidefKernel_norm_sq_mul_kernel_sub_eval
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : Type*} [RKHS ℂ H X ℂ] (g : H) :
    IsPosSemidefKernel (fun x y : X ↦
      ((‖g‖ ^ 2 : ℝ) : ℂ) * RKHS.kernel H x y 1 - g x * starRingEnd ℂ (g y)) := by
  have h := (exists_rkhs_eq_and_norm_le_iff_isPosSemidefKernel (H := H) (fun x ↦ g x)
    (norm_nonneg g)).mp ⟨g, fun _ ↦ rfl, le_rfl⟩
  simpa only [Complex.ofReal_pow] using h

/-- For any positive semi-definite kernel `K : X → X → ℂ` and basepoint `α : X`, the kernel
`(x, y) ↦ K(α, α) K(x, y) - K(x, α)\overline{K(y, α)}` is positive semi-definite
(`bddCO.tex:279-281, 635`). -/
theorem IsPosSemidefKernel.diag_mul_sub_apply_mul_conj {X : Type*} {K : X → X → ℂ}
    (hK : IsPosSemidefKernel K) (α : X) :
    IsPosSemidefKernel (fun x y : X ↦
      ((K α α).re : ℂ) * K x y - K x α * starRingEnd ℂ (K y α)) := by
  let KM := PaperLib.RKHS.scalarKernelMatrix K
  have : Fact KM.PosSemidef :=
    ⟨(isPosSemidefKernel_iff_posSemidef_scalarKernelMatrix K).mp hK⟩
  let g : RKHS.OfKernel KM := RKHS.scalarKerFun (RKHS.OfKernel KM) α
  have hker : ∀ x y : X, RKHS.kernel (RKHS.OfKernel KM) x y 1 = K x y := by
    intro x y
    rw [RKHS.OfKernel.kernel_ofKernel, PaperLib.RKHS.scalarKernelMatrix_apply_one]
  have hg_eval : ∀ x : X, g x = K x α := by
    intro x
    rw [RKHS.scalarKerFun_apply, hker]
  have hg_norm : ‖g‖ ^ 2 = (K α α).re := by
    rw [RKHS.norm_scalarKerFun_sq, hker, hK.norm_diagonal_eq_re]
  refine (isPosSemidefKernel_norm_sq_mul_kernel_sub_eval g).congr fun x y ↦ ?_
  rw [hg_norm, hker x y, hg_eval x, hg_eval y]

/-- A function `ψ : X → ℂ` is a multiplier from a scalar RKHS `H₁` on `X` into a scalar RKHS
`H₂` on `X` (`ψ ∈ M(H₁, H₂)`) if `ψ · f ∈ H₂` for every `f ∈ H₁` (`bddCO.tex:224-231`). -/
def IsRKHSMultiplierBetween
    (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    (H₂ : Type*) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {X : Type*} [RKHS ℂ H₁ X ℂ] [RKHS ℂ H₂ X ℂ] (ψ : X → ℂ) : Prop :=
  ∀ f : H₁, ∃ g : H₂, ∀ x : X, g x = ψ x * f x

/-- Definitional equation for `IsRKHSMultiplierBetween`. -/
theorem isRKHSMultiplierBetween_def
    (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    (H₂ : Type*) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {X : Type*} [RKHS ℂ H₁ X ℂ] [RKHS ℂ H₂ X ℂ] (ψ : X → ℂ) :
    IsRKHSMultiplierBetween H₁ H₂ ψ =
      ∀ f : H₁, ∃ g : H₂, ∀ x : X, g x = ψ x * f x := by
  rfl

/-- Characterization of `IsRKHSMultiplierBetween`. -/
@[grind =]
theorem isRKHSMultiplierBetween_iff
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {X : Type*} [RKHS ℂ H₁ X ℂ] [RKHS ℂ H₂ X ℂ] {ψ : X → ℂ} :
    IsRKHSMultiplierBetween H₁ H₂ ψ ↔
      ∀ f : H₁, ∃ g : H₂, ∀ x : X, g x = ψ x * f x := by
  rfl

/-- `IsRKHSMultiplierBetween H H ψ` coincides with Mathlib's `RKHS.IsMultiplier H ψ`. -/
theorem isRKHSMultiplierBetween_self_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {X : Type*} [RKHS ℂ H X ℂ] {ψ : X → ℂ} :
    IsRKHSMultiplierBetween H H ψ ↔ RKHS.IsMultiplier H ψ := by
  rw [isRKHSMultiplierBetween_iff, RKHS.isMultiplier_def]

private noncomputable def rkhsMulLinearMap
    (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    (H₂ : Type*) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {X : Type*} [RKHS ℂ H₁ X ℂ] [RKHS ℂ H₂ X ℂ]
    {ψ : X → ℂ} (hψ : IsRKHSMultiplierBetween H₁ H₂ ψ) : H₁ →ₗ[ℂ] H₂ where
  toFun f := (hψ f).choose
  map_add' f₁ f₂ := RKHS.ext fun x ↦ by
    rw [(hψ (f₁ + f₂)).choose_spec x, RKHS.coe_add, Pi.add_apply, RKHS.coe_add, Pi.add_apply,
      (hψ f₁).choose_spec x, (hψ f₂).choose_spec x, mul_add]
  map_smul' c f := RKHS.ext fun x ↦ by
    rw [(hψ (c • f)).choose_spec x, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, (hψ f).choose_spec x,
      mul_left_comm]

private lemma rkhsMulLinearMap_apply
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {X : Type*} [RKHS ℂ H₁ X ℂ] [RKHS ℂ H₂ X ℂ]
    {ψ : X → ℂ} (hψ : IsRKHSMultiplierBetween H₁ H₂ ψ) (f : H₁) (x : X) :
    rkhsMulLinearMap H₁ H₂ hψ f x = ψ x * f x :=
  (hψ f).choose_spec x

private lemma isClosed_graph_rkhsMulLinearMap
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {X : Type*} [RKHS ℂ H₁ X ℂ] [RKHS ℂ H₂ X ℂ]
    {ψ : X → ℂ} (hψ : IsRKHSMultiplierBetween H₁ H₂ ψ) :
    IsClosed ((rkhsMulLinearMap H₁ H₂ hψ).graph : Set (H₁ × H₂)) := by
  have hgraph : ((rkhsMulLinearMap H₁ H₂ hψ).graph : Set (H₁ × H₂)) =
      ⋂ x : X, {p : H₁ × H₂ | RKHS.eval H₂ x p.2 = ψ x * RKHS.eval H₁ x p.1} := by
    ext ⟨f, g⟩
    rw [SetLike.mem_coe, LinearMap.mem_graph_iff]
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, RKHS.eval_apply]
    exact ⟨fun hg x ↦ by rw [hg, rkhsMulLinearMap_apply],
      fun hg ↦ RKHS.ext fun x ↦ (hg x).trans (rkhsMulLinearMap_apply hψ f x).symm⟩
  rw [hgraph]
  exact isClosed_iInter fun x ↦ isClosed_eq ((RKHS.eval H₂ x).continuous.comp continuous_snd)
    (continuous_const.mul ((RKHS.eval H₁ x).continuous.comp continuous_fst))

/-- The bounded linear multiplication operator `M_ψ : H₁ →L[ℂ] H₂` associated with a multiplier
`ψ ∈ M(H₁, H₂)` (`bddCO.tex:232-235`), constructed via the closed graph theorem. -/
noncomputable def rkhsMultiplierOp
    (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (H₂ : Type*) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {X : Type*} [RKHS ℂ H₁ X ℂ] [RKHS ℂ H₂ X ℂ]
    {ψ : X → ℂ} (hψ : IsRKHSMultiplierBetween H₁ H₂ ψ) : H₁ →L[ℂ] H₂ :=
  ContinuousLinearMap.ofIsClosedGraph (isClosed_graph_rkhsMulLinearMap hψ)

/-- Pointwise evaluation formula `(rkhsMultiplierOp H₁ H₂ hψ f) x = ψ x * f x`
(`bddCO.tex:234`). -/
@[simp, grind =]
theorem rkhsMultiplierOp_apply_eval
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {X : Type*} [RKHS ℂ H₁ X ℂ] [RKHS ℂ H₂ X ℂ]
    {ψ : X → ℂ} (hψ : IsRKHSMultiplierBetween H₁ H₂ ψ) (f : H₁) (x : X) :
    (rkhsMultiplierOp H₁ H₂ hψ f) x = ψ x * f x :=
  rkhsMulLinearMap_apply hψ f x

/-- Uniqueness characterization of `rkhsMultiplierOp H₁ H₂ hψ`. -/
theorem eq_rkhsMultiplierOp_iff
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {X : Type*} [RKHS ℂ H₁ X ℂ] [RKHS ℂ H₂ X ℂ]
    {ψ : X → ℂ} (hψ : IsRKHSMultiplierBetween H₁ H₂ ψ) (T : H₁ →L[ℂ] H₂) :
    T = rkhsMultiplierOp H₁ H₂ hψ ↔ ∀ (f : H₁) (x : X), (T f) x = ψ x * f x := by
  constructor
  · rintro rfl f x
    exact rkhsMultiplierOp_apply_eval hψ f x
  · intro hT
    ext f : 1
    refine RKHS.ext fun x ↦ ?_
    rw [hT f x, rkhsMultiplierOp_apply_eval]

/-- Adjoint action of `rkhsMultiplierOp H₁ H₂ hψ` on scalar reproducing kernel vectors:
`M_ψ^* (k₂(·, x)) = \overline{ψ(x)} k₁(·, x)`. -/
@[simp, grind =]
theorem adjoint_rkhsMultiplierOp_scalarKerFun
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {X : Type*} [RKHS ℂ H₁ X ℂ] [RKHS ℂ H₂ X ℂ]
    {ψ : X → ℂ} (hψ : IsRKHSMultiplierBetween H₁ H₂ ψ) (x : X) :
    (rkhsMultiplierOp H₁ H₂ hψ).adjoint (RKHS.scalarKerFun H₂ x) =
      starRingEnd ℂ (ψ x) • RKHS.scalarKerFun H₁ x := by
  apply RKHS.ext
  intro y
  rw [← RKHS.inner_scalarKerFun_left (H := H₁), ContinuousLinearMap.adjoint_inner_right,
    RKHS.inner_scalarKerFun_right (H := H₂), rkhsMultiplierOp_apply_eval,
    RKHS.scalarKerFun_apply, map_mul, ← Complex.star_def,
    (IsPosSemidefKernel.rkhs_kernel H₁).conj_symm y x, RKHS.coe_smul, Pi.smul_apply,
    smul_eq_mul, RKHS.scalarKerFun_apply]

/-- **Paulsen–Raghupathi Theorem 5.21 (Two-RKHS Norm-Bound Form)** (Equation (2.2),
`bddCO.tex:236-239`):
A function `ψ : X → ℂ` belongs to `M(H₁, H₂)` with `‖M_ψ‖ ≤ M` (for `0 ≤ M`) if and only if
`(x, y) ↦ M^2 k₂(x, y) - ψ(x) k₁(x, y) \overline{ψ(y)}` is a positive semi-definite kernel. -/
theorem isRKHSMultiplierBetween_and_norm_le_iff_isPosSemidefKernel
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {X : Type*} [RKHS ℂ H₁ X ℂ] [RKHS ℂ H₂ X ℂ] (ψ : X → ℂ) {M : ℝ} (hM : 0 ≤ M) :
    (∃ hψ : IsRKHSMultiplierBetween H₁ H₂ ψ, ‖rkhsMultiplierOp H₁ H₂ hψ‖ ≤ M) ↔
      IsPosSemidefKernel (fun x y : X ↦
        (M ^ 2 : ℂ) * RKHS.kernel H₂ x y 1 -
          ψ x * RKHS.kernel H₁ x y 1 * starRingEnd ℂ (ψ y)) := by
  let T_ker : X → H₁ := fun x ↦ starRingEnd ℂ (ψ x) • RKHS.scalarKerFun H₁ x
  have hinner : ∀ x y : X,
      (M ^ 2 : ℂ) * RKHS.kernel H₂ x y 1 - ⟪T_ker x, T_ker y⟫_ℂ =
        (M ^ 2 : ℂ) * RKHS.kernel H₂ x y 1 -
          ψ x * RKHS.kernel H₁ x y 1 * starRingEnd ℂ (ψ y) := by
    intro x y
    simp only [T_ker, inner_smul_left, inner_smul_right, starRingEnd_self_apply,
      RKHS.inner_scalarKerFun_left, RKHS.scalarKerFun_apply]
    ring
  rw [isPosSemidefKernel_congr fun x y ↦ (hinner x y).symm,
    ← exists_clm_apply_scalarKerFun_eq_and_norm_le_iff T_ker hM]
  constructor
  · rintro ⟨hψ, hnorm⟩
    refine ⟨(rkhsMultiplierOp H₁ H₂ hψ).adjoint, fun x ↦ ?_, ?_⟩
    · exact adjoint_rkhsMultiplierOp_scalarKerFun hψ x
    · rwa [ContinuousLinearMap.adjoint.norm_map]
  · rintro ⟨A, hA, hnorm⟩
    have hmul : ∀ (f : H₁) (x : X), (A.adjoint f) x = ψ x * f x := by
      intro f x
      rw [← RKHS.inner_scalarKerFun_left, ContinuousLinearMap.adjoint_inner_right, hA x]
      simp [T_ker, inner_smul_left]
    have hψ : IsRKHSMultiplierBetween H₁ H₂ ψ := fun f ↦ ⟨A.adjoint f, hmul f⟩
    have hop : rkhsMultiplierOp H₁ H₂ hψ = A.adjoint :=
      ((eq_rkhsMultiplierOp_iff hψ A.adjoint).mpr hmul).symm
    refine ⟨hψ, ?_⟩
    rw [hop, ContinuousLinearMap.adjoint.norm_map]
    exact hnorm

/-- **Paulsen–Raghupathi Theorem 5.21 (Two-RKHS Characterization)** (Equation (2.2),
`bddCO.tex:236-239`):
A function `ψ : X → ℂ` belongs to `M(H₁, H₂)` if and only if there exists `c ≥ 0` such that
`(x, y) ↦ c^2 k₂(x, y) - ψ(x) k₁(x, y) \overline{ψ(y)}` is positive semi-definite. -/
theorem isRKHSMultiplierBetween_iff_exists_isPosSemidefKernel
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {X : Type*} [RKHS ℂ H₁ X ℂ] [RKHS ℂ H₂ X ℂ] (ψ : X → ℂ) :
    IsRKHSMultiplierBetween H₁ H₂ ψ ↔
      ∃ c : ℝ, 0 ≤ c ∧ IsPosSemidefKernel (fun x y : X ↦
        (c ^ 2 : ℂ) * RKHS.kernel H₂ x y 1 -
          ψ x * RKHS.kernel H₁ x y 1 * starRingEnd ℂ (ψ y)) := by
  constructor
  · intro hψ
    refine ⟨‖rkhsMultiplierOp H₁ H₂ hψ‖, norm_nonneg _, ?_⟩
    exact (isRKHSMultiplierBetween_and_norm_le_iff_isPosSemidefKernel ψ (norm_nonneg _)).mp
      ⟨hψ, le_rfl⟩
  · rintro ⟨c, hc, hpos⟩
    exact ((isRKHSMultiplierBetween_and_norm_le_iff_isPosSemidefKernel ψ hc).mpr hpos).1

/-- **Paulsen–Raghupathi Theorem 5.21 (Two-RKHS Norm Formula)** (Equation (2.3),
`bddCO.tex:240-243`):
For any multiplier `ψ ∈ M(H₁, H₂)`, the operator norm `‖M_ψ‖` equals the infimum of `c ≥ 0` such
that `(x, y) ↦ c^2 k₂(x, y) - ψ(x) k₁(x, y) \overline{ψ(y)}` is positive semi-definite. -/
theorem norm_rkhsMultiplierOp_eq_sInf
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {X : Type*} [RKHS ℂ H₁ X ℂ] [RKHS ℂ H₂ X ℂ]
    {ψ : X → ℂ} (hψ : IsRKHSMultiplierBetween H₁ H₂ ψ) :
    ‖rkhsMultiplierOp H₁ H₂ hψ‖ =
      sInf {c : ℝ | 0 ≤ c ∧ IsPosSemidefKernel (fun x y : X ↦
        (c ^ 2 : ℂ) * RKHS.kernel H₂ x y 1 -
          ψ x * RKHS.kernel H₁ x y 1 * starRingEnd ℂ (ψ y))} := by
  have hset : {c : ℝ | 0 ≤ c ∧ IsPosSemidefKernel (fun x y : X ↦
      (c ^ 2 : ℂ) * RKHS.kernel H₂ x y 1 -
        ψ x * RKHS.kernel H₁ x y 1 * starRingEnd ℂ (ψ y))} =
      Set.Ici ‖rkhsMultiplierOp H₁ H₂ hψ‖ := by
    ext c
    rw [Set.mem_Ici]
    change (0 ≤ c ∧ _) ↔ _
    constructor
    · rintro ⟨hc, hpos⟩
      obtain ⟨hψ', hle⟩ :=
        (isRKHSMultiplierBetween_and_norm_le_iff_isPosSemidefKernel ψ hc).mpr hpos
      have heq : rkhsMultiplierOp H₁ H₂ hψ' = rkhsMultiplierOp H₁ H₂ hψ :=
        (eq_rkhsMultiplierOp_iff hψ _).mpr (rkhsMultiplierOp_apply_eval hψ')
      rwa [heq] at hle
    · intro hle
      have hc : 0 ≤ c := (norm_nonneg _).trans hle
      exact ⟨hc,
        (isRKHSMultiplierBetween_and_norm_le_iff_isPosSemidefKernel ψ hc).mp ⟨hψ, hle⟩⟩
  rw [hset, csInf_Ici]

/-- **Paulsen–Raghupathi Theorem 5.21 (Single-RKHS Specialization)** (Equation (2.2),
`bddCO.tex:236-239`):
A function `ψ : X → ℂ` is a multiplier of a scalar RKHS `H` with operator norm
`‖RKHS.multiplierOp H hψ‖ ≤ M` (for `0 ≤ M`) if and only if
`(x, y) ↦ (M^2 - ψ(x)\overline{ψ(y)}) k(x, y)` is a positive semi-definite kernel. -/
theorem isMultiplier_and_norm_le_iff_isPosSemidefKernel
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : Type*} [RKHS ℂ H X ℂ] (ψ : X → ℂ) {M : ℝ} (hM : 0 ≤ M) :
    (∃ hψ : RKHS.IsMultiplier H ψ, ‖RKHS.multiplierOp H hψ‖ ≤ M) ↔
      IsPosSemidefKernel (fun x y : X ↦
        ((M ^ 2 : ℂ) - ψ x * starRingEnd ℂ (ψ y)) * RKHS.kernel H x y 1) := by
  let T_ker : X → H := fun x ↦ starRingEnd ℂ (ψ x) • RKHS.scalarKerFun H x
  have hinner : ∀ x y : X,
      (M ^ 2 : ℂ) * RKHS.kernel H x y 1 - ⟪T_ker x, T_ker y⟫_ℂ =
        ((M ^ 2 : ℂ) - ψ x * starRingEnd ℂ (ψ y)) * RKHS.kernel H x y 1 := by
    intro x y
    simp only [T_ker, inner_smul_left, inner_smul_right, starRingEnd_self_apply,
      RKHS.inner_scalarKerFun_left, RKHS.scalarKerFun_apply]
    ring
  rw [isPosSemidefKernel_congr fun x y ↦ (hinner x y).symm,
    ← exists_clm_apply_scalarKerFun_eq_and_norm_le_iff T_ker hM]
  constructor
  · rintro ⟨hψ, hnorm⟩
    refine ⟨(RKHS.multiplierOp H hψ).adjoint, fun x ↦ ?_, ?_⟩
    · simpa only [RKHS.scalarKerFun_def, T_ker] using RKHS.adjoint_multiplierOp_kerFun hψ x
    · rwa [ContinuousLinearMap.adjoint.norm_map]
  · rintro ⟨A, hA, hnorm⟩
    have hmul : ∀ (h : H) (x : X), (A.adjoint h) x = ψ x * h x := by
      intro h x
      rw [← RKHS.inner_scalarKerFun_left, ContinuousLinearMap.adjoint_inner_right, hA x]
      simp [T_ker, inner_smul_left]
    have hψ : RKHS.IsMultiplier H ψ :=
      (RKHS.isMultiplier_def H ψ).mpr fun h ↦ ⟨A.adjoint h, hmul h⟩
    have hop : RKHS.multiplierOp H hψ = A.adjoint := by
      ext h : 1
      refine RKHS.ext fun x ↦ ?_
      rw [RKHS.multiplierOp_apply_eval, hmul h x]
    refine ⟨hψ, ?_⟩
    rw [hop, ContinuousLinearMap.adjoint.norm_map]
    exact hnorm

/-- **Paulsen–Raghupathi Theorem 5.21 Norm Formula** (Equation (2.3),
`bddCO.tex:241-243`):
For any multiplier `ψ` of a scalar RKHS `H`, the operator norm `‖RKHS.multiplierOp H hψ‖` is the
infimum of `c ≥ 0` such that `(x, y) ↦ (c^2 - ψ(x)\overline{ψ(y)}) k(x, y)` is positive
semi-definite. -/
theorem norm_multiplierOp_eq_sInf
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : Type*} [RKHS ℂ H X ℂ] {ψ : X → ℂ} (hψ : RKHS.IsMultiplier H ψ) :
    ‖RKHS.multiplierOp H hψ‖ =
      sInf {c : ℝ | 0 ≤ c ∧ IsPosSemidefKernel (fun x y : X ↦
        ((c ^ 2 : ℂ) - ψ x * starRingEnd ℂ (ψ y)) * RKHS.kernel H x y 1)} := by
  have hset : {c : ℝ | 0 ≤ c ∧ IsPosSemidefKernel (fun x y : X ↦
      ((c ^ 2 : ℂ) - ψ x * starRingEnd ℂ (ψ y)) * RKHS.kernel H x y 1)} =
      Set.Ici ‖RKHS.multiplierOp H hψ‖ := by
    ext c
    rw [Set.mem_Ici]
    change (0 ≤ c ∧ _) ↔ _
    constructor
    · rintro ⟨hc, hpos⟩
      obtain ⟨_, hle⟩ := (isMultiplier_and_norm_le_iff_isPosSemidefKernel ψ hc).mpr hpos
      exact hle
    · intro hle
      have hc : 0 ≤ c := (norm_nonneg _).trans hle
      exact ⟨hc, (isMultiplier_and_norm_le_iff_isPosSemidefKernel ψ hc).mp ⟨hψ, hle⟩⟩
  rw [hset, csInf_Ici]

/-! ### Section 3: Composition Operators on Scalar RKHSs & Section 4 Theorem 4.1 -/

/-- A map `φ : X₂ → X₁` induces a bounded composition operator `C_φ : H₁ →L[ℂ] H₂` between
scalar RKHSs `H₁` on `X₁` and `H₂` on `X₂` if there exists a bounded linear operator
`T : H₁ →L[ℂ] H₂` satisfying `(T f)(x) = f(φ(x))` for all `f : H₁` and `x : X₂`
(`bddCO.tex:607-611`). -/
def IsRKHSCompositionBounded
    (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    (H₂ : Type*) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {X₁ X₂ : Type*} [RKHS ℂ H₁ X₁ ℂ] [RKHS ℂ H₂ X₂ ℂ] (φ : X₂ → X₁) : Prop :=
  ∃ T : H₁ →L[ℂ] H₂, ∀ (f : H₁) (x : X₂), (T f) x = f (φ x)

/-- Definitional equation for `IsRKHSCompositionBounded`. -/
theorem isRKHSCompositionBounded_def
    (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    (H₂ : Type*) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {X₁ X₂ : Type*} [RKHS ℂ H₁ X₁ ℂ] [RKHS ℂ H₂ X₂ ℂ] (φ : X₂ → X₁) :
    IsRKHSCompositionBounded H₁ H₂ φ =
      ∃ T : H₁ →L[ℂ] H₂, ∀ (f : H₁) (x : X₂), (T f) x = f (φ x) := by
  rfl

/-- Characterization of `IsRKHSCompositionBounded`. -/
@[grind =]
theorem isRKHSCompositionBounded_iff
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {X₁ X₂ : Type*} [RKHS ℂ H₁ X₁ ℂ] [RKHS ℂ H₂ X₂ ℂ] {φ : X₂ → X₁} :
    IsRKHSCompositionBounded H₁ H₂ φ ↔
      ∃ T : H₁ →L[ℂ] H₂, ∀ (f : H₁) (x : X₂), (T f) x = f (φ x) := by
  rfl

/-- The bounded composition operator `C_φ : H₁ →L[ℂ] H₂` between scalar RKHSs `H₁` and `H₂`
associated with `hφ : IsRKHSCompositionBounded H₁ H₂ φ` (`bddCO.tex:608-610`). -/
noncomputable def rkhsCompositionOp
    (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    (H₂ : Type*) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {X₁ X₂ : Type*} [RKHS ℂ H₁ X₁ ℂ] [RKHS ℂ H₂ X₂ ℂ]
    {φ : X₂ → X₁} (hφ : IsRKHSCompositionBounded H₁ H₂ φ) : H₁ →L[ℂ] H₂ :=
  hφ.choose

/-- Pointwise evaluation formula `(rkhsCompositionOp H₁ H₂ hφ f) x = f (φ x)`. -/
@[simp, grind =]
theorem rkhsCompositionOp_apply_eval
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {X₁ X₂ : Type*} [RKHS ℂ H₁ X₁ ℂ] [RKHS ℂ H₂ X₂ ℂ]
    {φ : X₂ → X₁} (hφ : IsRKHSCompositionBounded H₁ H₂ φ) (f : H₁) (x : X₂) :
    (rkhsCompositionOp H₁ H₂ hφ f) x = f (φ x) :=
  hφ.choose_spec f x

/-- Uniqueness characterization of `rkhsCompositionOp H₁ H₂ hφ`. -/
theorem eq_rkhsCompositionOp_iff
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {X₁ X₂ : Type*} [RKHS ℂ H₁ X₁ ℂ] [RKHS ℂ H₂ X₂ ℂ]
    {φ : X₂ → X₁} (hφ : IsRKHSCompositionBounded H₁ H₂ φ) (T : H₁ →L[ℂ] H₂) :
    T = rkhsCompositionOp H₁ H₂ hφ ↔ ∀ (f : H₁) (x : X₂), (T f) x = f (φ x) := by
  constructor
  · rintro rfl f x
    exact rkhsCompositionOp_apply_eval hφ f x
  · intro hT
    ext f : 1
    refine RKHS.ext fun x ↦ ?_
    rw [hT f x, rkhsCompositionOp_apply_eval]

/-- The adjoint of `rkhsCompositionOp H₁ H₂ hφ` maps the reproducing kernel vector at `x : X₂` to
the reproducing kernel vector at `φ x : X₁`. -/
@[simp, grind =]
theorem adjoint_rkhsCompositionOp_scalarKerFun
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {X₁ X₂ : Type*} [RKHS ℂ H₁ X₁ ℂ] [RKHS ℂ H₂ X₂ ℂ]
    {φ : X₂ → X₁} (hφ : IsRKHSCompositionBounded H₁ H₂ φ) (x : X₂) :
    (rkhsCompositionOp H₁ H₂ hφ).adjoint (RKHS.scalarKerFun H₂ x) =
      RKHS.scalarKerFun H₁ (φ x) := by
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, RKHS.inner_scalarKerFun_left,
    RKHS.inner_scalarKerFun_left, rkhsCompositionOp_apply_eval]

/-- **Paulsen–Raghupathi Theorem 5.10** (Equation (4.1), `bddCO.tex:611-615`):
The composition operator `C_φ` from `H₁` to `H₂` is bounded with operator norm `‖C_φ‖ ≤ M`
(for `0 ≤ M`) if and only if `(x, y) ↦ M^2 * k₂(x, y) - k₁(φ(x), φ(y))` is a positive
semi-definite kernel on `X₂`. -/
theorem isRKHSCompositionBounded_and_norm_le_iff_isPosSemidefKernel
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {X₁ X₂ : Type*} [RKHS ℂ H₁ X₁ ℂ] [RKHS ℂ H₂ X₂ ℂ]
    (φ : X₂ → X₁) {M : ℝ} (hM : 0 ≤ M) :
    (∃ hφ : IsRKHSCompositionBounded H₁ H₂ φ, ‖rkhsCompositionOp H₁ H₂ hφ‖ ≤ M) ↔
      IsPosSemidefKernel (fun x y : X₂ ↦
        (M ^ 2 : ℂ) * RKHS.kernel H₂ x y 1 - RKHS.kernel H₁ (φ x) (φ y) 1) := by
  let T_ker : X₂ → H₁ := fun x ↦ RKHS.scalarKerFun H₁ (φ x)
  have hinner : ∀ x y : X₂, ⟪T_ker x, T_ker y⟫_ℂ = RKHS.kernel H₁ (φ x) (φ y) 1 := by
    intro x y
    dsimp [T_ker]
    rw [RKHS.inner_scalarKerFun_left, RKHS.scalarKerFun_apply]
  rw [isPosSemidefKernel_congr fun x y ↦ by rw [← hinner x y],
    ← exists_clm_apply_scalarKerFun_eq_and_norm_le_iff (H₁ := H₂) (H₂ := H₁) T_ker hM]
  constructor
  · rintro ⟨hφ, hnorm⟩
    refine ⟨(rkhsCompositionOp H₁ H₂ hφ).adjoint, fun x ↦ ?_, ?_⟩
    · exact adjoint_rkhsCompositionOp_scalarKerFun hφ x
    · rwa [ContinuousLinearMap.adjoint.norm_map]
  · rintro ⟨A, hA, hnorm⟩
    have hcomp : ∀ (f : H₁) (x : X₂), (A.adjoint f) x = f (φ x) := by
      intro f x
      rw [← RKHS.inner_scalarKerFun_left, ContinuousLinearMap.adjoint_inner_right, hA x]
      simp [T_ker]
    have hφ : IsRKHSCompositionBounded H₁ H₂ φ := ⟨A.adjoint, hcomp⟩
    have hop : rkhsCompositionOp H₁ H₂ hφ = A.adjoint :=
      ((eq_rkhsCompositionOp_iff hφ A.adjoint).mpr hcomp).symm
    refine ⟨hφ, ?_⟩
    rw [hop, ContinuousLinearMap.adjoint.norm_map]
    exact hnorm

/-- **Paulsen–Raghupathi Theorem 5.10 Norm Formula** (Equation (4.1),
`bddCO.tex:615`):
For any bounded composition operator `C_φ : H₁ →L[ℂ] H₂`, its operator norm is the infimum of
`c ≥ 0` such that `(x, y) ↦ c^2 * k₂(x, y) - k₁(φ(x), φ(y))` is positive semi-definite. -/
theorem norm_rkhsCompositionOp_eq_sInf
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {X₁ X₂ : Type*} [RKHS ℂ H₁ X₁ ℂ] [RKHS ℂ H₂ X₂ ℂ]
    {φ : X₂ → X₁} (hφ : IsRKHSCompositionBounded H₁ H₂ φ) :
    ‖rkhsCompositionOp H₁ H₂ hφ‖ =
      sInf {c : ℝ | 0 ≤ c ∧ IsPosSemidefKernel (fun x y : X₂ ↦
        (c ^ 2 : ℂ) * RKHS.kernel H₂ x y 1 - RKHS.kernel H₁ (φ x) (φ y) 1)} := by
  have hset : {c : ℝ | 0 ≤ c ∧ IsPosSemidefKernel (fun x y : X₂ ↦
      (c ^ 2 : ℂ) * RKHS.kernel H₂ x y 1 - RKHS.kernel H₁ (φ x) (φ y) 1)} =
      Set.Ici ‖rkhsCompositionOp H₁ H₂ hφ‖ := by
    ext c
    rw [Set.mem_Ici]
    change (0 ≤ c ∧ _) ↔ _
    constructor
    · rintro ⟨hc, hpos⟩
      obtain ⟨_, hle⟩ := (isRKHSCompositionBounded_and_norm_le_iff_isPosSemidefKernel φ hc).mpr hpos
      exact hle
    · intro hle
      have hc : 0 ≤ c := (norm_nonneg _).trans hle
      exact ⟨hc, (isRKHSCompositionBounded_and_norm_le_iff_isPosSemidefKernel φ hc).mp ⟨hφ, hle⟩⟩
  rw [hset, csInf_Ici]

/-- The quotient kernel `k(x, y) = k₂(x, y) / k₁(φ(x), φ(y))` of Section 4, Theorem 4.1
(`bddCO.tex:621`). -/
noncomputable def rkhsQuotientKernel
    (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (H₂ : Type*) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {X₁ X₂ : Type*} [RKHS ℂ H₁ X₁ ℂ] [RKHS ℂ H₂ X₂ ℂ] (φ : X₂ → X₁) (x y : X₂) : ℂ :=
  RKHS.kernel H₂ x y 1 / RKHS.kernel H₁ (φ x) (φ y) 1

/-- Definitional equation for `rkhsQuotientKernel`. -/
theorem rkhsQuotientKernel_def
    (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (H₂ : Type*) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {X₁ X₂ : Type*} [RKHS ℂ H₁ X₁ ℂ] [RKHS ℂ H₂ X₂ ℂ] (φ : X₂ → X₁) (x y : X₂) :
    rkhsQuotientKernel H₁ H₂ φ x y =
      RKHS.kernel H₂ x y 1 / RKHS.kernel H₁ (φ x) (φ y) 1 := by
  rfl

/-- Evaluation of `rkhsQuotientKernel`. -/
@[simp, grind =]
theorem rkhsQuotientKernel_apply
    (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (H₂ : Type*) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {X₁ X₂ : Type*} [RKHS ℂ H₁ X₁ ℂ] [RKHS ℂ H₂ X₂ ℂ] (φ : X₂ → X₁) (x y : X₂) :
    rkhsQuotientKernel H₁ H₂ φ x y =
      RKHS.kernel H₂ x y 1 / RKHS.kernel H₁ (φ x) (φ y) 1 := by
  rfl

/-- Equation (4.2) (`bddCO.tex:638-640`):
If `k = rkhsQuotientKernel H₁ H₂ φ` is a positive semi-definite kernel with `k₁(φ(x), φ(y)) ≠ 0`
and `k(x, α) ≠ 0`, then
`k(α, α) k₂(x, y) / (k(x, α)\overline{k(y, α)}) - k₁(φ(x), φ(y))` is a positive semi-definite
kernel. -/
theorem isPosSemidefKernel_quotientKernel_eq_E2
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {X₁ X₂ : Type*} [RKHS ℂ H₁ X₁ ℂ] [RKHS ℂ H₂ X₂ ℂ]
    (φ : X₂ → X₁) (α : X₂)
    (hk_pos : IsPosSemidefKernel (rkhsQuotientKernel H₁ H₂ φ))
    (hk₁_ne : ∀ x y : X₂, RKHS.kernel H₁ (φ x) (φ y) 1 ≠ 0)
    (hkα_ne : ∀ x : X₂, rkhsQuotientKernel H₁ H₂ φ x α ≠ 0) :
    IsPosSemidefKernel (fun x y : X₂ ↦
      ((rkhsQuotientKernel H₁ H₂ φ α α).re : ℂ) *
        (rkhsQuotientKernel H₁ H₂ φ x α)⁻¹ *
        starRingEnd ℂ ((rkhsQuotientKernel H₁ H₂ φ y α)⁻¹) *
        RKHS.kernel H₂ x y 1 -
      RKHS.kernel H₁ (φ x) (φ y) 1) := by
  have h1 := hk_pos.diag_mul_sub_apply_mul_conj α
  have h2 := h1.mul ((IsPosSemidefKernel.rkhs_kernel H₁).pullback φ)
  have h3 := h2.conj_rescaling (fun x : X₂ ↦ (rkhsQuotientKernel H₁ H₂ φ x α)⁻¹)
  refine h3.congr fun x y ↦ ?_
  have hk1 : RKHS.kernel H₁ (φ x) (φ y) 1 ≠ 0 := hk₁_ne x y
  have hkx : rkhsQuotientKernel H₁ H₂ φ x α ≠ 0 := hkα_ne x
  have hky : starRingEnd ℂ (rkhsQuotientKernel H₁ H₂ φ y α) ≠ 0 :=
    star_ne_zero.mpr (hkα_ne y)
  have hdiv : rkhsQuotientKernel H₁ H₂ φ x y * RKHS.kernel H₁ (φ x) (φ y) 1 =
      RKHS.kernel H₂ x y 1 :=
    div_mul_cancel₀ _ hk1
  calc (rkhsQuotientKernel H₁ H₂ φ x α)⁻¹ *
        starRingEnd ℂ ((rkhsQuotientKernel H₁ H₂ φ y α)⁻¹) *
        ((((rkhsQuotientKernel H₁ H₂ φ α α).re : ℂ) * rkhsQuotientKernel H₁ H₂ φ x y -
          rkhsQuotientKernel H₁ H₂ φ x α *
            starRingEnd ℂ (rkhsQuotientKernel H₁ H₂ φ y α)) *
          RKHS.kernel H₁ (φ x) (φ y) 1)
      = ((rkhsQuotientKernel H₁ H₂ φ α α).re : ℂ) *
          (rkhsQuotientKernel H₁ H₂ φ x α)⁻¹ *
          starRingEnd ℂ ((rkhsQuotientKernel H₁ H₂ φ y α)⁻¹) *
          (rkhsQuotientKernel H₁ H₂ φ x y * RKHS.kernel H₁ (φ x) (φ y) 1) -
        ((rkhsQuotientKernel H₁ H₂ φ x α)⁻¹ * rkhsQuotientKernel H₁ H₂ φ x α) *
          ((starRingEnd ℂ (rkhsQuotientKernel H₁ H₂ φ y α))⁻¹ *
            starRingEnd ℂ (rkhsQuotientKernel H₁ H₂ φ y α)) *
          RKHS.kernel H₁ (φ x) (φ y) 1 := by
        rw [map_inv₀]
        ring
    _ = ((rkhsQuotientKernel H₁ H₂ φ α α).re : ℂ) *
          (rkhsQuotientKernel H₁ H₂ φ x α)⁻¹ *
          starRingEnd ℂ ((rkhsQuotientKernel H₁ H₂ φ y α)⁻¹) *
          RKHS.kernel H₂ x y 1 -
        RKHS.kernel H₁ (φ x) (φ y) 1 := by
        rw [hdiv, inv_mul_cancel₀ hkx, inv_mul_cancel₀ hky, one_mul, one_mul]

/-- Equation (4.3) (`bddCO.tex:642-644`):
If `x ↦ (k(x, α))⁻¹` is a multiplier of `H₂`, then
`‖M_{1/k(·, α)}‖^2 k₂(x, y) - k₂(x, y) / (k(x, α)\overline{k(y, α)})` is a positive
semi-definite kernel. -/
theorem isPosSemidefKernel_quotientKernel_eq_E3
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {X₁ X₂ : Type*} [RKHS ℂ H₁ X₁ ℂ] [RKHS ℂ H₂ X₂ ℂ]
    (φ : X₂ → X₁) (α : X₂)
    (hmult : RKHS.IsMultiplier H₂ (fun x : X₂ ↦ (rkhsQuotientKernel H₁ H₂ φ x α)⁻¹)) :
    IsPosSemidefKernel (fun x y : X₂ ↦
      ((‖RKHS.multiplierOp H₂ hmult‖ ^ 2 : ℂ) -
        (rkhsQuotientKernel H₁ H₂ φ x α)⁻¹ *
          starRingEnd ℂ ((rkhsQuotientKernel H₁ H₂ φ y α)⁻¹)) *
        RKHS.kernel H₂ x y 1) :=
  (isMultiplier_and_norm_le_iff_isPosSemidefKernel
    (fun x : X₂ ↦ (rkhsQuotientKernel H₁ H₂ φ x α)⁻¹) (norm_nonneg _)).mp ⟨hmult, le_rfl⟩

/-- **Theorem 4.1** (`bddCO.tex:618-654`):
Let `H₁` and `H₂` be scalar RKHSs on `X₁` and `X₂` with kernels `k₁` and `k₂`, and let
`φ : X₂ → X₁`. If the quotient kernel `k(x, y) = k₂(x, y) / k₁(φ(x), φ(y))` is positive
semi-definite and `1 / k(·, α)` is a multiplier of `H₂` for some `α ∈ X₂` (with nonvanishing
denominators), then `C_φ : H₁ →L[ℂ] H₂` is bounded and
`‖C_φ‖ ≤ √(k(α, α)) * ‖M_{1 / k(·, α)}‖`. -/
theorem rkhsCompositionOp_bounded_and_norm_le_of_quotientKernel
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {X₁ X₂ : Type*} [RKHS ℂ H₁ X₁ ℂ] [RKHS ℂ H₂ X₂ ℂ]
    (φ : X₂ → X₁) (α : X₂)
    (hk_pos : IsPosSemidefKernel (rkhsQuotientKernel H₁ H₂ φ))
    (hk₁_ne : ∀ x y : X₂, RKHS.kernel H₁ (φ x) (φ y) 1 ≠ 0)
    (hkα_ne : ∀ x : X₂, rkhsQuotientKernel H₁ H₂ φ x α ≠ 0)
    (hmult : RKHS.IsMultiplier H₂ (fun x : X₂ ↦ (rkhsQuotientKernel H₁ H₂ φ x α)⁻¹)) :
    ∃ hφ : IsRKHSCompositionBounded H₁ H₂ φ,
      ‖rkhsCompositionOp H₁ H₂ hφ‖ ≤
        Real.sqrt (rkhsQuotientKernel H₁ H₂ φ α α).re * ‖RKHS.multiplierOp H₂ hmult‖ := by
  let c : ℝ := Real.sqrt (rkhsQuotientKernel H₁ H₂ φ α α).re * ‖RKHS.multiplierOp H₂ hmult‖
  have hdiag : 0 ≤ (rkhsQuotientKernel H₁ H₂ φ α α).re := hk_pos.diagonal_re_nonneg α
  have hc : 0 ≤ c := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hc_sq : (c ^ 2 : ℂ) =
      ((rkhsQuotientKernel H₁ H₂ φ α α).re : ℂ) * (‖RKHS.multiplierOp H₂ hmult‖ ^ 2 : ℂ) := by
    have hreal : c ^ 2 =
        (rkhsQuotientKernel H₁ H₂ φ α α).re * ‖RKHS.multiplierOp H₂ hmult‖ ^ 2 := by
      dsimp only [c]
      rw [mul_pow, Real.sq_sqrt hdiag]
    exact_mod_cast hreal
  have hE2 := isPosSemidefKernel_quotientKernel_eq_E2 φ α hk_pos hk₁_ne hkα_ne
  have hE3 := (isPosSemidefKernel_quotientKernel_eq_E3 (H₁ := H₁) φ α hmult).smul hdiag
  refine (isRKHSCompositionBounded_and_norm_le_iff_isPosSemidefKernel φ hc).mpr ?_
  refine (hE3.add hE2).congr fun x y ↦ ?_
  rw [hc_sq]
  ring

/-! ### Section 4: Multipliers, de Branges–Rovnyak Kernel, and Theorem 2.1 on $H^2(\mathbb{D})$ -/

/-- Every bounded holomorphic function `ψ ∈ H^∞(𝔻)` defines a multiplier of `TauCeti.HardySpace`
viewed as a scalar RKHS on `Metric.ball (0 : ℂ) 1` (`bddCO.tex:244`). -/
theorem isMultiplier_hardySpace_of_isBoundedHolomorphicOn
    {ψ : ℂ → ℂ} (hψ : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) ψ) :
    RKHS.IsMultiplier TauCeti.HardySpace (fun z : ball (0 : ℂ) 1 ↦ ψ (z : ℂ)) := by
  rw [RKHS.isMultiplier_def]
  intro f
  refine ⟨PaperLib.HardySpace.analyticToeplitz ψ hψ f, fun z ↦ ?_⟩
  rw [TauCeti.HardySpace.coe_apply_ball, TauCeti.HardySpace.coe_apply_ball,
    PaperLib.HardySpace.diskFunction_analyticToeplitz hψ f z.2]

/-- The RKHS multiplication operator `RKHS.multiplierOp TauCeti.HardySpace` associated with
`ψ ∈ H^∞(𝔻)` coincides with the analytic Toeplitz operator
`PaperLib.HardySpace.analyticToeplitz ψ hψ` (`bddCO.tex:245`). -/
theorem multiplierOp_hardySpace_eq_analyticToeplitz
    {ψ : ℂ → ℂ} (hψ : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) ψ) :
    RKHS.multiplierOp TauCeti.HardySpace
      (isMultiplier_hardySpace_of_isBoundedHolomorphicOn hψ) =
      PaperLib.HardySpace.analyticToeplitz ψ hψ := by
  ext f : 1
  refine RKHS.ext fun z ↦ ?_
  rw [RKHS.multiplierOp_apply_eval, TauCeti.HardySpace.coe_apply_ball,
    TauCeti.HardySpace.coe_apply_ball,
    PaperLib.HardySpace.diskFunction_analyticToeplitz hψ f z.2]

/-- The operator norm of the RKHS multiplication operator on `TauCeti.HardySpace` for
`ψ ∈ H^∞(𝔻)` equals `discSupNorm ψ` (`bddCO.tex:246`). -/
theorem norm_multiplierOp_hardySpace_eq_discSupNorm
    {ψ : ℂ → ℂ} (hψ : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) ψ) :
    ‖RKHS.multiplierOp TauCeti.HardySpace
      (isMultiplier_hardySpace_of_isBoundedHolomorphicOn hψ)‖ = discSupNorm ψ := by
  rw [multiplierOp_hardySpace_eq_analyticToeplitz hψ,
    PaperLib.HardySpace.norm_analyticToeplitz_eq hψ, discSupNorm_def]

/-- The Szegő kernel `szegoKernel` on `Metric.ball (0 : ℂ) 1` is positive semi-definite
(`bddCO.tex:206-209`). -/
theorem isPosSemidefKernel_szegoKernel :
    IsPosSemidefKernel szegoKernel :=
  (IsPosSemidefKernel.rkhs_kernel TauCeti.HardySpace).congr fun z w ↦
    (szegoKernel_eq_hardy_kernel z w).symm

/-- For every `ψ ∈ H^∞(𝔻)` with `‖ψ‖_∞ ≤ 1`, the de Branges–Rovnyak kernel
`k_ψ(z, w) = (1 - ψ(z)\overline{ψ(w)}) / (1 - z\bar{w})` is a positive semi-definite kernel on `𝔻`
(`bddCO.tex:244-259`). -/
theorem isPosSemidefKernel_deBrangesRovnyakKernel_of_isBoundedHolomorphicOn
    {ψ : ℂ → ℂ} (hψ : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) ψ)
    (hnorm : discSupNorm ψ ≤ 1) :
    IsPosSemidefKernel (deBrangesRovnyakKernel ψ) := by
  have hle : ‖RKHS.multiplierOp TauCeti.HardySpace
      (isMultiplier_hardySpace_of_isBoundedHolomorphicOn hψ)‖ ≤ 1 := by
    rwa [norm_multiplierOp_hardySpace_eq_discSupNorm]
  have hpos := (isMultiplier_and_norm_le_iff_isPosSemidefKernel
    (H := TauCeti.HardySpace) (fun z : ball (0 : ℂ) 1 ↦ ψ (z : ℂ)) zero_le_one).mp
    ⟨isMultiplier_hardySpace_of_isBoundedHolomorphicOn hψ, hle⟩
  refine hpos.congr fun z w ↦ ?_
  rw [deBrangesRovnyakKernel_eq_mul_szegoKernel, szegoKernel_eq_hardy_kernel]
  push_cast
  ring

/-- For every analytic self-map `φ` of `𝔻`, the de Branges–Rovnyak kernel
`deBrangesRovnyakKernel φ` is positive semi-definite on `𝔻` (`bddCO.tex:271-275`). -/
theorem isPosSemidefKernel_deBrangesRovnyakKernel {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    IsPosSemidefKernel (deBrangesRovnyakKernel φ) :=
  isPosSemidefKernel_deBrangesRovnyakKernel_of_isBoundedHolomorphicOn
    hφ.isBoundedHolomorphicOn hφ.discSupNorm_le_one

/-- For a self-map `φ` of `𝔻`, the quotient kernel `rkhsQuotientKernel` on `TauCeti.HardySpace`
coincides with the de Branges–Rovnyak kernel `deBrangesRovnyakKernel φ`. -/
theorem rkhsQuotientKernel_hardySpace_eq_deBrangesRovnyakKernel
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (z w : ball (0 : ℂ) 1) :
    rkhsQuotientKernel TauCeti.HardySpace TauCeti.HardySpace
      (hφ.mapsTo.restrict φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) z w =
      deBrangesRovnyakKernel φ z w := by
  rw [rkhsQuotientKernel_apply, ← szegoKernel_eq_hardy_kernel, ← szegoKernel_eq_hardy_kernel,
    szegoKernel_apply, szegoKernel_apply, deBrangesRovnyakKernel_apply, inv_div_inv]
  rfl

/-- Equation (2.4) (`bddCO.tex:280-282`):
For a self-map `φ` of `𝔻`, the kernel
`(1 - ‖φ(0)‖^2) k_φ(z, w) - k_φ(z, 0)\overline{k_φ(w, 0)}` is positive semi-definite on `𝔻`. -/
theorem isPosSemidefKernel_deBrangesRovnyak_eq_R1 {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    IsPosSemidefKernel (fun z w : ball (0 : ℂ) 1 ↦
      ((1 - ‖φ 0‖ ^ 2 : ℝ) : ℂ) * deBrangesRovnyakKernel φ z w -
        deBrangesRovnyakKernel φ z ⟨0, mem_ball_self zero_lt_one⟩ *
          starRingEnd ℂ (deBrangesRovnyakKernel φ w ⟨0, mem_ball_self zero_lt_one⟩)) := by
  have h := (isPosSemidefKernel_deBrangesRovnyakKernel hφ).diag_mul_sub_apply_mul_conj
    ⟨0, mem_ball_self zero_lt_one⟩
  refine h.congr fun z w ↦ ?_
  rw [deBrangesRovnyakKernel_zero_zero, Complex.ofReal_re]

/-- Equation (2.5) (`bddCO.tex:309-311`):
For a self-map `φ` of `𝔻`, the kernel
`(1 - ‖φ(0)‖^2) (1 - \overline{φ(0)}φ(z))⁻¹ \overline{(1 - \overline{φ(0)}φ(w))⁻¹} S(z, w)
  - (1 - φ(z)\overline{φ(w)})⁻¹`
is positive semi-definite on `𝔻`. -/
theorem isPosSemidefKernel_deBrangesRovnyak_eq_R2 {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    IsPosSemidefKernel (fun z w : ball (0 : ℂ) 1 ↦
      ((1 - ‖φ 0‖ ^ 2 : ℝ) : ℂ) *
        (1 - starRingEnd ℂ (φ 0) * φ (z : ℂ))⁻¹ *
        starRingEnd ℂ ((1 - starRingEnd ℂ (φ 0) * φ (w : ℂ))⁻¹) *
        szegoKernel z w -
      (1 - φ (z : ℂ) * starRingEnd ℂ (φ (w : ℂ)))⁻¹) := by
  let φ_ball := hφ.mapsTo.restrict φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
  have hk_pos : IsPosSemidefKernel
      (rkhsQuotientKernel TauCeti.HardySpace TauCeti.HardySpace φ_ball) :=
    (isPosSemidefKernel_deBrangesRovnyakKernel hφ).congr fun z w ↦
      (rkhsQuotientKernel_hardySpace_eq_deBrangesRovnyakKernel hφ z w).symm
  have hk₁_ne : ∀ z w : ball (0 : ℂ) 1,
      RKHS.kernel TauCeti.HardySpace (φ_ball z) (φ_ball w) 1 ≠ 0 := by
    intro z w
    rw [← szegoKernel_eq_hardy_kernel]
    exact szegoKernel_ne_zero (φ_ball z) (φ_ball w)
  have hk0_ne : ∀ z : ball (0 : ℂ) 1,
      rkhsQuotientKernel TauCeti.HardySpace TauCeti.HardySpace φ_ball
        z ⟨0, mem_ball_self zero_lt_one⟩ ≠ 0 := by
    intro z
    rw [rkhsQuotientKernel_hardySpace_eq_deBrangesRovnyakKernel hφ,
      deBrangesRovnyakKernel_zero_right]
    exact hφ.one_sub_conj_mul_ne_zero z.2
  have hE2 := isPosSemidefKernel_quotientKernel_eq_E2 φ_ball
    ⟨0, mem_ball_self zero_lt_one⟩ hk_pos hk₁_ne hk0_ne
  refine hE2.congr fun z w ↦ ?_
  rw [rkhsQuotientKernel_hardySpace_eq_deBrangesRovnyakKernel hφ,
    rkhsQuotientKernel_hardySpace_eq_deBrangesRovnyakKernel hφ,
    rkhsQuotientKernel_hardySpace_eq_deBrangesRovnyakKernel hφ,
    deBrangesRovnyakKernel_zero_zero, Complex.ofReal_re,
    deBrangesRovnyakKernel_zero_right, deBrangesRovnyakKernel_zero_right,
    ← szegoKernel_eq_hardy_kernel, ← szegoKernel_eq_hardy_kernel,
    szegoKernel_apply (φ_ball z) (φ_ball w)]
  rfl

/-- Every self-map `φ` of `𝔻` induces a bounded RKHS composition operator on `TauCeti.HardySpace`
coinciding with `discCompositionOp φ hφ`. -/
theorem isRKHSCompositionBounded_hardySpace {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    IsRKHSCompositionBounded TauCeti.HardySpace TauCeti.HardySpace
      (hφ.mapsTo.restrict φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) := by
  refine ⟨discCompositionOp φ hφ, fun f z ↦ ?_⟩
  rw [TauCeti.HardySpace.coe_apply_ball, TauCeti.HardySpace.coe_apply_ball,
    diskFunction_discCompositionOp hφ f z.2]
  rfl

/-- `rkhsCompositionOp` on `TauCeti.HardySpace` agrees with `discCompositionOp φ hφ`. -/
theorem rkhsCompositionOp_hardySpace_eq_discCompositionOp {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    rkhsCompositionOp TauCeti.HardySpace TauCeti.HardySpace
      (isRKHSCompositionBounded_hardySpace hφ) = discCompositionOp φ hφ := by
  symm
  rw [eq_rkhsCompositionOp_iff]
  intro f z
  rw [TauCeti.HardySpace.coe_apply_ball, TauCeti.HardySpace.coe_apply_ball,
    diskFunction_discCompositionOp hφ f z.2]
  rfl

/-- Factorization of `newNormEstimate φ` as `√(1 - ‖φ(0)‖^2) * ‖(1 - \overline{φ(0)}φ)⁻¹‖_∞`
(`bddCO.tex:350`). -/
theorem newNormEstimate_eq_sqrt_mul_discSupNorm_inv {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    newNormEstimate φ =
      Real.sqrt (1 - ‖φ 0‖ ^ 2) *
        discSupNorm (fun z : ℂ ↦ (1 - starRingEnd ℂ (φ 0) * φ z)⁻¹) := by
  let c : ℝ := Real.sqrt (1 - ‖φ 0‖ ^ 2)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  rw [newNormEstimate_def, discSupNorm_def, discSupNorm_def]
  have himg : ((fun z : ℂ ↦ ‖newNormEstimateFun φ z‖) '' ball (0 : ℂ) 1) =
      (fun r : ℝ ↦ c * r) ''
        ((fun z : ℂ ↦ ‖(1 - starRingEnd ℂ (φ 0) * φ z)⁻¹‖) '' ball (0 : ℂ) 1) := by
    ext y
    simp only [Set.mem_image, exists_exists_and_eq_and, norm_newNormEstimateFun, norm_inv,
      div_eq_mul_inv, c]
  rw [himg]
  have hbdd : BddAbove
      ((fun z : ℂ ↦ ‖(1 - starRingEnd ℂ (φ 0) * φ z)⁻¹‖) '' ball (0 : ℂ) 1) := by
    refine bddAbove_norm_image_ball_of_forall_le (M := (1 - ‖φ 0‖)⁻¹) fun z hz ↦ ?_
    rw [norm_inv]
    exact inv_anti₀ hφ.one_sub_norm_zero_pos (hφ.one_sub_norm_zero_le_norm_one_sub_conj_mul hz)
  exact (Monotone.map_csSup_of_continuousAt (continuous_const.mul continuous_id).continuousAt
    (monotone_id.const_mul hc) (norm_image_ball_nonempty _) hbdd).symm

/-- **Theorem 2.1 (First Inequality)** (`bddCO.tex:264-269, 656-659`):
For any analytic self-map `φ` of the open unit disc `𝔻`,
`‖C_φ‖ ≤ ‖√(1 - |φ(0)|^2) / (1 - \overline{φ(0)}φ)‖_∞`. -/
theorem norm_discCompositionOp_le_newNormEstimate {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    ‖discCompositionOp φ hφ‖ ≤ newNormEstimate φ := by
  let φ_ball := hφ.mapsTo.restrict φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
  have hk_pos : IsPosSemidefKernel
      (rkhsQuotientKernel TauCeti.HardySpace TauCeti.HardySpace φ_ball) :=
    (isPosSemidefKernel_deBrangesRovnyakKernel hφ).congr fun z w ↦
      (rkhsQuotientKernel_hardySpace_eq_deBrangesRovnyakKernel hφ z w).symm
  have hk₁_ne : ∀ z w : ball (0 : ℂ) 1,
      RKHS.kernel TauCeti.HardySpace (φ_ball z) (φ_ball w) 1 ≠ 0 := by
    intro z w
    rw [← szegoKernel_eq_hardy_kernel]
    exact szegoKernel_ne_zero (φ_ball z) (φ_ball w)
  have hk0_ne : ∀ z : ball (0 : ℂ) 1,
      rkhsQuotientKernel TauCeti.HardySpace TauCeti.HardySpace φ_ball
        z ⟨0, mem_ball_self zero_lt_one⟩ ≠ 0 := by
    intro z
    rw [rkhsQuotientKernel_hardySpace_eq_deBrangesRovnyakKernel hφ,
      deBrangesRovnyakKernel_zero_right]
    exact hφ.one_sub_conj_mul_ne_zero z.2
  have hmult_inv : RKHS.IsMultiplier TauCeti.HardySpace
      (fun z : ball (0 : ℂ) 1 ↦
        (rkhsQuotientKernel TauCeti.HardySpace TauCeti.HardySpace φ_ball
          z ⟨0, mem_ball_self zero_lt_one⟩)⁻¹) := by
    have hmult₀ := isMultiplier_hardySpace_of_isBoundedHolomorphicOn
      hφ.isBoundedHolomorphicOn_inv_one_sub_conj_mul
    rw [RKHS.isMultiplier_def] at hmult₀ ⊢
    intro f
    obtain ⟨g, hg⟩ := hmult₀ f
    refine ⟨g, fun z ↦ ?_⟩
    rw [hg z, rkhsQuotientKernel_hardySpace_eq_deBrangesRovnyakKernel hφ,
      deBrangesRovnyakKernel_zero_right]
  obtain ⟨hcomp, hbound⟩ := rkhsCompositionOp_bounded_and_norm_le_of_quotientKernel
    φ_ball ⟨0, mem_ball_self zero_lt_one⟩ hk_pos hk₁_ne hk0_ne hmult_inv
  have hcomp_eq : rkhsCompositionOp TauCeti.HardySpace TauCeti.HardySpace hcomp =
      discCompositionOp φ hφ :=
    rkhsCompositionOp_hardySpace_eq_discCompositionOp hφ
  have hmult_eq : RKHS.multiplierOp TauCeti.HardySpace hmult_inv =
      RKHS.multiplierOp TauCeti.HardySpace
        (isMultiplier_hardySpace_of_isBoundedHolomorphicOn
          hφ.isBoundedHolomorphicOn_inv_one_sub_conj_mul) := by
    refine RKHS.multiplierOp_congr hmult_inv _ fun z ↦ ?_
    rw [rkhsQuotientKernel_hardySpace_eq_deBrangesRovnyakKernel hφ,
      deBrangesRovnyakKernel_zero_right]
  rw [hcomp_eq, hmult_eq,
    norm_multiplierOp_hardySpace_eq_discSupNorm hφ.isBoundedHolomorphicOn_inv_one_sub_conj_mul,
    rkhsQuotientKernel_hardySpace_eq_deBrangesRovnyakKernel hφ, deBrangesRovnyakKernel_zero_zero,
    Complex.ofReal_re, ← newNormEstimate_eq_sqrt_mul_discSupNorm_inv hφ] at hbound
  exact hbound

/-- **Theorem 1.1 and Theorem 2.1** (`bddCO.tex:130-135, 264-269`):
For any analytic self-map `φ` of `𝔻`,
`‖C_φ‖ ≤ ‖√(1 - |φ(0)|^2) / (1 - \overline{φ(0)}φ)‖_∞ ≤ √((1 + |φ(0)|) / (1 - |φ(0)|))`. -/
theorem norm_discCompositionOp_le_newNormEstimate_le_classicalNormEstimate
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    ‖discCompositionOp φ hφ‖ ≤ newNormEstimate φ ∧
      newNormEstimate φ ≤ classicalNormEstimate φ :=
  ⟨norm_discCompositionOp_le_newNormEstimate hφ, hφ.newNormEstimate_le_classicalNormEstimate⟩

/-- Concrete non-vacuity and nonzero-norm witness for `IsRKHSMultiplierBetween` and
`rkhsMultiplierOp` using `deddensThirdMap` on `TauCeti.HardySpace`. -/
theorem isRKHSMultiplierBetween_hardySpace_deddensThirdMap :
    ∃ hψ : IsRKHSMultiplierBetween TauCeti.HardySpace TauCeti.HardySpace
        (fun z : ball (0 : ℂ) 1 ↦ deddensThirdMap (z : ℂ)),
      ‖rkhsMultiplierOp TauCeti.HardySpace TauCeti.HardySpace hψ‖ = 2 / 3 := by
  have hle23 : ∀ z ∈ ball (0 : ℂ) 1, ‖deddensThirdMap z‖ ≤ 2 / 3 := by
    intro z hz
    rw [deddensThirdMap_apply, norm_mul]
    have h3 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z : ‖(1 : ℂ) + z‖ ≤ 2 :=
      (norm_add_le (1 : ℂ) z).trans (by rw [norm_one]; linarith)
    rw [h3]
    linarith
  have hbh : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) deddensThirdMap := by
    refine ⟨?_, 2 / 3, by norm_num, hle23⟩
    have hfun : deddensThirdMap = fun z : ℂ ↦ (1 / 3 : ℂ) * (1 + z) := by
      ext w; exact deddensThirdMap_apply w
    rw [hfun]
    fun_prop
  have hmult := isMultiplier_hardySpace_of_isBoundedHolomorphicOn hbh
  have hψ : IsRKHSMultiplierBetween TauCeti.HardySpace TauCeti.HardySpace
      (fun z : ball (0 : ℂ) 1 ↦ deddensThirdMap (z : ℂ)) :=
    isRKHSMultiplierBetween_self_iff.mpr hmult
  have hop : rkhsMultiplierOp TauCeti.HardySpace TauCeti.HardySpace hψ =
      RKHS.multiplierOp TauCeti.HardySpace hmult := by
    symm
    rw [eq_rkhsMultiplierOp_iff]
    intro f z
    rw [RKHS.multiplierOp_apply_eval]
  have hsup : discSupNorm deddensThirdMap = 2 / 3 := by
    refine le_antisymm ?_ ?_
    · rw [discSupNorm_def]
      refine csSup_le (norm_image_ball_nonempty _) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hle23 z hz
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let r : ℝ := 1 - min (ε / 2) (1 / 2)
      have hr0 : 0 < r := by
        have hm : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
        linarith
      have hr1 : r < 1 := by
        have hm : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
        linarith
      have hz_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact hr1
      have hle_sup : ‖deddensThirdMap (r : ℂ)‖ ≤ discSupNorm deddensThirdMap := by
        rw [discSupNorm_def]
        exact le_csSup ⟨2 / 3, by rintro _ ⟨z, hz, rfl⟩; exact hle23 z hz⟩
          ⟨(r : ℂ), hz_mem, rfl⟩
      have hval : ‖deddensThirdMap (r : ℂ)‖ = (1 + r) / 3 := by
        rw [deddensThirdMap_apply, norm_mul, show ‖(1 / 3 : ℂ)‖ = 1 / 3 by norm_num,
          ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        ring
      rw [hval] at hle_sup
      have hm_le : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
      dsimp only [r] at hle_sup
      linarith
  refine ⟨hψ, ?_⟩
  rw [hop, norm_multiplierOp_hardySpace_eq_discSupNorm hbh, hsup]

end Papers.arxiv_2509_14655
