module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Shuixin Fang, Tao Zhou, "Deep
   random difference method for high-dimensional quasilinear parabolic partial differential
   equations", arXiv:2506.20308 (v2), https://arxiv.org/abs/2506.20308v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear

/-!
# Core Operators and Regularity for the Deep Random Difference Method (`arXiv:2506.20308v2`)

This module formalizes the canonical Euclidean and matrix-Frobenius carriers, mixed time-space
partial derivatives, anisotropic `C^{2,4}` regularity, exact quasilinear parabolic differential
operators, random difference operators, residuals, and continuous PINN/RDM loss functionals for
`arXiv:2506.20308v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_20308.norm_toEuclideanLin_le`, `abs_trace_mul_le_frobenius`: Frobenius
  submultiplicativity for `Matrix.toEuclideanLin` and Cauchy-Schwarz trace bound.
- `Papers.arxiv_2506_20308.partialT`, `partialX`, `gradX`, `hessianX`, `multiDeriv`:
  time/space partial derivatives, spatial gradient, spatial Hessian matrix, and mixed multi-index
  differential operator `D^α`.
- `Papers.arxiv_2506_20308.IsC24On`: anisotropic `C^{2,4}` regularity on `[0, T] × ℝ^d`.
- `Papers.arxiv_2506_20308.multiIndexSet24`, `literalMultiIndexSet24`: repaired and literal
  multi-index sets `\mathcal{M}_{2,4}`.
- `Papers.arxiv_2506_20308.quasilinearOp`, `generalizedOp`, `rdmOp`, `generalizedRdmOp`:
  exact and random-difference convection-diffusion operators `\mathcal{D}`, `\hat{\mathcal{D}}`,
  `\mathcal{D}_h`, and `\hat{\mathcal{D}}_h`.
- `Papers.arxiv_2506_20308.IsQuasilinearPDESolution`, `rdmShift`, `rdmResidual`, `pinnLoss`,
  `rdmLoss`: terminal-value PDE problem, random difference residuals, and continuous losses.

## Source correspondence

- Equations `(eq_pde)`, `(eq_defD)`, `(eq_loss)` (`manuscript_r1.tex:268-296`).
- Equations `(eq_rdo)`, `(eq_defR)`, `(eq_def_xih)`, `(eq_Lrdm)` (`manuscript_r1.tex:445-491`).
- Appendix A notations `(txt_notation)`, `(eq_defDalp)`, `(eq_hatD)`, `(eq_hatDh)`
  (`manuscript_r1.tex:1510-1575`).

## Formalization Notes

In `manuscript_r1.tex:1513`, `\mathcal{M}_{2,4}` is written with `\alpha_0 \in \{1, 2\}` and
`\sum_{i=1}^d \alpha_i \in \{1, 2, 3, 4\}`, omitting pure spatial derivatives (`\alpha_0 = 0`)
and pure time derivatives (`\sum_{i=1}^d \alpha_i = 0`). Both `multiIndexSet24` (repaired) and
`literalMultiIndexSet24` (literal source) are defined here; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_20308

open MeasureTheory
open scoped Matrix.Norms.Frobenius

/-! ### Euclidean and Frobenius Matrix Helpers -/

section MatrixHelpers

/-- Coordinate formula for `Matrix.toEuclideanLin` on `EuclideanSpace ℝ`. -/
@[simp, grind =]
theorem toEuclideanLin_coord {d q : ℕ} (σ : Matrix (Fin d) (Fin q) ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (i : Fin d) :
    σ.toEuclideanLin z i = ∑ j : Fin q, σ i j * z j := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Square of the Frobenius norm of a real `d × q` matrix as the sum of squared entries. -/
theorem frobenius_norm_sq {d q : ℕ} (A : Matrix (Fin d) (Fin q) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin q, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin q, ‖A i j‖ ^ (2 : ℝ) := by positivity
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
  norm_num

/-- Submultiplicativity of the Euclidean vector norm under `Matrix.toEuclideanLin` with respect
to the matrix Frobenius norm (`|A z| ≤ |A| |z|`). -/
theorem norm_toEuclideanLin_le {d q : ℕ} (A : Matrix (Fin d) (Fin q) ℝ)
    (z : EuclideanSpace ℝ (Fin q)) :
    ‖A.toEuclideanLin z‖ ≤ ‖A‖ * ‖z‖ := by
  have h0 : 0 ≤ ‖A‖ * ‖z‖ := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) h0, mul_pow, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, frobenius_norm_sq]
  simp_rw [Real.norm_eq_abs, sq_abs, toEuclideanLin_coord]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ z j)

/-- Cauchy-Schwarz inequality for the matrix trace with respect to the Frobenius norm:
`|Tr(A B)| ≤ ‖A‖ ‖B‖` on square real matrices. -/
theorem abs_trace_mul_le_frobenius {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    |Matrix.trace (A * B)| ≤ ‖A‖ * ‖B‖ := by
  have h0 : 0 ≤ ‖A‖ * ‖B‖ := by positivity
  let BT := B.transpose
  have hBT : ‖BT‖ = ‖B‖ := Matrix.frobenius_norm_transpose B
  rw [← sq_le_sq₀ (abs_nonneg _) h0, sq_abs, mul_pow, frobenius_norm_sq,
    ← hBT, frobenius_norm_sq]
  have htr : Matrix.trace (A * B) =
      ∑ p : Fin d × Fin d, A p.1 p.2 * BT p.1 p.2 := by
    simp [BT, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [htr]
  calc (∑ p : Fin d × Fin d, A p.1 p.2 * BT p.1 p.2) ^ 2
      ≤ (∑ p : Fin d × Fin d, (A p.1 p.2) ^ 2) *
          (∑ p : Fin d × Fin d, (BT p.1 p.2) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun p : Fin d × Fin d ↦ A p.1 p.2) (fun p : Fin d × Fin d ↦ BT p.1 p.2)
    _ = (∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2) *
          (∑ i : Fin d, ∑ j : Fin d, (BT i j) ^ 2) := by
        simp [Fintype.sum_prod_type]

end MatrixHelpers

/-! ### Partial Derivatives, Multi-Indices, and `C^{2,4}` Regularity -/

section Calculus

/-- Partial derivative with respect to time `t` of `v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ`. -/
noncomputable def partialT {d : ℕ} (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun s ↦ v s x) t

theorem partialT_def {d : ℕ} (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    partialT v = fun t x ↦ deriv (fun s ↦ v s x) t := by rfl

@[simp, grind =]
theorem partialT_apply {d : ℕ} (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    partialT v t x = deriv (fun s ↦ v s x) t := by rfl

/-- Coordinate partial derivative `\partial_{x_i} w(x)` of a spatial function
`w : EuclideanSpace ℝ (Fin d) → ℝ`. -/
noncomputable def spatialPartial {d : ℕ} (i : Fin d)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ w x (EuclideanSpace.single i 1)

theorem spatialPartial_def {d : ℕ} (i : Fin d) (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    spatialPartial i w = fun x ↦ fderiv ℝ w x (EuclideanSpace.single i 1) := by rfl

@[simp, grind =]
theorem spatialPartial_apply {d : ℕ} (i : Fin d) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialPartial i w x = fderiv ℝ w x (EuclideanSpace.single i 1) := by rfl

/-- Coordinate partial derivative `\partial_{x_i} v(t, x)` of a time-space function. -/
noncomputable def partialX {d : ℕ} (i : Fin d) (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  spatialPartial i (v t) x

theorem partialX_def {d : ℕ} (i : Fin d) (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    partialX i v = fun t x ↦ spatialPartial i (v t) x := by rfl

@[simp, grind =]
theorem partialX_apply {d : ℕ} (i : Fin d) (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    partialX i v t x = fderiv ℝ (v t) x (EuclideanSpace.single i 1) := by rfl

/-- Spatial gradient `\partial_x v(t, x)` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gradX {d : ℕ} (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ partialX i v t x)

theorem gradX_def {d : ℕ} (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    gradX v = fun t x ↦ WithLp.toLp 2 (fun i ↦ partialX i v t x) := by rfl

@[simp, grind =]
theorem gradX_apply {d : ℕ} (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gradX v t x i = fderiv ℝ (v t) x (EuclideanSpace.single i 1) := by rfl

/-- Spatial Fréchet derivative expressed as the inner product with `gradX v t x`. -/
theorem fderiv_spatial_eq_inner_gradX {d : ℕ} (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x u : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (v t) x u = inner ℝ u (gradX v t x) := by
  have hu : u = ∑ i : Fin d, u i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hu]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    star_trivial, gradX_apply, mul_comm]

/-- Spatial Hessian matrix `\partial_{xx} v(t, x)` in `Matrix (Fin d) (Fin d) ℝ`, with `(i, j)`
entry `\partial_{x_i} (\partial_{x_j} v)(t, x)`. -/
noncomputable def hessianX {d : ℕ} (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ spatialPartial i (spatialPartial j (v t)) x

theorem hessianX_def {d : ℕ} (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    hessianX v = fun t x ↦ Matrix.of fun i j ↦ spatialPartial i (spatialPartial j (v t)) x := by
  rfl

@[simp, grind =]
theorem hessianX_apply {d : ℕ} (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    hessianX v t x i j = spatialPartial i (spatialPartial j (v t)) x := by rfl

/-- Iterated spatial partial derivative `\partial_{x_1}^{\beta_1} \cdots \partial_{x_d}^{\beta_d}`
applied in ascending coordinate order. -/
noncomputable def iteratedSpatialPartial {d : ℕ} (β : Fin d → ℕ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  Fin.foldr d (fun i g ↦ (spatialPartial i)^[β i] g) w

theorem iteratedSpatialPartial_def {d : ℕ} (β : Fin d → ℕ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    iteratedSpatialPartial β w = Fin.foldr d (fun i g ↦ (spatialPartial i)^[β i] g) w := by rfl

private lemma fin_foldr_id {α : Type*} (k : ℕ) (w : α) :
    Fin.foldr k (fun _ g ↦ g) w = w := by
  induction k with
  | zero => simp [Fin.foldr_zero]
  | succ n ih => simp [Fin.foldr_succ, ih]

@[simp, grind =]
theorem iteratedSpatialPartial_zero {d : ℕ} (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    iteratedSpatialPartial (0 : Fin d → ℕ) w = w := by
  simpa [iteratedSpatialPartial] using fin_foldr_id d w

/-- Mixed time-space differential operator
`D^{(α₀, β)} v(t, x) = \partial_t^{α₀} \partial_{x_1}^{β_1} \cdots \partial_{x_d}^{β_d} v(t, x)`
corresponding to Eq. (83). -/
noncomputable def multiDeriv {d : ℕ} (α : ℕ × (Fin d → ℕ))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  iteratedDeriv α.1 (fun s ↦ iteratedSpatialPartial α.2 (v s) x) t

theorem multiDeriv_def {d : ℕ} (α : ℕ × (Fin d → ℕ))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    multiDeriv α v =
      fun t x ↦ iteratedDeriv α.1 (fun s ↦ iteratedSpatialPartial α.2 (v s) x) t := by rfl

@[simp, grind =]
theorem multiDeriv_apply {d : ℕ} (α : ℕ × (Fin d → ℕ))
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    multiDeriv α v t x =
      iteratedDeriv α.1 (fun s ↦ iteratedSpatialPartial α.2 (v s) x) t := by rfl

/-- Repaired multi-index set `\mathcal{M}_{2,4}` consisting of all non-zero multi-indices
`α = (α₀, β)` with `α₀ ∈ {0, 1, 2}` and `∑ i, β i ∈ {0, 1, 2, 3, 4}`. -/
def multiIndexSet24 (d : ℕ) : Finset (ℕ × (Fin d → ℕ)) :=
  (Finset.range 3 ×ˢ Fintype.piFinset fun _ : Fin d ↦ Finset.range 5).filter
    fun α ↦ ∑ i : Fin d, α.2 i ≤ 4 ∧ 1 ≤ α.1 + ∑ i : Fin d, α.2 i

@[simp, grind =]
theorem mem_multiIndexSet24_iff {d : ℕ} {α : ℕ × (Fin d → ℕ)} :
    α ∈ multiIndexSet24 d ↔
      α.1 ≤ 2 ∧ (∑ i : Fin d, α.2 i) ≤ 4 ∧ 1 ≤ α.1 + ∑ i : Fin d, α.2 i := by
  simp only [multiIndexSet24, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Fintype.mem_piFinset]
  constructor
  · rintro ⟨⟨h1, _⟩, h2, h3⟩
    exact ⟨by omega, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨by omega, fun i ↦ ?_⟩, h2, h3⟩
    have hi : α.2 i ≤ ∑ j : Fin d, α.2 j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega

/-- Literal multi-index set written in `manuscript_r1.tex:1513`, restricting to `α₀ ∈ {1, 2}`
and `∑ i, β i ∈ {1, 2, 3, 4}` (used to formalize the errata counterexamples). -/
def literalMultiIndexSet24 (d : ℕ) : Finset (ℕ × (Fin d → ℕ)) :=
  (multiIndexSet24 d).filter fun α ↦ 1 ≤ α.1 ∧ 1 ≤ ∑ i : Fin d, α.2 i

@[simp, grind =]
theorem mem_literalMultiIndexSet24_iff {d : ℕ} {α : ℕ × (Fin d → ℕ)} :
    α ∈ literalMultiIndexSet24 d ↔
      (α.1 = 1 ∨ α.1 = 2) ∧ 1 ≤ ∑ i : Fin d, α.2 i ∧ (∑ i : Fin d, α.2 i) ≤ 4 := by
  simp only [literalMultiIndexSet24, Finset.mem_filter, mem_multiIndexSet24_iff]
  omega

/-- Anisotropic `C^{2,4}` regularity on `[0, T] × ℝ^d`: four times continuously differentiable
in space at each `t ∈ [0, T]`, twice continuously differentiable jointly in `(t, x)` at every
point of `[0, T] × ℝ^d`, and continuously differentiable spatial Hessian entries. Note that
functions that are only `C^2` in time and `C^4` in space (for example `(1 + t^2)^{5/4}
\cos(x_1)`) satisfy `IsC24On`. -/
structure IsC24On {d : ℕ} (T : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Spatial `C^4` regularity at every time `t ∈ [0, T]`. -/
  spatial_contDiff4 : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 4 (v t)
  /-- Joint `C^2` regularity in `(t, x)` at every point of `[0, T] × ℝ^d`. -/
  joint_contDiffAt2 : ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
    ContDiffAt ℝ 2 (Function.uncurry v) (t, x)
  /-- Joint `C^1` regularity of every spatial Hessian entry at every point of `[0, T] × ℝ^d`. -/
  hessian_contDiffAt1 : ∀ (i j : Fin d), ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
    ContDiffAt ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ hessianX v p.1 p.2 i j) (t, x)

/-- Any globally `C^4` function on `ℝ × ℝ^d` satisfies `IsC24On T`. -/
theorem IsC24On.of_contDiff {d : ℕ} (T : ℝ) {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiff ℝ 4 (Function.uncurry v)) : IsC24On T v := by
  refine ⟨fun t _ ↦ ?_, fun t _ x ↦ (hv.of_le (by norm_num)).contDiffAt, fun i j t _ x ↦ ?_⟩
  · have hpair : ContDiff ℝ 4 (fun y : EuclideanSpace ℝ (Fin d) ↦ (t, y)) :=
      contDiff_const.prodMk contDiff_id
    exact hv.comp hpair
  · let ej : ℝ × EuclideanSpace ℝ (Fin d) := (0, EuclideanSpace.single j 1)
    let ei : ℝ × EuclideanSpace ℝ (Fin d) := (0, EuclideanSpace.single i 1)
    have h1 : ContDiff ℝ 3 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (Function.uncurry v) p ej) :=
      (hv.fderiv_right (m := 3) (by norm_num)).clm_apply contDiff_const
    have h1_eq : ∀ p : ℝ × EuclideanSpace ℝ (Fin d),
        spatialPartial j (v p.1) p.2 = fderiv ℝ (Function.uncurry v) p ej := by
      intro p
      have hp : v p.1 = (Function.uncurry v) ∘ (fun y ↦ (p.1, y)) := rfl
      have hdiff1 : DifferentiableAt ℝ (Function.uncurry v) (p.1, p.2) :=
        (hv.of_le (m := 1) (by norm_num)).differentiable one_ne_zero _
      have hdiff2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (p.1, y))
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      rw [spatialPartial_apply, hp, (hdiff1.hasFDerivAt.comp p.2 hdiff2).fderiv]
      rfl
    have h2 : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fun q ↦ fderiv ℝ (Function.uncurry v) q ej) p ei) :=
      (h1.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
    have h2_eq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ hessianX v p.1 p.2 i j) =
        fun p ↦ fderiv ℝ (fun q ↦ fderiv ℝ (Function.uncurry v) q ej) p ei := by
      ext p
      rw [hessianX_apply, spatialPartial_apply]
      have hsub : spatialPartial j (v p.1) =
          (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            fderiv ℝ (Function.uncurry v) q ej) ∘ (fun y ↦ (p.1, y)) := by
        ext y
        exact h1_eq (p.1, y)
      have hdiff1 : DifferentiableAt ℝ
          (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (Function.uncurry v) q ej)
          (p.1, p.2) :=
        (h1.of_le (m := 1) (by norm_num)).differentiable one_ne_zero _
      have hdiff2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (p.1, y))
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      rw [hsub, (hdiff1.hasFDerivAt.comp p.2 hdiff2).fderiv]
      rfl
    rw [h2_eq]
    exact (h2.of_le (m := 1) (by norm_num)).contDiffAt

end Calculus

/-! ### Differential Operators, Random Difference Operators, and Losses -/

section Operators

/-- Generalized linear-frozen second-order evolutionary operator `\hat{\mathcal{D}} v(t, x)` from
Eq. (90), evaluating drift `μ` and diffusion `σ` at the pilot function `vHat`. -/
noncomputable def generalizedOp {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (vHat v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let μHat := μ t x (vHat t x)
  let σHat := σ t x (vHat t x)
  partialT v t x + inner ℝ μHat (gradX v t x) +
    (1 / 2 : ℝ) * Matrix.trace (σHat * σHat.transpose * hessianX v t x)

theorem generalizedOp_def {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (vHat v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    generalizedOp μ σ vHat v = fun t x ↦
      partialT v t x + inner ℝ (μ t x (vHat t x)) (gradX v t x) +
        (1 / 2 : ℝ) *
          Matrix.trace (σ t x (vHat t x) * (σ t x (vHat t x)).transpose * hessianX v t x) := by
  rfl

@[simp, grind =]
theorem generalizedOp_apply {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (vHat v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    generalizedOp μ σ vHat v t x =
      partialT v t x + inner ℝ (μ t x (vHat t x)) (gradX v t x) +
        (1 / 2 : ℝ) *
          Matrix.trace (σ t x (vHat t x) * (σ t x (vHat t x)).transpose * hessianX v t x) := by
  rfl

/-- Nonlinear evolutionary differential operator `\mathcal{D} v(t, x)` from Eq. (2). -/
noncomputable def quasilinearOp {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  generalizedOp μ σ v v t x

theorem quasilinearOp_def {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    quasilinearOp μ σ v = generalizedOp μ σ v v := by rfl

@[simp, grind =]
theorem quasilinearOp_apply {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quasilinearOp μ σ v t x =
      partialT v t x + inner ℝ (μ t x (v t x)) (gradX v t x) +
        (1 / 2 : ℝ) *
          Matrix.trace (σ t x (v t x) * (σ t x (v t x)).transpose * hessianX v t x) := by
  rfl

/-- Solution predicate for the terminal-value quasilinear parabolic PDE Eq. (1) on
`[0, T] × ℝ^d` with terminal condition `v(T, x) = g(x)`. -/
structure IsQuasilinearPDESolution {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Pointwise PDE `\mathcal{D} v(t, x) = f(t, x, v(t, x))` on `[0, T] × ℝ^d`. -/
  pde_eq : ∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
    quasilinearOp μ σ v t x = f t x (v t x)
  /-- Terminal condition `v(T, x) = g(x)` for all `x ∈ ℝ^d`. -/
  terminal_eq : ∀ x : EuclideanSpace ℝ (Fin d), v T x = g x

/-- Spatial Euler-Maruyama / RDM increment
`ξ_h = μ(t, x, vHat(t, x)) h + σ(t, x, vHat(t, x)) √h z` from Eq. (19) and
Eq. (125). -/
noncomputable def rdmShift {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (h t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin d) :=
  h • μ t x (vHat t x) + (σ t x (vHat t x)).toEuclideanLin (Real.sqrt h • z)

theorem rdmShift_def {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (h t : ℝ) :
    rdmShift μ σ vHat h t = fun x z ↦
      h • μ t x (vHat t x) + (σ t x (vHat t x)).toEuclideanLin (Real.sqrt h • z) := by rfl

@[simp, grind =]
theorem rdmShift_apply {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (h t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin q)) :
    rdmShift μ σ vHat h t x z =
      h • μ t x (vHat t x) + (σ t x (vHat t x)).toEuclideanLin (Real.sqrt h • z) := by rfl

/-- Generalized random difference operator `\hat{\mathcal{D}}_h v(t, x)` from Eq. (91). -/
noncomputable def generalizedRdmOp {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (ℙ : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q))
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (vHat v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (h t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / h) * ∫ ω, (v (t + h) (x + rdmShift μ σ vHat h t x (ξ ω)) - v t x) ∂ℙ

theorem generalizedRdmOp_def {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (ℙ : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q))
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (vHat v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) :
    generalizedRdmOp ℙ ξ μ σ vHat v h = fun t x ↦
      (1 / h) * ∫ ω, (v (t + h) (x + rdmShift μ σ vHat h t x (ξ ω)) - v t x) ∂ℙ := by rfl

@[simp, grind =]
theorem generalizedRdmOp_apply {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (ℙ : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q))
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (vHat v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (h t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    generalizedRdmOp ℙ ξ μ σ vHat v h t x =
      (1 / h) * ∫ ω, (v (t + h) (x + rdmShift μ σ vHat h t x (ξ ω)) - v t x) ∂ℙ := by rfl

/-- Random difference operator `\mathcal{D}_h v(t, x)` from Eq. (15). -/
noncomputable def rdmOp {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (ℙ : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q))
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (h t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  generalizedRdmOp ℙ ξ μ σ v v h t x

theorem rdmOp_def {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (ℙ : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q))
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) :
    rdmOp ℙ ξ μ σ v h = generalizedRdmOp ℙ ξ μ σ v v h := by rfl

@[simp, grind =]
theorem rdmOp_apply {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (ℙ : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q))
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (h t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rdmOp ℙ ξ μ σ v h t x =
      (1 / h) * ∫ ω, (v (t + h) (x + rdmShift μ σ v h t x (ξ ω)) - v t x) ∂ℙ := by rfl

/-- Random difference PDE residual `R(t, x, z; v)` from Eq. (18). -/
noncomputable def rdmResidual {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (h : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin q)) : ℝ :=
  (v (t + h) (x + rdmShift μ σ v h t x z) - v t x) / h - f t x (v t x)

theorem rdmResidual_def {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (h : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    rdmResidual μ σ f h v = fun t x z ↦
      (v (t + h) (x + rdmShift μ σ v h t x z) - v t x) / h - f t x (v t x) := by rfl

@[simp, grind =]
theorem rdmResidual_apply {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (h : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin q)) :
    rdmResidual μ σ f h v t x z =
      (v (t + h) (x + rdmShift μ σ v h t x z) - v t x) / h - f t x (v t x) := by rfl

/-- Continuous PINN squared-residual loss `L_{\mathrm{pinn}}(\hat{v})` from Eq. (3). -/
noncomputable def pinnLoss {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ t in Set.Icc 0 T, ∫ x : EuclideanSpace ℝ (Fin d),
    |quasilinearOp μ σ vHat t x - f t x (vHat t x)| ^ 2 * p t x

theorem pinnLoss_def {d q : ℕ}
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    pinnLoss μ σ f p T vHat =
      ∫ t in Set.Icc 0 T, ∫ x : EuclideanSpace ℝ (Fin d),
        |quasilinearOp μ σ vHat t x - f t x (vHat t x)| ^ 2 * p t x := by rfl

/-- Continuous RDM squared-expected-residual loss `L_{\mathrm{rdm}}(\hat{v})` from
Eq. (20). -/
noncomputable def rdmLoss {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (ℙ : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q))
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (T h : ℝ)
    (vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ t in Set.Icc 0 (T - h), ∫ x : EuclideanSpace ℝ (Fin d),
    |∫ ω, rdmResidual μ σ f h vHat t x (ξ ω) ∂ℙ| ^ 2 * p t x

theorem rdmLoss_def {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (ℙ : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q))
    (μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (T h : ℝ)
    (vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    rdmLoss ℙ ξ μ σ f p T h vHat =
      ∫ t in Set.Icc 0 (T - h), ∫ x : EuclideanSpace ℝ (Fin d),
        |∫ ω, rdmResidual μ σ f h vHat t x (ξ ω) ∂ℙ| ^ 2 * p t x := by rfl

end Operators

end Papers.arxiv_2506_20308
