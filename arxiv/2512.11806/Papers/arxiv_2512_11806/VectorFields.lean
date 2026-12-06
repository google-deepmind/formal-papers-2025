module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. E. Egwe, "Invariant Differential
   Operators on the Heisenberg Group", arXiv:2512.11806, https://arxiv.org/abs/2512.11806.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SubRiemannian.CayleyHeisenberg.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Coordinates and Complex Left-Invariant Vector Fields on the Heisenberg Group

This module establishes the global Euclidean coordinate calculus on `CRHeisenberg n`,
smoothness `IsSmoothHn`, the complex left-invariant vector fields $X_j, Y_j, T, Z_j, \bar Z_j$,
their Carnot dilation homogeneity, and their Lie bracket commutation relations.

## Main declarations

- `xIdx`, `yIdx`, `tIdx`, `exVec`, `eyVec`, `etVec`, `xCoord`, `yCoord`, `tCoord`:
  Euclidean coordinate indices, basis vectors, and coordinate projections on `CRHeisenberg n`.
- `coordPull`, `IsSmoothHn`: coordinate pullback and $C^\infty$ smoothness on `CRHeisenberg n`.
- `leftXC`, `leftYC`, `vertTC`, `leftZC`, `leftZBarC`: complex left-invariant vector fields
  on `CRHeisenberg n → ℂ`.
- `leftYC_leftXC_sub`, `leftXC_leftXC_sub`, `leftYC_leftYC_sub`, `leftXC_vertTC_sub`,
  `leftYC_vertTC_sub`: Heisenberg Lie algebra commutation relations on smooth functions.

## Source correspondence

- `Invariant_DOP_Hn.tex` §1 (`arXiv:2512.11806`, L72–L96): real and complex left-invariant
  vector fields $X_j, Y_j, T, Z_j, \bar Z_j$ and commutation relations.

## Formalization Notes

- `Invariant_DOP_Hn.tex` L94 writes $[Z_j, \bar Z_k] = -2 \delta_{jk} T$ (missing factor $i$;
  proved in `NonSolvability.lean` and logged in `README.md#formalization-notes`).
-/

noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology

public section

namespace Papers.arxiv_2512_11806

/-! ### Coordinates and Basis Vectors on `CRHeisenberg n` -/

section Coordinates

/-- Real horizontal $x_j$ coordinate index in `Fin (2 * n + 1)`. -/
@[expose] def xIdx {n : ℕ} (j : Fin n) : Fin (2 * n + 1) :=
  CRHeisenberg.coordIdxEquiv n (Sum.inl (Sum.inl j))

/-- Real horizontal $y_j$ coordinate index in `Fin (2 * n + 1)`. -/
@[expose] def yIdx {n : ℕ} (j : Fin n) : Fin (2 * n + 1) :=
  CRHeisenberg.coordIdxEquiv n (Sum.inl (Sum.inr j))

/-- Vertical $t$ coordinate index in `Fin (2 * n + 1)`. -/
@[expose] def tIdx (n : ℕ) : Fin (2 * n + 1) :=
  CRHeisenberg.coordIdxEquiv n (Sum.inr ())

/-- Standard $x_j$ basis vector in `EuclideanSpace ℝ (Fin (2 * n + 1))`. -/
@[expose] def exVec {n : ℕ} (j : Fin n) : EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  EuclideanSpace.single (xIdx j) 1

/-- Standard $y_j$ basis vector in `EuclideanSpace ℝ (Fin (2 * n + 1))`. -/
@[expose] def eyVec {n : ℕ} (j : Fin n) : EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  EuclideanSpace.single (yIdx j) 1

/-- Standard $t$ basis vector in `EuclideanSpace ℝ (Fin (2 * n + 1))`. -/
@[expose] def etVec (n : ℕ) : EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  EuclideanSpace.single (tIdx n) 1

@[simp] theorem xIdx_ne_yIdx {n : ℕ} (j k : Fin n) : xIdx j ≠ yIdx k := by
  intro h
  have := (CRHeisenberg.coordIdxEquiv n).injective h
  cases this

@[simp] theorem yIdx_ne_xIdx {n : ℕ} (j k : Fin n) : yIdx j ≠ xIdx k :=
  (xIdx_ne_yIdx k j).symm

@[simp] theorem xIdx_ne_tIdx {n : ℕ} (j : Fin n) : xIdx j ≠ tIdx n := by
  intro h
  have := (CRHeisenberg.coordIdxEquiv n).injective h
  cases this

@[simp] theorem tIdx_ne_xIdx {n : ℕ} (j : Fin n) : tIdx n ≠ xIdx j :=
  (xIdx_ne_tIdx j).symm

@[simp] theorem yIdx_ne_tIdx {n : ℕ} (j : Fin n) : yIdx j ≠ tIdx n := by
  intro h
  have := (CRHeisenberg.coordIdxEquiv n).injective h
  cases this

@[simp] theorem tIdx_ne_yIdx {n : ℕ} (j : Fin n) : tIdx n ≠ yIdx j :=
  (yIdx_ne_tIdx j).symm

@[simp] theorem xIdx_inj {n : ℕ} {j k : Fin n} : xIdx j = xIdx k ↔ j = k := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 := (CRHeisenberg.coordIdxEquiv n).injective h
  cases h1
  rfl

@[simp] theorem yIdx_inj {n : ℕ} {j k : Fin n} : yIdx j = yIdx k ↔ j = k := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 := (CRHeisenberg.coordIdxEquiv n).injective h
  cases h1
  rfl

@[simp] theorem exVec_xIdx {n : ℕ} (j k : Fin n) :
    (exVec j) (xIdx k) = if j = k then 1 else 0 := by
  simp [exVec, PiLp.single_apply, eq_comm]

@[simp] theorem exVec_yIdx {n : ℕ} (j k : Fin n) :
    (exVec j) (yIdx k) = 0 := by
  simp [exVec]

@[simp] theorem exVec_tIdx {n : ℕ} (j : Fin n) :
    (exVec j) (tIdx n) = 0 := by
  simp [exVec]

@[simp] theorem eyVec_xIdx {n : ℕ} (j k : Fin n) :
    (eyVec j) (xIdx k) = 0 := by
  simp [eyVec]

@[simp] theorem eyVec_yIdx {n : ℕ} (j k : Fin n) :
    (eyVec j) (yIdx k) = if j = k then 1 else 0 := by
  simp [eyVec, PiLp.single_apply, eq_comm]

@[simp] theorem eyVec_tIdx {n : ℕ} (j : Fin n) :
    (eyVec j) (tIdx n) = 0 := by
  simp [eyVec]

@[simp] theorem etVec_xIdx {n : ℕ} (j : Fin n) :
    (etVec n) (xIdx j) = 0 := by
  simp [etVec]

@[simp] theorem etVec_yIdx {n : ℕ} (j : Fin n) :
    (etVec n) (yIdx j) = 0 := by
  simp [etVec]

@[simp] theorem etVec_tIdx (n : ℕ) : (etVec n) (tIdx n) = 1 := by
  simp [etVec]

/-- Euclidean coordinate evaluation `x_j(w)` on `EuclideanSpace ℝ (Fin (2 * n + 1))`. -/
@[expose] def xCoord {n : ℕ} (j : Fin n) (w : EuclideanSpace ℝ (Fin (2 * n + 1))) : ℝ :=
  w (xIdx j)

/-- Euclidean coordinate evaluation `y_j(w)` on `EuclideanSpace ℝ (Fin (2 * n + 1))`. -/
@[expose] def yCoord {n : ℕ} (j : Fin n) (w : EuclideanSpace ℝ (Fin (2 * n + 1))) : ℝ :=
  w (yIdx j)

/-- Euclidean vertical coordinate evaluation `t(w)` on `EuclideanSpace ℝ (Fin (2 * n + 1))`. -/
@[expose] def tCoord {n : ℕ} (w : EuclideanSpace ℝ (Fin (2 * n + 1))) : ℝ :=
  w (tIdx n)

@[simp] theorem xCoord_euclidCoords {n : ℕ} (j : Fin n) (p : CRHeisenberg n) :
    xCoord j (CRHeisenberg.euclidCoords n p) = (p.horiz j).re := by
  simp [xCoord, xIdx]

@[simp] theorem yCoord_euclidCoords {n : ℕ} (j : Fin n) (p : CRHeisenberg n) :
    yCoord j (CRHeisenberg.euclidCoords n p) = (p.horiz j).im := by
  simp [yCoord, yIdx]

@[simp] theorem tCoord_euclidCoords {n : ℕ} (p : CRHeisenberg n) :
    tCoord (CRHeisenberg.euclidCoords n p) = p.vert := by
  simp [tCoord, tIdx]

/-- Smoothness of the `x_j` coordinate projection. -/
theorem contDiff_xCoord {n : ℕ} (j : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (xCoord (n := n) j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (xIdx j)).contDiff.of_le (by exact_mod_cast le_top)

/-- Smoothness of the `y_j` coordinate projection. -/
theorem contDiff_yCoord {n : ℕ} (j : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (yCoord (n := n) j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (yIdx j)).contDiff.of_le (by exact_mod_cast le_top)

/-- Smoothness of the `t` coordinate projection. -/
theorem contDiff_tCoord {n : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (tCoord (n := n)) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (tIdx n)).contDiff.of_le (by exact_mod_cast le_top)

/-- Pullback of a function on `CRHeisenberg n` to Euclidean coordinates. -/
@[expose] def coordPull {n : ℕ} {α : Type*} (f : CRHeisenberg n → α) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) → α :=
  f ∘ (CRHeisenberg.euclidCoords n).symm

@[simp] theorem coordPull_euclidCoords {n : ℕ} {α : Type*} (f : CRHeisenberg n → α)
    (p : CRHeisenberg n) :
    coordPull f (CRHeisenberg.euclidCoords n p) = f p := by
  simp [coordPull]

/-- Definitional unfolding of `coordPull`. -/
theorem coordPull_def {n : ℕ} {α : Type*} (f : CRHeisenberg n → α) :
    coordPull f = f ∘ (CRHeisenberg.euclidCoords n).symm := rfl

/-- Pointwise evaluation of `coordPull`. -/
theorem coordPull_apply {n : ℕ} {α : Type*} (f : CRHeisenberg n → α)
    (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    coordPull f w = f ((CRHeisenberg.euclidCoords n).symm w) := rfl

/-- Smoothness of a function on `CRHeisenberg n` in global Euclidean coordinates. -/
@[expose] def IsSmoothHn (n : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : CRHeisenberg n → F) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (coordPull f)

/-- Unfolding characterization of `IsSmoothHn`. -/
theorem isSmoothHn_iff {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : CRHeisenberg n → F) :
    IsSmoothHn n f ↔ ContDiff ℝ (⊤ : ℕ∞) (f ∘ (CRHeisenberg.euclidCoords n).symm) :=
  Iff.rfl

/-- A smooth function on `CRHeisenberg n` is continuous. -/
theorem IsSmoothHn.continuous {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : CRHeisenberg n → F} (hf : IsSmoothHn n f) : Continuous f := by
  have h : f = coordPull f ∘ CRHeisenberg.euclidCoords n := by
    ext p
    simp [coordPull]
  rw [h]
  exact (ContDiff.continuous hf).comp (CRHeisenberg.euclidCoords n).continuous

private def dilationScale (n : ℕ) (r : ℝ) (i : Fin (2 * n + 1)) : ℝ :=
  match (CRHeisenberg.coordIdxEquiv n).symm i with
  | Sum.inl _ => r
  | Sum.inr () => r ^ 2

private def euclidDilationLM (n : ℕ) (r : ℝ) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) where
  toFun w := WithLp.toLp 2 (fun i ↦ dilationScale n r i * w i)
  map_add' u v := by ext i; simp [mul_add]
  map_smul' c u := by ext i; simp [mul_left_comm]

/-- Smoothness on `CRHeisenberg n` is preserved under Carnot dilation. -/
theorem IsSmoothHn.comp_dilation {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : CRHeisenberg n → F} (hf : IsSmoothHn n f) (r : ℝ) :
    IsSmoothHn n (fun p ↦ f (CRHeisenberg.dilation r p)) := by
  let A : EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    (euclidDilationLM n r).toContinuousLinearMap
  have hcomp : coordPull (fun p ↦ f (CRHeisenberg.dilation r p)) = coordPull f ∘ A := by
    ext w
    change f (CRHeisenberg.dilation r ((CRHeisenberg.coords n).symm (WithLp.ofLp w))) =
      f ((CRHeisenberg.coords n).symm (WithLp.ofLp (A w)))
    congr 1
    ext j
    · apply Complex.ext
      · simp [A, euclidDilationLM, dilationScale]
      · simp [A, euclidDilationLM, dilationScale]
    · simp [A, euclidDilationLM, dilationScale]
  rw [IsSmoothHn, hcomp]
  exact hf.comp (A.contDiff.of_le (by exact_mod_cast le_top))

/-- Smoothness on `CRHeisenberg n` is preserved under left group translation. -/
theorem IsSmoothHn.comp_mul_left {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : CRHeisenberg n → F} (hf : IsSmoothHn n f) (g : CRHeisenberg n) :
    IsSmoothHn n (fun p ↦ f (g * p)) := by
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (2 * n + 1) ↦ ℝ)
  have hmul : ContDiff ℝ (⊤ : ℕ∞) (fun w : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
      CRHeisenberg.euclidCoords n (g * (CRHeisenberg.euclidCoords n).symm w)) := by
    change ContDiff ℝ (⊤ : ℕ∞) (E.symm ∘ fun w : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
      CRHeisenberg.coords n (g * (CRHeisenberg.euclidCoords n).symm w))
    refine (E.symm.toContinuousLinearMap.contDiff.of_le (by exact_mod_cast le_top)).comp
      (contDiff_pi.mpr fun i ↦ ?_)
    generalize h : (CRHeisenberg.coordIdxEquiv n).symm i = idx
    have hi := (Equiv.symm_apply_eq _).mp h; subst hi
    have hcoord (k : Fin (2 * n + 1)) : ContDiff ℝ (⊤ : ℕ∞)
        (fun w : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ w k) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.of_le (by exact_mod_cast le_top)
    rcases idx with (j | j) | ⟨⟩
    · change ContDiff ℝ (⊤ : ℕ∞) (fun w : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        CRHeisenberg.coords n (g * (CRHeisenberg.euclidCoords n).symm w) (xIdx j))
      have hfn : (fun w : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
          CRHeisenberg.coords n (g * (CRHeisenberg.euclidCoords n).symm w) (xIdx j)) =
          fun w ↦ (g.horiz j).re + w (xIdx j) := by
        ext w; rw [xIdx, CRHeisenberg.coords_re, CRHeisenberg.mul_horiz]; simp
      exact hfn ▸ contDiff_const.add (hcoord (xIdx j))
    · change ContDiff ℝ (⊤ : ℕ∞) (fun w : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
          CRHeisenberg.coords n (g * (CRHeisenberg.euclidCoords n).symm w) (yIdx j))
      have hfn : (fun w : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
          CRHeisenberg.coords n (g * (CRHeisenberg.euclidCoords n).symm w) (yIdx j)) =
          fun w ↦ (g.horiz j).im + w (yIdx j) := by
        ext w; rw [yIdx, CRHeisenberg.coords_im, CRHeisenberg.mul_horiz]; simp
      exact hfn ▸ contDiff_const.add (hcoord (yIdx j))
    · change ContDiff ℝ (⊤ : ℕ∞) (fun w : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
          CRHeisenberg.coords n (g * (CRHeisenberg.euclidCoords n).symm w) (tIdx n))
      have hfn : (fun w : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
          CRHeisenberg.coords n (g * (CRHeisenberg.euclidCoords n).symm w) (tIdx n)) =
          fun w ↦ g.vert + w (tIdx n) +
            2 * ∑ j : Fin n, ((g.horiz j).im * w (xIdx j) - (g.horiz j).re * w (yIdx j)) := by
        ext w
        rw [tIdx, CRHeisenberg.coords_vert, CRHeisenberg.mul_vert_eq_sum]
        simp [xIdx, yIdx]
      exact hfn ▸ ((contDiff_const.add (hcoord (tIdx n))).add (contDiff_const.mul
        (ContDiff.sum fun j _ ↦
          (contDiff_const.mul (hcoord (xIdx j))).sub (contDiff_const.mul (hcoord (yIdx j))))))
  have hcomp : coordPull (fun p ↦ f (g * p)) =
      coordPull f ∘ fun w ↦
        CRHeisenberg.euclidCoords n (g * (CRHeisenberg.euclidCoords n).symm w) := by
    ext w
    simp [coordPull]
  rw [IsSmoothHn, hcomp]
  exact hf.comp hmul

/-- Smoothness on `CRHeisenberg n` is closed under pointwise addition. -/
theorem IsSmoothHn.add {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : CRHeisenberg n → F} (hf : IsSmoothHn n f) (hg : IsSmoothHn n g) :
    IsSmoothHn n (f + g) :=
  ContDiff.add hf hg

/-- Smoothness on `CRHeisenberg n` is closed under pointwise subtraction. -/
theorem IsSmoothHn.sub {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : CRHeisenberg n → F} (hf : IsSmoothHn n f) (hg : IsSmoothHn n g) :
    IsSmoothHn n (f - g) :=
  ContDiff.sub hf hg

/-- Smoothness on `CRHeisenberg n` is closed under complex scalar multiplication. -/
theorem IsSmoothHn.smul {n : ℕ} {f : CRHeisenberg n → ℂ} (c : ℂ) (hf : IsSmoothHn n f) :
    IsSmoothHn n (fun p ↦ c * f p) :=
  (contDiff_const (c := c)).mul hf

/-- Constant functions on `CRHeisenberg n` are smooth. -/
theorem IsSmoothHn.const {n : ℕ} (c : ℂ) : IsSmoothHn n (fun _ ↦ c) :=
  contDiff_const

/-- Smoothness on `CRHeisenberg n` is closed under pointwise complex conjugation. -/
theorem IsSmoothHn.conj {n : ℕ} {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) :
    IsSmoothHn n (fun p ↦ starRingEnd ℂ (f p)) :=
  (Complex.conjCLE.contDiff.of_le (by exact_mod_cast le_top)).comp hf

end Coordinates

/-! ### Complex Left-Invariant Vector Fields -/

section ComplexVectorFields

/-- Complex left-invariant horizontal vector field $X_j = \partial_{x_j} + 2 y_j \partial_t$
acting on `CRHeisenberg n → ℂ`. -/
@[expose] def leftXC {n : ℕ} (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) : ℂ :=
  deriv (fun s : ℝ ↦ f (p * CRHeisenberg.horizBasisRe j s)) 0

/-- Complex left-invariant horizontal vector field $Y_j = \partial_{y_j} - 2 x_j \partial_t$
acting on `CRHeisenberg n → ℂ`. -/
@[expose] def leftYC {n : ℕ} (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) : ℂ :=
  deriv (fun s : ℝ ↦ f (p * CRHeisenberg.horizBasisIm j s)) 0

/-- Complex bi-invariant vertical vector field $T = \partial_t$ acting on `CRHeisenberg n → ℂ`. -/
@[expose] def vertTC {n : ℕ} (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) : ℂ :=
  deriv (fun s : ℝ ↦ f (p * CRHeisenberg.vertBasis s)) 0

/-- Complex Cauchy–Riemann vector field $Z_j = \frac{1}{2}(X_j - i Y_j)$. -/
@[expose] def leftZC {n : ℕ} (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) : ℂ :=
  (1 / 2 : ℂ) * (leftXC j f p - Complex.I * leftYC j f p)

/-- Conjugate complex Cauchy–Riemann vector field $\bar Z_j = \frac{1}{2}(X_j + i Y_j)$. -/
@[expose] def leftZBarC {n : ℕ} (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) : ℂ :=
  (1 / 2 : ℂ) * (leftXC j f p + Complex.I * leftYC j f p)

theorem leftXC_def {n : ℕ} (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    leftXC j f p = deriv (fun s : ℝ ↦ f (p * CRHeisenberg.horizBasisRe j s)) 0 := rfl

theorem leftYC_def {n : ℕ} (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    leftYC j f p = deriv (fun s : ℝ ↦ f (p * CRHeisenberg.horizBasisIm j s)) 0 := rfl

theorem vertTC_def {n : ℕ} (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    vertTC f p = deriv (fun s : ℝ ↦ f (p * CRHeisenberg.vertBasis s)) 0 := rfl

theorem leftZC_def {n : ℕ} (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    leftZC j f p = (1 / 2 : ℂ) * (leftXC j f p - Complex.I * leftYC j f p) := rfl

theorem leftZBarC_def {n : ℕ} (j : Fin n) (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) :
    leftZBarC j f p = (1 / 2 : ℂ) * (leftXC j f p + Complex.I * leftYC j f p) := rfl

/-- Left invariance of `leftXC j`. -/
theorem leftXC_mul_left {n : ℕ} (j : Fin n) (f : CRHeisenberg n → ℂ) (g p : CRHeisenberg n) :
    leftXC j (fun q ↦ f (g * q)) p = leftXC j f (g * p) := by
  simp only [leftXC_def, mul_assoc]

/-- Left invariance of `leftYC j`. -/
theorem leftYC_mul_left {n : ℕ} (j : Fin n) (f : CRHeisenberg n → ℂ) (g p : CRHeisenberg n) :
    leftYC j (fun q ↦ f (g * q)) p = leftYC j f (g * p) := by
  simp only [leftYC_def, mul_assoc]

/-- Left invariance of `vertTC`. -/
theorem vertTC_mul_left {n : ℕ} (f : CRHeisenberg n → ℂ) (g p : CRHeisenberg n) :
    vertTC (fun q ↦ f (g * q)) p = vertTC f (g * p) := by
  simp only [vertTC_def, mul_assoc]

private lemma euclidCoords_mul_horizBasisRe {n : ℕ} (p : CRHeisenberg n) (j : Fin n) (s : ℝ) :
    CRHeisenberg.euclidCoords n (p * CRHeisenberg.horizBasisRe j s) =
      CRHeisenberg.euclidCoords n p + s • (exVec j + (2 * (p.horiz j).im) • etVec n) := by
  ext i
  rw [CRHeisenberg.euclidCoords_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  generalize h : (CRHeisenberg.coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h
  subst hi
  rcases idx with (k | k) | ⟨⟩
  · change CRHeisenberg.coords n (p * CRHeisenberg.horizBasisRe j s) (xIdx k) =
      CRHeisenberg.coords n p (xIdx k) +
        s * ((exVec j) (xIdx k) + 2 * (p.horiz j).im * (etVec n) (xIdx k))
    rw [exVec_xIdx, etVec_xIdx, mul_zero, add_zero, xIdx, CRHeisenberg.coords_re,
      CRHeisenberg.coords_re, CRHeisenberg.mul_horizBasisRe]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  · change CRHeisenberg.coords n (p * CRHeisenberg.horizBasisRe j s) (yIdx k) =
      CRHeisenberg.coords n p (yIdx k) +
        s * ((exVec j) (yIdx k) + 2 * (p.horiz j).im * (etVec n) (yIdx k))
    rw [exVec_yIdx, etVec_yIdx, mul_zero, add_zero, yIdx, CRHeisenberg.coords_im,
      CRHeisenberg.coords_im, CRHeisenberg.mul_horizBasisRe]
    simp [PiLp.single_apply]
    split_ifs <;> simp
  · change CRHeisenberg.coords n (p * CRHeisenberg.horizBasisRe j s) (tIdx n) =
      CRHeisenberg.coords n p (tIdx n) +
        s * ((exVec j) (tIdx n) + 2 * (p.horiz j).im * (etVec n) (tIdx n))
    rw [exVec_tIdx, etVec_tIdx, mul_one, zero_add, tIdx, CRHeisenberg.coords_vert,
      CRHeisenberg.coords_vert, CRHeisenberg.mul_horizBasisRe]
    ring

private lemma euclidCoords_mul_horizBasisIm {n : ℕ} (p : CRHeisenberg n) (j : Fin n) (s : ℝ) :
    CRHeisenberg.euclidCoords n (p * CRHeisenberg.horizBasisIm j s) =
      CRHeisenberg.euclidCoords n p + s • (eyVec j - (2 * (p.horiz j).re) • etVec n) := by
  ext i
  rw [CRHeisenberg.euclidCoords_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  generalize h : (CRHeisenberg.coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h
  subst hi
  rcases idx with (k | k) | ⟨⟩
  · change CRHeisenberg.coords n (p * CRHeisenberg.horizBasisIm j s) (xIdx k) =
      CRHeisenberg.coords n p (xIdx k) +
        s * ((eyVec j) (xIdx k) - 2 * (p.horiz j).re * (etVec n) (xIdx k))
    rw [eyVec_xIdx, etVec_xIdx, mul_zero, sub_zero, xIdx, CRHeisenberg.coords_re,
      CRHeisenberg.coords_re, CRHeisenberg.mul_horizBasisIm]
    simp [PiLp.single_apply]
    split_ifs <;> simp
  · change CRHeisenberg.coords n (p * CRHeisenberg.horizBasisIm j s) (yIdx k) =
      CRHeisenberg.coords n p (yIdx k) +
        s * ((eyVec j) (yIdx k) - 2 * (p.horiz j).re * (etVec n) (yIdx k))
    rw [eyVec_yIdx, etVec_yIdx, mul_zero, sub_zero, yIdx, CRHeisenberg.coords_im,
      CRHeisenberg.coords_im, CRHeisenberg.mul_horizBasisIm]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  · change CRHeisenberg.coords n (p * CRHeisenberg.horizBasisIm j s) (tIdx n) =
      CRHeisenberg.coords n p (tIdx n) +
        s * ((eyVec j) (tIdx n) - 2 * (p.horiz j).re * (etVec n) (tIdx n))
    rw [eyVec_tIdx, etVec_tIdx, mul_one, zero_sub, tIdx, CRHeisenberg.coords_vert,
      CRHeisenberg.coords_vert, CRHeisenberg.mul_horizBasisIm]
    ring

private lemma euclidCoords_mul_vertBasis {n : ℕ} (p : CRHeisenberg n) (s : ℝ) :
    CRHeisenberg.euclidCoords n (p * CRHeisenberg.vertBasis s) =
      CRHeisenberg.euclidCoords n p + s • etVec n := by
  ext i
  rw [CRHeisenberg.euclidCoords_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  generalize h : (CRHeisenberg.coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h
  subst hi
  rcases idx with (k | k) | ⟨⟩
  · change CRHeisenberg.coords n (p * CRHeisenberg.vertBasis s) (xIdx k) =
      CRHeisenberg.coords n p (xIdx k) + s * (etVec n) (xIdx k)
    rw [etVec_xIdx, mul_zero, add_zero, xIdx, CRHeisenberg.coords_re, CRHeisenberg.coords_re,
      CRHeisenberg.mul_vertBasis]
  · change CRHeisenberg.coords n (p * CRHeisenberg.vertBasis s) (yIdx k) =
      CRHeisenberg.coords n p (yIdx k) + s * (etVec n) (yIdx k)
    rw [etVec_yIdx, mul_zero, add_zero, yIdx, CRHeisenberg.coords_im, CRHeisenberg.coords_im,
      CRHeisenberg.mul_vertBasis]
  · change CRHeisenberg.coords n (p * CRHeisenberg.vertBasis s) (tIdx n) =
      CRHeisenberg.coords n p (tIdx n) + s * (etVec n) (tIdx n)
    rw [etVec_tIdx, mul_one, tIdx, CRHeisenberg.coords_vert, CRHeisenberg.coords_vert,
      CRHeisenberg.mul_vertBasis]

private lemma deriv_comp_add_smul {n : ℕ} {g : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ}
    {w v : EuclideanSpace ℝ (Fin (2 * n + 1))} (hg : DifferentiableAt ℝ g w) :
    deriv (fun s : ℝ ↦ g (w + s • v)) 0 = fderiv ℝ g w v := by
  have h1 : HasDerivAt (fun s : ℝ ↦ w + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
  have hg' : HasFDerivAt g (fderiv ℝ g w) (w + (0 : ℝ) • v) := by
    simpa using hg.hasFDerivAt
  rw [show (fun s : ℝ ↦ g (w + s • v)) = g ∘ (fun s : ℝ ↦ w + s • v) from rfl]
  exact (hg'.comp_hasDerivAt 0 h1).deriv

/-- Coordinate expression of `leftXC j` at a differentiable point. -/
theorem leftXC_eq_coord {n : ℕ} (j : Fin n) {f : CRHeisenberg n → ℂ} {p : CRHeisenberg n}
    (hf : DifferentiableAt ℝ (coordPull f) (CRHeisenberg.euclidCoords n p)) :
    leftXC j f p =
      fderiv ℝ (coordPull f) (CRHeisenberg.euclidCoords n p) (exVec j) +
        ((2 * (p.horiz j).im : ℝ) : ℂ) *
          fderiv ℝ (coordPull f) (CRHeisenberg.euclidCoords n p) (etVec n) := by
  rw [leftXC_def]
  have hfun : (fun s : ℝ ↦ f (p * CRHeisenberg.horizBasisRe j s)) =
      fun s : ℝ ↦ coordPull f (CRHeisenberg.euclidCoords n p +
        s • (exVec j + (2 * (p.horiz j).im) • etVec n)) := by
    ext s
    rw [← euclidCoords_mul_horizBasisRe, coordPull_euclidCoords]
  rw [hfun, deriv_comp_add_smul hf, map_add, map_smul, Complex.real_smul]

/-- Coordinate expression of `leftYC j` at a differentiable point. -/
theorem leftYC_eq_coord {n : ℕ} (j : Fin n) {f : CRHeisenberg n → ℂ} {p : CRHeisenberg n}
    (hf : DifferentiableAt ℝ (coordPull f) (CRHeisenberg.euclidCoords n p)) :
    leftYC j f p =
      fderiv ℝ (coordPull f) (CRHeisenberg.euclidCoords n p) (eyVec j) -
        ((2 * (p.horiz j).re : ℝ) : ℂ) *
          fderiv ℝ (coordPull f) (CRHeisenberg.euclidCoords n p) (etVec n) := by
  rw [leftYC_def]
  have hfun : (fun s : ℝ ↦ f (p * CRHeisenberg.horizBasisIm j s)) =
      fun s : ℝ ↦ coordPull f (CRHeisenberg.euclidCoords n p +
        s • (eyVec j - (2 * (p.horiz j).re) • etVec n)) := by
    ext s
    rw [← euclidCoords_mul_horizBasisIm, coordPull_euclidCoords]
  rw [hfun, deriv_comp_add_smul hf, map_sub, map_smul, Complex.real_smul]

/-- Coordinate expression of `vertTC` at a differentiable point. -/
theorem vertTC_eq_coord {n : ℕ} {f : CRHeisenberg n → ℂ} {p : CRHeisenberg n}
    (hf : DifferentiableAt ℝ (coordPull f) (CRHeisenberg.euclidCoords n p)) :
    vertTC f p = fderiv ℝ (coordPull f) (CRHeisenberg.euclidCoords n p) (etVec n) := by
  rw [vertTC_def]
  have hfun : (fun s : ℝ ↦ f (p * CRHeisenberg.vertBasis s)) =
      fun s : ℝ ↦ coordPull f (CRHeisenberg.euclidCoords n p + s • etVec n) := by
    ext s
    rw [← euclidCoords_mul_vertBasis, coordPull_euclidCoords]
  rw [hfun, deriv_comp_add_smul hf]

private lemma differentiableAt_coordPull_symm {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    DifferentiableAt ℝ (coordPull f)
      (CRHeisenberg.euclidCoords n ((CRHeisenberg.euclidCoords n).symm w)) := by
  rw [(CRHeisenberg.euclidCoords n).apply_symm_apply w]
  exact hf.differentiable (by simp) w

/-- Global coordinate pullback of `leftXC j f` on smooth functions. -/
theorem coordPull_leftXC {n : ℕ} (j : Fin n) {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) :
    coordPull (leftXC j f) = fun w ↦
      fderiv ℝ (coordPull f) w (exVec j) +
        ((2 * yCoord j w : ℝ) : ℂ) * fderiv ℝ (coordPull f) w (etVec n) := by
  ext w
  change leftXC j f ((CRHeisenberg.euclidCoords n).symm w) = _
  rw [leftXC_eq_coord j (differentiableAt_coordPull_symm hf w),
    (CRHeisenberg.euclidCoords n).apply_symm_apply w]
  simp [yCoord, yIdx]

/-- Global coordinate pullback of `leftYC j f` on smooth functions. -/
theorem coordPull_leftYC {n : ℕ} (j : Fin n) {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) :
    coordPull (leftYC j f) = fun w ↦
      fderiv ℝ (coordPull f) w (eyVec j) -
        ((2 * xCoord j w : ℝ) : ℂ) * fderiv ℝ (coordPull f) w (etVec n) := by
  ext w
  change leftYC j f ((CRHeisenberg.euclidCoords n).symm w) = _
  rw [leftYC_eq_coord j (differentiableAt_coordPull_symm hf w),
    (CRHeisenberg.euclidCoords n).apply_symm_apply w]
  simp [xCoord, xIdx]

/-- Global coordinate pullback of `vertTC f` on smooth functions. -/
theorem coordPull_vertTC {n : ℕ} {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) :
    coordPull (vertTC f) = fun w ↦ fderiv ℝ (coordPull f) w (etVec n) := by
  ext w
  change vertTC f ((CRHeisenberg.euclidCoords n).symm w) = _
  rw [vertTC_eq_coord (differentiableAt_coordPull_symm hf w),
    (CRHeisenberg.euclidCoords n).apply_symm_apply w]

/-- Smoothness of a directional Fréchet derivative of a smooth function. -/
theorem contDiff_fderiv_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (v : E) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w ↦ fderiv ℝ g w v) := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) :=
    hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact ((ContinuousLinearMap.apply ℝ F v).contDiff.of_le (by exact_mod_cast le_top)).comp hf

/-- `leftXC j` preserves smoothness on `CRHeisenberg n`. -/
theorem IsSmoothHn.leftXC {n : ℕ} (j : Fin n) {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) :
    IsSmoothHn n (leftXC j f) := by
  rw [IsSmoothHn, coordPull_leftXC j hf]
  refine (contDiff_fderiv_apply hf (exVec j)).add ?_
  exact ((Complex.ofRealCLM.contDiff.of_le (by exact_mod_cast le_top)).comp
    ((contDiff_const (c := (2 : ℝ))).mul (contDiff_yCoord j))).mul
    (contDiff_fderiv_apply hf (etVec n))

/-- `leftYC j` preserves smoothness on `CRHeisenberg n`. -/
theorem IsSmoothHn.leftYC {n : ℕ} (j : Fin n) {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) :
    IsSmoothHn n (leftYC j f) := by
  rw [IsSmoothHn, coordPull_leftYC j hf]
  refine (contDiff_fderiv_apply hf (eyVec j)).sub ?_
  exact ((Complex.ofRealCLM.contDiff.of_le (by exact_mod_cast le_top)).comp
    ((contDiff_const (c := (2 : ℝ))).mul (contDiff_xCoord j))).mul
    (contDiff_fderiv_apply hf (etVec n))

/-- `vertTC` preserves smoothness on `CRHeisenberg n`. -/
theorem IsSmoothHn.vertTC {n : ℕ} {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) :
    IsSmoothHn n (vertTC f) := by
  rw [IsSmoothHn, coordPull_vertTC hf]
  exact contDiff_fderiv_apply hf (etVec n)

/-- Additivity of `leftXC j` on smooth functions. -/
theorem leftXC_add {n : ℕ} (j : Fin n) {f g : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hg : IsSmoothHn n g) (p : CRHeisenberg n) :
    leftXC j (f + g) p = leftXC j f p + leftXC j g p := by
  have hsum : coordPull (f + g) = coordPull f + coordPull g := rfl
  rw [leftXC_eq_coord j ((hf.add hg).differentiable (by simp) _),
    leftXC_eq_coord j (hf.differentiable (by simp) _),
    leftXC_eq_coord j (hg.differentiable (by simp) _), hsum,
    fderiv_add (hf.differentiable (by simp) _) (hg.differentiable (by simp) _)]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

/-- Additivity of `leftYC j` on smooth functions. -/
theorem leftYC_add {n : ℕ} (j : Fin n) {f g : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hg : IsSmoothHn n g) (p : CRHeisenberg n) :
    leftYC j (f + g) p = leftYC j f p + leftYC j g p := by
  have hsum : coordPull (f + g) = coordPull f + coordPull g := rfl
  rw [leftYC_eq_coord j ((hf.add hg).differentiable (by simp) _),
    leftYC_eq_coord j (hf.differentiable (by simp) _),
    leftYC_eq_coord j (hg.differentiable (by simp) _), hsum,
    fderiv_add (hf.differentiable (by simp) _) (hg.differentiable (by simp) _)]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

/-- Additivity of `vertTC` on smooth functions. -/
theorem vertTC_add {n : ℕ} {f g : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hg : IsSmoothHn n g) (p : CRHeisenberg n) :
    vertTC (f + g) p = vertTC f p + vertTC g p := by
  have hsum : coordPull (f + g) = coordPull f + coordPull g := rfl
  rw [vertTC_eq_coord ((hf.add hg).differentiable (by simp) _),
    vertTC_eq_coord (hf.differentiable (by simp) _),
    vertTC_eq_coord (hg.differentiable (by simp) _), hsum,
    fderiv_add (hf.differentiable (by simp) _) (hg.differentiable (by simp) _)]
  rfl

/-- `ℂ`-linearity of `leftXC j` on smooth functions. -/
theorem leftXC_smul {n : ℕ} (j : Fin n) (c : ℂ) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (p : CRHeisenberg n) :
    leftXC j (fun q ↦ c * f q) p = c * leftXC j f p := by
  let M : ℂ →L[ℝ] ℂ := (LinearMap.mulLeft ℝ c).toContinuousLinearMap
  have hM : coordPull (fun q ↦ c * f q) = M ∘ coordPull f := rfl
  rw [leftXC_eq_coord j ((hf.smul c).differentiable (by simp) _),
    leftXC_eq_coord j (hf.differentiable (by simp) _), hM,
    (M.hasFDerivAt.comp _ (hf.differentiable (by simp) _).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, M, LinearMap.coe_toContinuousLinearMap',
    LinearMap.mulLeft_apply]
  ring

/-- `ℂ`-linearity of `leftYC j` on smooth functions. -/
theorem leftYC_smul {n : ℕ} (j : Fin n) (c : ℂ) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (p : CRHeisenberg n) :
    leftYC j (fun q ↦ c * f q) p = c * leftYC j f p := by
  let M : ℂ →L[ℝ] ℂ := (LinearMap.mulLeft ℝ c).toContinuousLinearMap
  have hM : coordPull (fun q ↦ c * f q) = M ∘ coordPull f := rfl
  rw [leftYC_eq_coord j ((hf.smul c).differentiable (by simp) _),
    leftYC_eq_coord j (hf.differentiable (by simp) _), hM,
    (M.hasFDerivAt.comp _ (hf.differentiable (by simp) _).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, M, LinearMap.coe_toContinuousLinearMap',
    LinearMap.mulLeft_apply]
  ring

/-- `ℂ`-linearity of `vertTC` on smooth functions. -/
theorem vertTC_smul {n : ℕ} (c : ℂ) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (p : CRHeisenberg n) :
    vertTC (fun q ↦ c * f q) p = c * vertTC f p := by
  let M : ℂ →L[ℝ] ℂ := (LinearMap.mulLeft ℝ c).toContinuousLinearMap
  have hM : coordPull (fun q ↦ c * f q) = M ∘ coordPull f := rfl
  rw [vertTC_eq_coord ((hf.smul c).differentiable (by simp) _),
    vertTC_eq_coord (hf.differentiable (by simp) _), hM,
    (M.hasFDerivAt.comp _ (hf.differentiable (by simp) _).hasFDerivAt).fderiv]
  rfl

/-- Complex conjugation equivariance of `leftXC j` on smooth functions. -/
theorem leftXC_conj {n : ℕ} (j : Fin n) {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f)
    (p : CRHeisenberg n) :
    leftXC j (fun q ↦ starRingEnd ℂ (f q)) p = starRingEnd ℂ (leftXC j f p) := by
  have hc : coordPull (fun q ↦ starRingEnd ℂ (f q)) =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ coordPull f := rfl
  have hcc (z : ℂ) : (Complex.conjCLE : ℂ →L[ℝ] ℂ) z = starRingEnd ℂ z := rfl
  rw [leftXC_eq_coord j (hf.conj.differentiable (by simp) _),
    leftXC_eq_coord j (hf.differentiable (by simp) _), hc,
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp _
      (hf.differentiable (by simp) _).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, hcc, map_add, map_mul, Complex.conj_ofReal]

/-- Complex conjugation equivariance of `leftYC j` on smooth functions. -/
theorem leftYC_conj {n : ℕ} (j : Fin n) {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f)
    (p : CRHeisenberg n) :
    leftYC j (fun q ↦ starRingEnd ℂ (f q)) p = starRingEnd ℂ (leftYC j f p) := by
  have hc : coordPull (fun q ↦ starRingEnd ℂ (f q)) =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ coordPull f := rfl
  have hcc (z : ℂ) : (Complex.conjCLE : ℂ →L[ℝ] ℂ) z = starRingEnd ℂ z := rfl
  rw [leftYC_eq_coord j (hf.conj.differentiable (by simp) _),
    leftYC_eq_coord j (hf.differentiable (by simp) _), hc,
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp _
      (hf.differentiable (by simp) _).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, hcc, map_sub, map_mul, Complex.conj_ofReal]

/-- Complex conjugation equivariance of `vertTC` on smooth functions. -/
theorem vertTC_conj {n : ℕ} {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f)
    (p : CRHeisenberg n) :
    vertTC (fun q ↦ starRingEnd ℂ (f q)) p = starRingEnd ℂ (vertTC f p) := by
  have hc : coordPull (fun q ↦ starRingEnd ℂ (f q)) =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ coordPull f := rfl
  rw [vertTC_eq_coord (hf.conj.differentiable (by simp) _),
    vertTC_eq_coord (hf.differentiable (by simp) _), hc,
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp _
      (hf.differentiable (by simp) _).hasFDerivAt).fderiv]
  rfl

private lemma deriv_ofReal_comp_zero (φ : ℝ → ℝ) :
    deriv (fun s : ℝ ↦ (φ s : ℂ)) 0 = ((deriv φ (0 : ℝ) : ℝ) : ℂ) := by
  by_cases hd : DifferentiableAt ℝ φ 0
  · rw [show (fun s : ℝ ↦ (φ s : ℂ)) = Complex.ofRealCLM ∘ φ from rfl]
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd.hasDerivAt).deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun s : ℝ ↦ (φ s : ℂ)) 0 := by
      intro h
      apply hd
      have hre : φ = Complex.reCLM ∘ (fun s ↦ (φ s : ℂ)) := by ext s; simp
      rw [hre]
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h.hasDerivAt).differentiableAt
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd,
      Complex.ofReal_zero]

/-- Compatibility of `leftXC j` with `CRHeisenberg.leftX j` on real-valued functions. -/
theorem leftXC_ofReal {n : ℕ} (j : Fin n) (g : CRHeisenberg n → ℝ) (p : CRHeisenberg n) :
    leftXC j (fun q ↦ (g q : ℂ)) p = (CRHeisenberg.leftX j g p : ℂ) :=
  deriv_ofReal_comp_zero (fun s ↦ g (p * CRHeisenberg.horizBasisRe j s))

/-- Compatibility of `leftYC j` with `CRHeisenberg.leftY j` on real-valued functions. -/
theorem leftYC_ofReal {n : ℕ} (j : Fin n) (g : CRHeisenberg n → ℝ) (p : CRHeisenberg n) :
    leftYC j (fun q ↦ (g q : ℂ)) p = (CRHeisenberg.leftY j g p : ℂ) :=
  deriv_ofReal_comp_zero (fun s ↦ g (p * CRHeisenberg.horizBasisIm j s))

/-- Compatibility of `vertTC` with `CRHeisenberg.vertT` on real-valued functions. -/
theorem vertTC_ofReal {n : ℕ} (g : CRHeisenberg n → ℝ) (p : CRHeisenberg n) :
    vertTC (fun q ↦ (g q : ℂ)) p = (CRHeisenberg.vertT g p : ℂ) :=
  deriv_ofReal_comp_zero (fun s ↦ g (p * CRHeisenberg.vertBasis s))

private lemma deriv_comp_scale_zero {φ : ℝ → ℂ} (c : ℝ) (hd : DifferentiableAt ℝ φ 0) :
    deriv (fun s : ℝ ↦ φ (c * s)) 0 = (c : ℂ) * deriv φ 0 := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  have hd0 : HasDerivAt φ (deriv φ 0) (c * (0 : ℝ)) := by simpa using hd.hasDerivAt
  simpa [Function.comp_def, Complex.real_smul] using (hd0.scomp (0 : ℝ) hlin).deriv

/-- Carnot dilation degree-1 homogeneity of `leftXC j`. -/
theorem leftXC_comp_dilation {n : ℕ} (j : Fin n) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (r : ℝ) (p : CRHeisenberg n) :
    leftXC j (fun q ↦ f (CRHeisenberg.dilation r q)) p =
      (r : ℂ) * leftXC j f (CRHeisenberg.dilation r p) := by
  rw [leftXC_def, leftXC_def]
  have hc : (fun s : ℝ ↦ f (CRHeisenberg.dilation r (p * CRHeisenberg.horizBasisRe j s))) =
      fun s : ℝ ↦ f (CRHeisenberg.dilation r p * CRHeisenberg.horizBasisRe j (r * s)) := by
    ext s; rw [map_mul]; congr 2
    rw [← one_mul (CRHeisenberg.horizBasisRe j s), CRHeisenberg.mul_horizBasisRe,
      ← one_mul (CRHeisenberg.horizBasisRe j (r * s)), CRHeisenberg.mul_horizBasisRe]
    ext k
    · apply Complex.ext <;> simp [Complex.real_smul]
    · simp
  rw [hc]
  refine deriv_comp_scale_zero
    (φ := fun s : ℝ ↦ f (CRHeisenberg.dilation r p * CRHeisenberg.horizBasisRe j s)) r ?_
  have hfun : (fun s : ℝ ↦ f (CRHeisenberg.dilation r p * CRHeisenberg.horizBasisRe j s)) =
      coordPull f ∘ (fun s : ℝ ↦ CRHeisenberg.euclidCoords n (CRHeisenberg.dilation r p) +
        s • (exVec j + (2 * ((CRHeisenberg.dilation r p).horiz j).im) • etVec n)) := by
    ext s
    rw [Function.comp_apply, ← euclidCoords_mul_horizBasisRe, coordPull_euclidCoords]
  rw [hfun]
  exact (hf.differentiable (by simp) _).comp 0 (((differentiableAt_id).smul_const _).const_add _)

/-- Carnot dilation degree-1 homogeneity of `leftYC j`. -/
theorem leftYC_comp_dilation {n : ℕ} (j : Fin n) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (r : ℝ) (p : CRHeisenberg n) :
    leftYC j (fun q ↦ f (CRHeisenberg.dilation r q)) p =
      (r : ℂ) * leftYC j f (CRHeisenberg.dilation r p) := by
  rw [leftYC_def, leftYC_def]
  have hc : (fun s : ℝ ↦ f (CRHeisenberg.dilation r (p * CRHeisenberg.horizBasisIm j s))) =
      fun s : ℝ ↦ f (CRHeisenberg.dilation r p * CRHeisenberg.horizBasisIm j (r * s)) := by
    ext s; rw [map_mul]; congr 2
    rw [← one_mul (CRHeisenberg.horizBasisIm j s), CRHeisenberg.mul_horizBasisIm,
      ← one_mul (CRHeisenberg.horizBasisIm j (r * s)), CRHeisenberg.mul_horizBasisIm]
    ext k
    · apply Complex.ext <;> simp [Complex.real_smul, mul_assoc]
    · simp
  rw [hc]
  refine deriv_comp_scale_zero
    (φ := fun s : ℝ ↦ f (CRHeisenberg.dilation r p * CRHeisenberg.horizBasisIm j s)) r ?_
  have hfun : (fun s : ℝ ↦ f (CRHeisenberg.dilation r p * CRHeisenberg.horizBasisIm j s)) =
      coordPull f ∘ (fun s : ℝ ↦ CRHeisenberg.euclidCoords n (CRHeisenberg.dilation r p) +
        s • (eyVec j - (2 * ((CRHeisenberg.dilation r p).horiz j).re) • etVec n)) := by
    ext s
    rw [Function.comp_apply, ← euclidCoords_mul_horizBasisIm, coordPull_euclidCoords]
  rw [hfun]
  exact (hf.differentiable (by simp) _).comp 0 (((differentiableAt_id).smul_const _).const_add _)

/-- Carnot dilation degree-2 homogeneity of `vertTC`. -/
theorem vertTC_comp_dilation {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (r : ℝ) (p : CRHeisenberg n) :
    vertTC (fun q ↦ f (CRHeisenberg.dilation r q)) p =
      (r : ℂ) ^ 2 * vertTC f (CRHeisenberg.dilation r p) := by
  rw [vertTC_def, vertTC_def]
  have hc : (fun s : ℝ ↦ f (CRHeisenberg.dilation r (p * CRHeisenberg.vertBasis s))) =
      fun s : ℝ ↦ f (CRHeisenberg.dilation r p * CRHeisenberg.vertBasis (r ^ 2 * s)) := by
    ext s; rw [map_mul]; congr 2
    rw [← one_mul (CRHeisenberg.vertBasis s), CRHeisenberg.mul_vertBasis,
      ← one_mul (CRHeisenberg.vertBasis (r ^ 2 * s)), CRHeisenberg.mul_vertBasis]
    ext <;> simp
  rw [hc, ← Complex.ofReal_pow]
  refine deriv_comp_scale_zero
    (φ := fun s : ℝ ↦ f (CRHeisenberg.dilation r p * CRHeisenberg.vertBasis s)) (r ^ 2) ?_
  have hfun : (fun s : ℝ ↦ f (CRHeisenberg.dilation r p * CRHeisenberg.vertBasis s)) =
      coordPull f ∘ (fun s : ℝ ↦ CRHeisenberg.euclidCoords n (CRHeisenberg.dilation r p) +
        s • etVec n) := by
    ext s
    rw [Function.comp_apply, ← euclidCoords_mul_vertBasis, coordPull_euclidCoords]
  rw [hfun]
  exact (hf.differentiable (by simp) _).comp 0 (((differentiableAt_id).smul_const _).const_add _)

/-! ### Commutation Relations on $C^\infty(\mathbb{H}_n)$ -/

private lemma fderiv_fderiv_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (w v₁ v₂ : E) :
    fderiv ℝ (fun u ↦ fderiv ℝ g u v₂) w v₁ = fderiv ℝ (fderiv ℝ g) w v₁ v₂ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) w :=
    (hg.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by simp) w
  have h1 := ((ContinuousLinearMap.apply ℝ F v₂).hasFDerivAt.comp w hd.hasFDerivAt).fderiv
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ F v₂) ∘ fderiv ℝ g) w v₁ = _
  rw [h1]
  rfl

private lemma fderiv_coordPull_snd_symm {n : ℕ} {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f)
    (w v₁ v₂ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    fderiv ℝ (fderiv ℝ (coordPull f)) w v₁ v₂ =
      fderiv ℝ (fderiv ℝ (coordPull f)) w v₂ v₁ := by
  have h2 : ContDiffAt ℝ (2 : ℕ∞) (coordPull f) w :=
    hf.contDiffAt.of_le (by exact_mod_cast le_top)
  have hm : minSmoothness ℝ (2 : ℕ∞) ≤ 2 := by
    rw [minSmoothness_of_isRCLikeNormedField]
    rfl
  exact (h2.isSymmSndFDerivAt hm).eq v₁ v₂

private lemma hasFDerivAt_coord_mul_fderiv {n : ℕ} {g : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (idx : Fin (2 * n + 1))
    (v_dir : EuclideanSpace ℝ (Fin (2 * n + 1))) (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    HasFDerivAt (fun u ↦ ((2 * u idx : ℝ) : ℂ) * fderiv ℝ g u v_dir)
      ((Complex.ofRealCLM.comp ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) idx)).smulRight
          (fderiv ℝ g w v_dir) +
        ((2 * w idx : ℝ) : ℂ) •
          ((ContinuousLinearMap.apply ℝ ℂ v_dir).comp (fderiv ℝ (fderiv ℝ g) w)))
      w := by
  have hc : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ ((2 * u idx : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) idx)) w := by
    have hproj : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ 2 * u idx)
        ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) idx) w :=
      ((EuclideanSpace.proj (𝕜 := ℝ) idx).hasFDerivAt).const_mul 2
    exact Complex.ofRealCLM.hasFDerivAt.comp w hproj
  have hf : HasFDerivAt (fun u ↦ fderiv ℝ g u v_dir)
      ((ContinuousLinearMap.apply ℝ ℂ v_dir).comp (fderiv ℝ (fderiv ℝ g) w)) w := by
    have hd : DifferentiableAt ℝ (fderiv ℝ g) w :=
      (hg.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by simp) w
    exact (ContinuousLinearMap.apply ℝ ℂ v_dir).hasFDerivAt.comp w hd.hasFDerivAt
  refine (hc.mul hf).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]
  have hp : (EuclideanSpace.proj (𝕜 := ℝ) idx) v = v idx := rfl
  rw [hp]
  push_cast
  ring

private lemma fderiv_coordPull_leftXC {n : ℕ} (k : Fin n) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (w v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    fderiv ℝ (coordPull (leftXC k f)) w v =
      fderiv ℝ (fderiv ℝ (coordPull f)) w v (exVec k) +
        ((2 * v (yIdx k) : ℝ) : ℂ) * fderiv ℝ (coordPull f) w (etVec n) +
        ((2 * w (yIdx k) : ℝ) : ℂ) * fderiv ℝ (fderiv ℝ (coordPull f)) w v (etVec n) := by
  have hx1 : HasFDerivAt (fun u ↦ fderiv ℝ (coordPull f) u (exVec k))
      ((ContinuousLinearMap.apply ℝ ℂ (exVec k)).comp
        (fderiv ℝ (fderiv ℝ (coordPull f)) w)) w :=
    (ContinuousLinearMap.apply ℝ ℂ (exVec k)).hasFDerivAt.comp w
      ((hf.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by simp) w).hasFDerivAt
  have hx2 := hasFDerivAt_coord_mul_fderiv hf (yIdx k) (etVec n) w
  have hsum := hx1.add hx2
  have heq : (fun u ↦ fderiv ℝ (coordPull f) u (exVec k)) +
      (fun u ↦ ((2 * u (yIdx k) : ℝ) : ℂ) * fderiv ℝ (coordPull f) u (etVec n)) =
      coordPull (leftXC k f) := by
    rw [coordPull_leftXC k hf]
    ext u; rfl
  rw [heq] at hsum
  rw [hsum.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, Complex.ofRealCLM_apply]
  have hp : (EuclideanSpace.proj (𝕜 := ℝ) (yIdx k)) v = v (yIdx k) := rfl
  rw [hp]; push_cast; ring

private lemma fderiv_coordPull_leftYC {n : ℕ} (j : Fin n) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (w v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    fderiv ℝ (coordPull (leftYC j f)) w v =
      fderiv ℝ (fderiv ℝ (coordPull f)) w v (eyVec j) -
        (((2 * v (xIdx j) : ℝ) : ℂ) * fderiv ℝ (coordPull f) w (etVec n) +
        ((2 * w (xIdx j) : ℝ) : ℂ) * fderiv ℝ (fderiv ℝ (coordPull f)) w v (etVec n)) := by
  have hy1 : HasFDerivAt (fun u ↦ fderiv ℝ (coordPull f) u (eyVec j))
      ((ContinuousLinearMap.apply ℝ ℂ (eyVec j)).comp
        (fderiv ℝ (fderiv ℝ (coordPull f)) w)) w :=
    (ContinuousLinearMap.apply ℝ ℂ (eyVec j)).hasFDerivAt.comp w
      ((hf.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by simp) w).hasFDerivAt
  have hy2 := hasFDerivAt_coord_mul_fderiv hf (xIdx j) (etVec n) w
  have hdiff := hy1.sub hy2
  have heq : (fun u ↦ fderiv ℝ (coordPull f) u (eyVec j)) -
      (fun u ↦ ((2 * u (xIdx j) : ℝ) : ℂ) * fderiv ℝ (coordPull f) u (etVec n)) =
      coordPull (leftYC j f) := by
    rw [coordPull_leftYC j hf]
    ext u; rfl
  rw [heq] at hdiff
  rw [hdiff.fderiv]
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, Complex.ofRealCLM_apply]
  have hp : (EuclideanSpace.proj (𝕜 := ℝ) (xIdx j)) v = v (xIdx j) := rfl
  rw [hp]

/-- Heisenberg commutation relation `[Y_j, X_k] = 4 δ_{jk} T` on smooth functions. -/
theorem leftYC_leftXC_sub {n : ℕ} (j k : Fin n) {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) :
    ∀ p : CRHeisenberg n,
      leftYC j (leftXC k f) p - leftXC k (leftYC j f) p =
        (if j = k then (4 : ℂ) else 0) * vertTC f p := by
  intro p
  set w := CRHeisenberg.euclidCoords n p
  rw [leftYC_eq_coord j ((hf.leftXC k).differentiable (by simp) w),
    leftXC_eq_coord k ((hf.leftYC j).differentiable (by simp) w),
    vertTC_eq_coord (hf.differentiable (by simp) w)]
  change fderiv ℝ (coordPull (leftXC k f)) w (eyVec j) -
      ((2 * (p.horiz j).re : ℝ) : ℂ) * fderiv ℝ (coordPull (leftXC k f)) w (etVec n) -
      (fderiv ℝ (coordPull (leftYC j f)) w (exVec k) +
        ((2 * (p.horiz k).im : ℝ) : ℂ) * fderiv ℝ (coordPull (leftYC j f)) w (etVec n)) =
    (if j = k then (4 : ℂ) else 0) * fderiv ℝ (coordPull f) w (etVec n)
  rw [fderiv_coordPull_leftXC k hf w (eyVec j), fderiv_coordPull_leftXC k hf w (etVec n),
    fderiv_coordPull_leftYC j hf w (exVec k), fderiv_coordPull_leftYC j hf w (etVec n)]
  have hsym1 := fderiv_coordPull_snd_symm hf w (eyVec j) (exVec k)
  have hsym2 := fderiv_coordPull_snd_symm hf w (eyVec j) (etVec n)
  have hsym3 := fderiv_coordPull_snd_symm hf w (etVec n) (exVec k)
  have hp1 : w (xIdx j) = (p.horiz j).re := by simp [w, xIdx]
  have hp2 : w (yIdx k) = (p.horiz k).im := by simp [w, yIdx]
  simp only [eyVec_yIdx, etVec_yIdx, exVec_xIdx, etVec_xIdx, hsym1, hsym2, hsym3, hp1, hp2]
  by_cases hjk : j = k
  · subst hjk; simp; ring
  · have hkj : k ≠ j := Ne.symm hjk
    simp [hjk, hkj]; ring

/-- Commutation relation `[X_j, X_k] = 0` on smooth functions. -/
theorem leftXC_leftXC_sub {n : ℕ} (j k : Fin n) {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) :
    ∀ p : CRHeisenberg n, leftXC j (leftXC k f) p - leftXC k (leftXC j f) p = 0 := by
  intro p
  set w := CRHeisenberg.euclidCoords n p
  rw [leftXC_eq_coord j ((hf.leftXC k).differentiable (by simp) w),
    leftXC_eq_coord k ((hf.leftXC j).differentiable (by simp) w)]
  change fderiv ℝ (coordPull (leftXC k f)) w (exVec j) +
      ((2 * (p.horiz j).im : ℝ) : ℂ) * fderiv ℝ (coordPull (leftXC k f)) w (etVec n) -
      (fderiv ℝ (coordPull (leftXC j f)) w (exVec k) +
        ((2 * (p.horiz k).im : ℝ) : ℂ) * fderiv ℝ (coordPull (leftXC j f)) w (etVec n)) = 0
  rw [fderiv_coordPull_leftXC k hf w (exVec j), fderiv_coordPull_leftXC k hf w (etVec n),
    fderiv_coordPull_leftXC j hf w (exVec k), fderiv_coordPull_leftXC j hf w (etVec n)]
  have h1 := fderiv_coordPull_snd_symm hf w (exVec j) (exVec k)
  have h2 := fderiv_coordPull_snd_symm hf w (exVec j) (etVec n)
  have h3 := fderiv_coordPull_snd_symm hf w (etVec n) (exVec k)
  have hpj : w (yIdx j) = (p.horiz j).im := by simp [w, yIdx]
  have hpk : w (yIdx k) = (p.horiz k).im := by simp [w, yIdx]
  simp only [exVec_yIdx, etVec_yIdx, h1, h2, h3, hpj, hpk, mul_zero, Complex.ofReal_zero]
  ring

/-- Commutation relation `[Y_j, Y_k] = 0` on smooth functions. -/
theorem leftYC_leftYC_sub {n : ℕ} (j k : Fin n) {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) :
    ∀ p : CRHeisenberg n, leftYC j (leftYC k f) p - leftYC k (leftYC j f) p = 0 := by
  intro p
  set w := CRHeisenberg.euclidCoords n p
  rw [leftYC_eq_coord j ((hf.leftYC k).differentiable (by simp) w),
    leftYC_eq_coord k ((hf.leftYC j).differentiable (by simp) w)]
  change fderiv ℝ (coordPull (leftYC k f)) w (eyVec j) -
      ((2 * (p.horiz j).re : ℝ) : ℂ) * fderiv ℝ (coordPull (leftYC k f)) w (etVec n) -
      (fderiv ℝ (coordPull (leftYC j f)) w (eyVec k) -
        ((2 * (p.horiz k).re : ℝ) : ℂ) * fderiv ℝ (coordPull (leftYC j f)) w (etVec n)) = 0
  rw [fderiv_coordPull_leftYC k hf w (eyVec j), fderiv_coordPull_leftYC k hf w (etVec n),
    fderiv_coordPull_leftYC j hf w (eyVec k), fderiv_coordPull_leftYC j hf w (etVec n)]
  have h1 := fderiv_coordPull_snd_symm hf w (eyVec j) (eyVec k)
  have h2 := fderiv_coordPull_snd_symm hf w (eyVec j) (etVec n)
  have h3 := fderiv_coordPull_snd_symm hf w (etVec n) (eyVec k)
  have hpj : w (xIdx j) = (p.horiz j).re := by simp [w, xIdx]
  have hpk : w (xIdx k) = (p.horiz k).re := by simp [w, xIdx]
  simp only [eyVec_xIdx, etVec_xIdx, h1, h2, h3, hpj, hpk, mul_zero, Complex.ofReal_zero]
  ring

/-- Central commutation relation `[X_j, T] = 0` on smooth functions. -/
theorem leftXC_vertTC_sub {n : ℕ} (j : Fin n) {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) :
    ∀ p : CRHeisenberg n, leftXC j (vertTC f) p - vertTC (leftXC j f) p = 0 := by
  intro p
  set w := CRHeisenberg.euclidCoords n p
  have ht : fderiv ℝ (coordPull (vertTC f)) w (exVec j) +
      ((2 * (p.horiz j).im : ℝ) : ℂ) * fderiv ℝ (coordPull (vertTC f)) w (etVec n) =
      fderiv ℝ (fderiv ℝ (coordPull f)) w (exVec j) (etVec n) +
        ((2 * (p.horiz j).im : ℝ) : ℂ) *
          fderiv ℝ (fderiv ℝ (coordPull f)) w (etVec n) (etVec n) := by
    rw [coordPull_vertTC hf, fderiv_fderiv_apply hf w (exVec j) (etVec n),
      fderiv_fderiv_apply hf w (etVec n) (etVec n)]
  rw [leftXC_eq_coord j (hf.vertTC.differentiable (by simp) w),
    vertTC_eq_coord ((hf.leftXC j).differentiable (by simp) w)]
  change fderiv ℝ (coordPull (vertTC f)) w (exVec j) +
      ((2 * (p.horiz j).im : ℝ) : ℂ) * fderiv ℝ (coordPull (vertTC f)) w (etVec n) -
      fderiv ℝ (coordPull (leftXC j f)) w (etVec n) = 0
  rw [ht, fderiv_coordPull_leftXC j hf w (etVec n),
    fderiv_coordPull_snd_symm hf w (exVec j) (etVec n)]
  have hpj : w (yIdx j) = (p.horiz j).im := by simp [w, yIdx]
  simp [hpj]

/-- Central commutation relation `[Y_j, T] = 0` on smooth functions. -/
theorem leftYC_vertTC_sub {n : ℕ} (j : Fin n) {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) :
    ∀ p : CRHeisenberg n, leftYC j (vertTC f) p - vertTC (leftYC j f) p = 0 := by
  intro p
  set w := CRHeisenberg.euclidCoords n p
  have ht : fderiv ℝ (coordPull (vertTC f)) w (eyVec j) -
      ((2 * (p.horiz j).re : ℝ) : ℂ) * fderiv ℝ (coordPull (vertTC f)) w (etVec n) =
      fderiv ℝ (fderiv ℝ (coordPull f)) w (eyVec j) (etVec n) -
        ((2 * (p.horiz j).re : ℝ) : ℂ) *
          fderiv ℝ (fderiv ℝ (coordPull f)) w (etVec n) (etVec n) := by
    rw [coordPull_vertTC hf, fderiv_fderiv_apply hf w (eyVec j) (etVec n),
      fderiv_fderiv_apply hf w (etVec n) (etVec n)]
  rw [leftYC_eq_coord j (hf.vertTC.differentiable (by simp) w),
    vertTC_eq_coord ((hf.leftYC j).differentiable (by simp) w)]
  change fderiv ℝ (coordPull (vertTC f)) w (eyVec j) -
      ((2 * (p.horiz j).re : ℝ) : ℂ) * fderiv ℝ (coordPull (vertTC f)) w (etVec n) -
      fderiv ℝ (coordPull (leftYC j f)) w (etVec n) = 0
  rw [ht, fderiv_coordPull_leftYC j hf w (etVec n),
    fderiv_coordPull_snd_symm hf w (eyVec j) (etVec n)]
  have hpj : w (xIdx j) = (p.horiz j).re := by simp [w, xIdx]
  simp [hpj]

end ComplexVectorFields

end Papers.arxiv_2512_11806

end
