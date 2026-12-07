module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Vater, Katherine Rossella Foglia,
   Vittorio Colao, Alfio Borzì, "A Low-Rank Symplectic Gradient Adjustment Method for Computing
   Nash Equilibria", arXiv:2510.25716 (v2), https://arxiv.org/abs/2510.25716v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25716.GameBlockMatrices
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Papers.arxiv_2510_25716.Operators
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Low-Rank Symplectic Gradient Adjustment (LRSGA) Algorithm and Secant Error Bounds

This module formalizes the LRSGA algorithm, its fixed-point characterization, and its secant and
spectral-norm approximation bounds from Vater, Foglia, Colao, and Borzì,
*A Low-Rank Symplectic Gradient Adjustment Method for Computing Nash Equilibria*
(`arXiv:2510.25716v2`, Sections 3 and 5):

* Rank-one least-change Broyden secant updates `(eq:UpdateMixedDerivativesF)`–
  `(eq:UpdateMixedDerivativesG)`, mixed-derivative block extraction `lrsgaExtractM`,
  `lrsgaExtractN`, skew matrix `lrsgaAlpha`, and LRSGA iteration `lrsgaIterate`
  `(eq:def_sga_approx)`.
* Stationarity of fixed points of the LRSGA map (`prop:lrsga-fixed-point-zero`).
* Least-change secant error bounds (`lemma:BoundUpdates`,
  `(eq:UpdatedMixedDerivativeUpperBoundF)`–`(eq:UpdatedMixedDerivativeUpperBoundG)`).
* Block skew-symmetric spectral norm identity and approximation error bound
  `‖α_k - A(w_*)‖₂ ≤ δ` (`lemma:PropertiesSpectralNormBlockMatrices`).

## Source correspondence

* Equations `(eq:UpdateMixedDerivativesF)`–`(eq:def_sga_approx)` (`main.tex:854-889`):
  `broydenUpdate`, `lrsgaExtractM`, `lrsgaExtractN`, `lrsgaAlpha`, `lrsgaStep`, `lrsgaIterate`.
* `prop:lrsga-fixed-point-zero` (`main.tex:2301-2347`): `lrsga_fixed_point_eq_zero`.
* `lemma:BoundUpdates` (`main.tex:2358-2398`): `broydenUpdate_spectralNorm_sub_le`,
  `broydenUpdate_jacPartialGradX_spectralNorm_sub_le`,
  `broydenUpdate_jacPartialGradY_spectralNorm_sub_le`.
* `lemma:PropertiesSpectralNormBlockMatrices` (`main.tex:2402-2434`):
  `skewBlockMatrix_spectralNorm_eq`, `lrsgaAlpha_sub_gameHessianSkew_spectralNorm_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_25716

open Filter Topology
open scoped InnerProductSpace Interval Matrix

private lemma toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin v).ofLp i = (A.mulVec v.ofLp) i :=
  rfl

private lemma add_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    (A + B).toEuclideanLin v = A.toEuclideanLin v + B.toEuclideanLin v := by
  ext i
  exact congrFun (Matrix.add_mulVec A B v.ofLp) i

private lemma sub_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    (A - B).toEuclideanLin v = A.toEuclideanLin v - B.toEuclideanLin v := by
  ext i
  exact congrFun (Matrix.sub_mulVec A B v.ofLp) i

private lemma smul_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (c : ℝ) (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    (c • A).toEuclideanLin v = c • A.toEuclideanLin v := by
  ext i
  exact congrFun (Matrix.smul_mulVec c A v.ofLp) i

private lemma reindex_sub {m n m' n' : Type*} (e₁ : m ≃ m') (e₂ : n ≃ n')
    (A B : Matrix m n ℝ) :
    (A - B).reindex e₁ e₂ = A.reindex e₁ e₂ - B.reindex e₁ e₂ := by
  ext i j
  simp

section LRSGADefinitions

/-- Rank-one least-change Broyden secant update
`(eq:UpdateMixedDerivativesF)`–`(eq:UpdateMixedDerivativesG)`:
`B_{k+1} = B_k + ((Φ(w_{k+1}) - Φ(w_k) - B_k (w_{k+1} - w_k)) (w_{k+1} - w_k)ᵀ) / ‖w_{k+1} - w_k‖₂²`
(leaving `B_{k+1} = B_k` unchanged when `w_{k+1} = w_k`). -/
@[nolint defsWithUnderscore, expose]
noncomputable def broydenUpdate {d r : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r))
    (B : Matrix (Fin r) (Fin d) ℝ)
    (w wNext : EuclideanSpace ℝ (Fin d)) : Matrix (Fin r) (Fin d) ℝ :=
  if wNext = w then B else
    let s := wNext - w
    let res := Φ wNext - Φ w - B.toEuclideanLin s
    B + (1 / ‖s‖ ^ 2) • Matrix.of fun i j ↦ res.ofLp i * s.ofLp j

theorem broydenUpdate_def {d r : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r))
    (B : Matrix (Fin r) (Fin d) ℝ)
    (w wNext : EuclideanSpace ℝ (Fin d)) :
    broydenUpdate Φ B w wNext =
      if wNext = w then B else
        let s := wNext - w
        let res := Φ wNext - Φ w - B.toEuclideanLin s
        B + (1 / ‖s‖ ^ 2) • Matrix.of fun i j ↦ res.ofLp i * s.ofLp j :=
  rfl

@[simp]
theorem broydenUpdate_self {d r : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r))
    (B : Matrix (Fin r) (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    broydenUpdate Φ B w w = B :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

theorem broydenUpdate_of_ne {d r : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r))
    (B : Matrix (Fin r) (Fin d) ℝ)
    {w wNext : EuclideanSpace ℝ (Fin d)} (hne : wNext ≠ w) :
    broydenUpdate Φ B w wNext =
      let s := wNext - w
      let res := Φ wNext - Φ w - B.toEuclideanLin s
      B + (1 / ‖s‖ ^ 2) • Matrix.of fun i j ↦ res.ofLp i * s.ofLp j :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hne

/-- Extract the right `m × n` mixed-derivative block `M_k = (μ_k)_2` approximating `∂²_{xy} f`. -/
@[nolint defsWithUnderscore, expose]
def lrsgaExtractM {m n : ℕ} (μ : Matrix (Fin m) (Fin m ⊕ Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ μ i (Sum.inr j)

theorem lrsgaExtractM_def {m n : ℕ} (μ : Matrix (Fin m) (Fin m ⊕ Fin n) ℝ) :
    lrsgaExtractM μ = Matrix.of fun i j ↦ μ i (Sum.inr j) :=
  rfl

@[simp]
theorem lrsgaExtractM_apply {m n : ℕ} (μ : Matrix (Fin m) (Fin m ⊕ Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    lrsgaExtractM μ i j = μ i (Sum.inr j) :=
  rfl

/-- Extract the left `n × m` mixed-derivative block `N_k = (ν_k)_1` approximating `∂²_{yx} g`. -/
@[nolint defsWithUnderscore, expose]
def lrsgaExtractN {m n : ℕ} (ν : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun j i ↦ ν j (Sum.inl i)

theorem lrsgaExtractN_def {m n : ℕ} (ν : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ) :
    lrsgaExtractN ν = Matrix.of fun j i ↦ ν j (Sum.inl i) :=
  rfl

@[simp]
theorem lrsgaExtractN_apply {m n : ℕ} (ν : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ)
    (j : Fin n) (i : Fin m) :
    lrsgaExtractN ν j i = ν j (Sum.inl i) :=
  rfl

/-- Skew-symmetric LRSGA correction matrix
`α_k = (1/2) [[0, M_k - N_kᵀ], [N_k - M_kᵀ, 0]]` of `(eq:def_sga_approx)`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def lrsgaAlpha {m n : ℕ}
    (μ : Matrix (Fin m) (Fin m ⊕ Fin n) ℝ)
    (ν : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  lrsgaSkewMatrix (lrsgaExtractM μ) (lrsgaExtractN ν)

theorem lrsgaAlpha_def {m n : ℕ}
    (μ : Matrix (Fin m) (Fin m ⊕ Fin n) ℝ)
    (ν : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ) :
    lrsgaAlpha μ ν = lrsgaSkewMatrix (lrsgaExtractM μ) (lrsgaExtractN ν) :=
  rfl

/-- Jacobian matrix `D ∂_x f(w) ∈ ℝ^{m × (m + n)}` in Euclidean coordinates. -/
@[nolint defsWithUnderscore, expose]
noncomputable def jacPartialGradX {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m ⊕ Fin n)) :
    Matrix (Fin m) (Fin m ⊕ Fin n) ℝ :=
  Matrix.of fun i k ↦
    (fderiv ℝ (fun z ↦ partialGradX f ((sumEuclideanEquiv m n).symm z)) w
      (EuclideanSpace.single k 1)).ofLp i

theorem jacPartialGradX_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m ⊕ Fin n)) :
    jacPartialGradX f w = Matrix.of fun i k ↦
      (fderiv ℝ (fun z ↦ partialGradX f ((sumEuclideanEquiv m n).symm z)) w
        (EuclideanSpace.single k 1)).ofLp i :=
  rfl

@[simp]
theorem jacPartialGradX_apply {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m ⊕ Fin n)) (i : Fin m) (k : Fin m ⊕ Fin n) :
    jacPartialGradX f w i k =
      (fderiv ℝ (fun z ↦ partialGradX f ((sumEuclideanEquiv m n).symm z)) w
        (EuclideanSpace.single k 1)).ofLp i :=
  rfl

/-- Jacobian matrix `D ∂_y g(w) ∈ ℝ^{n × (m + n)}` in Euclidean coordinates. -/
@[nolint defsWithUnderscore, expose]
noncomputable def jacPartialGradY {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m ⊕ Fin n)) :
    Matrix (Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.of fun j k ↦
    (fderiv ℝ (fun z ↦ partialGradY g ((sumEuclideanEquiv m n).symm z)) w
      (EuclideanSpace.single k 1)).ofLp j

theorem jacPartialGradY_def {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m ⊕ Fin n)) :
    jacPartialGradY g w = Matrix.of fun j k ↦
      (fderiv ℝ (fun z ↦ partialGradY g ((sumEuclideanEquiv m n).symm z)) w
        (EuclideanSpace.single k 1)).ofLp j :=
  rfl

@[simp]
theorem jacPartialGradY_apply {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m ⊕ Fin n)) (j : Fin n) (k : Fin m ⊕ Fin n) :
    jacPartialGradY g w j k =
      (fderiv ℝ (fun z ↦ partialGradY g ((sumEuclideanEquiv m n).symm z)) w
        (EuclideanSpace.single k 1)).ofLp j :=
  rfl

/-- Extracting the right block of `jacPartialGradX f w` recovers `mixedHessianXY`. -/
theorem lrsgaExtractM_jacPartialGradX {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m ⊕ Fin n)) :
    lrsgaExtractM (jacPartialGradX f w) = mixedHessianXY f ((sumEuclideanEquiv m n).symm w) := by
  ext i j
  simp only [lrsgaExtractM, jacPartialGradX, mixedHessianXY_apply, Matrix.of_apply]
  have hcomp : (fun z ↦ partialGradX f ((sumEuclideanEquiv m n).symm z)) =
      (partialGradX f) ∘ (sumEuclideanCLE m n).symm := by
    ext z
    simp [sumEuclideanCLE_symm_apply]
  rw [hcomp, ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, sumEuclideanCLE_symm_apply, sumEuclideanCLE_symm_apply]
  have hsingle : (sumEuclideanEquiv m n).symm (EuclideanSpace.single (Sum.inr j) (1 : ℝ)) =
      (0, EuclideanSpace.single j 1) := by
    refine Prod.ext ?_ ?_
    · ext r
      simp [sumEuclideanEquiv_symm_apply_fst, EuclideanSpace.single]
    · ext r
      simp [sumEuclideanEquiv_symm_apply_snd, EuclideanSpace.single]
  rw [hsingle]

/-- Extracting the left block of `jacPartialGradY g w` recovers `mixedHessianYX`. -/
theorem lrsgaExtractN_jacPartialGradY {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin m ⊕ Fin n)) :
    lrsgaExtractN (jacPartialGradY g w) = mixedHessianYX g ((sumEuclideanEquiv m n).symm w) := by
  ext j i
  simp only [lrsgaExtractN, jacPartialGradY, mixedHessianYX_apply, Matrix.of_apply]
  have hcomp : (fun z ↦ partialGradY g ((sumEuclideanEquiv m n).symm z)) =
      (partialGradY g) ∘ (sumEuclideanCLE m n).symm := by
    ext z
    simp [sumEuclideanCLE_symm_apply]
  rw [hcomp, ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, sumEuclideanCLE_symm_apply, sumEuclideanCLE_symm_apply]
  have hsingle : (sumEuclideanEquiv m n).symm (EuclideanSpace.single (Sum.inl i) (1 : ℝ)) =
      (EuclideanSpace.single i 1, 0) := by
    refine Prod.ext ?_ ?_
    · ext r
      simp [sumEuclideanEquiv_symm_apply_fst, EuclideanSpace.single]
    · ext r
      simp [sumEuclideanEquiv_symm_apply_snd, EuclideanSpace.single]
  rw [hsingle]

/-- At exact partial-gradient Jacobians of `C²` payoffs, `lrsgaAlpha` equals
`gameHessianSkew`. -/
theorem lrsgaAlpha_jacPartialGrad_eq_gameHessianSkew {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {w : EuclideanSpace ℝ (Fin m ⊕ Fin n)}
    (hf : ContDiffAt ℝ 2 f ((sumEuclideanEquiv m n).symm w))
    (hg : ContDiffAt ℝ 2 g ((sumEuclideanEquiv m n).symm w)) :
    lrsgaAlpha (jacPartialGradX f w) (jacPartialGradY g w) =
      gameHessianSkew f g ((sumEuclideanEquiv m n).symm w) := by
  rw [lrsgaAlpha, lrsgaExtractM_jacPartialGradX, lrsgaExtractN_jacPartialGradY,
    gameHessianSkew_eq_lrsgaSkewMatrix hf hg]

/-- Single step of the LRSGA iteration `(eq:def_sga_approx)`:
`w_{k+1} = w_k - η (I - τ α_k) F(w_k)`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def lrsgaStep {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (η τ : ℝ)
    (w : EuclideanSpace ℝ (Fin m ⊕ Fin n))
    (μ : Matrix (Fin m) (Fin m ⊕ Fin n) ℝ)
    (ν : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ) :
    EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
  let F_w := sumEuclideanEquiv m n (gameGradient f g ((sumEuclideanEquiv m n).symm w))
  w - η • ((1 - τ • lrsgaAlpha μ ν).toEuclideanLin F_w)

theorem lrsgaStep_def {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (η τ : ℝ) :
    lrsgaStep f g η τ = fun w μ ν ↦
      w - η • ((1 - τ • lrsgaAlpha μ ν).toEuclideanLin
        (sumEuclideanEquiv m n (gameGradient f g ((sumEuclideanEquiv m n).symm w)))) :=
  rfl

@[simp]
theorem lrsgaStep_apply {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (η τ : ℝ)
    (w : EuclideanSpace ℝ (Fin m ⊕ Fin n))
    (μ : Matrix (Fin m) (Fin m ⊕ Fin n) ℝ)
    (ν : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ) :
    lrsgaStep f g η τ w μ ν =
      w - η • ((1 - τ • lrsgaAlpha μ ν).toEuclideanLin
        (sumEuclideanEquiv m n (gameGradient f g ((sumEuclideanEquiv m n).symm w)))) :=
  rfl

/-- Coupled LRSGA sequence `(w_k, μ_k, ν_k)` generated by `(eq:def_sga_approx)` and the rank-one
secant updates `(eq:UpdateMixedDerivativesF)`–`(eq:UpdateMixedDerivativesG)` (reindexed to
`Fin (m + n)` via `finSumFinEquiv` for the secant update). -/
@[nolint defsWithUnderscore, expose]
noncomputable def lrsgaIterate {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (η τ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin m ⊕ Fin n))
    (μ₀ : Matrix (Fin m) (Fin m ⊕ Fin n) ℝ)
    (ν₀ : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ) :
    ℕ → EuclideanSpace ℝ (Fin m ⊕ Fin n) ×
        Matrix (Fin m) (Fin m ⊕ Fin n) ℝ ×
        Matrix (Fin n) (Fin m ⊕ Fin n) ℝ
  | 0 => (w₀, μ₀, ν₀)
  | k + 1 =>
    let st := lrsgaIterate f g η τ w₀ μ₀ ν₀ k
    let w_k := st.1
    let μ_k := st.2.1
    let ν_k := st.2.2
    let w_next := lrsgaStep f g η τ w_k μ_k ν_k
    let e := finSumFinEquiv (m := m) (n := n)
    let eIso := finSumEucIso m n
    let Φx : EuclideanSpace ℝ (Fin (m + n)) → EuclideanSpace ℝ (Fin m) :=
      fun z ↦ partialGradX f ((sumEuclideanEquiv m n).symm (eIso.symm z))
    let Φy : EuclideanSpace ℝ (Fin (m + n)) → EuclideanSpace ℝ (Fin n) :=
      fun z ↦ partialGradY g ((sumEuclideanEquiv m n).symm (eIso.symm z))
    let μ_next :=
      (broydenUpdate Φx (μ_k.reindex (Equiv.refl _) e) (eIso w_k) (eIso w_next)).reindex
        (Equiv.refl _) e.symm
    let ν_next :=
      (broydenUpdate Φy (ν_k.reindex (Equiv.refl _) e) (eIso w_k) (eIso w_next)).reindex
        (Equiv.refl _) e.symm
    (w_next, μ_next, ν_next)

@[simp]
theorem lrsgaIterate_zero {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (η τ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin m ⊕ Fin n))
    (μ₀ : Matrix (Fin m) (Fin m ⊕ Fin n) ℝ)
    (ν₀ : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ) :
    lrsgaIterate f g η τ w₀ μ₀ ν₀ 0 = (w₀, μ₀, ν₀) :=
  rfl

theorem lrsgaIterate_succ {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (η τ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin m ⊕ Fin n))
    (μ₀ : Matrix (Fin m) (Fin m ⊕ Fin n) ℝ)
    (ν₀ : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ) (k : ℕ) :
    let st := lrsgaIterate f g η τ w₀ μ₀ ν₀ k
    let w_next := lrsgaStep f g η τ st.1 st.2.1 st.2.2
    let e := finSumFinEquiv (m := m) (n := n)
    let eIso := finSumEucIso m n
    let Φx : EuclideanSpace ℝ (Fin (m + n)) → EuclideanSpace ℝ (Fin m) :=
      fun z ↦ partialGradX f ((sumEuclideanEquiv m n).symm (eIso.symm z))
    let Φy : EuclideanSpace ℝ (Fin (m + n)) → EuclideanSpace ℝ (Fin n) :=
      fun z ↦ partialGradY g ((sumEuclideanEquiv m n).symm (eIso.symm z))
    lrsgaIterate f g η τ w₀ μ₀ ν₀ (k + 1) =
      (w_next,
        (broydenUpdate Φx (st.2.1.reindex (Equiv.refl _) e) (eIso st.1) (eIso w_next)).reindex
          (Equiv.refl _) e.symm,
        (broydenUpdate Φy (st.2.2.reindex (Equiv.refl _) e) (eIso st.1) (eIso w_next)).reindex
          (Equiv.refl _) e.symm) :=
  rfl

@[simp]
theorem lrsgaIterate_succ_fst {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (η τ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin m ⊕ Fin n))
    (μ₀ : Matrix (Fin m) (Fin m ⊕ Fin n) ℝ)
    (ν₀ : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ) (k : ℕ) :
    (lrsgaIterate f g η τ w₀ μ₀ ν₀ (k + 1)).1 =
      let st := lrsgaIterate f g η τ w₀ μ₀ ν₀ k
      lrsgaStep f g η τ st.1 st.2.1 st.2.2 :=
  rfl

@[simp]
theorem lrsgaIterate_succ_snd_fst {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (η τ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin m ⊕ Fin n))
    (μ₀ : Matrix (Fin m) (Fin m ⊕ Fin n) ℝ)
    (ν₀ : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ) (k : ℕ) :
    (lrsgaIterate f g η τ w₀ μ₀ ν₀ (k + 1)).2.1 =
      let st := lrsgaIterate f g η τ w₀ μ₀ ν₀ k
      let w_next := lrsgaStep f g η τ st.1 st.2.1 st.2.2
      let e := finSumFinEquiv (m := m) (n := n)
      let eIso := finSumEucIso m n
      let Φx : EuclideanSpace ℝ (Fin (m + n)) → EuclideanSpace ℝ (Fin m) :=
        fun z ↦ partialGradX f ((sumEuclideanEquiv m n).symm (eIso.symm z))
      (broydenUpdate Φx (st.2.1.reindex (Equiv.refl _) e) (eIso st.1) (eIso w_next)).reindex
        (Equiv.refl _) e.symm :=
  rfl

@[simp]
theorem lrsgaIterate_succ_snd_snd {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (η τ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin m ⊕ Fin n))
    (μ₀ : Matrix (Fin m) (Fin m ⊕ Fin n) ℝ)
    (ν₀ : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ) (k : ℕ) :
    (lrsgaIterate f g η τ w₀ μ₀ ν₀ (k + 1)).2.2 =
      let st := lrsgaIterate f g η τ w₀ μ₀ ν₀ k
      let w_next := lrsgaStep f g η τ st.1 st.2.1 st.2.2
      let e := finSumFinEquiv (m := m) (n := n)
      let eIso := finSumEucIso m n
      let Φy : EuclideanSpace ℝ (Fin (m + n)) → EuclideanSpace ℝ (Fin n) :=
        fun z ↦ partialGradY g ((sumEuclideanEquiv m n).symm (eIso.symm z))
      (broydenUpdate Φy (st.2.2.reindex (Equiv.refl _) e) (eIso st.1) (eIso w_next)).reindex
        (Equiv.refl _) e.symm :=
  rfl

end LRSGADefinitions

section LRSGALemmas

/-- **Proposition (`prop:lrsga-fixed-point-zero`)**: if `η ≠ 0` and the LRSGA step satisfies
`w_{k+1} = w_k`, then `F(w_k) = 0`. -/
theorem lrsga_fixed_point_eq_zero {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {η τ : ℝ} (hη : η ≠ 0)
    {w : EuclideanSpace ℝ (Fin m ⊕ Fin n)}
    {μ : Matrix (Fin m) (Fin m ⊕ Fin n) ℝ}
    {ν : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ}
    (hfix : lrsgaStep f g η τ w μ ν = w) :
    gameGradient f g ((sumEuclideanEquiv m n).symm w) = 0 := by
  set F_w := sumEuclideanEquiv m n (gameGradient f g ((sumEuclideanEquiv m n).symm w))
  have hstep0 : (1 - τ • lrsgaAlpha μ ν).toEuclideanLin F_w = 0 := by
    have h1 : w - η • ((1 - τ • lrsgaAlpha μ ν).toEuclideanLin F_w) = w := hfix
    rw [sub_eq_self, smul_eq_zero] at h1
    exact h1.resolve_left hη
  have hskew : (lrsgaAlpha μ ν)ᵀ = -lrsgaAlpha μ ν :=
    lrsgaSkewMatrix_transpose (lrsgaExtractM μ) (lrsgaExtractN ν)
  have hadj : ContinuousLinearMap.adjoint
      (LinearMap.toContinuousLinearMap (lrsgaAlpha μ ν).toEuclideanLin) =
      -LinearMap.toContinuousLinearMap (lrsgaAlpha μ ν).toEuclideanLin := by
    apply ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hconj : (lrsgaAlpha μ ν)ᴴ = -lrsgaAlpha μ ν := by
      ext i j
      have h := congrFun (congrFun hskew i) j
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      simp [Matrix.conjTranspose_apply, h]
    have h1 : ⟪(lrsgaAlpha μ ν)ᴴ.toEuclideanLin x, y⟫_ℝ =
        ⟪x, (lrsgaAlpha μ ν).toEuclideanLin y⟫_ℝ := by
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    rw [hconj, map_neg, LinearMap.neg_apply, inner_neg_left] at h1
    have h2 : ⟪x, (lrsgaAlpha μ ν).toEuclideanLin y⟫_ℝ =
        -⟪(lrsgaAlpha μ ν).toEuclideanLin x, y⟫_ℝ := h1.symm
    simpa [real_inner_comm] using h2
  have hFw0 : F_w = 0 := by
    have hsq : ‖F_w‖ ^ 2 + τ ^ 2 * ‖(lrsgaAlpha μ ν).toEuclideanLin F_w‖ ^ 2 = 0 := by
      change ‖F_w‖ ^ 2 +
        τ ^ 2 * ‖(LinearMap.toContinuousLinearMap (lrsgaAlpha μ ν).toEuclideanLin) F_w‖ ^ 2 = 0
      rw [← norm_sub_smul_skew_sq hadj τ F_w]
      have hsub_eq : F_w -
          τ • (LinearMap.toContinuousLinearMap (lrsgaAlpha μ ν).toEuclideanLin) F_w =
          (1 - τ • lrsgaAlpha μ ν).toEuclideanLin F_w := by
        ext i
        simp [toEuclideanLin_apply]
      rw [hsub_eq, hstep0, norm_zero, sq, mul_zero]
    have hnorm0 : ‖F_w‖ = 0 := by
      have : 0 ≤ τ ^ 2 * ‖(lrsgaAlpha μ ν).toEuclideanLin F_w‖ ^ 2 := by positivity
      nlinarith [norm_nonneg F_w]
    exact norm_eq_zero.mp hnorm0
  apply (sumEuclideanEquiv m n).injective
  rw [map_zero]
  exact hFw0

/-- Jacobian matrix of `Φ : EuclideanSpace ℝ d → EuclideanSpace ℝ r` at `w`. -/
@[nolint defsWithUnderscore, expose]
noncomputable def jacobianMatrix {d r : Type*} [DecidableEq d]
    (Φ : EuclideanSpace ℝ d → EuclideanSpace ℝ r)
    (w : EuclideanSpace ℝ d) : Matrix r d ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ Φ w (EuclideanSpace.single j 1)).ofLp i

theorem jacobianMatrix_def {d r : Type*} [DecidableEq d]
    (Φ : EuclideanSpace ℝ d → EuclideanSpace ℝ r)
    (w : EuclideanSpace ℝ d) :
    jacobianMatrix Φ w =
      Matrix.of fun i j ↦ (fderiv ℝ Φ w (EuclideanSpace.single j 1)).ofLp i :=
  rfl

@[simp]
theorem jacobianMatrix_apply {d r : Type*} [DecidableEq d]
    (Φ : EuclideanSpace ℝ d → EuclideanSpace ℝ r)
    (w : EuclideanSpace ℝ d) (i : r) (j : d) :
    jacobianMatrix Φ w i j = (fderiv ℝ Φ w (EuclideanSpace.single j 1)).ofLp i :=
  rfl

/-- Linear action of `jacobianMatrix Φ w` coincides with the Fréchet derivative `fderiv ℝ Φ w`. -/
theorem jacobianMatrix_toEuclideanLin {d r : Type*} [Fintype d] [DecidableEq d]
    {Φ : EuclideanSpace ℝ d → EuclideanSpace ℝ r}
    {w : EuclideanSpace ℝ d} (v : EuclideanSpace ℝ d) :
    (jacobianMatrix Φ w).toEuclideanLin v = fderiv ℝ Φ w v := by
  ext i
  have hv : v = ∑ j : d, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    have hsum := map_sum (WithLp.linearEquiv 2 ℝ (d → ℝ))
      (fun j : d ↦ v.ofLp j • EuclideanSpace.single j (1 : ℝ)) Finset.univ
    change v.ofLp k = (∑ j : d, v.ofLp j • EuclideanSpace.single j (1 : ℝ)).ofLp k
    rw [show (∑ j : d, v.ofLp j • EuclideanSpace.single j (1 : ℝ)).ofLp =
        ∑ j : d, (v.ofLp j • EuclideanSpace.single j (1 : ℝ)).ofLp from hsum]
    simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  conv_rhs => rw [hv]
  have hsum_f : (∑ j : d, v.ofLp j • fderiv ℝ Φ w (EuclideanSpace.single j 1)).ofLp =
      ∑ j : d, (v.ofLp j • fderiv ℝ Φ w (EuclideanSpace.single j 1)).ofLp :=
    map_sum (WithLp.linearEquiv 2 ℝ (r → ℝ)) _ Finset.univ
  simp only [jacobianMatrix, toEuclideanLin_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, map_sum, map_smul]
  rw [show (∑ x : d, v.ofLp x • fderiv ℝ Φ w (EuclideanSpace.single x 1)).ofLp =
      ∑ x : d, (v.ofLp x • fderiv ℝ Φ w (EuclideanSpace.single x 1)).ofLp from hsum_f]
  simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Lemma (`lemma:BoundUpdates`)**: on a convex set `Ω ⊆ ℝ^d` with `w_k, w_{k+1}, w_* ∈ Ω`,
if `Φ` is `C¹` on an open neighbourhood of `Ω` and `jacobianMatrix Φ` is `L_DΦ`-Lipschitz on `Ω`
in `Matrix.spectralNorm`, then
`‖B_{k+1} - DΦ(w_*)‖₂ ≤ ‖B_k - DΦ(w_*)‖₂ + 2 * L_DΦ * max ‖w_{k+1} - w_*‖ ‖w_k - w_*‖`. -/
theorem broydenUpdate_spectralNorm_sub_le {d r : ℕ}
    {U Ω : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩ_sub : Ω ⊆ U)
    (hΩ_conv : Convex ℝ Ω)
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r)}
    (hΦ_c1 : ContDiffOn ℝ 1 Φ U)
    {LDΦ : ℝ} (hLDΦ_nn : 0 ≤ LDΦ)
    (hLDΦ : ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω →
      (jacobianMatrix Φ x - jacobianMatrix Φ y).spectralNorm ≤ LDΦ * ‖x - y‖)
    {w_k w_next wStar : EuclideanSpace ℝ (Fin d)}
    (hwk : w_k ∈ Ω) (hwn : w_next ∈ Ω) (hws : wStar ∈ Ω)
    (B_k : Matrix (Fin r) (Fin d) ℝ) :
    (broydenUpdate Φ B_k w_k w_next - jacobianMatrix Φ wStar).spectralNorm ≤
      (B_k - jacobianMatrix Φ wStar).spectralNorm +
        2 * LDΦ * max ‖w_next - wStar‖ ‖w_k - wStar‖ := by
  set s : EuclideanSpace ℝ (Fin d) := w_next - w_k
  by_cases hs0 : s = 0
  · have hwn_eq : w_next = w_k := sub_eq_zero.mp hs0
    have hupd_eq : broydenUpdate Φ B_k w_k w_next = B_k := by
      simp [broydenUpdate, hwn_eq]
    rw [hupd_eq]
    have hnn : 0 ≤ 2 * LDΦ * max ‖w_next - wStar‖ ‖w_k - wStar‖ :=
      mul_nonneg (by positivity) (le_max_of_le_right (norm_nonneg _))
    linarith
  · have hwn_ne : w_next ≠ w_k := sub_ne_zero.mp hs0
    have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have hsn_sq : 0 < ‖s‖ ^ 2 := sq_pos_of_pos hsn
    set J_k := jacobianMatrix Φ w_k
    set J_star := jacobianMatrix Φ wStar
    set res : EuclideanSpace ℝ (Fin r) := Φ w_next - Φ w_k - B_k.toEuclideanLin s
    rw [Matrix.spectralNorm_le_iff (by
      have := Matrix.spectralNorm_nonneg (B_k - J_star)
      have : 0 ≤ max ‖w_next - wStar‖ ‖w_k - wStar‖ := le_max_of_le_right (norm_nonneg _)
      positivity)]
    intro v
    let Pperp := (Submodule.span ℝ ({s} : Set (EuclideanSpace ℝ (Fin d))))ᗮ.starProjection
    have hPperp_apply : Pperp v = v - (⟪s, v⟫_ℝ / ‖s‖ ^ 2) • s := by
      have h1 := Submodule.starProjection_orthogonal_val
        (K := Submodule.span ℝ ({s} : Set (EuclideanSpace ℝ (Fin d)))) v
      rw [Submodule.starProjection_singleton] at h1
      exact h1
    have hPperp_norm : ‖Pperp v‖ ≤ ‖v‖ :=
      (Pperp.le_opNorm v).trans
        (mul_le_of_le_one_left (norm_nonneg v) (Submodule.starProjection_norm_le _))
    have hdecomp : (broydenUpdate Φ B_k w_k w_next - J_star).toEuclideanLin v =
        (B_k - J_star).toEuclideanLin (Pperp v) +
          (⟪s, v⟫_ℝ / ‖s‖ ^ 2) • ((J_k - J_star).toEuclideanLin s +
            (Φ w_next - Φ w_k - J_k.toEuclideanLin s)) := by
      have hbu : broydenUpdate Φ B_k w_k w_next =
          B_k + (1 / ‖s‖ ^ 2) • Matrix.of fun i j ↦ res.ofLp i * s.ofLp j := by
        simp [broydenUpdate, hwn_ne, s, res]
      have hinner_sum : ∑ x : Fin d, s.ofLp x * v.ofLp x = ⟪s, v⟫_ℝ := by
        simp [PiLp.inner_apply, mul_comm]
      have hrank1 : ((1 / ‖s‖ ^ 2) • Matrix.of fun i j ↦ res.ofLp i * s.ofLp j).toEuclideanLin v =
          (⟪s, v⟫_ℝ / ‖s‖ ^ 2) • res := by
        ext i
        rw [smul_toEuclideanLin_apply, PiLp.smul_apply, PiLp.smul_apply, toEuclideanLin_apply,
          Matrix.mulVec, dotProduct]
        have hsum_eq : ∑ j : Fin d, (Matrix.of fun i j ↦ res.ofLp i * s.ofLp j) i j * v.ofLp j =
            res.ofLp i * ⟪s, v⟫_ℝ := by
          simp only [Matrix.of_apply, mul_assoc, ← Finset.mul_sum, hinner_sum]
        rw [hsum_eq, smul_eq_mul, smul_eq_mul]
        ring
      have hlin1 : (broydenUpdate Φ B_k w_k w_next - J_star).toEuclideanLin v =
          (B_k - J_star).toEuclideanLin v + (⟪s, v⟫_ℝ / ‖s‖ ^ 2) • res := by
        rw [hbu, show B_k + ((1 / ‖s‖ ^ 2) • Matrix.of fun i j ↦ res.ofLp i * s.ofLp j) - J_star =
          (B_k - J_star) + (1 / ‖s‖ ^ 2) • Matrix.of fun i j ↦ res.ofLp i * s.ofLp j by abel,
          add_toEuclideanLin_apply, hrank1]
      have hlin2 : (B_k - J_star).toEuclideanLin (Pperp v) =
          (B_k - J_star).toEuclideanLin v -
            (⟪s, v⟫_ℝ / ‖s‖ ^ 2) • (B_k - J_star).toEuclideanLin s := by
        rw [hPperp_apply, map_sub, map_smul]
      have hres_eq : res = (Φ w_next - Φ w_k - J_k.toEuclideanLin s) +
          (J_k - J_star).toEuclideanLin s - (B_k - J_star).toEuclideanLin s := by
        dsimp [res]
        rw [sub_toEuclideanLin_apply, sub_toEuclideanLin_apply]
        abel
      simp only [hlin1, hlin2, hres_eq, smul_sub, smul_add]
      abel
    have htaylor : ‖Φ w_next - Φ w_k - J_k.toEuclideanLin s‖ ≤ (1 / 2 : ℝ) * LDΦ * ‖s‖ ^ 2 := by
      let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ w_k + t • s
      have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ht ↦
        hΩ_conv.segment_subset hwk hwn (segment_eq_image' ℝ w_k w_next ▸ ⟨t, ht, rfl⟩)
      have hΦ_diff_U : ∀ u ∈ U, DifferentiableAt ℝ Φ u := fun u hu ↦
        (hΦ_c1.differentiableOn one_ne_zero u hu).differentiableAt (hU.mem_nhds hu)
      have hdΦ_cont : ContinuousOn (fderiv ℝ Φ) U :=
        hΦ_c1.continuousOn_fderiv_of_isOpen hU le_rfl
      let ψ : ℝ → EuclideanSpace ℝ (Fin r) := fun t ↦ fderiv ℝ Φ (γ t) s - J_k.toEuclideanLin s
      have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
      have hψ_on : ContinuousOn ψ (Set.Icc 0 1) :=
        ((ContinuousLinearMap.apply ℝ _ s).continuous.comp_continuousOn
          (hdΦ_cont.comp hγ_cont.continuousOn fun t ht ↦ hΩ_sub (hγ_mem t ht))).sub
          continuousOn_const
      have hftc : (∫ t in (0 : ℝ)..1, ψ t) = Φ w_next - Φ w_k - J_k.toEuclideanLin s := by
        have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun u ↦ Φ (γ u) - u • J_k.toEuclideanLin s) (ψ t) t := by
          intro t ht
          rw [Set.uIcc_of_le zero_le_one] at ht
          have hγ_deriv : HasDerivAt γ s t := by
            simpa [γ] using ((hasDerivAt_id t).smul_const s).const_add w_k
          have h1 := (hΦ_diff_U (γ t) (hΩ_sub (hγ_mem t ht))).hasFDerivAt.comp_hasDerivAt t hγ_deriv
          have h2 : HasDerivAt (fun u : ℝ ↦ u • J_k.toEuclideanLin s) (J_k.toEuclideanLin s) t := by
            simpa using (hasDerivAt_id t).smul_const (J_k.toEuclideanLin s)
          exact h1.sub h2
        have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (hψ_on.intervalIntegrable_of_Icc zero_le_one)
        rw [heq]
        dsimp [γ, s]
        simp only [one_smul, zero_smul, add_sub_cancel, add_zero]
        abel
      have hψ_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖ψ t‖ ≤ (LDΦ * ‖s‖ ^ 2) * t := by
        intro t ht
        have h1 : ψ t = (jacobianMatrix Φ (γ t) - J_k).toEuclideanLin s := by
          rw [sub_toEuclideanLin_apply, jacobianMatrix_toEuclideanLin]
        rw [h1]
        have h2 := Matrix.norm_toEuclideanLin_le_spectralNorm (jacobianMatrix Φ (γ t) - J_k) s
        have h3 := hLDΦ (hγ_mem t ht) hwk
        have hγ_sub : γ t - w_k = t • s := add_sub_cancel_left w_k (t • s)
        rw [hγ_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at h3
        calc ‖(jacobianMatrix Φ (γ t) - J_k).toEuclideanLin s‖
            ≤ (jacobianMatrix Φ (γ t) - J_k).spectralNorm * ‖s‖ := h2
          _ ≤ (LDΦ * (t * ‖s‖)) * ‖s‖ :=
              mul_le_mul_of_nonneg_right h3 (norm_nonneg s)
          _ = (LDΦ * ‖s‖ ^ 2) * t := by ring
      rw [← hftc]
      calc ‖∫ t in (0 : ℝ)..1, ψ t‖
          ≤ ∫ t in (0 : ℝ)..1, ‖ψ t‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ t in (0 : ℝ)..1, (LDΦ * ‖s‖ ^ 2) * t :=
            intervalIntegral.integral_mono_on zero_le_one
              (hψ_on.norm.intervalIntegrable_of_Icc zero_le_one)
              ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
              hψ_norm
        _ = (LDΦ * ‖s‖ ^ 2) * ∫ t in (0 : ℝ)..1, t :=
            intervalIntegral.integral_const_mul _ _
        _ = (1 / 2 : ℝ) * LDΦ * ‖s‖ ^ 2 := by
            rw [integral_id]
            ring
    have hcoeff_bd : |⟪s, v⟫_ℝ / ‖s‖ ^ 2| ≤ ‖v‖ / ‖s‖ := by
      rw [abs_div, abs_of_pos hsn_sq]
      calc |⟪s, v⟫_ℝ| / ‖s‖ ^ 2
          ≤ (‖s‖ * ‖v‖) / ‖s‖ ^ 2 :=
            div_le_div_of_nonneg_right (abs_real_inner_le_norm s v) hsn_sq.le
        _ = ‖v‖ / ‖s‖ := by field_simp [hsn.ne']
    have hJk_bd : ‖(J_k - J_star).toEuclideanLin s‖ ≤ LDΦ * ‖w_k - wStar‖ * ‖s‖ :=
      (Matrix.norm_toEuclideanLin_le_spectralNorm (J_k - J_star) s).trans
        (mul_le_mul_of_nonneg_right (hLDΦ hwk hws) (norm_nonneg s))
    have hterm1 : ‖(B_k - J_star).toEuclideanLin (Pperp v)‖ ≤
        (B_k - J_star).spectralNorm * ‖v‖ :=
      (Matrix.norm_toEuclideanLin_le_spectralNorm (B_k - J_star) (Pperp v)).trans
        (mul_le_mul_of_nonneg_left hPperp_norm (Matrix.spectralNorm_nonneg _))
    have hterm2 : ‖(⟪s, v⟫_ℝ / ‖s‖ ^ 2) • ((J_k - J_star).toEuclideanLin s +
        (Φ w_next - Φ w_k - J_k.toEuclideanLin s))‖ ≤
        LDΦ * (‖w_k - wStar‖ + (1 / 2 : ℝ) * ‖s‖) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hsum_bd : ‖(J_k - J_star).toEuclideanLin s +
          (Φ w_next - Φ w_k - J_k.toEuclideanLin s)‖ ≤
          LDΦ * (‖w_k - wStar‖ + (1 / 2 : ℝ) * ‖s‖) * ‖s‖ := by
        calc ‖(J_k - J_star).toEuclideanLin s +
              (Φ w_next - Φ w_k - J_k.toEuclideanLin s)‖
            ≤ ‖(J_k - J_star).toEuclideanLin s‖ +
              ‖Φ w_next - Φ w_k - J_k.toEuclideanLin s‖ := norm_add_le _ _
          _ ≤ LDΦ * ‖w_k - wStar‖ * ‖s‖ + (1 / 2 : ℝ) * LDΦ * ‖s‖ ^ 2 :=
              add_le_add hJk_bd htaylor
          _ = LDΦ * (‖w_k - wStar‖ + (1 / 2 : ℝ) * ‖s‖) * ‖s‖ := by ring
      calc |⟪s, v⟫_ℝ / ‖s‖ ^ 2| *
            ‖(J_k - J_star).toEuclideanLin s + (Φ w_next - Φ w_k - J_k.toEuclideanLin s)‖
          ≤ (‖v‖ / ‖s‖) * (LDΦ * (‖w_k - wStar‖ + (1 / 2 : ℝ) * ‖s‖) * ‖s‖) :=
            mul_le_mul hcoeff_bd hsum_bd (norm_nonneg _) (by positivity)
        _ = LDΦ * (‖w_k - wStar‖ + (1 / 2 : ℝ) * ‖s‖) * ‖v‖ := by field_simp [hsn.ne']
    have hs_tri : ‖s‖ ≤ 2 * max ‖w_next - wStar‖ ‖w_k - wStar‖ := by
      have h1 : ‖w_next - w_k‖ ≤ ‖w_next - wStar‖ + ‖wStar - w_k‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [norm_sub_rev wStar w_k] at h1
      have h2 := le_max_left ‖w_next - wStar‖ ‖w_k - wStar‖
      have h3 := le_max_right ‖w_next - wStar‖ ‖w_k - wStar‖
      dsimp [s]
      linarith
    have hcomb : ‖w_k - wStar‖ + (1 / 2 : ℝ) * ‖s‖ ≤ 2 * max ‖w_next - wStar‖ ‖w_k - wStar‖ := by
      have h3 := le_max_right ‖w_next - wStar‖ ‖w_k - wStar‖
      linarith
    rw [hdecomp]
    calc ‖(B_k - J_star).toEuclideanLin (Pperp v) +
          (⟪s, v⟫_ℝ / ‖s‖ ^ 2) • ((J_k - J_star).toEuclideanLin s +
            (Φ w_next - Φ w_k - J_k.toEuclideanLin s))‖
        ≤ ‖(B_k - J_star).toEuclideanLin (Pperp v)‖ +
          ‖(⟪s, v⟫_ℝ / ‖s‖ ^ 2) • ((J_k - J_star).toEuclideanLin s +
            (Φ w_next - Φ w_k - J_k.toEuclideanLin s))‖ := norm_add_le _ _
      _ ≤ (B_k - J_star).spectralNorm * ‖v‖ +
          LDΦ * (‖w_k - wStar‖ + (1 / 2 : ℝ) * ‖s‖) * ‖v‖ := add_le_add hterm1 hterm2
      _ ≤ (B_k - J_star).spectralNorm * ‖v‖ +
          LDΦ * (2 * max ‖w_next - wStar‖ ‖w_k - wStar‖) * ‖v‖ := by
          gcongr
      _ = ((B_k - J_star).spectralNorm +
          2 * LDΦ * max ‖w_next - wStar‖ ‖w_k - wStar‖) * ‖v‖ := by ring

/-- **Lemma (`lemma:PropertiesSpectralNormBlockMatrices`, Part 1)**: the spectral norm of the
block skew-symmetric matrix `[[0, C], [-Cᵀ, 0]]` equals `C.spectralNorm`. -/
theorem skewBlockMatrix_spectralNorm_eq {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) C (-Cᵀ) 0).spectralNorm =
      C.spectralNorm := by
  let B : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Matrix.fromBlocks 0 C (-Cᵀ) 0
  refine le_antisymm ?_ ?_
  · rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg C)]
    intro z
    set w := (sumEuclideanEquiv m n).symm z
    have hz_eq : z = sumEuclideanEquiv m n w := ((sumEuclideanEquiv m n).apply_symm_apply z).symm
    have hBz : B.toEuclideanLin z =
        sumEuclideanEquiv m n (C.toEuclideanLin w.2, -(Cᵀ.toEuclideanLin w.1)) := by
      rw [hz_eq]
      ext k
      cases k with
      | inl i =>
        simp [B, sumEuclideanEquiv_apply_inl, sumEuclideanEquiv_apply_inr,
          toEuclideanLin_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
      | inr j =>
        simp [B, sumEuclideanEquiv_apply_inl, sumEuclideanEquiv_apply_inr,
          toEuclideanLin_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    have hsq : ‖B.toEuclideanLin z‖ ^ 2 ≤ (C.spectralNorm * ‖z‖) ^ 2 := by
      rw [hBz, norm_sumEuclideanEquiv_sq, norm_neg, hz_eq, mul_pow, norm_sumEuclideanEquiv_sq]
      dsimp only
      have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm C w.2
      have h2 := Matrix.norm_toEuclideanLin_le_spectralNorm Cᵀ w.1
      rw [Matrix.spectralNorm_transpose] at h2
      have h1_sq : ‖C.toEuclideanLin w.2‖ ^ 2 ≤ C.spectralNorm ^ 2 * ‖w.2‖ ^ 2 := by
        nlinarith [norm_nonneg (C.toEuclideanLin w.2), norm_nonneg w.2,
          Matrix.spectralNorm_nonneg C]
      have h2_sq : ‖Cᵀ.toEuclideanLin w.1‖ ^ 2 ≤ C.spectralNorm ^ 2 * ‖w.1‖ ^ 2 := by
        nlinarith [norm_nonneg (Cᵀ.toEuclideanLin w.1), norm_nonneg w.1,
          Matrix.spectralNorm_nonneg C]
      nlinarith
    nlinarith [norm_nonneg (B.toEuclideanLin z),
      mul_nonneg (Matrix.spectralNorm_nonneg C) (norm_nonneg z)]
  · rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg B)]
    intro y
    set z : EuclideanSpace ℝ (Fin m ⊕ Fin n) := sumEuclideanEquiv m n (0, y)
    have hBz_norm : ‖C.toEuclideanLin y‖ ≤ ‖B.toEuclideanLin z‖ := by
      have hBz : B.toEuclideanLin z = sumEuclideanEquiv m n (C.toEuclideanLin y, 0) := by
        ext k
        cases k with
        | inl i =>
          simp [B, z, sumEuclideanEquiv_apply_inl, sumEuclideanEquiv_apply_inr,
            toEuclideanLin_apply, Matrix.mulVec, dotProduct,
            Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
        | inr j =>
          simp [B, z, sumEuclideanEquiv_apply_inl, sumEuclideanEquiv_apply_inr,
            toEuclideanLin_apply, Matrix.mulVec, dotProduct,
            Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
      rw [hBz]
      exact norm_fst_le_sumEuclideanEquiv (C.toEuclideanLin y, (0 : EuclideanSpace ℝ (Fin n)))
    have hz_norm : ‖z‖ = ‖y‖ := by
      have hsq : ‖z‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [show z = sumEuclideanEquiv m n (0, y) from rfl, norm_sumEuclideanEquiv_sq]
        simp
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    calc ‖C.toEuclideanLin y‖
        ≤ ‖B.toEuclideanLin z‖ := hBz_norm
      _ ≤ B.spectralNorm * ‖z‖ := Matrix.norm_toEuclideanLin_le_spectralNorm B z
      _ = B.spectralNorm * ‖y‖ := by rw [hz_norm]

/-- **Lemma (`lemma:PropertiesSpectralNormBlockMatrices`, Part 2)**: if
`‖μ_k - D ∂_x f(w_*)‖₂ ≤ δ` and `‖ν_k - D ∂_y g(w_*)‖₂ ≤ δ`, then
`‖α_k - A(w_*)‖₂ ≤ δ`. -/
theorem lrsgaAlpha_sub_gameHessianSkew_spectralNorm_le {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {wStar : EuclideanSpace ℝ (Fin m ⊕ Fin n)}
    (hf : ContDiffAt ℝ 2 f ((sumEuclideanEquiv m n).symm wStar))
    (hg : ContDiffAt ℝ 2 g ((sumEuclideanEquiv m n).symm wStar))
    {μ : Matrix (Fin m) (Fin m ⊕ Fin n) ℝ}
    {ν : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ} {δ : ℝ}
    (hμ : (μ - jacPartialGradX f wStar).spectralNorm ≤ δ)
    (hν : (ν - jacPartialGradY g wStar).spectralNorm ≤ δ) :
    (lrsgaAlpha μ ν -
      gameHessianSkew f g ((sumEuclideanEquiv m n).symm wStar)).spectralNorm ≤ δ := by
  have hA_eq := lrsgaAlpha_jacPartialGrad_eq_gameHessianSkew hf hg
  rw [← hA_eq]
  set dM : Matrix (Fin m) (Fin n) ℝ := lrsgaExtractM μ - lrsgaExtractM (jacPartialGradX f wStar)
  set dN : Matrix (Fin n) (Fin m) ℝ := lrsgaExtractN ν - lrsgaExtractN (jacPartialGradY g wStar)
  set C : Matrix (Fin m) (Fin n) ℝ := (1 / 2 : ℝ) • (dM - dNᵀ)
  have hdiff_block :
      lrsgaAlpha μ ν - lrsgaAlpha (jacPartialGradX f wStar) (jacPartialGradY g wStar) =
        Matrix.fromBlocks 0 C (-Cᵀ) 0 := by
    ext i j
    cases i <;> cases j <;>
      simp [lrsgaAlpha, lrsgaSkewMatrix_apply₁₁, lrsgaSkewMatrix_apply₁₂,
        lrsgaSkewMatrix_apply₂₁, lrsgaSkewMatrix_apply₂₂, C, dM, dN,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] <;> ring
  have hdM_le : dM.spectralNorm ≤ (μ - jacPartialGradX f wStar).spectralNorm := by
    rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg _)]
    intro y
    let z : EuclideanSpace ℝ (Fin m ⊕ Fin n) := sumEuclideanEquiv m n (0, y)
    have hz_norm : ‖z‖ = ‖y‖ := by
      have hsq : ‖z‖ ^ 2 = ‖y‖ ^ 2 := by simp [z, norm_sumEuclideanEquiv_sq]
      nlinarith [norm_nonneg z, norm_nonneg y]
    have h_eq : dM.toEuclideanLin y = (μ - jacPartialGradX f wStar).toEuclideanLin z := by
      ext i
      simp [dM, lrsgaExtractM, z, sumEuclideanEquiv_apply_inl, sumEuclideanEquiv_apply_inr,
        toEuclideanLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        sub_mul, Finset.sum_sub_distrib]
    rw [h_eq, ← hz_norm]
    exact Matrix.norm_toEuclideanLin_le_spectralNorm _ z
  have hdN_le : dN.spectralNorm ≤ (ν - jacPartialGradY g wStar).spectralNorm := by
    rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg _)]
    intro x
    let z : EuclideanSpace ℝ (Fin m ⊕ Fin n) := sumEuclideanEquiv m n (x, 0)
    have hz_norm : ‖z‖ = ‖x‖ := by
      have hsq : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by simp [z, norm_sumEuclideanEquiv_sq]
      nlinarith [norm_nonneg z, norm_nonneg x]
    have h_eq : dN.toEuclideanLin x = (ν - jacPartialGradY g wStar).toEuclideanLin z := by
      ext j
      simp [dN, lrsgaExtractN, z, sumEuclideanEquiv_apply_inl, sumEuclideanEquiv_apply_inr,
        toEuclideanLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        sub_mul, Finset.sum_sub_distrib]
    rw [h_eq, ← hz_norm]
    exact Matrix.norm_toEuclideanLin_le_spectralNorm _ z
  rw [hdiff_block, skewBlockMatrix_spectralNorm_eq]
  calc C.spectralNorm
      = |(1 / 2 : ℝ)| * (dM - dNᵀ).spectralNorm := Matrix.spectralNorm_smul _ _
    _ = (1 / 2 : ℝ) * (dM - dNᵀ).spectralNorm := by norm_num
    _ ≤ (1 / 2 : ℝ) * (dM.spectralNorm + dNᵀ.spectralNorm) :=
        mul_le_mul_of_nonneg_left (Matrix.spectralNorm_sub_le _ _) (by norm_num)
    _ = (1 / 2 : ℝ) * (dM.spectralNorm + dN.spectralNorm) := by
        rw [Matrix.spectralNorm_transpose]
    _ ≤ (1 / 2 : ℝ) * (δ + δ) := by linarith
    _ = δ := by ring

private lemma jacobianMatrix_comp_finSumEucIso {r m n : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin m ⊕ Fin n) → EuclideanSpace ℝ (Fin r))
    (w : EuclideanSpace ℝ (Fin m ⊕ Fin n)) :
    jacobianMatrix (fun z ↦ Ψ ((finSumEucIso m n).symm z)) (finSumEucIso m n w) =
      (jacobianMatrix Ψ w).reindex (Equiv.refl (Fin r)) finSumFinEquiv := by
  let e := finSumFinEquiv (m := m) (n := n)
  let eIso := finSumEucIso m n
  ext i k
  simp only [jacobianMatrix, Matrix.of_apply, Matrix.reindex_apply, Equiv.refl_symm,
    Equiv.coe_refl]
  have hcomp : (fun z ↦ Ψ (eIso.symm z)) = Ψ ∘ eIso.toContinuousLinearEquiv.symm := rfl
  have hsingle : eIso.symm (EuclideanSpace.single k (1 : ℝ)) =
      EuclideanSpace.single (e.symm k) (1 : ℝ) := by
    ext j
    simp only [eIso, finSumEucIso_symm_apply, EuclideanSpace.single]
    by_cases hjk : j = e.symm k
    · subst hjk
      simp [e]
    · have hejk : finSumFinEquiv j ≠ k := fun h ↦ hjk (by rw [← h, e.symm_apply_apply])
      simp [hjk, hejk]
  rw [hcomp, ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  change ((fderiv ℝ Ψ (eIso.symm (eIso w))) (eIso.symm (EuclideanSpace.single k 1))).ofLp i = _
  rw [hsingle, eIso.symm_apply_apply]
  rfl

/-- **Lemma (`lemma:BoundUpdates`, `(eq:UpdatedMixedDerivativeUpperBoundF)`)**: specialization of
`broydenUpdate_spectralNorm_sub_le` to the player-1 secant matrix `μ_k` in `ℝ^{m × (m + n)}`. -/
theorem broydenUpdate_jacPartialGradX_spectralNorm_sub_le {m n : ℕ}
    {U Ω : Set (EuclideanSpace ℝ (Fin m ⊕ Fin n))} (hU : IsOpen U) (hΩ_sub : Ω ⊆ U)
    (hΩ_conv : Convex ℝ Ω)
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hdx_c1 : ContDiffOn ℝ 1 (fun z ↦ partialGradX f ((sumEuclideanEquiv m n).symm z)) U)
    {LDf : ℝ} (hLDf_nn : 0 ≤ LDf)
    (hLDf : ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω →
      (jacPartialGradX f x - jacPartialGradX f y).spectralNorm ≤ LDf * ‖x - y‖)
    {w_k w_next wStar : EuclideanSpace ℝ (Fin m ⊕ Fin n)}
    (hwk : w_k ∈ Ω) (hwn : w_next ∈ Ω) (hws : wStar ∈ Ω)
    (μ_k : Matrix (Fin m) (Fin m ⊕ Fin n) ℝ) :
    let e := finSumFinEquiv (m := m) (n := n)
    let eIso := finSumEucIso m n
    let Φx : EuclideanSpace ℝ (Fin (m + n)) → EuclideanSpace ℝ (Fin m) :=
      fun z ↦ partialGradX f ((sumEuclideanEquiv m n).symm (eIso.symm z))
    let μ_next :=
      (broydenUpdate Φx (μ_k.reindex (Equiv.refl _) e) (eIso w_k) (eIso w_next)).reindex
        (Equiv.refl _) e.symm
    (μ_next - jacPartialGradX f wStar).spectralNorm ≤
      (μ_k - jacPartialGradX f wStar).spectralNorm +
        2 * LDf * max ‖w_next - wStar‖ ‖w_k - wStar‖ := by
  intro e eIso Φx μ_next
  let Ψx : EuclideanSpace ℝ (Fin m ⊕ Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun z ↦ partialGradX f ((sumEuclideanEquiv m n).symm z)
  have hJ_eq : ∀ w, jacobianMatrix Φx (eIso w) =
      (jacPartialGradX f w).reindex (Equiv.refl _) e := fun w ↦
    jacobianMatrix_comp_finSumEucIso Ψx w
  have hΦx_c1 : ContDiffOn ℝ 1 Φx (eIso.symm ⁻¹' U) :=
    hdx_c1.comp eIso.symm.toContinuousLinearEquiv.contDiff.contDiffOn fun _ hz ↦ hz
  have hLDΦ : ∀ ⦃x⦄, x ∈ eIso '' Ω → ∀ ⦃y⦄, y ∈ eIso '' Ω →
      (jacobianMatrix Φx x - jacobianMatrix Φx y).spectralNorm ≤ LDf * ‖x - y‖ := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hJ_eq x, hJ_eq y, ← reindex_sub, spectralNorm_reindex_right, ← map_sub,
      eIso.norm_map]
    exact hLDf hx hy
  have hbd := broydenUpdate_spectralNorm_sub_le (hU.preimage eIso.symm.continuous)
    (fun z hz ↦ by rcases hz with ⟨w, hw, rfl⟩; simpa using hΩ_sub hw)
    (hΩ_conv.linear_image eIso.toLinearEquiv.toLinearMap)
    hΦx_c1 hLDf_nn hLDΦ
    ⟨w_k, hwk, rfl⟩ ⟨w_next, hwn, rfl⟩ ⟨wStar, hws, rfl⟩
    (μ_k.reindex (Equiv.refl _) e)
  have hreindex_inv : ∀ M : Matrix (Fin m) (Fin (m + n)) ℝ,
      M.reindex (Equiv.refl _) e.symm - jacPartialGradX f wStar =
        (M - (jacPartialGradX f wStar).reindex (Equiv.refl _) e).reindex (Equiv.refl _) e.symm := by
    intro M
    ext i j
    simp [Matrix.reindex_apply, e]
  have hsn_symm : ∀ M : Matrix (Fin m) (Fin (m + n)) ℝ,
      (M.reindex (Equiv.refl _) e.symm).spectralNorm = M.spectralNorm := by
    intro M
    have h1 : M = (M.reindex (Equiv.refl _) e.symm).reindex (Equiv.refl _) e := by
      ext i j
      simp [Matrix.reindex_apply, e]
    conv_rhs => rw [h1]
    exact (spectralNorm_reindex_right _).symm
  rw [hreindex_inv, hsn_symm]
  change (broydenUpdate Φx (μ_k.reindex (Equiv.refl _) e) (eIso w_k) (eIso w_next) -
      jacobianMatrix Φx (eIso wStar)).spectralNorm ≤
    (μ_k.reindex (Equiv.refl _) e - jacobianMatrix Φx (eIso wStar)).spectralNorm +
      2 * LDf * max ‖eIso w_next - eIso wStar‖ ‖eIso w_k - eIso wStar‖ at hbd
  rw [hJ_eq wStar, ← reindex_sub, spectralNorm_reindex_right, ← map_sub, eIso.norm_map,
    ← map_sub, eIso.norm_map] at hbd
  exact hbd

/-- **Lemma (`lemma:BoundUpdates`, `(eq:UpdatedMixedDerivativeUpperBoundG)`)**: specialization of
`broydenUpdate_spectralNorm_sub_le` to the player-2 secant matrix `ν_k` in `ℝ^{n × (m + n)}`. -/
theorem broydenUpdate_jacPartialGradY_spectralNorm_sub_le {m n : ℕ}
    {U Ω : Set (EuclideanSpace ℝ (Fin m ⊕ Fin n))} (hU : IsOpen U) (hΩ_sub : Ω ⊆ U)
    (hΩ_conv : Convex ℝ Ω)
    {g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hdy_c1 : ContDiffOn ℝ 1 (fun z ↦ partialGradY g ((sumEuclideanEquiv m n).symm z)) U)
    {LDg : ℝ} (hLDg_nn : 0 ≤ LDg)
    (hLDg : ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃y⦄, y ∈ Ω →
      (jacPartialGradY g x - jacPartialGradY g y).spectralNorm ≤ LDg * ‖x - y‖)
    {w_k w_next wStar : EuclideanSpace ℝ (Fin m ⊕ Fin n)}
    (hwk : w_k ∈ Ω) (hwn : w_next ∈ Ω) (hws : wStar ∈ Ω)
    (ν_k : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ) :
    let e := finSumFinEquiv (m := m) (n := n)
    let eIso := finSumEucIso m n
    let Φy : EuclideanSpace ℝ (Fin (m + n)) → EuclideanSpace ℝ (Fin n) :=
      fun z ↦ partialGradY g ((sumEuclideanEquiv m n).symm (eIso.symm z))
    let ν_next :=
      (broydenUpdate Φy (ν_k.reindex (Equiv.refl _) e) (eIso w_k) (eIso w_next)).reindex
        (Equiv.refl _) e.symm
    (ν_next - jacPartialGradY g wStar).spectralNorm ≤
      (ν_k - jacPartialGradY g wStar).spectralNorm +
        2 * LDg * max ‖w_next - wStar‖ ‖w_k - wStar‖ := by
  intro e eIso Φy ν_next
  let Ψy : EuclideanSpace ℝ (Fin m ⊕ Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ partialGradY g ((sumEuclideanEquiv m n).symm z)
  have hJ_eq : ∀ w, jacobianMatrix Φy (eIso w) =
      (jacPartialGradY g w).reindex (Equiv.refl _) e := fun w ↦
    jacobianMatrix_comp_finSumEucIso Ψy w
  have hΦy_c1 : ContDiffOn ℝ 1 Φy (eIso.symm ⁻¹' U) :=
    hdy_c1.comp eIso.symm.toContinuousLinearEquiv.contDiff.contDiffOn fun _ hz ↦ hz
  have hLDΦ : ∀ ⦃x⦄, x ∈ eIso '' Ω → ∀ ⦃y⦄, y ∈ eIso '' Ω →
      (jacobianMatrix Φy x - jacobianMatrix Φy y).spectralNorm ≤ LDg * ‖x - y‖ := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hJ_eq x, hJ_eq y, ← reindex_sub, spectralNorm_reindex_right, ← map_sub,
      eIso.norm_map]
    exact hLDg hx hy
  have hbd := broydenUpdate_spectralNorm_sub_le (hU.preimage eIso.symm.continuous)
    (fun z hz ↦ by rcases hz with ⟨w, hw, rfl⟩; simpa using hΩ_sub hw)
    (hΩ_conv.linear_image eIso.toLinearEquiv.toLinearMap)
    hΦy_c1 hLDg_nn hLDΦ
    ⟨w_k, hwk, rfl⟩ ⟨w_next, hwn, rfl⟩ ⟨wStar, hws, rfl⟩
    (ν_k.reindex (Equiv.refl _) e)
  have hreindex_inv : ∀ M : Matrix (Fin n) (Fin (m + n)) ℝ,
      M.reindex (Equiv.refl _) e.symm - jacPartialGradY g wStar =
        (M - (jacPartialGradY g wStar).reindex (Equiv.refl _) e).reindex (Equiv.refl _) e.symm := by
    intro M
    ext i j
    simp [Matrix.reindex_apply, e]
  have hsn_symm : ∀ M : Matrix (Fin n) (Fin (m + n)) ℝ,
      (M.reindex (Equiv.refl _) e.symm).spectralNorm = M.spectralNorm := by
    intro M
    have h1 : M = (M.reindex (Equiv.refl _) e.symm).reindex (Equiv.refl _) e := by
      ext i j
      simp [Matrix.reindex_apply, e]
    conv_rhs => rw [h1]
    exact (spectralNorm_reindex_right _).symm
  rw [hreindex_inv, hsn_symm]
  change (broydenUpdate Φy (ν_k.reindex (Equiv.refl _) e) (eIso w_k) (eIso w_next) -
      jacobianMatrix Φy (eIso wStar)).spectralNorm ≤
    (ν_k.reindex (Equiv.refl _) e - jacobianMatrix Φy (eIso wStar)).spectralNorm +
      2 * LDg * max ‖eIso w_next - eIso wStar‖ ‖eIso w_k - eIso wStar‖ at hbd
  rw [hJ_eq wStar, ← reindex_sub, spectralNorm_reindex_right, ← map_sub, eIso.norm_map,
    ← map_sub, eIso.norm_map] at hbd
  exact hbd

/-- If `f` is `C^{k+1}` on an open set `S`, then `partialGradX f` is `C^k` on `S`. -/
theorem contDiffOn_partialGradX {m n : ℕ} {k : WithTop ℕ∞}
    {S : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ (k + 1) f S) :
    ContDiffOn ℝ k (partialGradX f) S := by
  have heq : Set.EqOn (partialGradX f)
      (fun w ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
        ((fderiv ℝ f w).comp (ContinuousLinearMap.inl ℝ _ _))) S := by
    intro w hw
    have hfd : DifferentiableAt ℝ f w :=
      ((hf.of_le (le_add_self)).differentiableOn one_ne_zero w hw).differentiableAt
        (hS.mem_nhds hw)
    ext i
    have hi : (partialGradX f w).ofLp i =
        ⟪partialGradX f w, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right]; simp
    have hi2 : ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
        ((fderiv ℝ f w).comp (ContinuousLinearMap.inl ℝ _ _))).ofLp i =
        ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
          ((fderiv ℝ f w).comp (ContinuousLinearMap.inl ℝ _ _)),
          EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [hi, hi2, inner_partialGradX_eq, InnerProductSpace.toDual_symm_apply]
    have hc : (fun x ↦ f (x, w.2)) = f ∘ (fun x ↦ (x, w.2)) := rfl
    have hpair : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) ↦ (x, w.2))
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).prod 0) w.1 :=
      (hasFDerivAt_id (𝕜 := ℝ) w.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) w.2 w.1)
    rw [hc, fderiv_comp w.1 hfd hpair.differentiableAt, hpair.fderiv]
    simp
  refine ContDiffOn.congr ?_ heq
  let preInl := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m))
    (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ℝ).flip
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.contDiff.contDiffOn.comp
    (preInl.contDiff.contDiffOn.comp (hf.fderiv_of_isOpen hS le_rfl) (Set.mapsTo_univ _ _))
    (Set.mapsTo_univ _ _)

/-- If `g` is `C^{k+1}` on an open set `S`, then `partialGradY g` is `C^k` on `S`. -/
theorem contDiffOn_partialGradY {m n : ℕ} {k : WithTop ℕ∞}
    {S : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    {g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiffOn ℝ (k + 1) g S) :
    ContDiffOn ℝ k (partialGradY g) S := by
  have heq : Set.EqOn (partialGradY g)
      (fun w ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        ((fderiv ℝ g w).comp (ContinuousLinearMap.inr ℝ _ _))) S := by
    intro w hw
    have hgd : DifferentiableAt ℝ g w :=
      ((hg.of_le (le_add_self)).differentiableOn one_ne_zero w hw).differentiableAt
        (hS.mem_nhds hw)
    ext j
    have hj : (partialGradY g w).ofLp j =
        ⟪partialGradY g w, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right]; simp
    have hj2 : ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        ((fderiv ℝ g w).comp (ContinuousLinearMap.inr ℝ _ _))).ofLp j =
        ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
          ((fderiv ℝ g w).comp (ContinuousLinearMap.inr ℝ _ _)),
          EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [hj, hj2, inner_partialGradY_eq, InnerProductSpace.toDual_symm_apply]
    have hc : (fun y ↦ g (w.1, y)) = g ∘ (fun y ↦ (w.1, y)) := rfl
    have hpair : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (w.1, y))
        ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) w.2 :=
      (hasFDerivAt_const (𝕜 := ℝ) w.1 w.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) w.2)
    rw [hc, fderiv_comp w.2 hgd hpair.differentiableAt, hpair.fderiv]
    simp
  refine ContDiffOn.congr ?_ heq
  let preInr := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ℝ).flip
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.contDiffOn.comp
    (preInr.contDiff.contDiffOn.comp (hg.fderiv_of_isOpen hS le_rfl) (Set.mapsTo_univ _ _))
    (Set.mapsTo_univ _ _)

/-- If `f` and `g` are `C^{k+1}` on the preimage of an open set `U`, then the Euclidean game
gradient `z ↦ sumEuclideanEquiv m n (gameGradient f g ((sumEuclideanEquiv m n).symm z))` is
`C^k` on `U`. -/
theorem contDiffOn_gameGradientEuc {m n : ℕ} {k : WithTop ℕ∞}
    {U : Set (EuclideanSpace ℝ (Fin m ⊕ Fin n))} (hU : IsOpen U)
    {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ (k + 1) f ((sumEuclideanEquiv m n) ⁻¹' U))
    (hg : ContDiffOn ℝ (k + 1) g ((sumEuclideanEquiv m n) ⁻¹' U)) :
    ContDiffOn ℝ k
      (fun z ↦ sumEuclideanEquiv m n (gameGradient f g ((sumEuclideanEquiv m n).symm z))) U := by
  have hopen_pre : IsOpen ((sumEuclideanEquiv m n) ⁻¹' U) :=
    hU.preimage (sumEuclideanCLE m n).continuous
  have hdx := contDiffOn_partialGradX hopen_pre hf
  have hdy := contDiffOn_partialGradY hopen_pre hg
  have heq : (fun z ↦ sumEuclideanEquiv m n (gameGradient f g ((sumEuclideanEquiv m n).symm z))) =
      (sumEuclideanCLE m n) ∘
        ((fun w ↦ (partialGradX f w, partialGradY g w)) ∘ (sumEuclideanCLE m n).symm) := by
    ext z
    simp [gameGradient_def, sumEuclideanCLE_symm_apply]
  rw [heq]
  exact (sumEuclideanCLE m n).contDiff.contDiffOn.comp
    ((hdx.prodMk hdy).comp (sumEuclideanCLE m n).symm.contDiff.contDiffOn
      fun z hz ↦ by simpa [sumEuclideanCLE_symm_apply] using hz)
    (Set.mapsTo_univ _ _)

end LRSGALemmas

end Papers.arxiv_2510_25716
