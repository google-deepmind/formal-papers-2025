module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Cescon, Andrea Martin, Giancarlo
   Ferrari-Trecate, "On the Global Optimality of Linear Policies for Sinkhorn Distributionally
   Robust Linear Quadratic Control", arXiv:2509.00956 (v2), https://arxiv.org/abs/2509.00956.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2509_00956.GelbrichAmbiguity
public import Papers.arxiv_2509_00956.GelbrichGeometry
public import Papers.arxiv_2509_00956.PurifiedLQG

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Exogenous Product Ambiguity Sets, Infinite-Dimensional DR-LQG Games, and Trace Expectations

This module defines the exogenous disturbance product space and ambiguity sets (`S`, `S_N`, `G`),
stacked block-diagonal covariance sets (`G_W`, `G_V`), stagewise LQG cost and `ℝ≥0∞`-valued
expected cost, the infinite-dimensional minimax/maximin games and weak-duality sandwich
inequalities, and the exact trace evaluation of causal affine purified-output policies under
zero-mean square-integrable product laws (arXiv:2509.00956, Sections 3–4).

## Main definitions

* `Papers.«arxiv-2509.00956».ExogSpace`, `Papers.«arxiv-2509.00956».exogProductMeasure`:
  exogenous disturbance space `ℝ^d × (ℝ^d)^T × (ℝ^p)^T` and independent product measures.
* `Papers.«arxiv-2509.00956».productSinkhornSet`,
  `Papers.«arxiv-2509.00956».gaussianSinkhornSet`,
  `Papers.«arxiv-2509.00956».productGelbrichSet`: Sinkhorn ambiguity set `S`, Gaussian
  restriction `S_N`, and Gelbrich outer ambiguity set `G`.
* `Papers.«arxiv-2509.00956».stackedCovW`, `Papers.«arxiv-2509.00956».stackedCovV`,
  `Papers.«arxiv-2509.00956».covMatrixSetW`, `Papers.«arxiv-2509.00956».covMatrixSetV`:
  block-diagonal stacked covariance matrices and finite-dimensional Gelbrich covariance sets.
* `Papers.«arxiv-2509.00956».trajCost`, `Papers.«arxiv-2509.00956».expectedCostENNReal`,
  `Papers.«arxiv-2509.00956».purifiedAffinePolicy`: stagewise quadratic cost, `ℝ≥0∞`-valued
  expected cost, and causal affine purified-output feedback policies.
* `Papers.«arxiv-2509.00956».primalValueENNReal`, `Papers.«arxiv-2509.00956».dualValueENNReal`,
  `Papers.«arxiv-2509.00956».lowerBoundValueENNReal`,
  `Papers.«arxiv-2509.00956».upperBoundValueENNReal`: infinite-dimensional game values.
* `Papers.«arxiv-2509.00956».traceMatrixM`, `Papers.«arxiv-2509.00956».traceMatrixF1`,
  `Papers.«arxiv-2509.00956».traceMatrixF2`, `Papers.«arxiv-2509.00956».traceObjective`,
  `Papers.«arxiv-2509.00956».traceLowerValue`, `Papers.«arxiv-2509.00956».traceUpperValue`:
  stacked matrix trace objective and finite-dimensional minimax/maximin values.

## Main statements

* `Papers.«arxiv-2509.00956».lowerBoundValueENNReal_le_dualValueENNReal`,
  `Papers.«arxiv-2509.00956».dualValueENNReal_le_primalValueENNReal`,
  `Papers.«arxiv-2509.00956».primalValueENNReal_le_upperBoundValueENNReal`: weak-duality
  sandwich inequalities for the infinite-dimensional games.
* `Papers.«arxiv-2509.00956».integral_trajCost_purifiedAffinePolicy` and
  `Papers.«arxiv-2509.00956».expectedCostENNReal_purifiedAffinePolicy`: exact trace evaluation
  of affine purified-output policies under zero-mean square-integrable product laws.

## Source correspondence

* Section 3 & Section 4.1–4.2 of arXiv:2509.00956.
-/

public section

namespace Papers.arxiv_2509_00956

noncomputable section

open MeasureTheory ProbabilityTheory Real Matrix Filter Topology
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

section ExogenousAmbiguitySets

/-- Exogenous disturbance trajectory space `ℝ^d × (ℝ^d)^T × (ℝ^p)^T` for `(x₀, w, v)`. -/
@[nolint defsWithUnderscore] abbrev ExogSpace (T d p : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d) × (Fin T → EuclideanSpace ℝ (Fin d)) ×
    (Fin T → EuclideanSpace ℝ (Fin p))

/-- Independent product probability measure on `ExogSpace T d p` built from initial-state law
`P₀`, process-noise laws `Pw t`, and measurement-noise laws `Pv t`. -/
@[expose] def exogProductMeasure {T d p : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (Pw : Fin T → Measure (EuclideanSpace ℝ (Fin d)))
    (Pv : Fin T → Measure (EuclideanSpace ℝ (Fin p))) : Measure (ExogSpace T d p) :=
  P₀.prod ((Measure.pi Pw).prod (Measure.pi Pv))

theorem exogProductMeasure_def {T d p : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (Pw : Fin T → Measure (EuclideanSpace ℝ (Fin d)))
    (Pv : Fin T → Measure (EuclideanSpace ℝ (Fin p))) :
    exogProductMeasure P₀ Pw Pv = P₀.prod ((Measure.pi Pw).prod (Measure.pi Pv)) := rfl

instance instIsProbabilityMeasureExogProductMeasure {T d p : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (Pw : Fin T → Measure (EuclideanSpace ℝ (Fin d)))
    (Pv : Fin T → Measure (EuclideanSpace ℝ (Fin p)))
    [IsProbabilityMeasure P₀] [∀ t, IsProbabilityMeasure (Pw t)]
    [∀ t, IsProbabilityMeasure (Pv t)] :
    IsProbabilityMeasure (exogProductMeasure P₀ Pw Pv) := by
  rw [exogProductMeasure_def]; infer_instance

/-- Exogenous Sinkhorn ambiguity set `\mathcal{S}` of independent product laws whose marginals lie
in the respective Sinkhorn balls. -/
@[expose] def productSinkhornSet {T d p : ℕ} (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ)
    (What : Fin T → Matrix (Fin d) (Fin d) ℝ) (Sv : Matrix (Fin p) (Fin p) ℝ)
    (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ) (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ) :
    Set (Measure (ExogSpace T d p)) :=
  { P | ∃ P₀ Pw Pv, P₀ ∈ sinkhornAmbiguitySet Sx Xhat₀ ε ρ₀ ∧
    (∀ t, Pw t ∈ sinkhornAmbiguitySet Sw (What t) ε (ρw t)) ∧
    (∀ t, Pv t ∈ sinkhornAmbiguitySet Sv (Vhat t) ε (ρv t)) ∧ P = exogProductMeasure P₀ Pw Pv }

@[simp] theorem mem_productSinkhornSet {T d p : ℕ} {Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ}
    {What : Fin T → Matrix (Fin d) (Fin d) ℝ} {Sv : Matrix (Fin p) (Fin p) ℝ}
    {Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ} {ε ρ₀ : ℝ} {ρw ρv : Fin T → ℝ}
    {P : Measure (ExogSpace T d p)} :
    P ∈ productSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv ↔
      ∃ P₀ Pw Pv, P₀ ∈ sinkhornAmbiguitySet Sx Xhat₀ ε ρ₀ ∧
        (∀ t, Pw t ∈ sinkhornAmbiguitySet Sw (What t) ε (ρw t)) ∧
        (∀ t, Pv t ∈ sinkhornAmbiguitySet Sv (Vhat t) ε (ρv t)) ∧
        P = exogProductMeasure P₀ Pw Pv := Iff.rfl

/-- Gaussian restriction `\mathcal{S}_{\mathcal{N}}` of the exogenous Sinkhorn ambiguity set. -/
@[expose] def gaussianSinkhornSet {T d p : ℕ} (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ)
    (What : Fin T → Matrix (Fin d) (Fin d) ℝ) (Sv : Matrix (Fin p) (Fin p) ℝ)
    (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ) (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ) :
    Set (Measure (ExogSpace T d p)) :=
  { P | ∃ (X₀ : Matrix (Fin d) (Fin d) ℝ) (W : Fin T → Matrix (Fin d) (Fin d) ℝ)
      (V : Fin T → Matrix (Fin p) (Fin p) ℝ),
    X₀ ∈ gelbrichMatrixSet Sx Xhat₀ ε ρ₀ ∧
    (∀ t, W t ∈ gelbrichMatrixSet Sw (What t) ε (ρw t)) ∧
    (∀ t, V t ∈ gelbrichMatrixSet Sv (Vhat t) ε (ρv t)) ∧
    P = exogProductMeasure (multivariateGaussian 0 X₀)
      (fun t ↦ multivariateGaussian 0 (W t)) (fun t ↦ multivariateGaussian 0 (V t)) }

@[simp] theorem mem_gaussianSinkhornSet {T d p : ℕ} {Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ}
    {What : Fin T → Matrix (Fin d) (Fin d) ℝ} {Sv : Matrix (Fin p) (Fin p) ℝ}
    {Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ} {ε ρ₀ : ℝ} {ρw ρv : Fin T → ℝ}
    {P : Measure (ExogSpace T d p)} :
    P ∈ gaussianSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv ↔
      ∃ (X₀ : Matrix (Fin d) (Fin d) ℝ) (W : Fin T → Matrix (Fin d) (Fin d) ℝ)
          (V : Fin T → Matrix (Fin p) (Fin p) ℝ),
        X₀ ∈ gelbrichMatrixSet Sx Xhat₀ ε ρ₀ ∧
        (∀ t, W t ∈ gelbrichMatrixSet Sw (What t) ε (ρw t)) ∧
        (∀ t, V t ∈ gelbrichMatrixSet Sv (Vhat t) ε (ρv t)) ∧
        P = exogProductMeasure (multivariateGaussian 0 X₀)
          (fun t ↦ multivariateGaussian 0 (W t)) (fun t ↦ multivariateGaussian 0 (V t)) := Iff.rfl

/-- Exogenous entropy-regularized Gelbrich outer ambiguity set `\mathcal{G}`. -/
@[expose] def productGelbrichSet {T d p : ℕ} (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ)
    (What : Fin T → Matrix (Fin d) (Fin d) ℝ) (Sv : Matrix (Fin p) (Fin p) ℝ)
    (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ) (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ) :
    Set (Measure (ExogSpace T d p)) :=
  { P | ∃ P₀ Pw Pv, P₀ ∈ gelbrichAmbiguitySet Sx Xhat₀ ε ρ₀ ∧
    (∀ t, Pw t ∈ gelbrichAmbiguitySet Sw (What t) ε (ρw t)) ∧
    (∀ t, Pv t ∈ gelbrichAmbiguitySet Sv (Vhat t) ε (ρv t)) ∧ P = exogProductMeasure P₀ Pw Pv }

@[simp] theorem mem_productGelbrichSet {T d p : ℕ} {Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ}
    {What : Fin T → Matrix (Fin d) (Fin d) ℝ} {Sv : Matrix (Fin p) (Fin p) ℝ}
    {Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ} {ε ρ₀ : ℝ} {ρw ρv : Fin T → ℝ}
    {P : Measure (ExogSpace T d p)} :
    P ∈ productGelbrichSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv ↔
      ∃ P₀ Pw Pv, P₀ ∈ gelbrichAmbiguitySet Sx Xhat₀ ε ρ₀ ∧
        (∀ t, Pw t ∈ gelbrichAmbiguitySet Sw (What t) ε (ρw t)) ∧
        (∀ t, Pv t ∈ gelbrichAmbiguitySet Sv (Vhat t) ε (ρv t)) ∧
        P = exogProductMeasure P₀ Pw Pv := Iff.rfl

/-- Inclusion `\mathcal{S}_{\mathcal{N}} \subseteq \mathcal{S}` of Gaussian laws into the
Sinkhorn ambiguity set. -/
theorem gaussianSinkhornSet_subset_productSinkhornSet {T d p : ℕ}
    {Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ} {What : Fin T → Matrix (Fin d) (Fin d) ℝ}
    {Sv : Matrix (Fin p) (Fin p) ℝ} {Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ}
    (hSx : Sx.PosDef) (hSw : Sw.PosDef) (hSv : Sv.PosDef)
    (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef) (hVhat : ∀ t, (Vhat t).PosDef)
    {ε ρ₀ : ℝ} {ρw ρv : Fin T → ℝ}
    (hε : 0 ≤ ε) (hρ₀ : 0 ≤ ρ₀) (hρw : ∀ t, 0 ≤ ρw t) (hρv : ∀ t, 0 ≤ ρv t) :
    gaussianSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv ⊆
      productSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv := by
  rintro P ⟨X₀, W, V, hX₀, hW, hV, rfl⟩
  exact ⟨_, _, _,
    (multivariateGaussian_mem_sinkhornAmbiguitySet_iff
      hSx hXhat₀ (mem_gelbrichMatrixSet.mp hX₀).1 hε hρ₀).mpr hX₀,
    fun t ↦ (multivariateGaussian_mem_sinkhornAmbiguitySet_iff
      hSw (hWhat t) (mem_gelbrichMatrixSet.mp (hW t)).1 hε (hρw t)).mpr (hW t),
    fun t ↦ (multivariateGaussian_mem_sinkhornAmbiguitySet_iff
      hSv (hVhat t) (mem_gelbrichMatrixSet.mp (hV t)).1 hε (hρv t)).mpr (hV t), rfl⟩

/-- Inclusion `\mathcal{S} \subseteq \mathcal{G}` of the Sinkhorn ambiguity set into the
Gelbrich outer ambiguity set for `0 ≤ ε`. -/
theorem productSinkhornSet_subset_productGelbrichSet {T d p : ℕ}
    {Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ} {What : Fin T → Matrix (Fin d) (Fin d) ℝ}
    {Sv : Matrix (Fin p) (Fin p) ℝ} {Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ}
    (hSx : Sx.PosDef) (hSw : Sw.PosDef) (hSv : Sv.PosDef)
    (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef) (hVhat : ∀ t, (Vhat t).PosDef)
    {ε ρ₀ : ℝ} {ρw ρv : Fin T → ℝ}
    (hε : 0 ≤ ε) (hρ₀ : 0 ≤ ρ₀) (hρw : ∀ t, 0 ≤ ρw t) (hρv : ∀ t, 0 ≤ ρv t) :
    productSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv ⊆
      productGelbrichSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv := by
  rintro P ⟨P₀, Pw, Pv, hP₀, hPw, hPv, rfl⟩
  exact ⟨P₀, Pw, Pv,
    sinkhornAmbiguitySet_subset_gelbrichAmbiguitySet hSx hXhat₀ hε hρ₀ hP₀,
    fun t ↦ sinkhornAmbiguitySet_subset_gelbrichAmbiguitySet hSw (hWhat t) hε (hρw t) (hPw t),
    fun t ↦ sinkhornAmbiguitySet_subset_gelbrichAmbiguitySet hSv (hVhat t) hε (hρv t) (hPv t), rfl⟩

/-- Stacked block-diagonal process-noise covariance matrix `\mathbf{W} = \mathrm{diag}(X_0, W_0,
..., W_{T-1})`. -/
@[expose] def stackedCovW {T d : ℕ} (X₀ : Matrix (Fin d) (Fin d) ℝ)
    (W : Fin T → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ :=
  Matrix.of fun (t, i) (s, j) ↦ if t = s then Fin.cases X₀ W t i j else 0

@[simp] theorem stackedCovW_apply {T d : ℕ} (X₀ : Matrix (Fin d) (Fin d) ℝ)
    (W : Fin T → Matrix (Fin d) (Fin d) ℝ) (t s : Fin (T + 1)) (i j : Fin d) :
    stackedCovW X₀ W (t, i) (s, j) = if t = s then Fin.cases X₀ W t i j else 0 := rfl

/-- Stacked block-diagonal measurement-noise covariance matrix `\mathbf{V} = \mathrm{diag}(V_0,
..., V_{T-1})`. -/
@[expose] def stackedCovV {T p : ℕ} (V : Fin T → Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ :=
  Matrix.of fun (t, i) (s, j) ↦ if t = s then V t i j else 0

@[simp] theorem stackedCovV_apply {T p : ℕ} (V : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (t s : Fin T) (i j : Fin p) :
    stackedCovV V (t, i) (s, j) = if t = s then V t i j else 0 := rfl

/-- `stackedCovW X₀ W` is positive definite whenever `X₀` and every `W t` are positive
definite. -/
theorem posDef_stackedCovW {T d : ℕ} {X₀ : Matrix (Fin d) (Fin d) ℝ}
    {W : Fin T → Matrix (Fin d) (Fin d) ℝ}
    (hX₀ : X₀.PosDef) (hW : ∀ t, (W t).PosDef) : (stackedCovW X₀ W).PosDef :=
  posDef_stackedR (Fin.cases hX₀ hW)

/-- `stackedCovV V` is positive definite whenever every `V t` is positive definite. -/
theorem posDef_stackedCovV {T p : ℕ} {V : Fin T → Matrix (Fin p) (Fin p) ℝ}
    (hV : ∀ t, (V t).PosDef) : (stackedCovV V).PosDef := posDef_stackedR hV

/-- Linear map assembling `(X₀, W)` into the block-diagonal matrix `stackedCovW X₀ W`. -/
@[expose, nolint defsWithUnderscore] def stackedCovWLinear (T d : ℕ) :
    (Matrix (Fin d) (Fin d) ℝ × (Fin T → Matrix (Fin d) (Fin d) ℝ)) →ₗ[ℝ]
      Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ where
  toFun p := stackedCovW p.1 p.2
  map_add' p q := by
    ext ⟨t, i⟩ ⟨s, j⟩
    rw [Matrix.add_apply, stackedCovW_apply, stackedCovW_apply, stackedCovW_apply]
    split_ifs with hts
    · subst hts; induction t using Fin.induction <;> rfl
    · simp
  map_smul' c p := by
    ext ⟨t, i⟩ ⟨s, j⟩
    rw [Matrix.smul_apply, stackedCovW_apply, stackedCovW_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs with hts
    · subst hts; induction t using Fin.induction <;> rfl
    · simp

@[simp] theorem stackedCovWLinear_apply {T d : ℕ}
    (p : Matrix (Fin d) (Fin d) ℝ × (Fin T → Matrix (Fin d) (Fin d) ℝ)) :
    stackedCovWLinear T d p = stackedCovW p.1 p.2 := rfl

/-- Linear map assembling `V` into the block-diagonal matrix `stackedCovV V`. -/
@[expose, nolint defsWithUnderscore] def stackedCovVLinear (T p : ℕ) :
    (Fin T → Matrix (Fin p) (Fin p) ℝ) →ₗ[ℝ] Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ where
  toFun := stackedCovV
  map_add' V₁ V₂ := by
    ext ⟨t, i⟩ ⟨s, j⟩; simp only [stackedCovV_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' c V := by
    ext ⟨t, i⟩ ⟨s, j⟩
    simp only [stackedCovV_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

@[simp] theorem stackedCovVLinear_apply {T p : ℕ} (V : Fin T → Matrix (Fin p) (Fin p) ℝ) :
    stackedCovVLinear T p V = stackedCovV V := rfl

/-- Finite-dimensional Gelbrich covariance set `\mathcal{G}_W` for stacked process noise. -/
@[expose] def covMatrixSetW {T d : ℕ} (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ)
    (What : Fin T → Matrix (Fin d) (Fin d) ℝ) (ε ρ₀ : ℝ) (ρw : Fin T → ℝ) :
    Set (Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ) :=
  { Wmat | ∃ X₀ W, X₀ ∈ gelbrichMatrixSet Sx Xhat₀ ε ρ₀ ∧
    (∀ t, W t ∈ gelbrichMatrixSet Sw (What t) ε (ρw t)) ∧ Wmat = stackedCovW X₀ W }

@[simp] theorem mem_covMatrixSetW {T d : ℕ} {Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ}
    {What : Fin T → Matrix (Fin d) (Fin d) ℝ} {ε ρ₀ : ℝ} {ρw : Fin T → ℝ}
    {Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ} :
    Wmat ∈ covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw ↔
      ∃ X₀ W, X₀ ∈ gelbrichMatrixSet Sx Xhat₀ ε ρ₀ ∧
        (∀ t, W t ∈ gelbrichMatrixSet Sw (What t) ε (ρw t)) ∧ Wmat = stackedCovW X₀ W := Iff.rfl

/-- Finite-dimensional Gelbrich covariance set `\mathcal{G}_V` for stacked measurement noise. -/
@[expose] def covMatrixSetV {T p : ℕ} (Sv : Matrix (Fin p) (Fin p) ℝ)
    (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ) (ε : ℝ) (ρv : Fin T → ℝ) :
    Set (Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ) :=
  { Vmat | ∃ V, (∀ t, V t ∈ gelbrichMatrixSet Sv (Vhat t) ε (ρv t)) ∧ Vmat = stackedCovV V }

@[simp] theorem mem_covMatrixSetV {T p : ℕ} {Sv : Matrix (Fin p) (Fin p) ℝ}
    {Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ} {ε : ℝ} {ρv : Fin T → ℝ}
    {Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ} :
    Vmat ∈ covMatrixSetV Sv Vhat ε ρv ↔
      ∃ V, (∀ t, V t ∈ gelbrichMatrixSet Sv (Vhat t) ε (ρv t)) ∧ Vmat = stackedCovV V := Iff.rfl

/-- Every matrix in `covMatrixSetW` is positive definite. -/
theorem posDef_of_mem_covMatrixSetW {T d : ℕ} {Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ}
    {What : Fin T → Matrix (Fin d) (Fin d) ℝ} {ε ρ₀ : ℝ} {ρw : Fin T → ℝ}
    {Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ}
    (hW : Wmat ∈ covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw) : Wmat.PosDef := by
  obtain ⟨X₀, W, hX₀, hWt, rfl⟩ := hW
  exact posDef_stackedCovW (mem_gelbrichMatrixSet.mp hX₀).1
    fun t ↦ (mem_gelbrichMatrixSet.mp (hWt t)).1

/-- Every matrix in `covMatrixSetV` is positive definite. -/
theorem posDef_of_mem_covMatrixSetV {T p : ℕ} {Sv : Matrix (Fin p) (Fin p) ℝ}
    {Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ} {ε : ℝ} {ρv : Fin T → ℝ}
    {Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ}
    (hV : Vmat ∈ covMatrixSetV Sv Vhat ε ρv) : Vmat.PosDef := by
  obtain ⟨V, hVt, rfl⟩ := hV
  exact posDef_stackedCovV fun t ↦ (mem_gelbrichMatrixSet.mp (hVt t)).1

end ExogenousAmbiguitySets

section CostAndInfiniteGames

variable {T d m p : ℕ}

/-- Stagewise finite-horizon LQG quadratic trajectory cost on `(x₀, w, v) : ExogSpace T d p`
under causal policy `pol`. -/
def trajCost (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ)
    (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (pol : CausalPolicyFn T p m) (ω : ExogSpace T d p) : ℝ :=
  ∑ t : Fin T,
    (⟪clState plant pol ω.1 ω.2.1 ω.2.2 t.castSucc,
      (Q t.castSucc).toEuclideanLin (clState plant pol ω.1 ω.2.1 ω.2.2 t.castSucc)⟫ +
     ⟪clInput plant pol ω.1 ω.2.1 ω.2.2 t,
      (R t).toEuclideanLin (clInput plant pol ω.1 ω.2.1 ω.2.2 t)⟫) +
  ⟪clState plant pol ω.1 ω.2.1 ω.2.2 (Fin.last T),
    (Q (Fin.last T)).toEuclideanLin (clState plant pol ω.1 ω.2.1 ω.2.2 (Fin.last T))⟫

theorem trajCost_def (plant : LtvPlant T d m p) (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ)
    (R : Fin T → Matrix (Fin m) (Fin m) ℝ) (pol : CausalPolicyFn T p m) (ω : ExogSpace T d p) :
    trajCost plant Q R pol ω =
      ∑ t : Fin T,
        (⟪clState plant pol ω.1 ω.2.1 ω.2.2 t.castSucc,
          (Q t.castSucc).toEuclideanLin (clState plant pol ω.1 ω.2.1 ω.2.2 t.castSucc)⟫ +
         ⟪clInput plant pol ω.1 ω.2.1 ω.2.2 t,
          (R t).toEuclideanLin (clInput plant pol ω.1 ω.2.1 ω.2.2 t)⟫) +
      ⟪clState plant pol ω.1 ω.2.1 ω.2.2 (Fin.last T),
        (Q (Fin.last T)).toEuclideanLin (clState plant pol ω.1 ω.2.1 ω.2.2 (Fin.last T))⟫ := by
  let _ := plant; rw [trajCost]

/-- Closed-loop trajectory cost expressed in stacked quadratic form `u^\top R u + x^\top Q x`. -/
theorem trajCost_eq_stacked_cl (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (pol : CausalPolicyFn T p m) (ω : ExogSpace T d p) :
    trajCost plant Q R pol ω =
      ⟪stackInput (clInput plant pol ω.1 ω.2.1 ω.2.2),
        (stackedR R).toEuclideanLin (stackInput (clInput plant pol ω.1 ω.2.1 ω.2.2))⟫ +
      ⟪stackState (clState plant pol ω.1 ω.2.1 ω.2.2),
        (stackedQ Q).toEuclideanLin (stackState (clState plant pol ω.1 ω.2.1 ω.2.2))⟫ :=
  trajCost_eq_stacked Q R (clState plant pol ω.1 ω.2.1 ω.2.2) (clInput plant pol ω.1 ω.2.1 ω.2.2)

theorem inner_toEuclideanLin_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (x : EuclideanSpace ℝ ι) :
    0 ≤ ⟪x, A.toEuclideanLin x⟫ := by
  have h := (Matrix.isPositive_toEuclideanLin_iff.mpr hA).inner_nonneg_right x
  simpa [real_inner_comm] using h

/-- Nonnegativity of `trajCost` when all stage cost weights `Q t` and `R t` are positive
semidefinite. -/
theorem trajCost_nonneg (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    (pol : CausalPolicyFn T p m) (ω : ExogSpace T d p) :
    0 ≤ trajCost plant Q R pol ω := by
  rw [trajCost_def]
  refine add_nonneg (Finset.sum_nonneg fun t _ ↦ add_nonneg ?_ ?_) ?_
  · exact inner_toEuclideanLin_nonneg_of_posSemidef (hQ t.castSucc) _
  · exact inner_toEuclideanLin_nonneg_of_posSemidef (hR t) _
  · exact inner_toEuclideanLin_nonneg_of_posSemidef (hQ (Fin.last T)) _

/-- Borel measurability of `trajCost plant Q R pol` on `ExogSpace T d p` for any causal measurable
policy `pol`. -/
theorem trajCost_measurable (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (pol : CausalPolicyFn T p m) (hpol : IsCausalPolicy pol) :
    Measurable (trajCost plant Q R pol) := by
  have hx := clState_measurable_prod plant pol hpol
  have hu := clInput_measurable_prod plant pol hpol
  have hstx : Measurable (fun ω : ExogSpace T d p ↦
      stackState (clState plant pol ω.1 ω.2.1 ω.2.2)) :=
    (stackState (T := T) (d := d)).toLinearMap.continuous_of_finiteDimensional.measurable.comp hx
  have hstu : Measurable (fun ω : ExogSpace T d p ↦
      stackInput (clInput plant pol ω.1 ω.2.1 ω.2.2)) :=
    (stackInput (T := T) (m := m)).toLinearMap.continuous_of_finiteDimensional.measurable.comp hu
  have hqR : Measurable (fun ω : ExogSpace T d p ↦
      ⟪stackInput (clInput plant pol ω.1 ω.2.1 ω.2.2),
        (stackedR R).toEuclideanLin (stackInput (clInput plant pol ω.1 ω.2.1 ω.2.2))⟫) :=
    continuous_inner.measurable.comp (hstu.prodMk
      ((stackedR R).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp hstu))
  have hqQ : Measurable (fun ω : ExogSpace T d p ↦
      ⟪stackState (clState plant pol ω.1 ω.2.1 ω.2.2),
        (stackedQ Q).toEuclideanLin (stackState (clState plant pol ω.1 ω.2.1 ω.2.2))⟫) :=
    continuous_inner.measurable.comp (hstx.prodMk
      ((stackedQ Q).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp hstx))
  rw [show trajCost plant Q R pol = fun ω ↦
      ⟪stackInput (clInput plant pol ω.1 ω.2.1 ω.2.2),
        (stackedR R).toEuclideanLin (stackInput (clInput plant pol ω.1 ω.2.1 ω.2.2))⟫ +
      ⟪stackState (clState plant pol ω.1 ω.2.1 ω.2.2),
        (stackedQ Q).toEuclideanLin (stackState (clState plant pol ω.1 ω.2.1 ω.2.2))⟫ by
    ext ω; exact trajCost_eq_stacked_cl plant Q R pol ω]
  exact hqR.add hqQ

/-- `ℝ≥0∞`-valued expected finite-horizon LQG cost `\mathbb{E}_P[J(\pi, \delta)]`. -/
@[expose] def expectedCostENNReal (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (P : Measure (ExogSpace T d p)) (pol : CausalPolicyFn T p m) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (trajCost plant Q R pol ω) ∂P

theorem expectedCostENNReal_def (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (P : Measure (ExogSpace T d p)) (pol : CausalPolicyFn T p m) :
    expectedCostENNReal plant Q R P pol =
      ∫⁻ ω, ENNReal.ofReal (trajCost plant Q R pol ω) ∂P := by
  let _ := plant; rw [expectedCostENNReal]

/-- When `trajCost plant Q R pol` is `P`-integrable and `Q, R` are positive semidefinite,
`expectedCostENNReal` equals `ENNReal.ofReal` of the Bochner expectation. -/
theorem expectedCostENNReal_eq_ofReal_integral (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    (P : Measure (ExogSpace T d p)) (pol : CausalPolicyFn T p m)
    (hint : Integrable (trajCost plant Q R pol) P) :
    expectedCostENNReal plant Q R P pol = ENNReal.ofReal (∫ ω, trajCost plant Q R pol ω ∂P) :=
  (ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun ω ↦ trajCost_nonneg plant Q R hQ hR pol ω)).symm

/-- Causal output-feedback policy realizing the affine purified-output feedback law
`u = U \eta + q` via `u = (I + U C H)^{-1} U y + (I + U C H)^{-1} q`. -/
@[nolint defsWithUnderscore] def purifiedAffinePolicy (plant : LtvPlant T d m p)
    (U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ)
    (q : EuclideanSpace ℝ (Fin T × Fin m)) : CausalPolicyFn T p m :=
  linearCausalPolicy (toOutputLinGain plant U)
    ((1 + U * stackedC plant * stackedH plant)⁻¹.toEuclideanLin q)

theorem purifiedAffinePolicy_def (plant : LtvPlant T d m p)
    (U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ)
    (q : EuclideanSpace ℝ (Fin T × Fin m)) :
    purifiedAffinePolicy plant U q =
      linearCausalPolicy (toOutputLinGain plant U)
        ((1 + U * stackedC plant * stackedH plant)⁻¹.toEuclideanLin q) := by
  let _ := plant; rw [purifiedAffinePolicy]

/-- Every `purifiedAffinePolicy plant U q` is a causal Borel-measurable policy. -/
theorem isCausalPolicy_purifiedAffinePolicy (plant : LtvPlant T d m p)
    (U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ)
    (q : EuclideanSpace ℝ (Fin T × Fin m)) :
    IsCausalPolicy (purifiedAffinePolicy plant U q) :=
  isCausalPolicy_linearCausalPolicy _ _

/-- For any causal purified-output gain `U \in \mathcal{U}^{\mathrm{lin}}`, the closed-loop
control trajectory under `purifiedAffinePolicy plant U q` satisfies `u = U \eta + q`. -/
theorem stackInput_clInput_purifiedAffinePolicy (plant : LtvPlant T d m p)
    {U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ} (hU : U ∈ causalLinSubmodule T m p)
    (q : EuclideanSpace ℝ (Fin T × Fin m)) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin p)) :
    stackInput (clInput plant (purifiedAffinePolicy plant U q) x₀ w v) =
      U.toEuclideanLin (stackOutput (purifiedOutput plant x₀ w v)) + q := by
  let pol := purifiedAffinePolicy plant U q
  let u := clInput plant pol x₀ w v
  have hK : toOutputLinGain plant U ∈ causalLinSubmodule T m p :=
    toOutputLinGain_mem_causalLinSubmodule plant hU
  have hcl : stackInput u = (toOutputLinGain plant U).toEuclideanLin
      (stackOutput (clOutput plant pol x₀ w v)) +
      (1 + U * stackedC plant * stackedH plant)⁻¹.toEuclideanLin q :=
    clInput_linearCausalPolicy_eq plant hK _ x₀ w v
  rw [clOutput_eq_olOutput] at hcl
  exact (feedback_inversion_trajectory plant hU u q x₀ w v).mpr hcl

/-- Closed-loop state trajectory under `purifiedAffinePolicy plant U q` in stacked coordinates:
`x = (H U D + G) w + (H U) v + H q`. -/
theorem stackState_clState_purifiedAffinePolicy (plant : LtvPlant T d m p)
    {U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ} (hU : U ∈ causalLinSubmodule T m p)
    (q : EuclideanSpace ℝ (Fin T × Fin m)) (x₀ : EuclideanSpace ℝ (Fin d))
    (w : Fin T → EuclideanSpace ℝ (Fin d)) (v : Fin T → EuclideanSpace ℝ (Fin p)) :
    stackState (clState plant (purifiedAffinePolicy plant U q) x₀ w v) =
      (stackedH plant * U * stackedD plant + stackedG plant).toEuclideanLin
        (stackNoiseW x₀ w) +
      (stackedH plant * U).toEuclideanLin (stackNoiseV v) +
      (stackedH plant).toEuclideanLin q := by
  rw [clState_eq_olState, stackState_olState_eq,
    stackInput_clInput_purifiedAffinePolicy plant hU q x₀ w v, stackOutput_purified_eq]
  simp only [map_add, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    map_add Matrix.toEuclideanLin, LinearMap.add_apply]
  abel

/-- Infinite-dimensional primal minimax value `p^\star` in `ℝ≥0∞`. -/
@[nolint defsWithUnderscore] def primalValueENNReal (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ) : ℝ≥0∞ :=
  sInf { val : ℝ≥0∞ | ∃ pol : CausalPolicyFn T p m, IsCausalPolicy pol ∧
    val = sSup { c : ℝ≥0∞ |
      ∃ P ∈ productSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv,
        c = expectedCostENNReal plant Q R P pol } }

theorem primalValueENNReal_def (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ) :
    primalValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv =
      sInf { val : ℝ≥0∞ | ∃ pol : CausalPolicyFn T p m, IsCausalPolicy pol ∧
        val = sSup { c : ℝ≥0∞ | ∃ P ∈ productSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv,
          c = expectedCostENNReal plant Q R P pol } } := by
  let _ := plant; rw [primalValueENNReal]

/-- Infinite-dimensional dual maximin value `d^\star` in `ℝ≥0∞`. -/
@[nolint defsWithUnderscore] def dualValueENNReal (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ) : ℝ≥0∞ :=
  sSup { val : ℝ≥0∞ | ∃ P ∈ productSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv,
    val = sInf { c : ℝ≥0∞ | ∃ pol : CausalPolicyFn T p m, IsCausalPolicy pol ∧
      c = expectedCostENNReal plant Q R P pol } }

theorem dualValueENNReal_def (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ) :
    dualValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv =
      sSup { val : ℝ≥0∞ | ∃ P ∈ productSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv,
        val = sInf { c : ℝ≥0∞ | ∃ pol : CausalPolicyFn T p m, IsCausalPolicy pol ∧
          c = expectedCostENNReal plant Q R P pol } } := by
  let _ := plant; rw [dualValueENNReal]

/-- Infinite-dimensional Gaussian lower bound `\underline{d}^\star` in `ℝ≥0∞`. -/
@[nolint defsWithUnderscore] def lowerBoundValueENNReal (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ) : ℝ≥0∞ :=
  sSup { val : ℝ≥0∞ | ∃ P ∈ gaussianSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv,
    val = sInf { c : ℝ≥0∞ | ∃ pol : CausalPolicyFn T p m, IsCausalPolicy pol ∧
      c = expectedCostENNReal plant Q R P pol } }

theorem lowerBoundValueENNReal_def (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ) :
    lowerBoundValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv =
      sSup { val : ℝ≥0∞ | ∃ P ∈ gaussianSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv,
        val = sInf { c : ℝ≥0∞ | ∃ pol : CausalPolicyFn T p m, IsCausalPolicy pol ∧
          c = expectedCostENNReal plant Q R P pol } } := by
  let _ := plant; rw [lowerBoundValueENNReal]

/-- Infinite-dimensional Gelbrich/linear-policy upper bound `\overline{p}^\star` in `ℝ≥0∞`. -/
@[nolint defsWithUnderscore] def upperBoundValueENNReal (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ) : ℝ≥0∞ :=
  sInf { val : ℝ≥0∞ | ∃ U ∈ causalLinSubmodule T m p, ∃ q : EuclideanSpace ℝ (Fin T × Fin m),
    val = sSup { c : ℝ≥0∞ | ∃ P ∈ productGelbrichSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv,
      c = expectedCostENNReal plant Q R P (purifiedAffinePolicy plant U q) } }

theorem upperBoundValueENNReal_def (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ) :
    upperBoundValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv =
      sInf { val : ℝ≥0∞ | ∃ U ∈ causalLinSubmodule T m p, ∃ q : EuclideanSpace ℝ (Fin T × Fin m),
        val = sSup { c : ℝ≥0∞ | ∃ P ∈ productGelbrichSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv,
          c = expectedCostENNReal plant Q R P (purifiedAffinePolicy plant U q) } } := by
  let _ := plant; rw [upperBoundValueENNReal]

/-- Weak duality lower bound `\underline{d}^\star \le d^\star`. -/
theorem lowerBoundValueENNReal_le_dualValueENNReal (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (hSx : Sx.PosDef) (hSw : Sw.PosDef) (hSv : Sv.PosDef)
    (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef) (hVhat : ∀ t, (Vhat t).PosDef)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ)
    (hε : 0 ≤ ε) (hρ₀ : 0 ≤ ρ₀) (hρw : ∀ t, 0 ≤ ρw t) (hρv : ∀ t, 0 ≤ ρv t) :
    lowerBoundValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv ≤
      dualValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv :=
  sSup_le_sSup fun _ ⟨P, hP, hval⟩ ↦ ⟨P, gaussianSinkhornSet_subset_productSinkhornSet
    hSx hSw hSv hXhat₀ hWhat hVhat hε hρ₀ hρw hρv hP, hval⟩

/-- Weak min-max inequality `d^\star \le p^\star` in `ℝ≥0∞`. -/
theorem dualValueENNReal_le_primalValueENNReal (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ) :
    dualValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv ≤
      primalValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv := by
  refine le_sInf fun b ⟨pol, hpol, hb⟩ ↦ sSup_le fun a ⟨P, hP, ha⟩ ↦ ?_
  rw [ha, hb]
  exact le_trans (sInf_le ⟨pol, hpol, rfl⟩) (le_sSup ⟨P, hP, rfl⟩)

/-- Weak duality upper bound `p^\star \le \overline{p}^\star`. -/
theorem primalValueENNReal_le_upperBoundValueENNReal (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (hSx : Sx.PosDef) (hSw : Sw.PosDef) (hSv : Sv.PosDef)
    (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef) (hVhat : ∀ t, (Vhat t).PosDef)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ)
    (hε : 0 ≤ ε) (hρ₀ : 0 ≤ ρ₀) (hρw : ∀ t, 0 ≤ ρw t) (hρv : ∀ t, 0 ≤ ρv t) :
    primalValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv ≤
      upperBoundValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv := by
  refine le_sInf fun b ⟨U, hU, q, hb⟩ ↦ ?_
  refine le_trans (sInf_le ⟨purifiedAffinePolicy plant U q,
    isCausalPolicy_purifiedAffinePolicy plant U q, rfl⟩) ?_
  rw [hb]
  exact sSup_le_sSup fun _ ⟨P, hP, hc⟩ ↦ ⟨P, productSinkhornSet_subset_productGelbrichSet
    hSx hSw hSv hXhat₀ hWhat hVhat hε hρ₀ hρw hρv hP, hc⟩

end CostAndInfiniteGames

section TraceObjectiveAndExpectations

variable {T d m p : ℕ}

theorem posSemidef_stackedR {K n : ℕ} {R : Fin K → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ t, (R t).PosSemidef) : (stackedR R).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext ⟨t, i⟩ ⟨s, j⟩
    simp only [Matrix.conjTranspose_apply, stackedR_apply, star_trivial]
    rcases eq_or_ne t s with rfl | hts
    · simpa using (hR t).isHermitian.apply i j
    · simp [hts, hts.symm]
  · simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, stackedR_apply, star_trivial]
    have hsum : ∀ t : Fin K, (∑ i : Fin n, x (t, i) * ∑ s : Fin K, ∑ j : Fin n,
        (if t = s then R t i j else 0) * x (s, j)) =
        (fun i ↦ x (t, i)) ⬝ᵥ (R t) *ᵥ (fun i ↦ x (t, i)) := fun t ↦ by
      simp [dotProduct, Matrix.mulVec]
    simp_rw [hsum]
    exact Finset.sum_nonneg fun t _ ↦ (hR t).dotProduct_mulVec_nonneg _

theorem posSemidef_conj_transpose {ι₁ ι₂ : Type*} [Fintype ι₁] [Finite ι₂]
    {A : Matrix ι₁ ι₁ ℝ} (hA : A.PosSemidef) (B : Matrix ι₁ ι₂ ℝ) :
    (Bᵀ * A * B).PosSemidef := by
  classical
  have : Fintype ι₂ := Fintype.ofFinite ι₂
  have h := hA.mul_mul_conjTranspose_same Bᵀ
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using h

/-- Matrix `\mathbf{M} = \mathbf{R} + \mathbf{H}^\top \mathbf{Q} \mathbf{H}`. -/
@[expose, nolint defsWithUnderscore] def traceMatrixM (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ :=
  stackedR R + (stackedH plant)ᵀ * stackedQ Q * stackedH plant

theorem traceMatrixM_def (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ) :
    traceMatrixM plant Q R = stackedR R + (stackedH plant)ᵀ * stackedQ Q * stackedH plant := by
  let _ := plant; rw [traceMatrixM]

/-- `traceMatrixM plant Q R` is positive definite when `Q t \succeq 0` and `R t \succ 0`. -/
theorem posDef_traceMatrixM (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef) : (traceMatrixM plant Q R).PosDef :=
  (posDef_stackedR hR).add_posSemidef
    (posSemidef_conj_transpose (posSemidef_stackedQ hQ) (stackedH plant))

/-- Matrix `\mathbf{F}_1(\mathbf{U}) = \mathbf{D}^\top \mathbf{U}^\top \mathbf{R} \mathbf{U}
\mathbf{D} + (\mathbf{H U D} + \mathbf{G})^\top \mathbf{Q} (\mathbf{H U D} + \mathbf{G})`. -/
@[nolint defsWithUnderscore] def traceMatrixF1 (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ) :
    Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ :=
  (stackedD plant)ᵀ * Uᵀ * stackedR R * U * stackedD plant +
    (stackedH plant * U * stackedD plant + stackedG plant)ᵀ * stackedQ Q *
      (stackedH plant * U * stackedD plant + stackedG plant)

theorem traceMatrixF1_def (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ) :
    traceMatrixF1 plant Q R U =
      (stackedD plant)ᵀ * Uᵀ * stackedR R * U * stackedD plant +
        (stackedH plant * U * stackedD plant + stackedG plant)ᵀ * stackedQ Q *
          (stackedH plant * U * stackedD plant + stackedG plant) := by
  let _ := plant; rw [traceMatrixF1]

/-- `traceMatrixF1 plant Q R U` is positive semidefinite when `Q t \succeq 0` and
`R t \succeq 0`. -/
theorem posSemidef_traceMatrixF1 (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    (U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ) : (traceMatrixF1 plant Q R U).PosSemidef := by
  have h1 : ((stackedD plant)ᵀ * Uᵀ * stackedR R * U * stackedD plant).PosSemidef := by
    have h := posSemidef_conj_transpose (posSemidef_stackedR hR) (U * stackedD plant)
    simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using h
  exact h1.add (posSemidef_conj_transpose (posSemidef_stackedQ hQ)
    (stackedH plant * U * stackedD plant + stackedG plant))

/-- Matrix `\mathbf{F}_2(\mathbf{U}) = \mathbf{U}^\top \mathbf{R} \mathbf{U} +
\mathbf{U}^\top \mathbf{H}^\top \mathbf{Q} \mathbf{H} \mathbf{U}`. -/
@[nolint defsWithUnderscore] def traceMatrixF2 (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ) :
    Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ :=
  Uᵀ * stackedR R * U + Uᵀ * (stackedH plant)ᵀ * stackedQ Q * stackedH plant * U

theorem traceMatrixF2_def (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ) :
    traceMatrixF2 plant Q R U =
      Uᵀ * stackedR R * U + Uᵀ * (stackedH plant)ᵀ * stackedQ Q * stackedH plant * U := by
  let _ := plant; rw [traceMatrixF2]

/-- `traceMatrixF2 plant Q R U` is positive semidefinite when `Q t \succeq 0` and
`R t \succeq 0`. -/
theorem posSemidef_traceMatrixF2 (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    (U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ) : (traceMatrixF2 plant Q R U).PosSemidef := by
  have h1 := posSemidef_conj_transpose (posSemidef_stackedR hR) U
  have h2 : (Uᵀ * (stackedH plant)ᵀ * stackedQ Q * stackedH plant * U).PosSemidef := by
    have h := posSemidef_conj_transpose (posSemidef_stackedQ hQ) (stackedH plant * U)
    simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using h
  exact h1.add h2

/-- Finite-dimensional trace objective `\mathrm{Tr}(\mathbf{F}_1 \mathbf{W} + \mathbf{F}_2
\mathbf{V}) + \mathbf{q}^\top \mathbf{M} \mathbf{q}`. -/
@[nolint defsWithUnderscore] def traceObjective (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ) (q : EuclideanSpace ℝ (Fin T × Fin m))
    (Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ)
    (Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ) : ℝ :=
  (traceMatrixF1 plant Q R U * Wmat).trace + (traceMatrixF2 plant Q R U * Vmat).trace +
    ⟪q, (traceMatrixM plant Q R).toEuclideanLin q⟫

theorem traceObjective_def (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ) (q : EuclideanSpace ℝ (Fin T × Fin m))
    (Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ)
    (Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ) :
    traceObjective plant Q R U q Wmat Vmat =
      (traceMatrixF1 plant Q R U * Wmat).trace + (traceMatrixF2 plant Q R U * Vmat).trace +
        ⟪q, (traceMatrixM plant Q R).toEuclideanLin q⟫ := by
  let _ := plant; rw [traceObjective]

theorem trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  have hR : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hpsd : (CFC.sqrt A * B * CFC.sqrt A).PosSemidef := by
    have h := hB.mul_mul_conjTranspose_same (CFC.sqrt A)
    rwa [hR] at h
  have htr : (A * B).trace = (CFC.sqrt A * B * CFC.sqrt A).trace := by
    nth_rw 1 [← CFC.sqrt_mul_sqrt_self A hA.nonneg]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  exact htr ▸ hpsd.trace_nonneg

theorem inner_toEuclideanLin_le_trace_mul_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (u : EuclideanSpace ℝ ι) :
    ⟪u, B.toEuclideanLin u⟫ ≤ B.trace * ‖u‖ ^ 2 := by
  let b := Matrix.IsHermitian.eigenvectorBasis hB.isHermitian
  let ev := Matrix.IsHermitian.eigenvalues hB.isHermitian
  have hu : u = ∑ j, ⟪b j, u⟫ • b j := by
    simpa [OrthonormalBasis.repr_apply_apply] using (b.sum_repr u).symm
  have hquad : ⟪u, B.toEuclideanLin u⟫ = ∑ j, ev j * ‖⟪b j, u⟫‖ ^ 2 := by
    conv_lhs => rw [hu]
    exact Matrix.IsHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis hB.isHermitian _
  have hnorm : ∑ j, ‖⟪b j, u⟫‖ ^ 2 = ‖u‖ ^ 2 := by
    simpa [real_inner_comm] using b.sum_sq_norm_inner_right u
  rw [hquad, ← hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [Matrix.IsHermitian.trace_eq_sum_eigenvalues hB.isHermitian]
  exact Finset.single_le_sum (fun j _ ↦ hB.eigenvalues_nonneg j) (Finset.mem_univ i)

theorem trace_mul_le_trace_mul_trace {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace ≤ A.trace * B.trace := by
  classical
  have hsub : (B.trace • (1 : Matrix ι ι ℝ) - B).PosSemidef := by
    have hsym : (B.trace • (1 : Matrix ι ι ℝ) - B).IsHermitian :=
      (Matrix.isHermitian_one.smul (star_trivial _)).sub hB.isHermitian
    rw [← Matrix.isPositive_toEuclideanLin_iff]
    refine ⟨fun x y ↦ ?_, fun u ↦ ?_⟩
    · rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        hsym.eq]
    · simp only [map_sub, map_smul, Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq,
        RCLike.re_to_real, starRingEnd_apply, star_trivial]
      have hle : ⟪B.toEuclideanLin u, u⟫ ≤ B.trace * ‖u‖ ^ 2 := by
        simpa [real_inner_comm] using inner_toEuclideanLin_le_trace_mul_norm_sq hB u
      linarith
  have htr := trace_mul_nonneg_of_posSemidef hA hsub
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, mul_comm] at htr
  linarith

/-- Nonnegativity of `traceObjective plant Q R U q Wmat Vmat` when `Q, R, Wmat, Vmat` are
positive semidefinite. -/
theorem traceObjective_nonneg (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    (U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ) (q : EuclideanSpace ℝ (Fin T × Fin m))
    {Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ}
    {Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ}
    (hW : Wmat.PosSemidef) (hV : Vmat.PosSemidef) :
    0 ≤ traceObjective plant Q R U q Wmat Vmat := by
  rw [traceObjective_def]
  have hM : (traceMatrixM plant Q R).PosSemidef := (posSemidef_stackedR hR).add
    (posSemidef_conj_transpose (posSemidef_stackedQ hQ) (stackedH plant))
  exact add_nonneg (add_nonneg
    (trace_mul_nonneg_of_posSemidef (posSemidef_traceMatrixF1 plant Q R hQ hR U) hW)
    (trace_mul_nonneg_of_posSemidef (posSemidef_traceMatrixF2 plant Q R hQ hR U) hV))
    (inner_toEuclideanLin_nonneg_of_posSemidef hM q)

/-- Finite-dimensional maximin lower bound value in `ℝ`. -/
@[nolint defsWithUnderscore] def traceLowerValue (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ) : ℝ :=
  sSup { val : ℝ | ∃ Wmat ∈ covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw,
    ∃ Vmat ∈ covMatrixSetV Sv Vhat ε ρv,
      val = sInf { c : ℝ | ∃ U ∈ causalLinSubmodule T m p,
        ∃ q : EuclideanSpace ℝ (Fin T × Fin m), c = traceObjective plant Q R U q Wmat Vmat } }

theorem traceLowerValue_def (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ) :
    traceLowerValue plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv =
      sSup { val : ℝ | ∃ Wmat ∈ covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw,
        ∃ Vmat ∈ covMatrixSetV Sv Vhat ε ρv,
          val = sInf { c : ℝ | ∃ U ∈ causalLinSubmodule T m p,
            ∃ q : EuclideanSpace ℝ (Fin T × Fin m),
              c = traceObjective plant Q R U q Wmat Vmat } } := by
  let _ := plant; rw [traceLowerValue]

/-- Finite-dimensional minimax upper bound value in `ℝ`. -/
@[nolint defsWithUnderscore] def traceUpperValue (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ) : ℝ :=
  sInf { val : ℝ | ∃ U ∈ causalLinSubmodule T m p, ∃ q : EuclideanSpace ℝ (Fin T × Fin m),
    val = sSup { c : ℝ | ∃ Wmat ∈ covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw,
      ∃ Vmat ∈ covMatrixSetV Sv Vhat ε ρv, c = traceObjective plant Q R U q Wmat Vmat } }

theorem traceUpperValue_def (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ) :
    traceUpperValue plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv =
      sInf { val : ℝ | ∃ U ∈ causalLinSubmodule T m p, ∃ q : EuclideanSpace ℝ (Fin T × Fin m),
        val = sSup { c : ℝ | ∃ Wmat ∈ covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw,
          ∃ Vmat ∈ covMatrixSetV Sv Vhat ε ρv, c = traceObjective plant Q R U q Wmat Vmat } } := by
  let _ := plant; rw [traceUpperValue]

/-- Joint index type `(Fin (T + 1) × Fin d) ⊕ (Fin T × Fin p)` for stacked exogenous noise. -/
abbrev ExogStackIdx (T d p : ℕ) : Type := (Fin (T + 1) × Fin d) ⊕ (Fin T × Fin p)

/-- Continuous linear map stacking `(x₀, w, v)` into `EuclideanSpace ℝ (ExogStackIdx T d p)`. -/
@[expose, nolint defsWithUnderscore]
def exogStackCLM (T d p : ℕ) : ExogSpace T d p →L[ℝ] EuclideanSpace ℝ (ExogStackIdx T d p) :=
  { toFun := fun ω ↦
      WithLp.toLp 2 (Sum.elim (WithLp.ofLp (stackNoiseW ω.1 ω.2.1))
        (WithLp.ofLp (stackNoiseV ω.2.2)))
    map_add' := fun ω₁ ω₂ ↦ by
      ext α; rcases α with ⟨t, i⟩ | ⟨t, i⟩
      · induction t using Fin.induction <;> rfl
      · rfl
    map_smul' := fun c ω ↦ by
      ext α; rcases α with ⟨t, i⟩ | ⟨t, i⟩
      · induction t using Fin.induction <;> rfl
      · rfl
    cont := (WithLp.linearEquiv 2 ℝ
        (ExogStackIdx T d p → ℝ)).symm.continuous_of_finiteDimensional.comp
      (continuous_pi fun α ↦ by
        rcases α with ⟨t, i⟩ | ⟨t, i⟩
        · induction t using Fin.induction with
          | zero => exact (EuclideanSpace.proj i).continuous.comp continuous_fst
          | succ t _ =>
            exact (EuclideanSpace.proj i).continuous.comp
              ((continuous_apply t).comp (continuous_fst.comp continuous_snd))
        · exact (EuclideanSpace.proj i).continuous.comp
            ((continuous_apply t).comp (continuous_snd.comp continuous_snd))) }

@[simp] theorem exogStackCLM_inl_zero (ω : ExogSpace T d p) (i : Fin d) :
    exogStackCLM T d p ω (Sum.inl (0, i)) = ω.1 i := rfl

@[simp] theorem exogStackCLM_inl_succ (ω : ExogSpace T d p) (t : Fin T) (i : Fin d) :
    exogStackCLM T d p ω (Sum.inl (t.succ, i)) = ω.2.1 t i := rfl

@[simp] theorem exogStackCLM_inr (ω : ExogSpace T d p) (t : Fin T) (i : Fin p) :
    exogStackCLM T d p ω (Sum.inr (t, i)) = ω.2.2 t i := rfl

theorem exogStackCLM_inl (ω : ExogSpace T d p) (k : Fin (T + 1) × Fin d) :
    exogStackCLM T d p ω (Sum.inl k) = stackNoiseW ω.1 ω.2.1 k := by
  rcases k with ⟨t, i⟩; induction t using Fin.induction <;> rfl

theorem exogStackCLM_inr_eq (ω : ExogSpace T d p) (k : Fin T × Fin p) :
    exogStackCLM T d p ω (Sum.inr k) = stackNoiseV ω.2.2 k := rfl

private def coordCLM {ι : Type*} (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i

@[simp] private lemma coordCLM_apply {ι : Type*} (i : ι) (x : EuclideanSpace ℝ ι) :
    coordCLM i x = x i := rfl

private lemma memLp_finsetSum {ι E Ω : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (s : Finset ι) (f : ι → Ω → E) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact MemLp.zero
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem memLp_exogStackCLM {P₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {Pw : Fin T → Measure (EuclideanSpace ℝ (Fin d))}
    {Pv : Fin T → Measure (EuclideanSpace ℝ (Fin p))}
    [IsProbabilityMeasure P₀] [∀ t, IsProbabilityMeasure (Pw t)]
    [∀ t, IsProbabilityMeasure (Pv t)]
    (hP₀2 : MemLp id 2 P₀) (hPw2 : ∀ t, MemLp id 2 (Pw t)) (hPv2 : ∀ t, MemLp id 2 (Pv t)) :
    MemLp (exogStackCLM T d p) 2 (exogProductMeasure P₀ Pw Pv) := by
  let P := exogProductMeasure P₀ Pw Pv
  have h1 : MemLp (fun ω : ExogSpace T d p ↦ ω.1) 2 P := by
    simpa [P, exogProductMeasure_def] using
      hP₀2.comp_fst ((Measure.pi Pw).prod (Measure.pi Pv))
  have hw : ∀ t : Fin T, MemLp (fun ω : ExogSpace T d p ↦ ω.2.1 t) 2 P := fun t ↦ by
    have hmp := measurePreserving_eval Pw t
    have hpi : MemLp (fun f : Fin T → EuclideanSpace ℝ (Fin d) ↦ f t) 2 (Measure.pi Pw) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hmp.aemeasurable).mp
        (by simpa [hmp.map_eq] using hPw2 t)
    simpa [P, exogProductMeasure_def] using (hpi.comp_fst (Measure.pi Pv)).comp_snd P₀
  have hv : ∀ t : Fin T, MemLp (fun ω : ExogSpace T d p ↦ ω.2.2 t) 2 P := fun t ↦ by
    have hmp := measurePreserving_eval Pv t
    have hpi : MemLp (fun f : Fin T → EuclideanSpace ℝ (Fin p) ↦ f t) 2 (Measure.pi Pv) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hmp.aemeasurable).mp
        (by simpa [hmp.map_eq] using hPv2 t)
    simpa [P, exogProductMeasure_def] using (hpi.comp_snd (Measure.pi Pw)).comp_snd P₀
  have hcoord : ∀ α : ExogStackIdx T d p, MemLp (fun ω ↦ exogStackCLM T d p ω α) 2 P := fun α ↦ by
    rcases α with ⟨t, i⟩ | ⟨t, i⟩
    · induction t using Fin.induction with
      | zero => exact (coordCLM i).comp_memLp' h1
      | succ t _ => exact (coordCLM i).comp_memLp' (hw t)
    · exact (coordCLM i).comp_memLp' (hv t)
  let basisCLM : ExogStackIdx T d p → (ℝ →L[ℝ] EuclideanSpace ℝ (ExogStackIdx T d p)) :=
    fun α ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single α (1 : ℝ))
  have hsum : MemLp (fun ω ↦ ∑ α : ExogStackIdx T d p,
      basisCLM α (exogStackCLM T d p ω α)) 2 P :=
    memLp_finsetSum Finset.univ (fun α ω ↦ basisCLM α (exogStackCLM T d p ω α))
      fun α _ ↦ (basisCLM α).comp_memLp' (hcoord α)
  refine hsum.ae_eq (.of_forall fun ω ↦ ?_)
  ext β
  rcases β with b | b <;> simp [basisCLM, Pi.single_apply]

private lemma integral_exogStackCLM_eq_zero {P₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {Pw : Fin T → Measure (EuclideanSpace ℝ (Fin d))}
    {Pv : Fin T → Measure (EuclideanSpace ℝ (Fin p))}
    [IsProbabilityMeasure P₀] [∀ t, IsProbabilityMeasure (Pw t)]
    [∀ t, IsProbabilityMeasure (Pv t)]
    (hP₀2 : MemLp id 2 P₀) (hPw2 : ∀ t, MemLp id 2 (Pw t)) (hPv2 : ∀ t, MemLp id 2 (Pv t))
    (hP₀0 : ∫ x, x ∂P₀ = 0) (hPw0 : ∀ t, ∫ w, w ∂(Pw t) = 0)
    (hPv0 : ∀ t, ∫ v, v ∂(Pv t) = 0) :
    ∫ ω, exogStackCLM T d p ω ∂(exogProductMeasure P₀ Pw Pv) = 0 := by
  let P := exogProductMeasure P₀ Pw Pv
  have hint : Integrable (exogStackCLM T d p) P :=
    (memLp_exogStackCLM hP₀2 hPw2 hPv2).integrable one_le_two
  ext α
  rw [eval_integral_piLp (q := 2) (fun β ↦ (coordCLM β).integrable_comp hint) α, PiLp.zero_apply]
  rcases α with ⟨t, i⟩ | ⟨t, i⟩
  · induction t using Fin.induction with
    | zero =>
      change ∫ ω : ExogSpace T d p, coordCLM i ω.1 ∂P = 0
      dsimp only [P]
      rw [exogProductMeasure_def, ← integral_map measurable_fst.aemeasurable
        (coordCLM i).continuous.aestronglyMeasurable]
      change ∫ x : EuclideanSpace ℝ (Fin d), coordCLM i x
        ∂(P₀.prod ((Measure.pi Pw).prod (Measure.pi Pv))).fst = 0
      rw [Measure.fst_prod]
      simpa [hP₀0] using (eval_integral_piLp (q := 2) (μ := P₀)
        (fun j ↦ (coordCLM j).integrable_comp (hP₀2.integrable one_le_two)) i).symm
    | succ t _ =>
      let πW : ExogSpace T d p → EuclideanSpace ℝ (Fin d) := fun ω ↦ ω.2.1 t
      have hπW : Measurable πW := (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
      have hmapW : P.map πW = Pw t := by
        have h1 : P.map (Prod.fst ∘ Prod.snd) = Measure.pi Pw := by
          dsimp only [P]
          rw [exogProductMeasure_def, ← Measure.map_map measurable_fst measurable_snd]
          simp
        rw [show πW = Function.eval t ∘ (Prod.fst ∘ Prod.snd) from rfl,
          ← Measure.map_map (measurable_pi_apply t) (measurable_fst.comp measurable_snd), h1,
          (measurePreserving_eval Pw t).map_eq]
      change ∫ ω : ExogSpace T d p, coordCLM i (πW ω) ∂P = 0
      rw [← integral_map hπW.aemeasurable (coordCLM i).continuous.aestronglyMeasurable, hmapW]
      simpa [hPw0 t] using (eval_integral_piLp (q := 2) (μ := Pw t)
        (fun j ↦ (coordCLM j).integrable_comp ((hPw2 t).integrable one_le_two)) i).symm
  · let πV : ExogSpace T d p → EuclideanSpace ℝ (Fin p) := fun ω ↦ ω.2.2 t
    have hπV : Measurable πV := (measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)
    have hmapV : P.map πV = Pv t := by
      have h1 : P.map (Prod.snd ∘ Prod.snd) = Measure.pi Pv := by
        dsimp only [P]
        rw [exogProductMeasure_def, ← Measure.map_map measurable_snd measurable_snd]
        simp
      rw [show πV = Function.eval t ∘ (Prod.snd ∘ Prod.snd) from rfl,
        ← Measure.map_map (measurable_pi_apply t) (measurable_snd.comp measurable_snd), h1,
        (measurePreserving_eval Pv t).map_eq]
    change ∫ ω : ExogSpace T d p, coordCLM i (πV ω) ∂P = 0
    rw [← integral_map hπV.aemeasurable (coordCLM i).continuous.aestronglyMeasurable, hmapV]
    simpa [hPv0 t] using (eval_integral_piLp (q := 2) (μ := Pv t)
      (fun j ↦ (coordCLM j).integrable_comp ((hPv2 t).integrable one_le_two)) i).symm

private lemma cov_pi_apply {K n : ℕ} (μ : Fin K → Measure (EuclideanSpace ℝ (Fin n)))
    [∀ t, IsProbabilityMeasure (μ t)] (hμ : ∀ t, MemLp id 2 (μ t))
    (t s : Fin K) (i j : Fin n) :
    cov[fun f : Fin K → EuclideanSpace ℝ (Fin n) ↦ f t i,
      fun f ↦ f s j; Measure.pi μ] =
      if t = s then TauCeti.covMatrix (μ t) i j else 0 := by
  have hmem : ∀ r : Fin K, MemLp (fun f : Fin K → EuclideanSpace ℝ (Fin n) ↦ f r) 2
      (Measure.pi μ) := fun r ↦ by
    have hmp := measurePreserving_eval μ r
    exact (memLp_map_measure_iff aestronglyMeasurable_id hmp.aemeasurable).mp
      (by simpa [hmp.map_eq] using hμ r)
  split_ifs with hts
  · subst hts
    change cov[coordCLM i ∘ Function.eval t, coordCLM j ∘ Function.eval t; Measure.pi μ] = _
    rw [← covariance_map (coordCLM i).continuous.aestronglyMeasurable
        (coordCLM j).continuous.aestronglyMeasurable (measurable_pi_apply t).aemeasurable,
      (measurePreserving_eval μ t).map_eq, TauCeti.covMatrix_apply]
    rfl
  · have hind : IndepFun (fun f : Fin K → EuclideanSpace ℝ (Fin n) ↦ f t i)
        (fun f ↦ f s j) (Measure.pi μ) :=
      ((iIndepFun_pi (X := fun _ (x : EuclideanSpace ℝ (Fin n)) ↦ x)
        (fun _ ↦ aemeasurable_id)).indepFun hts).comp
        (coordCLM i).continuous.measurable (coordCLM j).continuous.measurable
    exact hind.covariance_eq_zero ((coordCLM i).comp_memLp' (hmem t))
      ((coordCLM j).comp_memLp' (hmem s))

private lemma covMatrix_map_exogStackCLM {P₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {Pw : Fin T → Measure (EuclideanSpace ℝ (Fin d))}
    {Pv : Fin T → Measure (EuclideanSpace ℝ (Fin p))}
    [IsProbabilityMeasure P₀] [∀ t, IsProbabilityMeasure (Pw t)]
    [∀ t, IsProbabilityMeasure (Pv t)]
    (hP₀2 : MemLp id 2 P₀) (hPw2 : ∀ t, MemLp id 2 (Pw t)) (hPv2 : ∀ t, MemLp id 2 (Pv t)) :
    TauCeti.covMatrix ((exogProductMeasure P₀ Pw Pv).map (exogStackCLM T d p)) =
      Matrix.fromBlocks
        (stackedCovW (TauCeti.covMatrix P₀) (fun t ↦ TauCeti.covMatrix (Pw t))) 0 0
        (stackedCovV (fun t ↦ TauCeti.covMatrix (Pv t))) := by
  let P := exogProductMeasure P₀ Pw Pv
  have hwmem : ∀ t : Fin T, MemLp (fun f : Fin T → EuclideanSpace ℝ (Fin d) ↦ f t) 2
      (Measure.pi Pw) := fun t ↦ by
    have hmp := measurePreserving_eval Pw t
    exact (memLp_map_measure_iff aestronglyMeasurable_id hmp.aemeasurable).mp
      (by simpa [hmp.map_eq] using hPw2 t)
  have hvmem : ∀ t : Fin T, MemLp (fun f : Fin T → EuclideanSpace ℝ (Fin p) ↦ f t) 2
      (Measure.pi Pv) := fun t ↦ by
    have hmp := measurePreserving_eval Pv t
    exact (memLp_map_measure_iff aestronglyMeasurable_id hmp.aemeasurable).mp
      (by simpa [hmp.map_eq] using hPv2 t)
  have hfst : P.map Prod.fst = P₀ := by simp [P, exogProductMeasure_def]
  have hsnd : P.map Prod.snd = (Measure.pi Pw).prod (Measure.pi Pv) := by
    simp [P, exogProductMeasure_def]
  have hwmap : P.map (Prod.fst ∘ Prod.snd) = Measure.pi Pw := by
    rw [← Measure.map_map measurable_fst measurable_snd, hsnd]; simp
  have hvmap : P.map (Prod.snd ∘ Prod.snd) = Measure.pi Pv := by
    rw [← Measure.map_map measurable_snd measurable_snd, hsnd]; simp
  ext α β
  rw [TauCeti.covMatrix_apply]
  change cov[coordCLM α, coordCLM β; P.map (exogStackCLM T d p)] = _
  rw [covariance_map (coordCLM α).continuous.aestronglyMeasurable
    (coordCLM β).continuous.aestronglyMeasurable (exogStackCLM T d p).continuous.aemeasurable]
  rcases α with ⟨t, i⟩ | ⟨t, i⟩ <;> rcases β with ⟨s, j⟩ | ⟨s, j⟩
  · induction t using Fin.induction with
    | zero =>
      induction s using Fin.induction with
      | zero =>
        simp only [Matrix.fromBlocks_apply₁₁, stackedCovW_apply, ↓reduceIte]
        have h0 : Fin.cases (motive := fun _ ↦ Fin d → Fin d → ℝ)
            (TauCeti.covMatrix P₀) (fun t ↦ TauCeti.covMatrix (Pw t)) 0 =
            TauCeti.covMatrix P₀ := Fin.cases_zero
        rw [h0, TauCeti.covMatrix_apply]
        change cov[coordCLM i ∘ Prod.fst, coordCLM j ∘ Prod.fst; P] = _
        rw [← covariance_map (coordCLM i).continuous.aestronglyMeasurable
          (coordCLM j).continuous.aestronglyMeasurable measurable_fst.aemeasurable, hfst]
        rfl
      | succ s _ =>
        simp only [Matrix.fromBlocks_apply₁₁, stackedCovW_apply, (Fin.succ_ne_zero s).symm,
          ↓reduceIte]
        change cov[fun ω : ExogSpace T d p ↦ ω.1 i, fun ω ↦ ω.2.1 s j; P] = 0
        dsimp only [P]; rw [exogProductMeasure_def]
        exact covariance_fst_snd_prod ((coordCLM i).comp_memLp' hP₀2)
          (((coordCLM j).comp_memLp' (hwmem s)).comp_fst (Measure.pi Pv))
    | succ t _ =>
      induction s using Fin.induction with
      | zero =>
        simp only [Matrix.fromBlocks_apply₁₁, stackedCovW_apply, Fin.succ_ne_zero, ↓reduceIte]
        change cov[fun ω : ExogSpace T d p ↦ ω.2.1 t i, fun ω ↦ ω.1 j; P] = 0
        rw [covariance_comm]; dsimp only [P]; rw [exogProductMeasure_def]
        exact covariance_fst_snd_prod ((coordCLM j).comp_memLp' hP₀2)
          (((coordCLM i).comp_memLp' (hwmem t)).comp_fst (Measure.pi Pv))
      | succ s _ =>
        simp only [Matrix.fromBlocks_apply₁₁, stackedCovW_apply, Fin.succ_inj]
        let gW : Fin T → (Fin T → EuclideanSpace ℝ (Fin d)) → ℝ := fun r f ↦ coordCLM i (f r)
        let hW : Fin T → (Fin T → EuclideanSpace ℝ (Fin d)) → ℝ := fun r f ↦ coordCLM j (f r)
        have hgW : ∀ r, Continuous (gW r) := fun r ↦ by fun_prop
        have hhW : ∀ r, Continuous (hW r) := fun r ↦ by fun_prop
        change cov[gW t ∘ (Prod.fst ∘ Prod.snd), hW s ∘ (Prod.fst ∘ Prod.snd); P] = _
        rw [← covariance_map (hgW t).aestronglyMeasurable (hhW s).aestronglyMeasurable
          (measurable_fst.comp measurable_snd).aemeasurable, hwmap]
        exact cov_pi_apply Pw hPw2 t s i j
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    induction t using Fin.induction with
    | zero =>
      change cov[fun ω : ExogSpace T d p ↦ ω.1 i, fun ω ↦ ω.2.2 s j; P] = 0
      dsimp only [P]; rw [exogProductMeasure_def]
      exact covariance_fst_snd_prod ((coordCLM i).comp_memLp' hP₀2)
        (((coordCLM j).comp_memLp' (hvmem s)).comp_snd (Measure.pi Pw))
    | succ t _ =>
      change cov[(fun y : (Fin T → EuclideanSpace ℝ (Fin d)) ×
          (Fin T → EuclideanSpace ℝ (Fin p)) ↦ coordCLM i (y.1 t)) ∘ Prod.snd,
        (fun y : (Fin T → EuclideanSpace ℝ (Fin d)) ×
          (Fin T → EuclideanSpace ℝ (Fin p)) ↦ coordCLM j (y.2 s)) ∘ Prod.snd; P] = 0
      rw [← covariance_map (by fun_prop) (by fun_prop) measurable_snd.aemeasurable, hsnd]
      exact covariance_fst_snd_prod ((coordCLM i).comp_memLp' (hwmem t))
        ((coordCLM j).comp_memLp' (hvmem s))
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    rw [covariance_comm]
    induction s using Fin.induction with
    | zero =>
      change cov[fun ω : ExogSpace T d p ↦ ω.1 j, fun ω ↦ ω.2.2 t i; P] = 0
      dsimp only [P]; rw [exogProductMeasure_def]
      exact covariance_fst_snd_prod ((coordCLM j).comp_memLp' hP₀2)
        (((coordCLM i).comp_memLp' (hvmem t)).comp_snd (Measure.pi Pw))
    | succ s _ =>
      change cov[(fun y : (Fin T → EuclideanSpace ℝ (Fin d)) ×
          (Fin T → EuclideanSpace ℝ (Fin p)) ↦ coordCLM j (y.1 s)) ∘ Prod.snd,
        (fun y : (Fin T → EuclideanSpace ℝ (Fin d)) ×
          (Fin T → EuclideanSpace ℝ (Fin p)) ↦ coordCLM i (y.2 t)) ∘ Prod.snd; P] = 0
      rw [← covariance_map (by fun_prop) (by fun_prop) measurable_snd.aemeasurable, hsnd]
      exact covariance_fst_snd_prod ((coordCLM j).comp_memLp' (hwmem s))
        ((coordCLM i).comp_memLp' (hvmem t))
  · simp only [Matrix.fromBlocks_apply₂₂, stackedCovV_apply]
    let gV : Fin T → (Fin T → EuclideanSpace ℝ (Fin p)) → ℝ := fun r f ↦ coordCLM i (f r)
    let hV : Fin T → (Fin T → EuclideanSpace ℝ (Fin p)) → ℝ := fun r f ↦ coordCLM j (f r)
    have hgV : ∀ r, Continuous (gV r) := fun r ↦ by fun_prop
    have hhV : ∀ r, Continuous (hV r) := fun r ↦ by fun_prop
    change cov[gV t ∘ (Prod.snd ∘ Prod.snd), hV s ∘ (Prod.snd ∘ Prod.snd); P] = _
    rw [← covariance_map (hgV t).aestronglyMeasurable (hhV s).aestronglyMeasurable
      (measurable_snd.comp measurable_snd).aemeasurable, hvmap]
    exact cov_pi_apply Pv hPv2 t s i j

private lemma exogStackCLM_fst_snd (ω : ExogSpace T d p) :
    (EuclideanSpace.sumEquivProd (exogStackCLM T d p ω)).1 = stackNoiseW ω.1 ω.2.1 ∧
    (EuclideanSpace.sumEquivProd (exogStackCLM T d p ω)).2 = stackNoiseV ω.2.2 := by
  constructor <;> ext ⟨t, i⟩
  · exact exogStackCLM_inl ω (t, i)
  · exact exogStackCLM_inr_eq ω (t, i)

private lemma inner_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : ⟪x, y⟫ = ⟪y, x⟫ := (real_inner_comm x y).symm

private lemma inner_eq_sum {n : Type*} [Fintype n] (u v : EuclideanSpace ℝ n) :
    ⟪u, v⟫ = ∑ i, u i * v i := by simp [PiLp.inner_apply, mul_comm]

private lemma toEuclideanLin_apply' {r s : Type*} [Fintype s] [DecidableEq s]
    (M : Matrix r s ℝ) (u : EuclideanSpace ℝ s) (i : r) :
    (M.toEuclideanLin u) i = ∑ j, M i j * u j := rfl

private lemma inner_fromBlocks_toEuclideanLin {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (A : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₂ ι₁ ℝ) (D : Matrix ι₂ ι₂ ℝ)
    (z : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) :
    ⟪z, (Matrix.fromBlocks A B C D).toEuclideanLin z⟫ =
      ⟪(EuclideanSpace.sumEquivProd z).1, A.toEuclideanLin (EuclideanSpace.sumEquivProd z).1⟫ +
      ⟪(EuclideanSpace.sumEquivProd z).1, B.toEuclideanLin (EuclideanSpace.sumEquivProd z).2⟫ +
      ⟪(EuclideanSpace.sumEquivProd z).2, C.toEuclideanLin (EuclideanSpace.sumEquivProd z).1⟫ +
      ⟪(EuclideanSpace.sumEquivProd z).2, D.toEuclideanLin (EuclideanSpace.sumEquivProd z).2⟫ := by
  rw [inner_eq_sum, inner_eq_sum, inner_eq_sum, inner_eq_sum, inner_eq_sum]
  simp_rw [toEuclideanLin_apply', Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  have h1 : ∀ i, (EuclideanSpace.sumEquivProd z).1 i = z (Sum.inl i) := fun _ ↦ rfl
  have h2 : ∀ j, (EuclideanSpace.sumEquivProd z).2 j = z (Sum.inr j) := fun _ ↦ rfl
  simp_rw [h1, h2]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, add_assoc]

private lemma inner_toEuclideanLin_left {r s : Type*} [Fintype r] [Fintype s]
    [DecidableEq r] [DecidableEq s]
    (M : Matrix r s ℝ) (x : EuclideanSpace ℝ s) (y : EuclideanSpace ℝ r) :
    ⟪M.toEuclideanLin x, y⟫ = ⟪x, Mᵀ.toEuclideanLin y⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial M,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma inner_toEuclideanLin_quad {r s u : Type*} [Fintype r] [Fintype s] [Fintype u]
    [DecidableEq r] [DecidableEq s] [DecidableEq u]
    (M₁ : Matrix r s ℝ) (M₂ : Matrix r r ℝ) (M₃ : Matrix r u ℝ)
    (x : EuclideanSpace ℝ s) (y : EuclideanSpace ℝ u) :
    ⟪M₁.toEuclideanLin x, M₂.toEuclideanLin (M₃.toEuclideanLin y)⟫ =
      ⟪x, (M₁ᵀ * M₂ * M₃).toEuclideanLin y⟫ := by
  rw [inner_toEuclideanLin_left M₁ x _, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_assoc]

private lemma inner_affine_quad {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    (A : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₁ ι₃ ℝ) {K : Matrix ι₁ ι₁ ℝ} (hK : Kᵀ = K)
    (q : EuclideanSpace ℝ ι₁) (w : EuclideanSpace ℝ ι₂) (v : EuclideanSpace ℝ ι₃) :
    ⟪A.toEuclideanLin w + C.toEuclideanLin v + q,
      K.toEuclideanLin (A.toEuclideanLin w + C.toEuclideanLin v + q)⟫ =
      ⟪(Aᵀ * K * A).toEuclideanLin w, w⟫ + 2 * ⟪w, (Aᵀ * K * C).toEuclideanLin v⟫ +
      ⟪(Cᵀ * K * C).toEuclideanLin v, v⟫ + 2 * ⟪w, (Aᵀ * K).toEuclideanLin q⟫ +
      2 * ⟪v, (Cᵀ * K).toEuclideanLin q⟫ + ⟪q, K.toEuclideanLin q⟫ := by
  simp only [map_add, inner_add_left, inner_add_right]
  have hww : ⟪A.toEuclideanLin w, K.toEuclideanLin (A.toEuclideanLin w)⟫ =
      ⟪(Aᵀ * K * A).toEuclideanLin w, w⟫ := by
    rw [inner_toEuclideanLin_quad A K A w w, inner_symm]
  have hwv : ⟪A.toEuclideanLin w, K.toEuclideanLin (C.toEuclideanLin v)⟫ =
      ⟪w, (Aᵀ * K * C).toEuclideanLin v⟫ :=
    inner_toEuclideanLin_quad A K C w v
  have hvw : ⟪C.toEuclideanLin v, K.toEuclideanLin (A.toEuclideanLin w)⟫ =
      ⟪w, (Aᵀ * K * C).toEuclideanLin v⟫ := by
    rw [inner_toEuclideanLin_quad C K A v w, inner_symm v _, inner_toEuclideanLin_left,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hK, Matrix.mul_assoc]
  have hvv : ⟪C.toEuclideanLin v, K.toEuclideanLin (C.toEuclideanLin v)⟫ =
      ⟪(Cᵀ * K * C).toEuclideanLin v, v⟫ := by
    rw [inner_toEuclideanLin_quad C K C v v, inner_symm]
  have hwq1 : ⟪A.toEuclideanLin w, K.toEuclideanLin q⟫ = ⟪w, (Aᵀ * K).toEuclideanLin q⟫ := by
    rw [inner_toEuclideanLin_left A w, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  have hwq2 : ⟪q, K.toEuclideanLin (A.toEuclideanLin w)⟫ = ⟪w, (Aᵀ * K).toEuclideanLin q⟫ := by
    rw [inner_symm q _, inner_toEuclideanLin_left K (A.toEuclideanLin w) q, hK,
      inner_toEuclideanLin_left A w, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  have hvq1 : ⟪C.toEuclideanLin v, K.toEuclideanLin q⟫ = ⟪v, (Cᵀ * K).toEuclideanLin q⟫ := by
    rw [inner_toEuclideanLin_left C v, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  have hvq2 : ⟪q, K.toEuclideanLin (C.toEuclideanLin v)⟫ = ⟪v, (Cᵀ * K).toEuclideanLin q⟫ := by
    rw [inner_symm q _, inner_toEuclideanLin_left K (C.toEuclideanLin v) q, hK,
      inner_toEuclideanLin_left C v, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  rw [hww, hwv, hvw, hvv, hwq1, hwq2, hvq1, hvq2]
  ring

private lemma trajCost_purifiedAffinePolicy_eq (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    {U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ} (hU : U ∈ causalLinSubmodule T m p)
    (q : EuclideanSpace ℝ (Fin T × Fin m)) (ω : ExogSpace T d p) :
    let B₁₂ := (stackedD plant)ᵀ * Uᵀ * stackedR R * U +
      (stackedH plant * U * stackedD plant + stackedG plant)ᵀ * stackedQ Q *
        (stackedH plant * U)
    let Btot := Matrix.fromBlocks (traceMatrixF1 plant Q R U) B₁₂ B₁₂ᵀ
      (traceMatrixF2 plant Q R U)
    let cLin : EuclideanSpace ℝ (ExogStackIdx T d p) :=
      EuclideanSpace.sumEquivProd.symm
        ((2 : ℝ) • (((stackedD plant)ᵀ * Uᵀ * stackedR R +
            (stackedH plant * U * stackedD plant + stackedG plant)ᵀ * stackedQ Q *
              stackedH plant).toEuclideanLin q),
         (2 : ℝ) • ((Uᵀ * stackedR R +
            (stackedH plant * U)ᵀ * stackedQ Q * stackedH plant).toEuclideanLin q))
    trajCost plant Q R (purifiedAffinePolicy plant U q) ω =
      ⟪Btot.toEuclideanLin (exogStackCLM T d p ω), exogStackCLM T d p ω⟫ +
        ⟪exogStackCLM T d p ω, cLin⟫ +
        ⟪q, (traceMatrixM plant Q R).toEuclideanLin q⟫ := by
  intro B₁₂ Btot cLin
  set w := stackNoiseW ω.1 ω.2.1
  set v := stackNoiseV ω.2.2
  have hfst : (EuclideanSpace.sumEquivProd (exogStackCLM T d p ω)).1 = w :=
    (exogStackCLM_fst_snd ω).1
  have hsnd : (EuclideanSpace.sumEquivProd (exogStackCLM T d p ω)).2 = v :=
    (exogStackCLM_fst_snd ω).2
  have hu : stackInput (clInput plant (purifiedAffinePolicy plant U q) ω.1 ω.2.1 ω.2.2) =
      (U * stackedD plant).toEuclideanLin w + U.toEuclideanLin v + q := by
    rw [stackInput_clInput_purifiedAffinePolicy plant hU q ω.1 ω.2.1 ω.2.2,
      stackOutput_purified_eq, map_add, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hx : stackState (clState plant (purifiedAffinePolicy plant U q) ω.1 ω.2.1 ω.2.2) =
      (stackedH plant * U * stackedD plant + stackedG plant).toEuclideanLin w +
        (stackedH plant * U).toEuclideanLin v + (stackedH plant).toEuclideanLin q :=
    stackState_clState_purifiedAffinePolicy plant hU q ω.1 ω.2.1 ω.2.2
  have hRtr : (stackedR R)ᵀ = stackedR R :=
    (Matrix.conjTranspose_eq_transpose_of_trivial _).symm.trans
      (posSemidef_stackedR hR).isHermitian.eq
  have hQtr : (stackedQ Q)ᵀ = stackedQ Q :=
    (Matrix.conjTranspose_eq_transpose_of_trivial _).symm.trans
      (posSemidef_stackedQ hQ).isHermitian.eq
  rw [trajCost_eq_stacked_cl, hu, hx,
    inner_affine_quad (U * stackedD plant) U hRtr q w v,
    inner_affine_quad (stackedH plant * U * stackedD plant + stackedG plant)
      (stackedH plant * U) hQtr ((stackedH plant).toEuclideanLin q) w v]
  have hBtot : ⟪Btot.toEuclideanLin (exogStackCLM T d p ω), exogStackCLM T d p ω⟫ =
      ⟪(traceMatrixF1 plant Q R U).toEuclideanLin w, w⟫ + 2 * ⟪w, B₁₂.toEuclideanLin v⟫ +
      ⟪(traceMatrixF2 plant Q R U).toEuclideanLin v, v⟫ := by
    rw [inner_symm (Btot.toEuclideanLin (exogStackCLM T d p ω)) _,
      inner_fromBlocks_toEuclideanLin, hfst, hsnd,
      inner_symm w ((traceMatrixF1 plant Q R U).toEuclideanLin w),
      inner_symm v (B₁₂ᵀ.toEuclideanLin w), inner_toEuclideanLin_left B₁₂ᵀ w v,
      Matrix.transpose_transpose, inner_symm v ((traceMatrixF2 plant Q R U).toEuclideanLin v)]
    ring
  have hcLin : ⟪exogStackCLM T d p ω, cLin⟫ =
      2 * ⟪w, (((stackedD plant)ᵀ * Uᵀ * stackedR R +
        (stackedH plant * U * stackedD plant + stackedG plant)ᵀ * stackedQ Q *
          stackedH plant).toEuclideanLin q)⟫ +
      2 * ⟪v, ((Uᵀ * stackedR R +
        (stackedH plant * U)ᵀ * stackedQ Q * stackedH plant).toEuclideanLin q)⟫ := by
    have hsum : ⟪exogStackCLM T d p ω, cLin⟫ =
        ⟪(EuclideanSpace.sumEquivProd (exogStackCLM T d p ω)).1,
          (EuclideanSpace.sumEquivProd cLin).1⟫ +
        ⟪(EuclideanSpace.sumEquivProd (exogStackCLM T d p ω)).2,
          (EuclideanSpace.sumEquivProd cLin).2⟫ := by
      simp [PiLp.inner_apply, Fintype.sum_sum_type]
    rw [hsum, hfst, hsnd]
    dsimp only [cLin]
    rw [ContinuousLinearEquiv.apply_symm_apply]
    simp only [inner_smul_right]
  have hF1 : (traceMatrixF1 plant Q R U).toEuclideanLin w =
      ((U * stackedD plant)ᵀ * stackedR R * (U * stackedD plant)).toEuclideanLin w +
      ((stackedH plant * U * stackedD plant + stackedG plant)ᵀ * stackedQ Q *
        (stackedH plant * U * stackedD plant + stackedG plant)).toEuclideanLin w := by
    rw [traceMatrixF1_def, map_add Matrix.toEuclideanLin, LinearMap.add_apply,
      Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hF2 : (traceMatrixF2 plant Q R U).toEuclideanLin v =
      (Uᵀ * stackedR R * U).toEuclideanLin v +
      ((stackedH plant * U)ᵀ * stackedQ Q * (stackedH plant * U)).toEuclideanLin v := by
    rw [traceMatrixF2_def, map_add Matrix.toEuclideanLin, LinearMap.add_apply,
      Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hB12 : B₁₂.toEuclideanLin v =
      ((U * stackedD plant)ᵀ * stackedR R * U).toEuclideanLin v +
      ((stackedH plant * U * stackedD plant + stackedG plant)ᵀ * stackedQ Q *
        (stackedH plant * U)).toEuclideanLin v := by
    dsimp only [B₁₂]
    rw [map_add Matrix.toEuclideanLin, LinearMap.add_apply, Matrix.transpose_mul]
  have hqM : ⟪q, (stackedR R).toEuclideanLin q⟫ +
      ⟪(stackedH plant).toEuclideanLin q,
        (stackedQ Q).toEuclideanLin ((stackedH plant).toEuclideanLin q)⟫ =
      ⟪q, (traceMatrixM plant Q R).toEuclideanLin q⟫ := by
    have hadjH : ⟪(stackedH plant).toEuclideanLin q,
        (stackedQ Q).toEuclideanLin ((stackedH plant).toEuclideanLin q)⟫ =
        ⟪q, ((stackedH plant)ᵀ * stackedQ Q * stackedH plant).toEuclideanLin q⟫ :=
      inner_toEuclideanLin_quad _ _ _ q q
    rw [hadjH, traceMatrixM_def, map_add Matrix.toEuclideanLin, LinearMap.add_apply,
      inner_add_right]
  have hlin1 : ⟪w, ((U * stackedD plant)ᵀ * stackedR R).toEuclideanLin q⟫ +
      ⟪w, ((stackedH plant * U * stackedD plant + stackedG plant)ᵀ * stackedQ Q).toEuclideanLin
        ((stackedH plant).toEuclideanLin q)⟫ =
      ⟪w, (((stackedD plant)ᵀ * Uᵀ * stackedR R +
        (stackedH plant * U * stackedD plant + stackedG plant)ᵀ * stackedQ Q *
          stackedH plant).toEuclideanLin q)⟫ := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.transpose_mul,
      map_add Matrix.toEuclideanLin, LinearMap.add_apply, inner_add_right]
  have hlin2 : ⟪v, (Uᵀ * stackedR R).toEuclideanLin q⟫ +
      ⟪v, ((stackedH plant * U)ᵀ * stackedQ Q).toEuclideanLin ((stackedH plant).toEuclideanLin q)⟫ =
      ⟪v, ((Uᵀ * stackedR R +
        (stackedH plant * U)ᵀ * stackedQ Q * stackedH plant).toEuclideanLin q)⟫ := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      map_add Matrix.toEuclideanLin, LinearMap.add_apply, inner_add_right]
  rw [hBtot, hcLin, hF1, hF2, hB12]
  simp only [inner_add_left, inner_add_right]
  linear_combination hqM + 2 * hlin1 + 2 * hlin2

/-- Integrability of `trajCost plant Q R (purifiedAffinePolicy plant U q)` under any zero-mean
square-integrable exogenous product probability measure. -/
theorem integrable_trajCost_purifiedAffinePolicy (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    {U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ} (hU : U ∈ causalLinSubmodule T m p)
    (q : EuclideanSpace ℝ (Fin T × Fin m)) {P₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {Pw : Fin T → Measure (EuclideanSpace ℝ (Fin d))}
    {Pv : Fin T → Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure P₀]
    [∀ t, IsProbabilityMeasure (Pw t)] [∀ t, IsProbabilityMeasure (Pv t)]
    (hP₀2 : MemLp id 2 P₀) (hPw2 : ∀ t, MemLp id 2 (Pw t)) (hPv2 : ∀ t, MemLp id 2 (Pv t)) :
    Integrable (trajCost plant Q R (purifiedAffinePolicy plant U q))
      (exogProductMeasure P₀ Pw Pv) := by
  have hmem := memLp_exogStackCLM hP₀2 hPw2 hPv2
  have hfn : trajCost plant Q R (purifiedAffinePolicy plant U q) = fun ω ↦
      ⟪(Matrix.fromBlocks (traceMatrixF1 plant Q R U)
          ((stackedD plant)ᵀ * Uᵀ * stackedR R * U +
            (stackedH plant * U * stackedD plant + stackedG plant)ᵀ * stackedQ Q *
              (stackedH plant * U))
          ((stackedD plant)ᵀ * Uᵀ * stackedR R * U +
            (stackedH plant * U * stackedD plant + stackedG plant)ᵀ * stackedQ Q *
              (stackedH plant * U))ᵀ
          (traceMatrixF2 plant Q R U)).toEuclideanLin (exogStackCLM T d p ω),
        exogStackCLM T d p ω⟫ +
      ⟪exogStackCLM T d p ω, EuclideanSpace.sumEquivProd.symm
        ((2 : ℝ) • (((stackedD plant)ᵀ * Uᵀ * stackedR R +
            (stackedH plant * U * stackedD plant + stackedG plant)ᵀ * stackedQ Q *
              stackedH plant).toEuclideanLin q),
         (2 : ℝ) • ((Uᵀ * stackedR R +
            (stackedH plant * U)ᵀ * stackedQ Q * stackedH plant).toEuclideanLin q))⟫ +
      ⟪q, (traceMatrixM plant Q R).toEuclideanLin q⟫ :=
    funext fun ω ↦ trajCost_purifiedAffinePolicy_eq plant Q R hQ hR hU q ω
  rw [hfn]
  exact ((hmem.integrable_inner_toEuclideanLin _).add
    (((innerSL ℝ (E := EuclideanSpace ℝ (ExogStackIdx T d p))).flip _).integrable_comp
      (hmem.integrable one_le_two))).add (integrable_const _)

/-- Exact trace expectation identity for `purifiedAffinePolicy plant U q` under any zero-mean
square-integrable exogenous product probability measure `P`. -/
theorem integral_trajCost_purifiedAffinePolicy (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    {U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ} (hU : U ∈ causalLinSubmodule T m p)
    (q : EuclideanSpace ℝ (Fin T × Fin m)) {P₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {Pw : Fin T → Measure (EuclideanSpace ℝ (Fin d))}
    {Pv : Fin T → Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure P₀]
    [∀ t, IsProbabilityMeasure (Pw t)] [∀ t, IsProbabilityMeasure (Pv t)]
    (hP₀2 : MemLp id 2 P₀) (hPw2 : ∀ t, MemLp id 2 (Pw t)) (hPv2 : ∀ t, MemLp id 2 (Pv t))
    (hP₀0 : ∫ x, x ∂P₀ = 0) (hPw0 : ∀ t, ∫ w, w ∂(Pw t) = 0) (hPv0 : ∀ t, ∫ v, v ∂(Pv t) = 0) :
    ∫ ω, trajCost plant Q R (purifiedAffinePolicy plant U q) ω
        ∂(exogProductMeasure P₀ Pw Pv) =
      traceObjective plant Q R U q
        (stackedCovW (TauCeti.covMatrix P₀) (fun t ↦ TauCeti.covMatrix (Pw t)))
        (stackedCovV (fun t ↦ TauCeti.covMatrix (Pv t))) := by
  let P := exogProductMeasure P₀ Pw Pv
  have hmem := memLp_exogStackCLM hP₀2 hPw2 hPv2
  have hzero := integral_exogStackCLM_eq_zero hP₀2 hPw2 hPv2 hP₀0 hPw0 hPv0
  have hcov := covMatrix_map_exogStackCLM hP₀2 hPw2 hPv2
  set B₁₂ := (stackedD plant)ᵀ * Uᵀ * stackedR R * U +
    (stackedH plant * U * stackedD plant + stackedG plant)ᵀ * stackedQ Q *
      (stackedH plant * U)
  set Btot := Matrix.fromBlocks (traceMatrixF1 plant Q R U) B₁₂ B₁₂ᵀ (traceMatrixF2 plant Q R U)
  set cLin : EuclideanSpace ℝ (ExogStackIdx T d p) :=
    EuclideanSpace.sumEquivProd.symm
      ((2 : ℝ) • (((stackedD plant)ᵀ * Uᵀ * stackedR R +
          (stackedH plant * U * stackedD plant + stackedG plant)ᵀ * stackedQ Q *
            stackedH plant).toEuclideanLin q),
       (2 : ℝ) • ((Uᵀ * stackedR R +
          (stackedH plant * U)ᵀ * stackedQ Q * stackedH plant).toEuclideanLin q))
  have hfn : trajCost plant Q R (purifiedAffinePolicy plant U q) = fun ω ↦
      ⟪Btot.toEuclideanLin (exogStackCLM T d p ω), exogStackCLM T d p ω⟫ +
        ⟪exogStackCLM T d p ω, cLin⟫ + ⟪q, (traceMatrixM plant Q R).toEuclideanLin q⟫ :=
    funext fun ω ↦ trajCost_purifiedAffinePolicy_eq plant Q R hQ hR hU q ω
  rw [hfn]
  dsimp only
  have hi1 := hmem.integrable_inner_toEuclideanLin Btot
  have hi2 : Integrable (fun ω ↦ ⟪exogStackCLM T d p ω, cLin⟫) P :=
    ((innerSL ℝ (E := EuclideanSpace ℝ (ExogStackIdx T d p))).flip cLin).integrable_comp
      (hmem.integrable one_le_two)
  have hi12 : Integrable (fun ω ↦
      ⟪Btot.toEuclideanLin (exogStackCLM T d p ω), exogStackCLM T d p ω⟫ +
        ⟪exogStackCLM T d p ω, cLin⟫) P := hi1.add hi2
  rw [integral_add hi12 (integrable_const _), integral_add hi1 hi2,
    integral_const, probReal_univ, one_smul]
  have hquad : ∫ ω, ⟪Btot.toEuclideanLin (exogStackCLM T d p ω), exogStackCLM T d p ω⟫ ∂P =
      (Btot * TauCeti.covMatrix (P.map (exogStackCLM T d p))).trace := by
    simpa [hzero] using
      TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix_map hmem Btot
  have hlin : ∫ ω, ⟪exogStackCLM T d p ω, cLin⟫ ∂P = 0 := by
    let φ := (innerSL ℝ (E := EuclideanSpace ℝ (ExogStackIdx T d p))).flip cLin
    have h := φ.integral_comp_comm (hmem.integrable one_le_two)
    rw [hzero, map_zero] at h
    exact h
  rw [hquad, hlin, add_zero, hcov, traceObjective_def, Matrix.fromBlocks_multiply]
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- Extended-nonnegative expected cost of `purifiedAffinePolicy plant U q` under any zero-mean
square-integrable exogenous product probability measure. -/
theorem expectedCostENNReal_purifiedAffinePolicy (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    {U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ} (hU : U ∈ causalLinSubmodule T m p)
    (q : EuclideanSpace ℝ (Fin T × Fin m)) {P₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {Pw : Fin T → Measure (EuclideanSpace ℝ (Fin d))}
    {Pv : Fin T → Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure P₀]
    [∀ t, IsProbabilityMeasure (Pw t)] [∀ t, IsProbabilityMeasure (Pv t)]
    (hP₀2 : MemLp id 2 P₀) (hPw2 : ∀ t, MemLp id 2 (Pw t)) (hPv2 : ∀ t, MemLp id 2 (Pv t))
    (hP₀0 : ∫ x, x ∂P₀ = 0) (hPw0 : ∀ t, ∫ w, w ∂(Pw t) = 0) (hPv0 : ∀ t, ∫ v, v ∂(Pv t) = 0) :
    expectedCostENNReal plant Q R (exogProductMeasure P₀ Pw Pv) (purifiedAffinePolicy plant U q) =
      ENNReal.ofReal (traceObjective plant Q R U q
        (stackedCovW (TauCeti.covMatrix P₀) (fun t ↦ TauCeti.covMatrix (Pw t)))
        (stackedCovV (fun t ↦ TauCeti.covMatrix (Pv t)))) := by
  rw [expectedCostENNReal_eq_ofReal_integral plant Q R hQ hR _ _
      (integrable_trajCost_purifiedAffinePolicy plant Q R hQ hR hU q hP₀2 hPw2 hPv2),
    integral_trajCost_purifiedAffinePolicy plant Q R hQ hR hU q hP₀2 hPw2 hPv2 hP₀0 hPw0 hPv0]

end TraceObjectiveAndExpectations

end

attribute [nolint defsWithUnderscore] exogProductMeasure productSinkhornSet gaussianSinkhornSet
  productGelbrichSet stackedCovW stackedCovV covMatrixSetW covMatrixSetV trajCost
  expectedCostENNReal ExogStackIdx

end Papers.arxiv_2509_00956
