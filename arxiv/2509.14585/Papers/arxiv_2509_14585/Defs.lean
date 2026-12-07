module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh Vu, Konstantinos Slavakis, "Online
   reinforcement learning via sparse Gaussian mixture model Q-functions", arXiv:2509.14585 (v3),
   https://arxiv.org/abs/2509.14585v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.FinitelyAdditiveMeasure.Duality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Manifold.Instances.PositiveDefiniteMatrix

/-!
# Core Definitions for Sparse Gaussian Mixture Model Q-Functions

This module defines the shared mathematical objects and canonical carriers for the formalization of
Minh Vu and Konstantinos Slavakis, *Online Reinforcement Learning via Sparse Gaussian Mixture Model
Q-Functions* (`arXiv:2509.14585v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_14585.StateVec`: Ambient Euclidean state space $\mathbb{R}^{D_s}$.
* `Papers.arxiv_2509_14585.actionCard`, `Papers.arxiv_2509_14585.Policy`,
  `Papers.arxiv_2509_14585.policySpace`: Action cardinality $N_a = |\mathfrak{A}|$ and
  deterministic policies $\mu \colon \mathfrak{S} \to \mathfrak{A}$.
* `Papers.arxiv_2509_14585.BoundedQFun`: Canonical Banach space
  `MeasureTheory.BoundedMeasurableFun (S × A)` of bounded measurable Q-functions on any measurable
  state-action space $\mathfrak{S} \times \mathfrak{A}$.
* `Papers.arxiv_2509_14585.SymmMatrix` and `Papers.arxiv_2509_14585.PDMatrix`: Canonical real
  symmetric matrices `selfAdjoint (Matrix (Fin Ds) (Fin Ds) ℝ)` and the positive definite cone
  open submanifold `Matrix.posDefOpens (Fin Ds) ℝ` ($\mathbb{S}_{++}^{D_s}$).
* `Papers.arxiv_2509_14585.mahalanobisQuad` and `Papers.arxiv_2509_14585.gaussianComponent`:
  Mahalanobis quadratic form and unnormalized Gaussian component
  $\mathscr{G}(\boldsymbol{s} \mid \boldsymbol{m}, \boldsymbol{C})$.
* `Papers.arxiv_2509_14585.hadamardWeights`: Hadamard product factorization
  $\boldsymbol{\Xi} = \bigodot_{j=1}^J \boldsymbol{\Upsilon}_j$.
* `Papers.arxiv_2509_14585.SGMMParams` and `Papers.arxiv_2509_14585.SGMMTangent`: Parameter
  manifold $\mathfrak{M}_K$ and its tangent space $T_{\boldsymbol{\Omega}}\mathfrak{M}_K$.
* `Papers.arxiv_2509_14585.evalSGMM`, `Papers.arxiv_2509_14585.evalSGMMOn`,
  `Papers.arxiv_2509_14585.sgmmClass`, `Papers.arxiv_2509_14585.sgmmFullClass`: Sparse GMM
  Q-function evaluation and functional class $\mathcal{Q}_K$ (Equation (2)).
* `Papers.arxiv_2509_14585.ExperienceTuple`, `Papers.arxiv_2509_14585.empiricalBRLoss`,
  `Papers.arxiv_2509_14585.empiricalParamLoss`,
  `Papers.arxiv_2509_14585.frobeniusNormSq`, `Papers.arxiv_2509_14585.hadamardRegularizer`,
  `Papers.arxiv_2509_14585.regularizedParamLoss`: Empirical Bellman-residual / TD loss and
  Hadamard-regularized objective (Equations (3a)–(3b)).

## Source correspondence

* Section II.A (`MV.tex`, lines 138–160): State space $\mathfrak{S} \subset \mathbb{R}^{D_s}$,
  finite discrete action space $\mathfrak{A}$, deterministic policies $\mu \in \mathcal{M}$, and
  the Banach space $\mathcal{B}$ of bounded Q-functions.
* Section II.B (`MV.tex`, lines 182–268): Equation (2), Hadamard
  factorization, parameter manifold $\mathfrak{M}_K$, tangent space
  $T_{\boldsymbol{\Omega}}\mathfrak{M}_K$, and Equations (3a)–(3b).
-/

public section

namespace Papers.arxiv_2509_14585

open MeasureTheory Matrix PaperLib.MeasureTheory
open scoped Matrix

/-! ### Section II.A: State Spaces, Action Spaces, Policies, and Bounded Q-Functions -/

/-- Ambient Euclidean state space $\mathbb{R}^{D_s}$. -/
abbrev StateVec (Ds : ℕ) : Type := EuclideanSpace ℝ (Fin Ds)

/-- Cardinality $N_a \coloneqq |\mathfrak{A}| < \infty$ of a finite discrete action space
$\mathfrak{A}$. -/
abbrev actionCard (A : Type*) [Fintype A] : ℕ := Fintype.card A

/-- A deterministic policy $\mu \colon \mathfrak{S} \to \mathfrak{A}$ mapping states to actions. -/
abbrev Policy (S A : Type*) : Type _ := S → A

/-- The set $\mathcal{M}$ of all deterministic policies from $\mathfrak{S}$ to $\mathfrak{A}$. -/
def policySpace (S A : Type*) : Set (Policy S A) := Set.univ

theorem policySpace_def (S A : Type*) : policySpace S A = Set.univ := by rfl

@[simp]
theorem mem_policySpace {S A : Type*} (μ : Policy S A) : μ ∈ policySpace S A := by
  exact Set.mem_univ μ

/-- The integer interval $\overline{1, N} \coloneqq \{1, \ldots, N\}$. -/
def IccOne (N : ℕ) : Finset ℕ := Finset.Icc 1 N

theorem IccOne_def (N : ℕ) : IccOne N = Finset.Icc 1 N := by rfl

@[simp]
theorem mem_IccOne_iff {N n : ℕ} : n ∈ IccOne N ↔ 1 ≤ n ∧ n ≤ N := by
  exact Finset.mem_Icc

@[simp]
theorem card_IccOne (N : ℕ) : (IccOne N).card = N := by simp [IccOne]

/-- The Banach space $\mathcal{B}$ of bounded measurable Q-functions
$Q \colon \mathfrak{S} \times \mathfrak{A} \to \mathbb{R}$ equipped with the supremum norm,
realized on any measurable space $\mathfrak{S} \times \mathfrak{A}$ (including continuous Euclidean
state spaces $\mathfrak{S} \subseteq \mathbb{R}^{D_s}$ with their Borel $\sigma$-algebra). -/
abbrev BoundedQFun (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] : Type _ :=
  BoundedMeasurableFun (S × A)

/-! ### Section II.B: Symmetric and Positive Definite Matrix Carriers -/

/-- The real vector space $T_{\boldsymbol{C}}\mathbb{S}_{++}^{D_s}$ of $D_s \times D_s$ real
symmetric matrices, represented by the canonical Mathlib carrier
`selfAdjoint (Matrix (Fin Ds) (Fin Ds) ℝ)`. -/
abbrev SymmMatrix (Ds : ℕ) : Type := selfAdjoint (Matrix (Fin Ds) (Fin Ds) ℝ)

/-- Construct a real symmetric matrix in `SymmMatrix Ds` from a matrix satisfying `X.IsSymm`. -/
def SymmMatrix.ofIsSymm {Ds : ℕ} (X : Matrix (Fin Ds) (Fin Ds) ℝ) (hX : X.IsSymm) :
    SymmMatrix Ds :=
  ⟨X, Matrix.isHermitian_iff_isSelfAdjoint.mp hX⟩

@[simp]
theorem SymmMatrix.coe_ofIsSymm {Ds : ℕ} (X : Matrix (Fin Ds) (Fin Ds) ℝ) (hX : X.IsSymm) :
    ((SymmMatrix.ofIsSymm X hX : SymmMatrix Ds) : Matrix (Fin Ds) (Fin Ds) ℝ) = X := by rfl

theorem SymmMatrix.isHermitian {Ds : ℕ} (X : SymmMatrix Ds) :
    (X : Matrix (Fin Ds) (Fin Ds) ℝ).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr X.2

theorem SymmMatrix.isSymm {Ds : ℕ} (X : SymmMatrix Ds) :
    (X : Matrix (Fin Ds) (Fin Ds) ℝ).IsSymm :=
  SymmMatrix.isHermitian X

/-- The open submanifold $\mathbb{S}_{++}^{D_s}$ of $D_s \times D_s$ real symmetric positive
definite matrices, represented by the canonical TauCeti manifold carrier
`Matrix.posDefOpens (Fin Ds) ℝ`. -/
abbrev PDMatrix (Ds : ℕ) : Type := Matrix.posDefOpens (Fin Ds) ℝ

/-- Underlying $D_s \times D_s$ real matrix of $\boldsymbol{C} \in \mathbb{S}_{++}^{D_s}$. -/
def PDMatrix.toMatrix {Ds : ℕ} (C : PDMatrix Ds) : Matrix (Fin Ds) (Fin Ds) ℝ :=
  (C.1 : Matrix (Fin Ds) (Fin Ds) ℝ)

theorem PDMatrix.toMatrix_def {Ds : ℕ} (C : PDMatrix Ds) :
    PDMatrix.toMatrix C = (C.1 : Matrix (Fin Ds) (Fin Ds) ℝ) := by rfl

theorem PDMatrix.ext {Ds : ℕ} {C₁ C₂ : PDMatrix Ds}
    (h : PDMatrix.toMatrix C₁ = PDMatrix.toMatrix C₂) : C₁ = C₂ :=
  Subtype.ext (Subtype.ext h)

/-- Construct an element of $\mathbb{S}_{++}^{D_s}$ from a matrix satisfying `C.PosDef`. -/
def PDMatrix.ofPosDef {Ds : ℕ} (C : Matrix (Fin Ds) (Fin Ds) ℝ) (hC : C.PosDef) : PDMatrix Ds :=
  ⟨⟨C, Matrix.isHermitian_iff_isSelfAdjoint.mp hC.isHermitian⟩,
    (Matrix.mem_posDefOpens _).mpr hC⟩

@[simp]
theorem PDMatrix.toMatrix_ofPosDef {Ds : ℕ} (C : Matrix (Fin Ds) (Fin Ds) ℝ) (hC : C.PosDef) :
    PDMatrix.toMatrix (PDMatrix.ofPosDef C hC) = C := by rfl

@[simp]
theorem PDMatrix.coe_val_ofPosDef {Ds : ℕ} (C : Matrix (Fin Ds) (Fin Ds) ℝ) (hC : C.PosDef) :
    ((PDMatrix.ofPosDef C hC).1 : Matrix (Fin Ds) (Fin Ds) ℝ) = C := by rfl

/-- The identity matrix $\boldsymbol{I}_{D_s} \in \mathbb{S}_{++}^{D_s}$. -/
def PDMatrix.one (Ds : ℕ) : PDMatrix Ds :=
  PDMatrix.ofPosDef 1 Matrix.PosDef.one

@[simp]
theorem PDMatrix.toMatrix_one (Ds : ℕ) :
    PDMatrix.toMatrix (PDMatrix.one Ds) = (1 : Matrix (Fin Ds) (Fin Ds) ℝ) := by rfl

theorem PDMatrix.posDef {Ds : ℕ} (C : PDMatrix Ds) : (PDMatrix.toMatrix C).PosDef := by
  exact (Matrix.mem_posDefOpens C.1).mp C.2

theorem PDMatrix.isHermitian {Ds : ℕ} (C : PDMatrix Ds) : (PDMatrix.toMatrix C).IsHermitian :=
  (PDMatrix.posDef C).isHermitian

theorem PDMatrix.isSymm {Ds : ℕ} (C : PDMatrix Ds) : (PDMatrix.toMatrix C).IsSymm :=
  (PDMatrix.posDef C).isHermitian

theorem PDMatrix.posSemidef {Ds : ℕ} (C : PDMatrix Ds) : (PDMatrix.toMatrix C).PosSemidef :=
  (PDMatrix.posDef C).posSemidef

theorem PDMatrix.isUnit {Ds : ℕ} (C : PDMatrix Ds) : IsUnit (PDMatrix.toMatrix C) :=
  (PDMatrix.posDef C).isUnit

theorem PDMatrix.det_pos {Ds : ℕ} (C : PDMatrix Ds) : 0 < (PDMatrix.toMatrix C).det :=
  (PDMatrix.posDef C).det_pos

theorem PDMatrix.inv_posDef {Ds : ℕ} (C : PDMatrix Ds) : (PDMatrix.toMatrix C)⁻¹.PosDef :=
  (PDMatrix.posDef C).inv

/-- Matrix inversion on $\mathbb{S}_{++}^{D_s}$. -/
noncomputable def PDMatrix.inv {Ds : ℕ} (C : PDMatrix Ds) : PDMatrix Ds :=
  PDMatrix.ofPosDef (PDMatrix.toMatrix C)⁻¹ (PDMatrix.inv_posDef C)

@[simp]
theorem PDMatrix.toMatrix_inv {Ds : ℕ} (C : PDMatrix Ds) :
    PDMatrix.toMatrix (PDMatrix.inv C) = (PDMatrix.toMatrix C)⁻¹ := by rfl

/-! ### Mahalanobis Quadratic Form and Multivariate Gaussian Components -/

/-- The Mahalanobis quadratic form
$(\boldsymbol{s} - \boldsymbol{m})^{\intercal} \boldsymbol{C}^{-1}
(\boldsymbol{s} - \boldsymbol{m})$
associated with a mean vector $\boldsymbol{m} \in \mathbb{R}^{D_s}$ and a positive definite
covariance matrix $\boldsymbol{C} \in \mathbb{S}_{++}^{D_s}$. -/
noncomputable def mahalanobisQuad {Ds : ℕ} (s m : StateVec Ds) (C : PDMatrix Ds) : ℝ :=
  dotProduct (s.ofLp - m.ofLp) ((PDMatrix.toMatrix C)⁻¹ *ᵥ (s.ofLp - m.ofLp))

theorem mahalanobisQuad_def {Ds : ℕ} (s m : StateVec Ds) (C : PDMatrix Ds) :
    mahalanobisQuad s m C =
      dotProduct (s.ofLp - m.ofLp) ((PDMatrix.toMatrix C)⁻¹ *ᵥ (s.ofLp - m.ofLp)) := by rfl

@[simp]
theorem mahalanobisQuad_self {Ds : ℕ} (m : StateVec Ds) (C : PDMatrix Ds) :
    mahalanobisQuad m m C = 0 := by simp [mahalanobisQuad]

theorem mahalanobisQuad_comm {Ds : ℕ} (s m : StateVec Ds) (C : PDMatrix Ds) :
    mahalanobisQuad s m C = mahalanobisQuad m s C := by
  rw [mahalanobisQuad_def, mahalanobisQuad_def]
  have hneg : m.ofLp - s.ofLp = -(s.ofLp - m.ofLp) := by abel
  rw [hneg, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

theorem mahalanobisQuad_nonneg {Ds : ℕ} (s m : StateVec Ds) (C : PDMatrix Ds) :
    0 ≤ mahalanobisQuad s m C := by
  simpa [mahalanobisQuad_def] using
    (PDMatrix.inv_posDef C).posSemidef.dotProduct_mulVec_nonneg (s.ofLp - m.ofLp)

theorem mahalanobisQuad_pos_of_ne {Ds : ℕ} {s m : StateVec Ds} (hsm : s ≠ m) (C : PDMatrix Ds) :
    0 < mahalanobisQuad s m C := by
  have hsub : s.ofLp - m.ofLp ≠ 0 := fun h ↦ hsm (WithLp.ofLp_injective 2 (sub_eq_zero.mp h))
  simpa [mahalanobisQuad_def] using (PDMatrix.inv_posDef C).dotProduct_mulVec_pos hsub

@[simp]
theorem mahalanobisQuad_eq_zero_iff {Ds : ℕ} (s m : StateVec Ds) (C : PDMatrix Ds) :
    mahalanobisQuad s m C = 0 ↔ s = m := by
  refine ⟨fun h ↦ by_contra fun hne ↦ (ne_of_gt (mahalanobisQuad_pos_of_ne hne C)) h, ?_⟩
  rintro rfl
  exact mahalanobisQuad_self s C

/-- The unnormalized multivariate Gaussian component
$\mathscr{G}(\boldsymbol{s} \mid \boldsymbol{m}_k, \boldsymbol{C}_k) \coloneqq
\exp\bigl[-(\boldsymbol{s} - \boldsymbol{m}_k)^{\intercal} \boldsymbol{C}_k^{-1}
(\boldsymbol{s} - \boldsymbol{m}_k)\bigr]$. -/
noncomputable def gaussianComponent {Ds : ℕ} (m : StateVec Ds) (C : PDMatrix Ds)
    (s : StateVec Ds) : ℝ :=
  Real.exp (-mahalanobisQuad s m C)

theorem gaussianComponent_def {Ds : ℕ} (m : StateVec Ds) (C : PDMatrix Ds) (s : StateVec Ds) :
    gaussianComponent m C s = Real.exp (-mahalanobisQuad s m C) := by rfl

theorem gaussianComponent_pos {Ds : ℕ} (m : StateVec Ds) (C : PDMatrix Ds) (s : StateVec Ds) :
    0 < gaussianComponent m C s := by
  rw [gaussianComponent_def]
  exact Real.exp_pos _

theorem gaussianComponent_nonneg {Ds : ℕ} (m : StateVec Ds) (C : PDMatrix Ds) (s : StateVec Ds) :
    0 ≤ gaussianComponent m C s := (gaussianComponent_pos m C s).le

theorem gaussianComponent_le_one {Ds : ℕ} (m : StateVec Ds) (C : PDMatrix Ds) (s : StateVec Ds) :
    gaussianComponent m C s ≤ 1 := by
  rw [gaussianComponent_def, Real.exp_le_one_iff]
  linarith [mahalanobisQuad_nonneg s m C]

theorem abs_gaussianComponent_le_one {Ds : ℕ} (m : StateVec Ds) (C : PDMatrix Ds)
    (s : StateVec Ds) : |gaussianComponent m C s| ≤ 1 := by
  rw [abs_of_pos (gaussianComponent_pos m C s)]
  exact gaussianComponent_le_one m C s

@[simp]
theorem gaussianComponent_self {Ds : ℕ} (m : StateVec Ds) (C : PDMatrix Ds) :
    gaussianComponent m C m = 1 := by simp [gaussianComponent_def]

@[simp]
theorem gaussianComponent_eq_one_iff {Ds : ℕ} (m : StateVec Ds) (C : PDMatrix Ds)
    (s : StateVec Ds) : gaussianComponent m C s = 1 ↔ s = m := by
  rw [gaussianComponent_def, Real.exp_eq_one_iff, neg_eq_zero, mahalanobisQuad_eq_zero_iff]

theorem gaussianComponent_lt_one_of_ne {Ds : ℕ} (m : StateVec Ds) (C : PDMatrix Ds)
    {s : StateVec Ds} (hsm : s ≠ m) : gaussianComponent m C s < 1 :=
  lt_of_le_of_ne (gaussianComponent_le_one m C s)
    (mt (gaussianComponent_eq_one_iff m C s).mp hsm)

theorem gaussianComponent_comm {Ds : ℕ} (m : StateVec Ds) (C : PDMatrix Ds) (s : StateVec Ds) :
    gaussianComponent m C s = gaussianComponent s C m := by
  simp [gaussianComponent_def, mahalanobisQuad_comm]

theorem continuous_gaussianComponent {Ds : ℕ} (m : StateVec Ds) (C : PDMatrix Ds) :
    Continuous (gaussianComponent m C) := by
  have hfun : gaussianComponent m C = fun s : StateVec Ds ↦
      Real.exp (-(∑ i : Fin Ds, (s.ofLp i - m.ofLp i) *
        ∑ j : Fin Ds, (PDMatrix.toMatrix C)⁻¹ i j * (s.ofLp j - m.ofLp j))) := by
    ext s
    rw [gaussianComponent_def, mahalanobisQuad_def]
    simp [dotProduct, mulVec]
  rw [hfun]
  fun_prop

/-! ### Hadamard Overparametrization, Parameter Space $\mathfrak{M}_K$, and Tangent Space -/

/-- A $K \times N_a$ weight factor matrix $\boldsymbol{\Upsilon}_j \in \mathbb{R}^{K \times N_a}$
with entries $[\boldsymbol{\Upsilon}_j]_{k, a} = \upsilon_{k, j}(a)$. -/
abbrev WeightMatrix (K : ℕ) (A : Type*) : Type _ := Matrix (Fin K) A ℝ

/-- The Hadamard product $\boldsymbol{\Xi} = \bigodot_{j=1}^J \boldsymbol{\Upsilon}_j \in
\mathbb{R}^{K \times N_a}$ with entries $[\boldsymbol{\Xi}]_{k, a} = \xi_k(a) =
\prod_{j=1}^J \upsilon_{k, j}(a)$. -/
def hadamardWeights {J K : ℕ} {A : Type*} (Υ : Fin J → WeightMatrix K A) : WeightMatrix K A :=
  fun k a ↦ ∏ j : Fin J, Υ j k a

theorem hadamardWeights_def {J K : ℕ} {A : Type*} (Υ : Fin J → WeightMatrix K A) :
    hadamardWeights Υ = fun k a ↦ ∏ j : Fin J, Υ j k a := by rfl

@[simp]
theorem hadamardWeights_apply {J K : ℕ} {A : Type*} (Υ : Fin J → WeightMatrix K A)
    (k : Fin K) (a : A) : hadamardWeights Υ k a = ∏ j : Fin J, Υ j k a := by rfl

/-- Step recurrence relating `hadamardWeights` to Mathlib's binary matrix Hadamard product
`Matrix.hadamard` (`⊙`). -/
theorem hadamardWeights_succ {J K : ℕ} {A : Type*} (Υ : Fin (J + 1) → WeightMatrix K A) :
    hadamardWeights Υ = Matrix.hadamard (Υ 0) (hadamardWeights (fun j : Fin J ↦ Υ j.succ)) := by
  ext k a
  simp [hadamardWeights_apply, Matrix.hadamard_apply, Fin.prod_univ_succ]

/-- For $J = 2$ factors, `hadamardWeights` coincides with `Matrix.hadamard (Υ 0) (Υ 1)`. -/
theorem hadamardWeights_two {K : ℕ} {A : Type*} (Υ : Fin 2 → WeightMatrix K A) :
    hadamardWeights Υ = Matrix.hadamard (Υ 0) (Υ 1) := by
  ext k a
  simp [hadamardWeights_apply, Matrix.hadamard_apply, Fin.prod_univ_two]

/-- Collection of $K$ mean vectors $\boldsymbol{M} = [\boldsymbol{m}_1, \ldots, \boldsymbol{m}_K]
\in \mathbb{R}^{D_s \times K}$. -/
abbrev MeanMatrix (Ds K : ℕ) : Type := Fin K → StateVec Ds

/-- Linear isomorphism identifying a family of $K$ state vectors
$[\boldsymbol{m}_1, \ldots, \boldsymbol{m}_K]$ with a $D_s \times K$ matrix
$\boldsymbol{M} \in \mathbb{R}^{D_s \times K}$. -/
def meanMatrixEquiv (Ds K : ℕ) : MeanMatrix Ds K ≃ₗ[ℝ] Matrix (Fin Ds) (Fin K) ℝ where
  toFun M i k := (M k).ofLp i
  invFun M k := WithLp.toLp 2 (fun i ↦ M i k)
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

@[simp]
theorem meanMatrixEquiv_apply {Ds K : ℕ} (M : MeanMatrix Ds K) (i : Fin Ds) (k : Fin K) :
    meanMatrixEquiv Ds K M i k = (M k).ofLp i := by rfl

@[simp]
theorem meanMatrixEquiv_symm_apply {Ds K : ℕ} (M : Matrix (Fin Ds) (Fin K) ℝ)
    (k : Fin K) (i : Fin Ds) : ((meanMatrixEquiv Ds K).symm M k).ofLp i = M i k := by rfl

/-- The parameter manifold
$\mathfrak{M}_K \coloneqq (\mathbb{R}^{K \times N_a})^J \times \mathbb{R}^{D_s \times K} \times
(\mathbb{S}_{++}^{D_s})^K$ collecting the learnable parameters
$\boldsymbol{\Omega} = (\boldsymbol{\Upsilon}_1, \ldots, \boldsymbol{\Upsilon}_J, \boldsymbol{M},
\boldsymbol{C}_1, \ldots, \boldsymbol{C}_K)$ of a sparse GMM Q-function. -/
@[ext]
structure SGMMParams (Ds K J : ℕ) (A : Type*) where
  /-- Weight factor matrices $\boldsymbol{\Upsilon}_1, \ldots, \boldsymbol{\Upsilon}_J$. -/
  upsilon : Fin J → WeightMatrix K A
  /-- Component mean vectors $\boldsymbol{M} = [\boldsymbol{m}_1, \ldots, \boldsymbol{m}_K]$. -/
  means : Fin K → StateVec Ds
  /-- Positive definite covariance matrices $\boldsymbol{C}_1, \ldots, \boldsymbol{C}_K$. -/
  covs : Fin K → PDMatrix Ds

instance instInhabitedSGMMParams (Ds K J : ℕ) (A : Type*) : Inhabited (SGMMParams Ds K J A) :=
  ⟨{ upsilon := 0, means := 0, covs := fun _ ↦ PDMatrix.one Ds }⟩

/-- The effective Hadamard-factorized weight matrix
$\boldsymbol{\Xi} = \bigodot_{j=1}^J \boldsymbol{\Upsilon}_j \in \mathbb{R}^{K \times N_a}$ of
$\boldsymbol{\Omega} \in \mathfrak{M}_K$. -/
def SGMMParams.effectiveWeights {Ds K J : ℕ} {A : Type*} (Ω : SGMMParams Ds K J A) :
    WeightMatrix K A :=
  hadamardWeights Ω.upsilon

theorem SGMMParams.effectiveWeights_def {Ds K J : ℕ} {A : Type*} (Ω : SGMMParams Ds K J A) :
    Ω.effectiveWeights = hadamardWeights Ω.upsilon := by rfl

@[simp]
theorem SGMMParams.effectiveWeights_apply {Ds K J : ℕ} {A : Type*} (Ω : SGMMParams Ds K J A)
    (k : Fin K) (a : A) : Ω.effectiveWeights k a = ∏ j : Fin J, Ω.upsilon j k a := by rfl

/-- The tangent space
$T_{\boldsymbol{\Omega}}\mathfrak{M}_K = (\mathbb{R}^{K \times N_a})^J \times
\mathbb{R}^{D_s \times K} \times T_{\boldsymbol{C}_1}\mathbb{S}_{++}^{D_s} \times \cdots \times
T_{\boldsymbol{C}_K}\mathbb{S}_{++}^{D_s}$ to the parameter manifold $\mathfrak{M}_K$. -/
@[ext]
structure SGMMTangent (Ds K J : ℕ) (A : Type*) where
  /-- Tangent variations $\boldsymbol{\Theta}_1, \ldots, \boldsymbol{\Theta}_J$ on weights. -/
  dUpsilon : Fin J → WeightMatrix K A
  /-- Tangent variations $\boldsymbol{P}$ along component mean vectors. -/
  dMeans : Fin K → StateVec Ds
  /-- Symmetric matrix tangent variations $\boldsymbol{X}_k$ along component covariances. -/
  dCovs : Fin K → SymmMatrix Ds

namespace SGMMTangent

variable {Ds K J : ℕ} {A : Type*}

instance instZero : Zero (SGMMTangent Ds K J A) := ⟨⟨0, 0, 0⟩⟩
instance instAdd : Add (SGMMTangent Ds K J A) :=
  ⟨fun Λ₁ Λ₂ ↦ ⟨Λ₁.dUpsilon + Λ₂.dUpsilon, Λ₁.dMeans + Λ₂.dMeans, Λ₁.dCovs + Λ₂.dCovs⟩⟩
instance instNeg : Neg (SGMMTangent Ds K J A) := ⟨fun Λ ↦ ⟨-Λ.dUpsilon, -Λ.dMeans, -Λ.dCovs⟩⟩
instance instSub : Sub (SGMMTangent Ds K J A) :=
  ⟨fun Λ₁ Λ₂ ↦ ⟨Λ₁.dUpsilon - Λ₂.dUpsilon, Λ₁.dMeans - Λ₂.dMeans, Λ₁.dCovs - Λ₂.dCovs⟩⟩
instance instSMulNat : SMul ℕ (SGMMTangent Ds K J A) :=
  ⟨fun n Λ ↦ ⟨n • Λ.dUpsilon, n • Λ.dMeans, n • Λ.dCovs⟩⟩
instance instSMulInt : SMul ℤ (SGMMTangent Ds K J A) :=
  ⟨fun z Λ ↦ ⟨z • Λ.dUpsilon, z • Λ.dMeans, z • Λ.dCovs⟩⟩
instance instSMulReal : SMul ℝ (SGMMTangent Ds K J A) :=
  ⟨fun c Λ ↦ ⟨c • Λ.dUpsilon, c • Λ.dMeans, c • Λ.dCovs⟩⟩

@[simp] theorem zero_dUpsilon : (0 : SGMMTangent Ds K J A).dUpsilon = 0 := by rfl
@[simp] theorem zero_dMeans : (0 : SGMMTangent Ds K J A).dMeans = 0 := by rfl
@[simp] theorem zero_dCovs : (0 : SGMMTangent Ds K J A).dCovs = 0 := by rfl
@[simp] theorem add_dUpsilon (Λ₁ Λ₂ : SGMMTangent Ds K J A) :
    (Λ₁ + Λ₂).dUpsilon = Λ₁.dUpsilon + Λ₂.dUpsilon := by rfl
@[simp] theorem add_dMeans (Λ₁ Λ₂ : SGMMTangent Ds K J A) :
    (Λ₁ + Λ₂).dMeans = Λ₁.dMeans + Λ₂.dMeans := by rfl
@[simp] theorem add_dCovs (Λ₁ Λ₂ : SGMMTangent Ds K J A) :
    (Λ₁ + Λ₂).dCovs = Λ₁.dCovs + Λ₂.dCovs := by rfl
@[simp] theorem neg_dUpsilon (Λ : SGMMTangent Ds K J A) : (-Λ).dUpsilon = -Λ.dUpsilon := by rfl
@[simp] theorem neg_dMeans (Λ : SGMMTangent Ds K J A) : (-Λ).dMeans = -Λ.dMeans := by rfl
@[simp] theorem neg_dCovs (Λ : SGMMTangent Ds K J A) : (-Λ).dCovs = -Λ.dCovs := by rfl
@[simp] theorem sub_dUpsilon (Λ₁ Λ₂ : SGMMTangent Ds K J A) :
    (Λ₁ - Λ₂).dUpsilon = Λ₁.dUpsilon - Λ₂.dUpsilon := by rfl
@[simp] theorem sub_dMeans (Λ₁ Λ₂ : SGMMTangent Ds K J A) :
    (Λ₁ - Λ₂).dMeans = Λ₁.dMeans - Λ₂.dMeans := by rfl
@[simp] theorem sub_dCovs (Λ₁ Λ₂ : SGMMTangent Ds K J A) :
    (Λ₁ - Λ₂).dCovs = Λ₁.dCovs - Λ₂.dCovs := by rfl
@[simp] theorem smul_dUpsilon (c : ℝ) (Λ : SGMMTangent Ds K J A) :
    (c • Λ).dUpsilon = c • Λ.dUpsilon := by rfl
@[simp] theorem smul_dMeans (c : ℝ) (Λ : SGMMTangent Ds K J A) :
    (c • Λ).dMeans = c • Λ.dMeans := by rfl
@[simp] theorem smul_dCovs (c : ℝ) (Λ : SGMMTangent Ds K J A) :
    (c • Λ).dCovs = c • Λ.dCovs := by rfl

theorem toProd_injective (Ds K J : ℕ) (A : Type*) :
    Function.Injective (fun Λ : SGMMTangent Ds K J A ↦ (Λ.dUpsilon, Λ.dMeans, Λ.dCovs)) := by
  intro Λ₁ Λ₂ h; cases Λ₁; cases Λ₂; simpa using h

instance instAddCommGroup : AddCommGroup (SGMMTangent Ds K J A) :=
  (toProd_injective Ds K J A).addCommGroup (fun Λ ↦ (Λ.dUpsilon, Λ.dMeans, Λ.dCovs))
    (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl) (fun _ _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

instance instModule : Module ℝ (SGMMTangent Ds K J A) :=
  (toProd_injective Ds K J A).module ℝ
    { toFun := fun Λ ↦ (Λ.dUpsilon, Λ.dMeans, Λ.dCovs)
      map_zero' := by rfl, map_add' := fun _ _ ↦ by rfl }
    (fun _ _ ↦ by rfl)

/-- Linear equivalence identifying `SGMMTangent Ds K J A` with the ambient product vector space
$(\mathbb{R}^{K \times N_a})^J \times (\mathbb{R}^{D_s})^K \times (\mathrm{Sym}_{D_s})^K$. -/
def toProdLinearEquiv (Ds K J : ℕ) (A : Type*) :
    SGMMTangent Ds K J A ≃ₗ[ℝ]
      (Fin J → WeightMatrix K A) × (Fin K → StateVec Ds) × (Fin K → SymmMatrix Ds) where
  toFun Λ := (Λ.dUpsilon, Λ.dMeans, Λ.dCovs)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp]
theorem toProdLinearEquiv_apply (Λ : SGMMTangent Ds K J A) :
    toProdLinearEquiv Ds K J A Λ = (Λ.dUpsilon, Λ.dMeans, Λ.dCovs) := by rfl

@[simp]
theorem toProdLinearEquiv_symm_apply
    (p : (Fin J → WeightMatrix K A) × (Fin K → StateVec Ds) × (Fin K → SymmMatrix Ds)) :
    (toProdLinearEquiv Ds K J A).symm p = ⟨p.1, p.2.1, p.2.2⟩ := by rfl

end SGMMTangent

/-! ### Equation (2): Sparse GMM Q-Function Evaluation and Functional Class $\mathcal{Q}_K$ -/

/-- Evaluation of a sparse Gaussian mixture model Q-function $Q_{\boldsymbol{\Omega}}$ at a
state-action pair $(\boldsymbol{s}, a) \in \mathbb{R}^{D_s} \times \mathfrak{A}$ (Equation (2)):
$Q_{\boldsymbol{\Omega}}(\boldsymbol{s}, a) \coloneqq \sum_{k=1}^K \bigl(\prod_{j=1}^J
\upsilon_{k, j}(a)\bigr) \mathscr{G}(\boldsymbol{s} \mid \boldsymbol{m}_k, \boldsymbol{C}_k)$. -/
noncomputable def evalSGMM {Ds K J : ℕ} {A : Type*} (Ω : SGMMParams Ds K J A)
    (s : StateVec Ds) (a : A) : ℝ :=
  ∑ k : Fin K, (∏ j : Fin J, Ω.upsilon j k a) * gaussianComponent (Ω.means k) (Ω.covs k) s

theorem evalSGMM_def {Ds K J : ℕ} {A : Type*} (Ω : SGMMParams Ds K J A)
    (s : StateVec Ds) (a : A) :
    evalSGMM Ω s a =
      ∑ k : Fin K, (∏ j : Fin J, Ω.upsilon j k a) *
        gaussianComponent (Ω.means k) (Ω.covs k) s := by rfl

theorem evalSGMM_eq_sum_effectiveWeights {Ds K J : ℕ} {A : Type*} (Ω : SGMMParams Ds K J A)
    (s : StateVec Ds) (a : A) :
    evalSGMM Ω s a =
      ∑ k : Fin K, Ω.effectiveWeights k a * gaussianComponent (Ω.means k) (Ω.covs k) s := by rfl

@[simp]
theorem evalSGMM_zero_upsilon {Ds K J : ℕ} {A : Type*} (hJ : 0 < J)
    (means : Fin K → StateVec Ds) (covs : Fin K → PDMatrix Ds) (s : StateVec Ds) (a : A) :
    evalSGMM ({ upsilon := 0, means := means, covs := covs } : SGMMParams Ds K J A) s a = 0 := by
  rw [evalSGMM_def]
  have hprod : (∏ _j : Fin J, (0 : ℝ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (⟨0, hJ⟩ : Fin J)) rfl
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  change (∏ _j : Fin J, (0 : ℝ)) * gaussianComponent (means k) (covs k) s = 0
  rw [hprod, zero_mul]

/-- Restriction of the S-GMM-QF $Q_{\boldsymbol{\Omega}}$ to a state space subset
$\mathfrak{S} \subset \mathbb{R}^{D_s}$. -/
noncomputable def evalSGMMOn {Ds K J : ℕ} {A : Type*} (S : Set (StateVec Ds))
    (Ω : SGMMParams Ds K J A) (sa : S × A) : ℝ :=
  evalSGMM Ω sa.1.1 sa.2

@[simp]
theorem evalSGMMOn_apply {Ds K J : ℕ} {A : Type*} (S : Set (StateVec Ds))
    (Ω : SGMMParams Ds K J A) (sa : S × A) :
    evalSGMMOn S Ω sa = evalSGMM Ω sa.1.1 sa.2 := by rfl

/-- The functional class $\mathcal{Q}_K$ of sparse GMM Q-functions on
$\mathfrak{S} \times \mathfrak{A}$ (Equation (2)). -/
noncomputable def sgmmClass {Ds : ℕ} (S : Set (StateVec Ds)) (K J : ℕ) (A : Type*) :
    Set (S × A → ℝ) :=
  Set.range (evalSGMMOn S (K := K) (J := J) (A := A))

theorem sgmmClass_def {Ds : ℕ} (S : Set (StateVec Ds)) (K J : ℕ) (A : Type*) :
    sgmmClass S K J A = Set.range (evalSGMMOn S (K := K) (J := J) (A := A)) := by rfl

@[simp]
theorem mem_sgmmClass_iff {Ds : ℕ} {S : Set (StateVec Ds)} {K J : ℕ} {A : Type*}
    {Q : S × A → ℝ} :
    Q ∈ sgmmClass S K J A ↔ ∃ Ω : SGMMParams Ds K J A, evalSGMMOn S Ω = Q := by rfl

/-- The functional class $\mathcal{Q}_K$ of sparse GMM Q-functions on the full ambient domain
$\mathbb{R}^{D_s} \times \mathfrak{A}$. -/
noncomputable def sgmmFullClass (Ds K J : ℕ) (A : Type*) : Set (StateVec Ds × A → ℝ) :=
  Set.range (fun Ω : SGMMParams Ds K J A ↦ Function.uncurry (evalSGMM Ω))

theorem sgmmFullClass_def (Ds K J : ℕ) (A : Type*) :
    sgmmFullClass Ds K J A =
      Set.range (fun Ω : SGMMParams Ds K J A ↦ Function.uncurry (evalSGMM Ω)) := by rfl

@[simp]
theorem mem_sgmmFullClass_iff {Ds K J : ℕ} {A : Type*} {Q : StateVec Ds × A → ℝ} :
    Q ∈ sgmmFullClass Ds K J A ↔
      ∃ Ω : SGMMParams Ds K J A, Function.uncurry (evalSGMM Ω) = Q := by rfl

/-- Pointwise bound on any S-GMM-QF: since $0 < \mathscr{G}_k(\boldsymbol{s}) \le 1$,
$|Q_{\boldsymbol{\Omega}}(\boldsymbol{s}, a)| \le \sum_{k=1}^K \bigl|\prod_{j=1}^J
\upsilon_{k, j}(a)\bigr|$. -/
theorem abs_evalSGMM_le {Ds K J : ℕ} {A : Type*} (Ω : SGMMParams Ds K J A)
    (s : StateVec Ds) (a : A) :
    |evalSGMM Ω s a| ≤ ∑ k : Fin K, |∏ j : Fin J, Ω.upsilon j k a| := by
  rw [evalSGMM_def]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (abs_gaussianComponent_le_one (Ω.means k) (Ω.covs k) s)

theorem abs_evalSGMMOn_le {Ds K J : ℕ} {A : Type*} (S : Set (StateVec Ds))
    (Ω : SGMMParams Ds K J A) (sa : S × A) :
    |evalSGMMOn S Ω sa| ≤ ∑ k : Fin K, |∏ j : Fin J, Ω.upsilon j k sa.2| :=
  abs_evalSGMM_le Ω sa.1.1 sa.2

/-- Uniform bound over $\mathbb{R}^{D_s} \times \mathfrak{A}$ on any S-GMM-QF when the action
space $\mathfrak{A}$ is finite. -/
theorem abs_evalSGMM_le_uniform {Ds K J : ℕ} {A : Type*} [Fintype A]
    (Ω : SGMMParams Ds K J A) (s : StateVec Ds) (a : A) :
    |evalSGMM Ω s a| ≤ ∑ k : Fin K, ∑ a' : A, |∏ j : Fin J, Ω.upsilon j k a'| := by
  refine le_trans (abs_evalSGMM_le Ω s a) (Finset.sum_le_sum fun k _ ↦ ?_)
  exact Finset.single_le_sum (fun a' _ ↦ abs_nonneg (∏ j : Fin J, Ω.upsilon j k a'))
    (Finset.mem_univ a)

theorem measurable_evalSGMM {Ds K J : ℕ} {A : Type*} [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (Ω : SGMMParams Ds K J A) :
    Measurable (Function.uncurry (evalSGMM Ω)) := by
  have hfun : Function.uncurry (evalSGMM Ω) =
      fun sa : StateVec Ds × A ↦
        ∑ k : Fin K, (∏ j : Fin J, Ω.upsilon j k sa.2) *
          gaussianComponent (Ω.means k) (Ω.covs k) sa.1 := by
    ext sa; exact evalSGMM_def Ω sa.1 sa.2
  rw [hfun]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.mul ?_ ?_
  · exact (Measurable.of_discrete (f := fun a : A ↦ ∏ j : Fin J, Ω.upsilon j k a)).comp
      measurable_snd
  · exact (continuous_gaussianComponent (Ω.means k) (Ω.covs k)).measurable.comp measurable_fst

theorem measurable_evalSGMMOn {Ds K J : ℕ} {A : Type*} [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (S : Set (StateVec Ds)) (Ω : SGMMParams Ds K J A) :
    Measurable (evalSGMMOn S Ω) := by
  have hfun : evalSGMMOn S Ω =
      Function.uncurry (evalSGMM Ω) ∘ (fun sa : S × A ↦ (sa.1.1, sa.2)) := by
    ext sa; exact evalSGMMOn_apply S Ω sa
  rw [hfun]
  exact (measurable_evalSGMM Ω).comp (measurable_subtype_coe.prodMap measurable_id)

/-! ### Equations (3a) & (3b): Experience Tuples, Empirical BR-TD Loss, and Regularization -/

/-- A single interaction experience tuple
$(\boldsymbol{s}_t, a_t, r_t, \boldsymbol{s}'_t) \in \mathbb{R}^{D_s} \times \mathfrak{A} \times
\mathbb{R} \times \mathbb{R}^{D_s}$. -/
@[ext]
structure ExperienceTuple (Ds : ℕ) (A : Type*) where
  /-- Current state $\boldsymbol{s}_t \in \mathbb{R}^{D_s}$. -/
  state : StateVec Ds
  /-- Action $a_t \in \mathfrak{A}$. -/
  action : A
  /-- Immediate reward $r_t \in \mathbb{R}$. -/
  reward : ℝ
  /-- Next state $\boldsymbol{s}'_t \in \mathbb{R}^{D_s}$. -/
  nextState : StateVec Ds

/-- Single-sample Bellman residual
$\overline{Q}(\boldsymbol{s}_t, a_t) - r_t - \alpha \overline{Q}(\boldsymbol{s}'_t,
\mu(\boldsymbol{s}'_t))$ for a Q-function $\overline{Q}$ and policy $\mu$. -/
def bellmanResidualSample {Ds : ℕ} {A : Type*} (Qbar : StateVec Ds × A → ℝ)
    (μ : Policy (StateVec Ds) A) (α : ℝ) (e : ExperienceTuple Ds A) : ℝ :=
  Qbar (e.state, e.action) - e.reward - α * Qbar (e.nextState, μ e.nextState)

theorem bellmanResidualSample_def {Ds : ℕ} {A : Type*} (Qbar : StateVec Ds × A → ℝ)
    (μ : Policy (StateVec Ds) A) (α : ℝ) (e : ExperienceTuple Ds A) :
    bellmanResidualSample Qbar μ α e =
      Qbar (e.state, e.action) - e.reward - α * Qbar (e.nextState, μ e.nextState) := by rfl

/-- The classical empirical Bellman-residual loss
$\frac{1}{T} \sum_{t=1}^T \bigl[\overline{Q}(\boldsymbol{s}_t, a_t) - r_t -
\alpha \overline{Q}(\boldsymbol{s}'_t, \mu(\boldsymbol{s}'_t))\bigr]^2$ on a dataset
$\mathcal{D} = \{(\boldsymbol{s}_t, a_t, r_t, \boldsymbol{s}'_t)\}_{t=1}^T$. -/
noncomputable def empiricalBRLoss {Ds T : ℕ} {A : Type*} (Qbar : StateVec Ds × A → ℝ)
    (μ : Policy (StateVec Ds) A) (α : ℝ) (D : Fin T → ExperienceTuple Ds A) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, (bellmanResidualSample Qbar μ α (D t)) ^ 2

theorem empiricalBRLoss_def {Ds T : ℕ} {A : Type*} (Qbar : StateVec Ds × A → ℝ)
    (μ : Policy (StateVec Ds) A) (α : ℝ) (D : Fin T → ExperienceTuple Ds A) :
    empiricalBRLoss Qbar μ α D =
      (1 / (T : ℝ)) * ∑ t : Fin T, (bellmanResidualSample Qbar μ α (D t)) ^ 2 := by rfl

theorem empiricalBRLoss_nonneg {Ds T : ℕ} {A : Type*} (Qbar : StateVec Ds × A → ℝ)
    (μ : Policy (StateVec Ds) A) (α : ℝ) (D : Fin T → ExperienceTuple Ds A) :
    0 ≤ empiricalBRLoss Qbar μ α D := by
  rw [empiricalBRLoss_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The single-sample temporal-difference residual
$\delta_t \coloneqq Q_{\boldsymbol{\Omega}}(\boldsymbol{s}_t, a_t) - r_t -
\alpha \overline{Q}(\boldsymbol{s}'_t, \mu(\boldsymbol{s}'_t))$ of an S-GMM-QF
$Q_{\boldsymbol{\Omega}}$ relative to a target Q-function $\overline{Q}$ and policy $\mu$. -/
noncomputable def tdErrorSample {Ds K J : ℕ} {A : Type*} (Ω : SGMMParams Ds K J A)
    (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A) (α : ℝ)
    (e : ExperienceTuple Ds A) : ℝ :=
  evalSGMM Ω e.state e.action - e.reward - α * Qbar (e.nextState, μ e.nextState)

theorem tdErrorSample_def {Ds K J : ℕ} {A : Type*} (Ω : SGMMParams Ds K J A)
    (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A) (α : ℝ)
    (e : ExperienceTuple Ds A) :
    tdErrorSample Ω Qbar μ α e =
      evalSGMM Ω e.state e.action - e.reward - α * Qbar (e.nextState, μ e.nextState) := by rfl

/-- Equation (3a): The smooth empirical Bellman-residual / temporal-difference loss
$L_\mu(\boldsymbol{\Omega}; \overline{Q}, \mathcal{D}) \coloneqq
\frac{1}{T} \sum_{t=1}^T \bigl[\sum_{k=1}^K \prod_{j=1}^J \upsilon_{k, j}(a_t)
\mathscr{G}_k(\boldsymbol{s}_t) - r_t -
\alpha \overline{Q}(\boldsymbol{s}'_t, \mu(\boldsymbol{s}'_t))\bigr]^2$. -/
noncomputable def empiricalParamLoss {Ds K J T : ℕ} {A : Type*} (Ω : SGMMParams Ds K J A)
    (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A) (α : ℝ)
    (D : Fin T → ExperienceTuple Ds A) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, (tdErrorSample Ω Qbar μ α (D t)) ^ 2

theorem empiricalParamLoss_def {Ds K J T : ℕ} {A : Type*} (Ω : SGMMParams Ds K J A)
    (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A) (α : ℝ)
    (D : Fin T → ExperienceTuple Ds A) :
    empiricalParamLoss Ω Qbar μ α D =
      (1 / (T : ℝ)) * ∑ t : Fin T, (tdErrorSample Ω Qbar μ α (D t)) ^ 2 := by rfl

/-- When the target Q-function $\overline{Q}$ equals $Q_{\boldsymbol{\Omega}}$ itself, the
parametric TD loss $L_\mu(\boldsymbol{\Omega}; Q_{\boldsymbol{\Omega}}, \mathcal{D})$ coincides
with the classical empirical Bellman-residual loss of $Q_{\boldsymbol{\Omega}}$. -/
theorem empiricalParamLoss_self_eq_empiricalBRLoss {Ds K J T : ℕ} {A : Type*}
    (Ω : SGMMParams Ds K J A) (μ : Policy (StateVec Ds) A) (α : ℝ)
    (D : Fin T → ExperienceTuple Ds A) :
    empiricalParamLoss Ω (Function.uncurry (evalSGMM Ω)) μ α D =
      empiricalBRLoss (Function.uncurry (evalSGMM Ω)) μ α D := by rfl

theorem empiricalParamLoss_nonneg {Ds K J T : ℕ} {A : Type*} (Ω : SGMMParams Ds K J A)
    (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A) (α : ℝ)
    (D : Fin T → ExperienceTuple Ds A) :
    0 ≤ empiricalParamLoss Ω Qbar μ α D := by
  rw [empiricalParamLoss_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem empiricalParamLoss_eq_zero_iff {Ds K J T : ℕ} {A : Type*} (hT : 0 < T)
    (Ω : SGMMParams Ds K J A) (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A)
    (α : ℝ) (D : Fin T → ExperienceTuple Ds A) :
    empiricalParamLoss Ω Qbar μ α D = 0 ↔
      ∀ t : Fin T, tdErrorSample Ω Qbar μ α (D t) = 0 := by
  rw [empiricalParamLoss_def]
  have hTpos : (0 : ℝ) < 1 / (T : ℝ) := by positivity
  rw [mul_eq_zero, or_iff_right hTpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp

/-- Column invariance of the empirical TD loss $L_\mu(\boldsymbol{\Omega}; \overline{Q},
\mathcal{D})$ (`MV.tex`, lines 252–254): only the columns of $\{\boldsymbol{\Upsilon}_j\}_{j=1}^J$
corresponding to observed actions $\{a_t\}_{t=1}^T$ in $\mathcal{D}$ enter $L_\mu$; modifying
columns corresponding to unobserved actions $a \notin \{a_t\}_{t=1}^T$ leaves $L_\mu$ unchanged. -/
theorem empiricalParamLoss_congr_observedActions {Ds K J T : ℕ} {A : Type*}
    {Ω₁ Ω₂ : SGMMParams Ds K J A} (Qbar : StateVec Ds × A → ℝ)
    (μ : Policy (StateVec Ds) A) (α : ℝ) (D : Fin T → ExperienceTuple Ds A)
    (hmeans : Ω₁.means = Ω₂.means) (hcovs : Ω₁.covs = Ω₂.covs)
    (hups : ∀ (t : Fin T) (j : Fin J) (k : Fin K),
      Ω₁.upsilon j k (D t).action = Ω₂.upsilon j k (D t).action) :
    empiricalParamLoss Ω₁ Qbar μ α D = empiricalParamLoss Ω₂ Qbar μ α D := by
  rw [empiricalParamLoss_def, empiricalParamLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [tdErrorSample_def, tdErrorSample_def, evalSGMM_def, evalSGMM_def]
  have hsum :
      (∑ k : Fin K, (∏ j : Fin J, Ω₁.upsilon j k (D t).action) *
        gaussianComponent (Ω₁.means k) (Ω₁.covs k) (D t).state) =
      (∑ k : Fin K, (∏ j : Fin J, Ω₂.upsilon j k (D t).action) *
        gaussianComponent (Ω₂.means k) (Ω₂.covs k) (D t).state) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hmeans, hcovs]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ hups t j k
  rw [hsum]

/-! ### Frobenius Norm and Equation (3b): Hadamard-Regularized Objective -/

/-- Squared Frobenius norm
$\|\boldsymbol{\Upsilon}\|_{\mathrm{F}}^2 \coloneqq \sum_{k=1}^K \sum_{a \in \mathfrak{A}}
[\boldsymbol{\Upsilon}]_{k, a}^2$ of a weight matrix
$\boldsymbol{\Upsilon} \in \mathbb{R}^{K \times N_a}$. -/
def frobeniusNormSq {K : ℕ} {A : Type*} [Fintype A] (Υ : WeightMatrix K A) : ℝ :=
  ∑ k : Fin K, ∑ a : A, (Υ k a) ^ 2

theorem frobeniusNormSq_def {K : ℕ} {A : Type*} [Fintype A] (Υ : WeightMatrix K A) :
    frobeniusNormSq Υ = ∑ k : Fin K, ∑ a : A, (Υ k a) ^ 2 := by rfl

@[simp]
theorem frobeniusNormSq_zero {K : ℕ} {A : Type*} [Fintype A] :
    frobeniusNormSq (0 : WeightMatrix K A) = 0 := by simp [frobeniusNormSq]

theorem frobeniusNormSq_nonneg {K : ℕ} {A : Type*} [Fintype A] (Υ : WeightMatrix K A) :
    0 ≤ frobeniusNormSq Υ := by
  rw [frobeniusNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem frobeniusNormSq_eq_zero_iff {K : ℕ} {A : Type*} [Fintype A] (Υ : WeightMatrix K A) :
    frobeniusNormSq Υ = 0 ↔ Υ = 0 := by
  rw [frobeniusNormSq_def]
  refine (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans ?_
  constructor
  · intro h
    ext k a
    have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      (h k (Finset.mem_univ k)) a (Finset.mem_univ a)
    exact sq_eq_zero_iff.mp hk
  · rintro rfl
    intro k _
    simp

/-- The squared Frobenius norm equals $\mathrm{tr}(\boldsymbol{\Upsilon}^{\intercal}
\boldsymbol{\Upsilon})$. -/
theorem frobeniusNormSq_eq_trace_transpose_mul {K : ℕ} {A : Type*} [Fintype A]
    (Υ : WeightMatrix K A) :
    frobeniusNormSq Υ = Matrix.trace (Υᵀ * Υ) := by
  rw [frobeniusNormSq_def, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- The squared Frobenius norm also equals $\mathrm{tr}(\boldsymbol{\Upsilon}
\boldsymbol{\Upsilon}^{\intercal})$. -/
theorem frobeniusNormSq_eq_trace_mul_transpose {K : ℕ} {A : Type*} [Fintype A]
    (Υ : WeightMatrix K A) :
    frobeniusNormSq Υ = Matrix.trace (Υ * Υᵀ) := by
  rw [frobeniusNormSq_def]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- The smooth Hadamard weight regularizer
$\mathscr{R}(\boldsymbol{\Omega}) \coloneqq \rho \sum_{j=1}^J
\|\boldsymbol{\Upsilon}_j\|_{\mathrm{F}}^2$ (Equation (3b)). -/
def hadamardRegularizer {Ds K J : ℕ} {A : Type*} [Fintype A] (ρ : ℝ)
    (Ω : SGMMParams Ds K J A) : ℝ :=
  ρ * ∑ j : Fin J, frobeniusNormSq (Ω.upsilon j)

theorem hadamardRegularizer_def {Ds K J : ℕ} {A : Type*} [Fintype A] (ρ : ℝ)
    (Ω : SGMMParams Ds K J A) :
    hadamardRegularizer ρ Ω = ρ * ∑ j : Fin J, frobeniusNormSq (Ω.upsilon j) := by rfl

theorem hadamardRegularizer_nonneg {Ds K J : ℕ} {A : Type*} [Fintype A] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (Ω : SGMMParams Ds K J A) : 0 ≤ hadamardRegularizer ρ Ω := by
  rw [hadamardRegularizer_def]
  exact mul_nonneg hρ (Finset.sum_nonneg fun j _ ↦ frobeniusNormSq_nonneg (Ω.upsilon j))

theorem hadamardRegularizer_eq_zero_iff {Ds K J : ℕ} {A : Type*} [Fintype A] {ρ : ℝ}
    (hρ : 0 < ρ) (Ω : SGMMParams Ds K J A) :
    hadamardRegularizer ρ Ω = 0 ↔ ∀ j : Fin J, Ω.upsilon j = 0 := by
  rw [hadamardRegularizer_def, mul_eq_zero, or_iff_right hρ.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ frobeniusNormSq_nonneg (Ω.upsilon j))]
  simp

/-- Equation (3b): The regularized empirical Bellman-residual / temporal-difference objective
$\mathscr{L}_\mu(\boldsymbol{\Omega}; \overline{Q}, \mathcal{D}) \coloneqq
L_\mu(\boldsymbol{\Omega}; \overline{Q}, \mathcal{D}) + \mathscr{R}(\boldsymbol{\Omega})$. -/
noncomputable def regularizedParamLoss {Ds K J T : ℕ} {A : Type*} [Fintype A] (ρ : ℝ)
    (Ω : SGMMParams Ds K J A) (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A)
    (α : ℝ) (D : Fin T → ExperienceTuple Ds A) : ℝ :=
  empiricalParamLoss Ω Qbar μ α D + hadamardRegularizer ρ Ω

theorem regularizedParamLoss_def {Ds K J T : ℕ} {A : Type*} [Fintype A] (ρ : ℝ)
    (Ω : SGMMParams Ds K J A) (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A)
    (α : ℝ) (D : Fin T → ExperienceTuple Ds A) :
    regularizedParamLoss ρ Ω Qbar μ α D =
      empiricalParamLoss Ω Qbar μ α D + hadamardRegularizer ρ Ω := by rfl

theorem regularizedParamLoss_nonneg {Ds K J T : ℕ} {A : Type*} [Fintype A] {ρ : ℝ}
    (hρ : 0 ≤ ρ) (Ω : SGMMParams Ds K J A) (Qbar : StateVec Ds × A → ℝ)
    (μ : Policy (StateVec Ds) A) (α : ℝ) (D : Fin T → ExperienceTuple Ds A) :
    0 ≤ regularizedParamLoss ρ Ω Qbar μ α D := by
  rw [regularizedParamLoss_def]
  exact add_nonneg (empiricalParamLoss_nonneg Ω Qbar μ α D) (hadamardRegularizer_nonneg hρ Ω)

theorem regularizedParamLoss_eq_zero_iff {Ds K J T : ℕ} {A : Type*} [Fintype A]
    (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ) (Ω : SGMMParams Ds K J A)
    (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A) (α : ℝ)
    (D : Fin T → ExperienceTuple Ds A) :
    regularizedParamLoss ρ Ω Qbar μ α D = 0 ↔
      (∀ t : Fin T, tdErrorSample Ω Qbar μ α (D t) = 0) ∧
        (∀ j : Fin J, Ω.upsilon j = 0) := by
  rw [regularizedParamLoss_def,
    add_eq_zero_iff_of_nonneg (empiricalParamLoss_nonneg Ω Qbar μ α D)
      (hadamardRegularizer_nonneg hρ.le Ω),
    empiricalParamLoss_eq_zero_iff hT, hadamardRegularizer_eq_zero_iff hρ]

end Papers.arxiv_2509_14585
