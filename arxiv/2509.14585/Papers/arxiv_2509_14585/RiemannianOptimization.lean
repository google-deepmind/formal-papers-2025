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

public import Papers.arxiv_2509_14585.Defs
public import Papers.arxiv_2509_14585.HadamardSparsity
public import Papers.arxiv_2509_14585.RiemannianGeometry

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.Matrix

/-!
# Riemannian Gradients and Riesz Representation on $\mathfrak{M}_K$

This module formalizes the Riemannian gradients of the empirical Bellman-residual / TD loss,
the Hadamard weight regularizer, and the regularized objective on the sparse Gaussian mixture model
parameter manifold $\mathfrak{M}_K$ under the affine-invariant Riemannian metric, together with
directional-derivative proofs, Riesz uniqueness, retraction Taylor identities, and descent-direction
nonpositivity for Minh Vu and Konstantinos Slavakis, *Online Reinforcement Learning via Sparse
Gaussian Mixture Model Q-Functions* (`arXiv:2509.14585v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_14585.sampleCovGradientMatrix`: Symmetric outer-product covariance gradient
  matrix $\boldsymbol{B}_{t,k} = \mathscr{G}(\boldsymbol{s}_t \mid \boldsymbol{m}_k,
  \boldsymbol{C}_k) (\boldsymbol{s}_t - \boldsymbol{m}_k)(\boldsymbol{s}_t -
  \boldsymbol{m}_k)^{\intercal} \in \mathrm{Sym}_{D_s}$.
* `Papers.arxiv_2509_14585.gradEmpiricalLoss`,
  `Papers.arxiv_2509_14585.gradRegularizer`, and
  `Papers.arxiv_2509_14585.gradRegularizedLoss`: Riemannian gradients $\mathrm{grad}\,L_\mu$,
  $\mathrm{grad}\,\mathscr{R}$, and $\mathrm{grad}\,\mathscr{L}_\mu = \mathrm{grad}\,L_\mu +
  \mathrm{grad}\,\mathscr{R}$ on $\mathfrak{M}_K$.
* `Papers.arxiv_2509_14585.hasDerivAt_ambientEmpiricalParamLoss`,
  `Papers.arxiv_2509_14585.hasDerivAt_ambientHadamardRegularizer`, and
  `Papers.arxiv_2509_14585.hasDerivAt_ambientRegularizedParamLoss`: Exact directional-derivative
  identities along tangent variations at $\boldsymbol{\Omega} \in \mathfrak{M}_K$.
* `Papers.arxiv_2509_14585.eq_gradEmpiricalLoss_of_hasDerivAt`,
  `Papers.arxiv_2509_14585.eq_gradRegularizer_of_hasDerivAt`, and
  `Papers.arxiv_2509_14585.eq_gradRegularizedLoss_of_hasDerivAt`: Riesz uniqueness of the
  Riemannian gradients under `canonicalSGMMRiemannianStructure`.
* `Papers.arxiv_2509_14585.hadamardRegularizer_retraction_sub` and
  `Papers.arxiv_2509_14585.affineInvariantSGMMInner_gradRegularizedLoss_neg_smul_nonpos`:
  Exact second-order Taylor identity for $\mathscr{R}$ under `canonicalSGMMRetraction` and
  nonpositivity of the directional derivative along $-\eta\,\mathrm{grad}\,\mathscr{L}_\mu$.

## Source correspondence

* Section III (`MV.tex`, lines 298–347): Riemannian gradient decomposition
  $\mathrm{grad}\,\mathscr{L}_\mu = \mathrm{grad}\,L_\mu + \mathrm{grad}\,\mathscr{R}$ on
  $\mathfrak{M}_K$ (explicit formulas are proved here for the standard affine-invariant SPD
  instantiation `canonicalSGMMRiemannianStructure`, since `MV.tex` lines 344–347 defer detailed
  Riemannian derivations to future work).
-/

public section

namespace Papers.arxiv_2509_14585

open Filter Matrix Topology
open scoped Matrix

/-! ### Symmetric Outer-Product Covariance Gradient Matrix -/

/-- The symmetric outer-product covariance gradient matrix
$\boldsymbol{B}_{t, k} \coloneqq \mathscr{G}(\boldsymbol{s}_t \mid \boldsymbol{m}_k,
\boldsymbol{C}_k) (\boldsymbol{s}_t - \boldsymbol{m}_k)(\boldsymbol{s}_t -
\boldsymbol{m}_k)^{\intercal} \in \mathrm{Sym}_{D_s}$. -/
noncomputable def sampleCovGradientMatrix {Ds : ℕ} (m : StateVec Ds) (C : PDMatrix Ds)
    (s : StateVec Ds) : SymmMatrix Ds :=
  SymmMatrix.ofIsSymm
    (fun i j ↦ gaussianComponent m C s * ((s.ofLp i - m.ofLp i) * (s.ofLp j - m.ofLp j)))
    (Matrix.IsSymm.ext fun _ _ ↦ by ring)

@[simp]
theorem sampleCovGradientMatrix_apply {Ds : ℕ} (m : StateVec Ds) (C : PDMatrix Ds)
    (s : StateVec Ds) (i j : Fin Ds) :
    ((sampleCovGradientMatrix m C s : SymmMatrix Ds) : Matrix (Fin Ds) (Fin Ds) ℝ) i j =
      gaussianComponent m C s * ((s.ofLp i - m.ofLp i) * (s.ofLp j - m.ofLp j)) :=
  congrFun (congrFun (SymmMatrix.coe_ofIsSymm _ _) i) j

@[simp]
theorem sampleCovGradientMatrix_self {Ds : ℕ} (m : StateVec Ds) (C : PDMatrix Ds) :
    sampleCovGradientMatrix m C m = 0 := by
  ext i j
  simp

private lemma affineInvariantCovInner_sampleCovGradientMatrix {Ds : ℕ}
    (m : StateVec Ds) (C : PDMatrix Ds) (s : StateVec Ds) (X : SymmMatrix Ds) :
    affineInvariantCovInner C (sampleCovGradientMatrix m C s) X =
      gaussianComponent m C s *
        ∑ i : Fin Ds, ∑ j : Fin Ds,
          (s.ofLp i - m.ofLp i) *
            (((PDMatrix.toMatrix C)⁻¹ * (X : Matrix (Fin Ds) (Fin Ds) ℝ) *
              (PDMatrix.toMatrix C)⁻¹) i j) *
            (s.ofLp j - m.ofLp j) := by
  let Cinv := (PDMatrix.toMatrix C)⁻¹
  let X₀ : Matrix (Fin Ds) (Fin Ds) ℝ := X
  let g := gaussianComponent m C s
  let d : Fin Ds → ℝ := fun i ↦ s.ofLp i - m.ofLp i
  let F : Fin Ds → Fin Ds → Fin Ds → Fin Ds → ℝ :=
    fun b c a e ↦ g * (d b * (Cinv b a * X₀ a e * Cinv e c) * d c)
  have hCinv_symm : ∀ a b : Fin Ds, Cinv a b = Cinv b a := fun a b ↦ by
    simpa [Cinv, star_trivial] using (C.inv_posDef.isHermitian.apply a b).symm
  have hX_symm : ∀ e a : Fin Ds, X₀ e a = X₀ a e := fun e a ↦ by
    simpa [X₀] using congrFun (congrFun X.isSymm.eq a) e
  have hL :
      affineInvariantCovInner C (sampleCovGradientMatrix m C s) X =
        ∑ a : Fin Ds, ∑ e : Fin Ds, ∑ b : Fin Ds, ∑ c : Fin Ds, F b c a e := by
    rw [affineInvariantCovInner_def]
    change Matrix.trace (Cinv * ((sampleCovGradientMatrix m C s : SymmMatrix Ds) :
        Matrix (Fin Ds) (Fin Ds) ℝ) * Cinv * X₀) =
      ∑ a : Fin Ds, ∑ e : Fin Ds, ∑ b : Fin Ds, ∑ c : Fin Ds, F b c a e
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Matrix.mul_apply, sampleCovGradientMatrix_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    dsimp only [F, g, d]
    rw [hCinv_symm a b, hCinv_symm c e, hX_symm e a]
    ring
  have hswap1 :
      (∑ a : Fin Ds, ∑ e : Fin Ds, ∑ b : Fin Ds, ∑ c : Fin Ds, F b c a e) =
        ∑ b : Fin Ds, ∑ a : Fin Ds, ∑ e : Fin Ds, ∑ c : Fin Ds, F b c a e := by
    calc
      (∑ a : Fin Ds, ∑ e : Fin Ds, ∑ b : Fin Ds, ∑ c : Fin Ds, F b c a e)
        = ∑ a : Fin Ds, ∑ b : Fin Ds, ∑ e : Fin Ds, ∑ c : Fin Ds, F b c a e :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ b : Fin Ds, ∑ a : Fin Ds, ∑ e : Fin Ds, ∑ c : Fin Ds, F b c a e :=
          Finset.sum_comm
  have hswap2 :
      (∑ b : Fin Ds, ∑ a : Fin Ds, ∑ e : Fin Ds, ∑ c : Fin Ds, F b c a e) =
        ∑ b : Fin Ds, ∑ c : Fin Ds, ∑ a : Fin Ds, ∑ e : Fin Ds, F b c a e := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    calc
      (∑ a : Fin Ds, ∑ e : Fin Ds, ∑ c : Fin Ds, F b c a e)
        = ∑ a : Fin Ds, ∑ c : Fin Ds, ∑ e : Fin Ds, F b c a e :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ c : Fin Ds, ∑ a : Fin Ds, ∑ e : Fin Ds, F b c a e :=
          Finset.sum_comm (f := fun a c ↦ ∑ e : Fin Ds, F b c a e)
  have hR :
      (∑ b : Fin Ds, ∑ c : Fin Ds, ∑ a : Fin Ds, ∑ e : Fin Ds, F b c a e) =
        g * ∑ b : Fin Ds, ∑ c : Fin Ds, d b * ((Cinv * X₀ * Cinv) b c) * d c := by
    symm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  exact hL.trans (hswap1.trans (hswap2.trans hR))

/-! ### Riemannian Gradients on $\mathfrak{M}_K$ -/

/-- The Riemannian gradient $\mathrm{grad}\,L_\mu(\boldsymbol{\Omega}; \overline{Q},
\mathcal{D}) \in T_{\boldsymbol{\Omega}}\mathfrak{M}_K$ of the empirical Bellman-residual / TD
loss under the affine-invariant Riemannian metric on $\mathfrak{M}_K$. -/
noncomputable def gradEmpiricalLoss {Ds K J T : ℕ} {A : Type*} [DecidableEq A]
    (Ω : SGMMParams Ds K J A) (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A)
    (α : ℝ) (D : Fin T → ExperienceTuple Ds A) : SGMMTangent Ds K J A where
  dUpsilon j k a :=
    (1 / (T : ℝ)) * ∑ t : Fin T,
      if (D t).action = a then
        2 * tdErrorSample Ω Qbar μ α (D t) *
          (∏ j' ∈ Finset.univ.erase j, Ω.upsilon j' k (D t).action) *
          gaussianComponent (Ω.means k) (Ω.covs k) (D t).state
      else 0
  dMeans k :=
    WithLp.toLp 2 fun i : Fin Ds ↦
      (1 / (T : ℝ)) * ∑ t : Fin T,
        4 * tdErrorSample Ω Qbar μ α (D t) * Ω.effectiveWeights k (D t).action *
          gaussianComponent (Ω.means k) (Ω.covs k) (D t).state *
          (((PDMatrix.toMatrix (Ω.covs k))⁻¹ *ᵥ ((D t).state.ofLp - (Ω.means k).ofLp)) i)
  dCovs k :=
    (1 / (T : ℝ)) • ∑ t : Fin T,
      (2 * tdErrorSample Ω Qbar μ α (D t) * Ω.effectiveWeights k (D t).action) •
        sampleCovGradientMatrix (Ω.means k) (Ω.covs k) (D t).state

@[simp]
theorem gradEmpiricalLoss_dUpsilon {Ds K J T : ℕ} {A : Type*} [DecidableEq A]
    (Ω : SGMMParams Ds K J A) (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A)
    (α : ℝ) (D : Fin T → ExperienceTuple Ds A) (j : Fin J) (k : Fin K) (a : A) :
    (gradEmpiricalLoss Ω Qbar μ α D).dUpsilon j k a =
      (1 / (T : ℝ)) * ∑ t : Fin T,
        if (D t).action = a then
          2 * tdErrorSample Ω Qbar μ α (D t) *
            (∏ j' ∈ Finset.univ.erase j, Ω.upsilon j' k (D t).action) *
            gaussianComponent (Ω.means k) (Ω.covs k) (D t).state
        else 0 := by rfl

@[simp]
theorem gradEmpiricalLoss_dMeans {Ds K J T : ℕ} {A : Type*} [DecidableEq A]
    (Ω : SGMMParams Ds K J A) (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A)
    (α : ℝ) (D : Fin T → ExperienceTuple Ds A) (k : Fin K) :
    (gradEmpiricalLoss Ω Qbar μ α D).dMeans k =
      WithLp.toLp 2 fun i : Fin Ds ↦
        (1 / (T : ℝ)) * ∑ t : Fin T,
          4 * tdErrorSample Ω Qbar μ α (D t) * Ω.effectiveWeights k (D t).action *
            gaussianComponent (Ω.means k) (Ω.covs k) (D t).state *
            (((PDMatrix.toMatrix (Ω.covs k))⁻¹ *ᵥ ((D t).state.ofLp - (Ω.means k).ofLp)) i) := by
  rfl

@[simp]
theorem gradEmpiricalLoss_dCovs {Ds K J T : ℕ} {A : Type*} [DecidableEq A]
    (Ω : SGMMParams Ds K J A) (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A)
    (α : ℝ) (D : Fin T → ExperienceTuple Ds A) (k : Fin K) :
    (gradEmpiricalLoss Ω Qbar μ α D).dCovs k =
      (1 / (T : ℝ)) • ∑ t : Fin T,
        (2 * tdErrorSample Ω Qbar μ α (D t) * Ω.effectiveWeights k (D t).action) •
          sampleCovGradientMatrix (Ω.means k) (Ω.covs k) (D t).state := by rfl

/-- When every sample in $\mathcal{D}$ has zero TD error $\delta_t = 0$, the Riemannian
gradient $\mathrm{grad}\,L_\mu(\boldsymbol{\Omega}; \overline{Q}, \mathcal{D})$ vanishes. -/
theorem gradEmpiricalLoss_eq_zero_of_tdErrorSample_eq_zero {Ds K J T : ℕ} {A : Type*}
    [DecidableEq A] (Ω : SGMMParams Ds K J A) (Qbar : StateVec Ds × A → ℝ)
    (μ : Policy (StateVec Ds) A) (α : ℝ) (D : Fin T → ExperienceTuple Ds A)
    (hδ : ∀ t : Fin T, tdErrorSample Ω Qbar μ α (D t) = 0) :
    gradEmpiricalLoss Ω Qbar μ α D = 0 := by
  ext j k a
  · simp [hδ]
  · simp [hδ]
  · simp [hδ]

/-- The Riemannian gradient $\mathrm{grad}\,\mathscr{R}(\boldsymbol{\Omega}) \in
T_{\boldsymbol{\Omega}}\mathfrak{M}_K$ of the smooth Hadamard regularizer
$\mathscr{R}(\boldsymbol{\Omega}) = \rho \sum_{j=1}^J \|\boldsymbol{\Upsilon}_j\|_{\mathrm{F}}^2$.
-/
def gradRegularizer {Ds K J : ℕ} {A : Type*} (ρ : ℝ) (Ω : SGMMParams Ds K J A) :
    SGMMTangent Ds K J A where
  dUpsilon j := (2 * ρ) • Ω.upsilon j
  dMeans := 0
  dCovs := 0

@[simp]
theorem gradRegularizer_dUpsilon {Ds K J : ℕ} {A : Type*} (ρ : ℝ) (Ω : SGMMParams Ds K J A)
    (j : Fin J) :
    (gradRegularizer ρ Ω).dUpsilon j = (2 * ρ) • Ω.upsilon j := by rfl

@[simp]
theorem gradRegularizer_dMeans {Ds K J : ℕ} {A : Type*} (ρ : ℝ) (Ω : SGMMParams Ds K J A) :
    (gradRegularizer ρ Ω).dMeans = 0 := by rfl

@[simp]
theorem gradRegularizer_dCovs {Ds K J : ℕ} {A : Type*} (ρ : ℝ) (Ω : SGMMParams Ds K J A) :
    (gradRegularizer ρ Ω).dCovs = 0 := by rfl

@[simp]
theorem gradRegularizer_zero_rho {Ds K J : ℕ} {A : Type*} (Ω : SGMMParams Ds K J A) :
    gradRegularizer 0 Ω = 0 := by
  ext <;> simp

/-- The total Riemannian gradient $\mathrm{grad}\,\mathscr{L}_\mu(\boldsymbol{\Omega};
\overline{Q}, \mathcal{D}) = \mathrm{grad}\,L_\mu(\boldsymbol{\Omega}; \overline{Q},
\mathcal{D}) + \mathrm{grad}\,\mathscr{R}(\boldsymbol{\Omega}) \in
T_{\boldsymbol{\Omega}}\mathfrak{M}_K$ of the Hadamard-regularized objective. -/
noncomputable def gradRegularizedLoss {Ds K J T : ℕ} {A : Type*} [DecidableEq A] (ρ : ℝ)
    (Ω : SGMMParams Ds K J A) (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A)
    (α : ℝ) (D : Fin T → ExperienceTuple Ds A) : SGMMTangent Ds K J A :=
  gradEmpiricalLoss Ω Qbar μ α D + gradRegularizer ρ Ω

theorem gradRegularizedLoss_eq_add {Ds K J T : ℕ} {A : Type*} [DecidableEq A] (ρ : ℝ)
    (Ω : SGMMParams Ds K J A) (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A)
    (α : ℝ) (D : Fin T → ExperienceTuple Ds A) :
    gradRegularizedLoss ρ Ω Qbar μ α D =
      gradEmpiricalLoss Ω Qbar μ α D + gradRegularizer ρ Ω := by rfl

@[simp]
theorem gradRegularizedLoss_zero_rho {Ds K J T : ℕ} {A : Type*} [DecidableEq A]
    (Ω : SGMMParams Ds K J A) (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A)
    (α : ℝ) (D : Fin T → ExperienceTuple Ds A) :
    gradRegularizedLoss 0 Ω Qbar μ α D = gradEmpiricalLoss Ω Qbar μ α D := by
  simp [gradRegularizedLoss_eq_add]

/-! ### Directional-Derivative Identities on $\mathfrak{M}_K$ -/

private lemma hasDerivAt_finset_sum_fun {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (f' : ι → ℝ) {x : ℝ} (h : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) x := by
  have hsum := HasDerivAt.sum h
  have hfun : (∑ i ∈ s, f i) = fun t ↦ ∑ i ∈ s, f i t := by
    ext t
    exact Finset.sum_apply t s f
  rwa [hfun] at hsum

private lemma hasDerivAt_finset_prod_linear {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (u v : ι → ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∏ j ∈ s, (u j + t * v j))
      (∑ j ∈ s, v j * ∏ j' ∈ s.erase j, u j') 0 := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | @insert a s ha ih =>
    have ha_lin : HasDerivAt (fun t : ℝ ↦ u a + t * v a) (v a) 0 := by
      simpa only [id_eq, one_mul] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (v a)).const_add (u a)
    have hmul := ha_lin.fun_mul ih
    have hfun : (fun t : ℝ ↦ ∏ j ∈ insert a s, (u j + t * v j)) =
        fun t : ℝ ↦ (u a + t * v a) * ∏ j ∈ s, (u j + t * v j) := by
      ext t
      exact Finset.prod_insert ha
    have hderiv :
        v a * (∏ j ∈ s, (u j + 0 * v j)) +
          (u a + 0 * v a) * (∑ j ∈ s, v j * ∏ j' ∈ s.erase j, u j') =
        ∑ j ∈ insert a s, v j * ∏ j' ∈ (insert a s).erase j, u j' := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      simp only [zero_mul, add_zero, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hja : j ≠ a := ne_of_mem_of_not_mem hj ha
      have ha_not : a ∉ s.erase j := fun hmem ↦ ha (Finset.mem_of_mem_erase hmem)
      rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert ha_not]
      ring
    rw [hfun, ← hderiv]
    exact hmul

section MatrixDeriv

open scoped Matrix.Norms.Elementwise

private lemma hasDerivAt_matrix_inv_add_smul_entry {Ds : ℕ} (C : PDMatrix Ds) (X : SymmMatrix Ds)
    (i j : Fin Ds) :
    HasDerivAt
      (fun t : ℝ ↦ (PDMatrix.toMatrix C + t • (X : Matrix (Fin Ds) (Fin Ds) ℝ))⁻¹ i j)
      ((-(PDMatrix.toMatrix C)⁻¹ * (X : Matrix (Fin Ds) (Fin Ds) ℝ) *
        (PDMatrix.toMatrix C)⁻¹) i j) 0 := by
  let C₀ := PDMatrix.toMatrix C
  let X₀ : Matrix (Fin Ds) (Fin Ds) ℝ := X
  let curve : ℝ → Matrix (Fin Ds) (Fin Ds) ℝ := fun t ↦ C₀ + t • X₀
  have hopen_unit : IsOpen {M : Matrix (Fin Ds) (Fin Ds) ℝ | IsUnit M} := by
    have hset : {M : Matrix (Fin Ds) (Fin Ds) ℝ | IsUnit M} =
        (fun M : Matrix (Fin Ds) (Fin Ds) ℝ ↦ M.det) ⁻¹' {x : ℝ | x ≠ 0} := by
      ext M
      simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rw [hset]
    exact isOpen_ne.preimage (Continuous.matrix_det continuous_id)
  have hinv_contDiff : ContDiffAt ℝ 1 (fun M : Matrix (Fin Ds) (Fin Ds) ℝ ↦ M⁻¹) C₀ :=
    (contDiffOn_matrix_inv_isUnit C₀ C.isUnit).contDiffAt (hopen_unit.mem_nhds C.isUnit)
  have hinv_diff : DifferentiableAt ℝ (fun M : Matrix (Fin Ds) (Fin Ds) ℝ ↦ M⁻¹) C₀ :=
    hinv_contDiff.differentiableAt one_ne_zero
  have hcurve0 : curve 0 = C₀ := by simp [curve]
  have hcurve_diff : DifferentiableAt ℝ curve 0 :=
    (differentiableAt_const C₀).add ((differentiableAt_id).smul_const X₀)
  have hcomp_diff : DifferentiableAt ℝ (fun t : ℝ ↦ (curve t)⁻¹) 0 := by
    have h1 : DifferentiableAt ℝ (fun M : Matrix (Fin Ds) (Fin Ds) ℝ ↦ M⁻¹) (curve 0) := by
      rwa [hcurve0]
    exact h1.comp 0 hcurve_diff
  let L : Matrix (Fin Ds) (Fin Ds) ℝ := fderiv ℝ (fun t : ℝ ↦ (curve t)⁻¹) 0 1
  have hL_fderiv :
      HasFDerivAt (fun t : ℝ ↦ (curve t)⁻¹) (fderiv ℝ (fun t : ℝ ↦ (curve t)⁻¹) 0) 0 :=
    hcomp_diff.hasFDerivAt
  let entryCLM (a b : Fin Ds) : Matrix (Fin Ds) (Fin Ds) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M a b
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      (fun M ↦ by
        have hle : |M a b| ≤ 1 * ‖M‖ := by
          simpa using Matrix.norm_apply_le_norm M (i := a) (j := b)
        exact hle)
  have hcurve_entry : ∀ a b : Fin Ds, HasDerivAt (fun t : ℝ ↦ curve t a b) (X₀ a b) 0 :=
    fun a b ↦ by
      simpa only [curve, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, id_eq, one_mul] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (X₀ a b)).const_add (C₀ a b)
  have hL_entry : ∀ a b : Fin Ds, HasDerivAt (fun t : ℝ ↦ (curve t)⁻¹ a b) (L a b) 0 :=
    fun a b ↦ ((entryCLM a b).hasFDerivAt.comp 0 hL_fderiv).hasDerivAt
  have hcurve_cont : ContinuousAt curve 0 := by
    refine continuousAt_pi.mpr fun a ↦ continuousAt_pi.mpr fun b ↦ ?_
    exact (hcurve_entry a b).continuousAt
  have hev_unit : ∀ᶠ t : ℝ in 𝓝 0, IsUnit (curve t) :=
    hcurve_cont.preimage_mem_nhds (hopen_unit.mem_nhds (by simpa [hcurve0] using C.isUnit))
  have heq0 : X₀ * C₀⁻¹ + C₀ * L = 0 := by
    ext a b
    have hprod_entry :
        HasDerivAt (fun t : ℝ ↦ (curve t * (curve t)⁻¹) a b)
          ((X₀ * C₀⁻¹ + C₀ * L) a b) 0 := by
      have hsum :
          HasDerivAt (fun t : ℝ ↦ ∑ k : Fin Ds, curve t a k * (curve t)⁻¹ k b)
            (∑ k : Fin Ds, (X₀ a k * (curve 0)⁻¹ k b + curve 0 a k * L k b)) 0 :=
        hasDerivAt_finset_sum_fun Finset.univ
          (fun k t ↦ curve t a k * (curve t)⁻¹ k b)
          (fun k ↦ X₀ a k * (curve 0)⁻¹ k b + curve 0 a k * L k b)
          (fun k _ ↦ (hcurve_entry a k).fun_mul (hL_entry k b))
      have hfun : (fun t : ℝ ↦ (curve t * (curve t)⁻¹) a b) =
          fun t : ℝ ↦ ∑ k : Fin Ds, curve t a k * (curve t)⁻¹ k b :=
        funext fun t ↦ by simp only [Matrix.mul_apply]
      have hval :
          (∑ k : Fin Ds, (X₀ a k * (curve 0)⁻¹ k b + curve 0 a k * L k b)) =
          (X₀ * C₀⁻¹ + C₀ * L) a b := by
        simp [hcurve0, Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
      rw [hfun, ← hval]
      exact hsum
    have hev_one : (fun t : ℝ ↦ (curve t * (curve t)⁻¹) a b) =ᶠ[𝓝 0]
        fun _ ↦ (1 : Matrix (Fin Ds) (Fin Ds) ℝ) a b :=
      hev_unit.mono fun t ht ↦ by
        dsimp only
        rw [Matrix.mul_nonsing_inv (curve t) ((Matrix.isUnit_iff_isUnit_det _).mp ht)]
    have hzero : HasDerivAt (fun t : ℝ ↦ (curve t * (curve t)⁻¹) a b) 0 0 :=
      (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin Ds) (Fin Ds) ℝ) a b)).congr_of_eventuallyEq
        hev_one
    exact hprod_entry.unique hzero
  have hC₀_det : IsUnit C₀.det := (Matrix.isUnit_iff_isUnit_det C₀).mp C.isUnit
  have hL_eq : L = -C₀⁻¹ * X₀ * C₀⁻¹ := by
    have hCL : C₀ * L = -(X₀ * C₀⁻¹) := eq_neg_of_add_eq_zero_right heq0
    calc
      L = (C₀⁻¹ * C₀) * L := by rw [Matrix.nonsing_inv_mul C₀ hC₀_det, Matrix.one_mul]
      _ = C₀⁻¹ * (C₀ * L) := by simp only [Matrix.mul_assoc]
      _ = C₀⁻¹ * (-(X₀ * C₀⁻¹)) := by rw [hCL]
      _ = -C₀⁻¹ * X₀ * C₀⁻¹ := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  simpa [curve, C₀, X₀, hL_eq] using hL_entry i j

end MatrixDeriv

private lemma hasDerivAt_ambientMahalanobisQuad_line {Ds : ℕ} (s m p : StateVec Ds)
    (C : PDMatrix Ds) (X : SymmMatrix Ds) :
    HasDerivAt
      (fun t : ℝ ↦ ambientMahalanobisQuad s (m + t • p) (C.1 + t • X))
      (-2 * ∑ i : Fin Ds, (((PDMatrix.toMatrix C)⁻¹ *ᵥ (s.ofLp - m.ofLp)) i) * p.ofLp i -
        ∑ i : Fin Ds, ∑ j : Fin Ds,
          (s.ofLp i - m.ofLp i) *
            (((PDMatrix.toMatrix C)⁻¹ * (X : Matrix (Fin Ds) (Fin Ds) ℝ) *
              (PDMatrix.toMatrix C)⁻¹) i j) *
            (s.ofLp j - m.ofLp j)) 0 := by
  let C₀ := PDMatrix.toMatrix C
  let X₀ : Matrix (Fin Ds) (Fin Ds) ℝ := X
  let Q := -C₀⁻¹ * X₀ * C₀⁻¹
  have hCinv_symm : ∀ i j : Fin Ds, C₀⁻¹ i j = C₀⁻¹ j i := fun i j ↦ by
    simpa [C₀, star_trivial] using (C.inv_posDef.isHermitian.apply i j).symm
  have hcoord : ∀ (i : Fin Ds),
      HasDerivAt (fun t : ℝ ↦ s.ofLp i - (m + t • p).ofLp i) (-p.ofLp i) 0 := by
    intro i
    have hfun : (fun t : ℝ ↦ s.ofLp i - (m + t • p).ofLp i) =
        fun t : ℝ ↦ (s.ofLp i - m.ofLp i) + t * (-p.ofLp i) := by
      ext t
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hfun]
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (-p.ofLp i)).const_add (s.ofLp i - m.ofLp i)
  have hterm : ∀ (i j : Fin Ds),
      HasDerivAt
        (fun t : ℝ ↦
          (s.ofLp i - (m + t • p).ofLp i) *
            (((C.1 + t • X : SymmMatrix Ds) : Matrix (Fin Ds) (Fin Ds) ℝ)⁻¹ i j) *
            (s.ofLp j - (m + t • p).ofLp j))
        ((-p.ofLp i * C₀⁻¹ i j + (s.ofLp i - m.ofLp i) * Q i j) * (s.ofLp j - m.ofLp j) +
          (s.ofLp i - m.ofLp i) * C₀⁻¹ i j * (-p.ofLp j)) 0 := by
    intro i j
    have hm_entry :
        HasDerivAt
          (fun t : ℝ ↦ ((C.1 + t • X : SymmMatrix Ds) : Matrix (Fin Ds) (Fin Ds) ℝ)⁻¹ i j)
          (Q i j) 0 := by
      simpa [C₀, X₀, Q, PDMatrix.toMatrix_def] using hasDerivAt_matrix_inv_add_smul_entry C X i j
    have hmul := ((hcoord i).fun_mul hm_entry).fun_mul (hcoord j)
    simpa [C₀, PDMatrix.toMatrix_def] using hmul
  have hsum :
      HasDerivAt
        (fun t : ℝ ↦ ∑ i : Fin Ds, ∑ j : Fin Ds,
          (s.ofLp i - (m + t • p).ofLp i) *
            (((C.1 + t • X : SymmMatrix Ds) : Matrix (Fin Ds) (Fin Ds) ℝ)⁻¹ i j) *
            (s.ofLp j - (m + t • p).ofLp j))
        (∑ i : Fin Ds, ∑ j : Fin Ds,
          ((-p.ofLp i * C₀⁻¹ i j + (s.ofLp i - m.ofLp i) * Q i j) * (s.ofLp j - m.ofLp j) +
            (s.ofLp i - m.ofLp i) * C₀⁻¹ i j * (-p.ofLp j))) 0 :=
    hasDerivAt_finset_sum_fun Finset.univ
      (fun i t ↦ ∑ j : Fin Ds,
        (s.ofLp i - (m + t • p).ofLp i) *
          (((C.1 + t • X : SymmMatrix Ds) : Matrix (Fin Ds) (Fin Ds) ℝ)⁻¹ i j) *
          (s.ofLp j - (m + t • p).ofLp j))
      (fun i ↦ ∑ j : Fin Ds,
        ((-p.ofLp i * C₀⁻¹ i j + (s.ofLp i - m.ofLp i) * Q i j) * (s.ofLp j - m.ofLp j) +
          (s.ofLp i - m.ofLp i) * C₀⁻¹ i j * (-p.ofLp j)))
      fun i _ ↦ hasDerivAt_finset_sum_fun Finset.univ _ _ fun j _ ↦ hterm i j
  have hfun : (fun t : ℝ ↦ ambientMahalanobisQuad s (m + t • p) (C.1 + t • X)) =
      fun t : ℝ ↦ ∑ i : Fin Ds, ∑ j : Fin Ds,
        (s.ofLp i - (m + t • p).ofLp i) *
          (((C.1 + t • X : SymmMatrix Ds) : Matrix (Fin Ds) (Fin Ds) ℝ)⁻¹ i j) *
          (s.ofLp j - (m + t • p).ofLp j) := by
    ext t
    rw [ambientMahalanobisQuad_def]
    simp only [dotProduct, mulVec, Pi.sub_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hderiv :
      (∑ i : Fin Ds, ∑ j : Fin Ds,
        ((-p.ofLp i * C₀⁻¹ i j + (s.ofLp i - m.ofLp i) * Q i j) * (s.ofLp j - m.ofLp j) +
          (s.ofLp i - m.ofLp i) * C₀⁻¹ i j * (-p.ofLp j))) =
      -2 * ∑ i : Fin Ds, ((C₀⁻¹ *ᵥ (s.ofLp - m.ofLp)) i) * p.ofLp i -
        ∑ i : Fin Ds, ∑ j : Fin Ds,
          (s.ofLp i - m.ofLp i) * ((C₀⁻¹ * X₀ * C₀⁻¹) i j) * (s.ofLp j - m.ofLp j) := by
    have hQ_entry : ∀ i j : Fin Ds, Q i j = -((C₀⁻¹ * X₀ * C₀⁻¹) i j) := fun i j ↦ by
      simp [Q]
    simp_rw [hQ_entry]
    have hsymm_sum :
        (∑ i : Fin Ds, ∑ j : Fin Ds, (s.ofLp i - m.ofLp i) * C₀⁻¹ i j * (-p.ofLp j)) =
        ∑ i : Fin Ds, ∑ j : Fin Ds, (-p.ofLp i * C₀⁻¹ i j) * (s.ofLp j - m.ofLp j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hCinv_symm j i]
      ring
    have hsplit :
        (∑ i : Fin Ds, ∑ j : Fin Ds,
          ((-p.ofLp i * C₀⁻¹ i j + (s.ofLp i - m.ofLp i) * -((C₀⁻¹ * X₀ * C₀⁻¹) i j)) *
            (s.ofLp j - m.ofLp j) +
            (s.ofLp i - m.ofLp i) * C₀⁻¹ i j * (-p.ofLp j))) =
        (∑ i : Fin Ds, ∑ j : Fin Ds, (-p.ofLp i * C₀⁻¹ i j) * (s.ofLp j - m.ofLp j)) +
          (∑ i : Fin Ds, ∑ j : Fin Ds, (s.ofLp i - m.ofLp i) * C₀⁻¹ i j * (-p.ofLp j)) -
          ∑ i : Fin Ds, ∑ j : Fin Ds,
            (s.ofLp i - m.ofLp i) * ((C₀⁻¹ * X₀ * C₀⁻¹) i j) * (s.ofLp j - m.ofLp j) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hsymm_sum]
    simp only [mulVec, dotProduct, Pi.sub_apply, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine congrArg (· - _) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    ring
  rw [hfun, ← hderiv]
  exact hsum

private lemma hasDerivAt_ambientGaussianComponent_line {Ds : ℕ} (s m p : StateVec Ds)
    (C : PDMatrix Ds) (X : SymmMatrix Ds) :
    HasDerivAt
      (fun t : ℝ ↦ ambientGaussianComponent (m + t • p) (C.1 + t • X) s)
      (gaussianComponent m C s *
        (2 * ∑ i : Fin Ds, (((PDMatrix.toMatrix C)⁻¹ *ᵥ (s.ofLp - m.ofLp)) i) * p.ofLp i) +
        affineInvariantCovInner C (sampleCovGradientMatrix m C s) X) 0 := by
  have hq := (hasDerivAt_ambientMahalanobisQuad_line s m p C X).neg
  have hexp := Real.hasDerivAt_exp _ |>.comp 0 hq
  have hfun : (fun t : ℝ ↦ ambientGaussianComponent (m + t • p) (C.1 + t • X) s) =
      fun t : ℝ ↦ Real.exp (-ambientMahalanobisQuad s (m + t • p) (C.1 + t • X)) :=
    funext fun t ↦ ambientGaussianComponent_def (m + t • p) (C.1 + t • X) s
  have h0 : Real.exp (-ambientMahalanobisQuad s (m + (0 : ℝ) • p) (C.1 + (0 : ℝ) • X)) =
      gaussianComponent m C s := by
    simp [gaussianComponent_def]
  have hderiv :
      Real.exp (-ambientMahalanobisQuad s (m + (0 : ℝ) • p) (C.1 + (0 : ℝ) • X)) *
        -(-2 * ∑ i : Fin Ds, (((PDMatrix.toMatrix C)⁻¹ *ᵥ (s.ofLp - m.ofLp)) i) * p.ofLp i -
          ∑ i : Fin Ds, ∑ j : Fin Ds,
            (s.ofLp i - m.ofLp i) *
              (((PDMatrix.toMatrix C)⁻¹ * (X : Matrix (Fin Ds) (Fin Ds) ℝ) *
                (PDMatrix.toMatrix C)⁻¹) i j) *
              (s.ofLp j - m.ofLp j)) =
      gaussianComponent m C s *
        (2 * ∑ i : Fin Ds, (((PDMatrix.toMatrix C)⁻¹ *ᵥ (s.ofLp - m.ofLp)) i) * p.ofLp i) +
        affineInvariantCovInner C (sampleCovGradientMatrix m C s) X := by
    rw [h0, affineInvariantCovInner_sampleCovGradientMatrix]
    ring
  rw [hfun, ← hderiv]
  exact hexp

private noncomputable def evalSGMMDirectionalDeriv {Ds K J : ℕ} {A : Type*}
    (Ω : SGMMParams Ds K J A) (Λ : SGMMTangent Ds K J A) (s : StateVec Ds) (a : A) : ℝ :=
  ∑ k : Fin K,
    ((∑ j : Fin J, Λ.dUpsilon j k a * (∏ j' ∈ Finset.univ.erase j, Ω.upsilon j' k a)) *
        gaussianComponent (Ω.means k) (Ω.covs k) s +
      Ω.effectiveWeights k a *
        (gaussianComponent (Ω.means k) (Ω.covs k) s *
          (2 * ∑ i : Fin Ds,
            (((PDMatrix.toMatrix (Ω.covs k))⁻¹ *ᵥ (s.ofLp - (Ω.means k).ofLp)) i) *
              (Λ.dMeans k).ofLp i) +
          affineInvariantCovInner (Ω.covs k)
            (sampleCovGradientMatrix (Ω.means k) (Ω.covs k) s) (Λ.dCovs k)))

private lemma hasDerivAt_ambientEvalSGMM_line {Ds K J : ℕ} {A : Type*}
    (Ω : SGMMParams Ds K J A) (Λ : SGMMTangent Ds K J A) (s : StateVec Ds) (a : A) :
    HasDerivAt
      (fun t : ℝ ↦ ambientEvalSGMM (Ω.toAmbient + t • SGMMTangent.toProdLinearEquiv Ds K J A Λ) s a)
      (evalSGMMDirectionalDeriv Ω Λ s a) 0 := by
  have hfun :
      (fun t : ℝ ↦
        ambientEvalSGMM (Ω.toAmbient + t • SGMMTangent.toProdLinearEquiv Ds K J A Λ) s a) =
      fun t : ℝ ↦ ∑ k : Fin K,
        (∏ j : Fin J, (Ω.upsilon j k a + t * Λ.dUpsilon j k a)) *
          ambientGaussianComponent (Ω.means k + t • Λ.dMeans k) ((Ω.covs k).1 +
            t • Λ.dCovs k) s := by
    ext t
    rw [ambientEvalSGMM_def, SGMMParams.toAmbient_def, SGMMTangent.toProdLinearEquiv_apply]
    rfl
  have hterm : ∀ k : Fin K,
      HasDerivAt
        (fun t : ℝ ↦
          (∏ j : Fin J, (Ω.upsilon j k a + t * Λ.dUpsilon j k a)) *
            ambientGaussianComponent (Ω.means k + t • Λ.dMeans k) ((Ω.covs k).1 +
              t • Λ.dCovs k) s)
        ((∑ j : Fin J, Λ.dUpsilon j k a * (∏ j' ∈ Finset.univ.erase j, Ω.upsilon j' k a)) *
            gaussianComponent (Ω.means k) (Ω.covs k) s +
          Ω.effectiveWeights k a *
            (gaussianComponent (Ω.means k) (Ω.covs k) s *
              (2 * ∑ i : Fin Ds,
                (((PDMatrix.toMatrix (Ω.covs k))⁻¹ *ᵥ (s.ofLp - (Ω.means k).ofLp)) i) *
                  (Λ.dMeans k).ofLp i) +
              affineInvariantCovInner (Ω.covs k)
                (sampleCovGradientMatrix (Ω.means k) (Ω.covs k) s) (Λ.dCovs k))) 0 := by
    intro k
    have hw := hasDerivAt_finset_prod_linear Finset.univ
      (fun j : Fin J ↦ Ω.upsilon j k a) (fun j : Fin J ↦ Λ.dUpsilon j k a)
    have hg := hasDerivAt_ambientGaussianComponent_line s (Ω.means k) (Λ.dMeans k)
      (Ω.covs k) (Λ.dCovs k)
    have hprod0 : (∏ j : Fin J, (Ω.upsilon j k a + (0 : ℝ) * Λ.dUpsilon j k a)) =
        Ω.effectiveWeights k a := by
      simp [SGMMParams.effectiveWeights_apply]
    have hg0 : ambientGaussianComponent (Ω.means k + (0 : ℝ) • Λ.dMeans k)
        ((Ω.covs k).1 + (0 : ℝ) • Λ.dCovs k) s =
        gaussianComponent (Ω.means k) (Ω.covs k) s := by
      simp
    simpa [hprod0, hg0] using hw.fun_mul hg
  rw [hfun, evalSGMMDirectionalDeriv]
  exact hasDerivAt_finset_sum_fun Finset.univ _ _ fun k _ ↦ hterm k

private lemma affineInvariantCovInner_sum_left {Ds : ℕ} {ι : Type*} (s : Finset ι)
    (C : PDMatrix Ds) (f : ι → SymmMatrix Ds) (Y : SymmMatrix Ds) :
    affineInvariantCovInner C (∑ x ∈ s, f x) Y = ∑ x ∈ s, affineInvariantCovInner C (f x) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [affineInvariantCovInner_def]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, affineInvariantCovInner_add_left, ih]

private lemma inner_gradEmpiricalLoss_eq {Ds K J T : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (Ω : SGMMParams Ds K J A) (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A)
    (α : ℝ) (D : Fin T → ExperienceTuple Ds A) (Λ : SGMMTangent Ds K J A) :
    affineInvariantSGMMInner Ω (gradEmpiricalLoss Ω Qbar μ α D) Λ =
      (1 / (T : ℝ)) * ∑ t : Fin T,
        2 * tdErrorSample Ω Qbar μ α (D t) *
          evalSGMMDirectionalDeriv Ω Λ (D t).state (D t).action := by
  have hw :
      (∑ j : Fin J, weightInner ((gradEmpiricalLoss Ω Qbar μ α D).dUpsilon j) (Λ.dUpsilon j)) =
      (1 / (T : ℝ)) * ∑ t : Fin T, 2 * tdErrorSample Ω Qbar μ α (D t) *
        ∑ k : Fin K,
          (∑ j : Fin J, Λ.dUpsilon j k (D t).action *
            (∏ j' ∈ Finset.univ.erase j, Ω.upsilon j' k (D t).action)) *
            gaussianComponent (Ω.means k) (Ω.covs k) (D t).state := by
    have hL :
        (∑ j : Fin J, weightInner ((gradEmpiricalLoss Ω Qbar μ α D).dUpsilon j) (Λ.dUpsilon j)) =
          ∑ j : Fin J, ∑ k : Fin K, ∑ a : A, ∑ t : Fin T,
            1 / (T : ℝ) *
              (if (D t).action = a then
                2 * tdErrorSample Ω Qbar μ α (D t) *
                  (∏ j' ∈ Finset.univ.erase j, Ω.upsilon j' k (D t).action) *
                  gaussianComponent (Ω.means k) (Ω.covs k) (D t).state
              else 0) * Λ.dUpsilon j k a := by
      simp only [weightInner_def, gradEmpiricalLoss_dUpsilon, Finset.sum_mul, Finset.mul_sum]
    have hite : ∀ (j : Fin J) (k : Fin K) (t : Fin T),
        (∑ a : A,
          1 / (T : ℝ) *
            (if (D t).action = a then
              2 * tdErrorSample Ω Qbar μ α (D t) *
                (∏ j' ∈ Finset.univ.erase j, Ω.upsilon j' k (D t).action) *
                gaussianComponent (Ω.means k) (Ω.covs k) (D t).state
            else 0) * Λ.dUpsilon j k a) =
        1 / (T : ℝ) * (2 * tdErrorSample Ω Qbar μ α (D t) *
          ((Λ.dUpsilon j k (D t).action *
            (∏ j' ∈ Finset.univ.erase j, Ω.upsilon j' k (D t).action)) *
            gaussianComponent (Ω.means k) (Ω.covs k) (D t).state)) := by
      intro j k t
      have hrewrite :
          (∑ a : A,
            1 / (T : ℝ) *
              (if (D t).action = a then
                2 * tdErrorSample Ω Qbar μ α (D t) *
                  (∏ j' ∈ Finset.univ.erase j, Ω.upsilon j' k (D t).action) *
                  gaussianComponent (Ω.means k) (Ω.covs k) (D t).state
              else 0) * Λ.dUpsilon j k a) =
          ∑ a : A,
            if a = (D t).action then
              1 / (T : ℝ) * (2 * tdErrorSample Ω Qbar μ α (D t) *
                ((Λ.dUpsilon j k (D t).action *
                  (∏ j' ∈ Finset.univ.erase j, Ω.upsilon j' k (D t).action)) *
                  gaussianComponent (Ω.means k) (Ω.covs k) (D t).state))
            else 0 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : a = (D t).action
        · subst ha
          simp only [↓reduceIte]
          ring
        · have ha' : (D t).action ≠ a := Ne.symm ha
          simp [ha, ha']
      rw [hrewrite, Finset.sum_ite_eq']
      simp
    let G : Fin T → Fin K → Fin J → ℝ := fun t k j ↦
      1 / (T : ℝ) * (2 * tdErrorSample Ω Qbar μ α (D t) *
        ((Λ.dUpsilon j k (D t).action *
          (∏ j' ∈ Finset.univ.erase j, Ω.upsilon j' k (D t).action)) *
          gaussianComponent (Ω.means k) (Ω.covs k) (D t).state))
    have h1 :
        (∑ j : Fin J, ∑ k : Fin K, ∑ a : A, ∑ t : Fin T,
          1 / (T : ℝ) *
            (if (D t).action = a then
              2 * tdErrorSample Ω Qbar μ α (D t) *
                (∏ j' ∈ Finset.univ.erase j, Ω.upsilon j' k (D t).action) *
                gaussianComponent (Ω.means k) (Ω.covs k) (D t).state
            else 0) * Λ.dUpsilon j k a) =
        ∑ j : Fin J, ∑ k : Fin K, ∑ t : Fin T, G t k j :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ ↦ hite j k t
    have h2 :
        (∑ j : Fin J, ∑ k : Fin K, ∑ t : Fin T, G t k j) =
          ∑ t : Fin T, ∑ k : Fin K, ∑ j : Fin J, G t k j := by
      calc
        (∑ j : Fin J, ∑ k : Fin K, ∑ t : Fin T, G t k j)
          = ∑ k : Fin K, ∑ j : Fin J, ∑ t : Fin T, G t k j := Finset.sum_comm
        _ = ∑ k : Fin K, ∑ t : Fin T, ∑ j : Fin J, G t k j :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ t : Fin T, ∑ k : Fin K, ∑ j : Fin J, G t k j := Finset.sum_comm
    have h3 :
        (∑ t : Fin T, ∑ k : Fin K, ∑ j : Fin J, G t k j) =
          (1 / (T : ℝ)) * ∑ t : Fin T, 2 * tdErrorSample Ω Qbar μ α (D t) *
            ∑ k : Fin K,
              (∑ j : Fin J, Λ.dUpsilon j k (D t).action *
                (∏ j' ∈ Finset.univ.erase j, Ω.upsilon j' k (D t).action)) *
                gaussianComponent (Ω.means k) (Ω.covs k) (D t).state := by
      symm
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [G]
    exact hL.trans (h1.trans (h2.trans h3))
  have hm :
      meanInner (gradEmpiricalLoss Ω Qbar μ α D).dMeans Λ.dMeans =
      (1 / (T : ℝ)) * ∑ t : Fin T, 2 * tdErrorSample Ω Qbar μ α (D t) *
        ∑ k : Fin K, Ω.effectiveWeights k (D t).action *
          (gaussianComponent (Ω.means k) (Ω.covs k) (D t).state *
            (2 * ∑ i : Fin Ds,
              (((PDMatrix.toMatrix (Ω.covs k))⁻¹ *ᵥ ((D t).state.ofLp - (Ω.means k).ofLp)) i) *
                (Λ.dMeans k).ofLp i)) := by
    let M : Fin T → Fin K → Fin Ds → ℝ := fun t k i ↦
      1 / (T : ℝ) *
        (4 * tdErrorSample Ω Qbar μ α (D t) * Ω.effectiveWeights k (D t).action *
          gaussianComponent (Ω.means k) (Ω.covs k) (D t).state *
          ((PDMatrix.toMatrix (Ω.covs k))⁻¹ *ᵥ ((D t).state.ofLp - (Ω.means k).ofLp)) i) *
        (Λ.dMeans k).ofLp i
    have hL :
        meanInner (gradEmpiricalLoss Ω Qbar μ α D).dMeans Λ.dMeans =
          ∑ k : Fin K, ∑ i : Fin Ds, ∑ t : Fin T, M t k i := by
      simp only [meanInner_def, gradEmpiricalLoss_dMeans, Finset.sum_mul, Finset.mul_sum, M]
    have hswap :
        (∑ k : Fin K, ∑ i : Fin Ds, ∑ t : Fin T, M t k i) =
          ∑ t : Fin T, ∑ k : Fin K, ∑ i : Fin Ds, M t k i := by
      calc
        (∑ k : Fin K, ∑ i : Fin Ds, ∑ t : Fin T, M t k i)
          = ∑ k : Fin K, ∑ t : Fin T, ∑ i : Fin Ds, M t k i :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ t : Fin T, ∑ k : Fin K, ∑ i : Fin Ds, M t k i := Finset.sum_comm
    have hR :
        (∑ t : Fin T, ∑ k : Fin K, ∑ i : Fin Ds, M t k i) =
          (1 / (T : ℝ)) * ∑ t : Fin T, 2 * tdErrorSample Ω Qbar μ α (D t) *
            ∑ k : Fin K, Ω.effectiveWeights k (D t).action *
              (gaussianComponent (Ω.means k) (Ω.covs k) (D t).state *
                (2 * ∑ i : Fin Ds,
                  (((PDMatrix.toMatrix (Ω.covs k))⁻¹ *ᵥ ((D t).state.ofLp - (Ω.means k).ofLp)) i) *
                    (Λ.dMeans k).ofLp i)) := by
      symm
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [M]
          ring
    exact hL.trans (hswap.trans hR)
  have hc :
      (∑ k : Fin K, affineInvariantCovInner (Ω.covs k)
        ((gradEmpiricalLoss Ω Qbar μ α D).dCovs k) (Λ.dCovs k)) =
      (1 / (T : ℝ)) * ∑ t : Fin T, 2 * tdErrorSample Ω Qbar μ α (D t) *
        ∑ k : Fin K, Ω.effectiveWeights k (D t).action *
          affineInvariantCovInner (Ω.covs k)
            (sampleCovGradientMatrix (Ω.means k) (Ω.covs k) (D t).state) (Λ.dCovs k) := by
    have hL :
        (∑ k : Fin K, affineInvariantCovInner (Ω.covs k)
          ((gradEmpiricalLoss Ω Qbar μ α D).dCovs k) (Λ.dCovs k)) =
          ∑ k : Fin K, ∑ t : Fin T,
            1 / (T : ℝ) * (2 * tdErrorSample Ω Qbar μ α (D t) *
              Ω.effectiveWeights k (D t).action *
              affineInvariantCovInner (Ω.covs k)
                (sampleCovGradientMatrix (Ω.means k) (Ω.covs k) (D t).state) (Λ.dCovs k)) := by
      simp only [gradEmpiricalLoss_dCovs, affineInvariantCovInner_smul_left,
        affineInvariantCovInner_sum_left, Finset.mul_sum]
    rw [hL]
    symm
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  rw [affineInvariantSGMMInner_def, hw, hm, hc]
  dsimp only [evalSGMMDirectionalDeriv]
  rw [← mul_add, ← mul_add]
  refine congrArg ((1 / (T : ℝ)) * ·) ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← mul_add, ← mul_add]
  refine congrArg (2 * tdErrorSample Ω Qbar μ α (D t) * ·) ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact directional derivative of the empirical Bellman-residual / TD loss $L_\mu$ along any
tangent direction $\boldsymbol{\Lambda} \in T_{\boldsymbol{\Omega}}\mathfrak{M}_K$:
$\left.\frac{d}{dt}\right|_{t=0} L_\mu(\boldsymbol{\Omega} + t\boldsymbol{\Lambda};
\overline{Q}, \mathcal{D}) = \langle \mathrm{grad}\,L_\mu(\boldsymbol{\Omega}; \overline{Q},
\mathcal{D}) \mid \boldsymbol{\Lambda} \rangle_{\boldsymbol{\Omega}}$. -/
theorem hasDerivAt_ambientEmpiricalParamLoss {Ds K J T : ℕ} {A : Type*} [Fintype A]
    [DecidableEq A] (Ω : SGMMParams Ds K J A) (Qbar : StateVec Ds × A → ℝ)
    (μ : Policy (StateVec Ds) A) (α : ℝ) (D : Fin T → ExperienceTuple Ds A)
    (Λ : SGMMTangent Ds K J A) :
    HasDerivAt
      (fun t : ℝ ↦
        ambientEmpiricalParamLoss
          (Ω.toAmbient + t • SGMMTangent.toProdLinearEquiv Ds K J A Λ) Qbar μ α D)
      (affineInvariantSGMMInner Ω (gradEmpiricalLoss Ω Qbar μ α D) Λ) 0 := by
  have hsample : ∀ t : Fin T,
      HasDerivAt
        (fun τ : ℝ ↦
          (ambientEvalSGMM (Ω.toAmbient + τ • SGMMTangent.toProdLinearEquiv Ds K J A Λ)
            (D t).state (D t).action - (D t).reward -
            α * Qbar ((D t).nextState, μ (D t).nextState)) ^ 2)
        (2 * tdErrorSample Ω Qbar μ α (D t) *
          evalSGMMDirectionalDeriv Ω Λ (D t).state (D t).action) 0 := by
    intro t
    have hbase :
        HasDerivAt
          (fun τ : ℝ ↦
            ambientEvalSGMM (Ω.toAmbient + τ • SGMMTangent.toProdLinearEquiv Ds K J A Λ)
              (D t).state (D t).action - (D t).reward -
              α * Qbar ((D t).nextState, μ (D t).nextState))
          (evalSGMMDirectionalDeriv Ω Λ (D t).state (D t).action) 0 :=
      ((hasDerivAt_ambientEvalSGMM_line Ω Λ (D t).state (D t).action).sub_const _).sub_const _
    have hpow := hbase.fun_pow 2
    have h0 :
        ambientEvalSGMM (Ω.toAmbient + (0 : ℝ) • SGMMTangent.toProdLinearEquiv Ds K J A Λ)
          (D t).state (D t).action - (D t).reward -
          α * Qbar ((D t).nextState, μ (D t).nextState) =
        tdErrorSample Ω Qbar μ α (D t) := by
      rw [zero_smul, add_zero, ambientEvalSGMM_toAmbient, tdErrorSample_def]
    simpa only [h0, Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_assoc] using hpow
  have hloss :
      HasDerivAt
        (fun τ : ℝ ↦
          (1 / (T : ℝ)) * ∑ t : Fin T,
            (ambientEvalSGMM (Ω.toAmbient + τ • SGMMTangent.toProdLinearEquiv Ds K J A Λ)
              (D t).state (D t).action - (D t).reward -
              α * Qbar ((D t).nextState, μ (D t).nextState)) ^ 2)
        ((1 / (T : ℝ)) * ∑ t : Fin T,
          2 * tdErrorSample Ω Qbar μ α (D t) *
            evalSGMMDirectionalDeriv Ω Λ (D t).state (D t).action) 0 := by
    exact (hasDerivAt_finset_sum_fun Finset.univ _ _ fun t _ ↦ hsample t).const_mul
      (1 / (T : ℝ))
  have hfun :
      (fun t : ℝ ↦
        ambientEmpiricalParamLoss
          (Ω.toAmbient + t • SGMMTangent.toProdLinearEquiv Ds K J A Λ) Qbar μ α D) =
      fun τ : ℝ ↦
        (1 / (T : ℝ)) * ∑ t : Fin T,
          (ambientEvalSGMM (Ω.toAmbient + τ • SGMMTangent.toProdLinearEquiv Ds K J A Λ)
            (D t).state (D t).action - (D t).reward -
            α * Qbar ((D t).nextState, μ (D t).nextState)) ^ 2 := by
    ext τ
    rw [ambientEmpiricalParamLoss_def]
  rw [hfun, inner_gradEmpiricalLoss_eq]
  exact hloss

/-- Exact directional derivative of the smooth Hadamard weight regularizer $\mathscr{R}$ along
any tangent direction $\boldsymbol{\Lambda} \in T_{\boldsymbol{\Omega}}\mathfrak{M}_K$:
$\left.\frac{d}{dt}\right|_{t=0} \mathscr{R}(\boldsymbol{\Omega} + t\boldsymbol{\Lambda}) =
\langle \mathrm{grad}\,\mathscr{R}(\boldsymbol{\Omega}) \mid \boldsymbol{\Lambda}
\rangle_{\boldsymbol{\Omega}}$. -/
theorem hasDerivAt_ambientHadamardRegularizer {Ds K J : ℕ} {A : Type*} [Fintype A]
    (ρ : ℝ) (Ω : SGMMParams Ds K J A) (Λ : SGMMTangent Ds K J A) :
    HasDerivAt
      (fun t : ℝ ↦
        ambientHadamardRegularizer ρ
          (Ω.toAmbient + t • SGMMTangent.toProdLinearEquiv Ds K J A Λ))
      (affineInvariantSGMMInner Ω (gradRegularizer ρ Ω) Λ) 0 := by
  have ha : ∀ (j : Fin J) (k : Fin K) (a : A),
      HasDerivAt (fun t : ℝ ↦ (Ω.upsilon j k a + t * Λ.dUpsilon j k a) ^ 2)
        ((2 : ℝ) * Ω.upsilon j k a * Λ.dUpsilon j k a) 0 := by
    intro j k a
    have hlin : HasDerivAt (fun t : ℝ ↦ Ω.upsilon j k a + t * Λ.dUpsilon j k a)
        (Λ.dUpsilon j k a) 0 := by
      simpa only [id_eq, one_mul] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (Λ.dUpsilon j k a)).const_add (Ω.upsilon j k a)
    simpa [mul_assoc] using hlin.fun_pow 2
  have hreg :
      HasDerivAt
        (fun t : ℝ ↦
          ρ * ∑ j : Fin J, ∑ k : Fin K, ∑ a : A, (Ω.upsilon j k a + t * Λ.dUpsilon j k a) ^ 2)
        (ρ * ∑ j : Fin J, ∑ k : Fin K, ∑ a : A,
          (2 : ℝ) * Ω.upsilon j k a * Λ.dUpsilon j k a) 0 := by
    exact (hasDerivAt_finset_sum_fun Finset.univ _ _ fun j _ ↦
      hasDerivAt_finset_sum_fun Finset.univ _ _ fun k _ ↦
        hasDerivAt_finset_sum_fun Finset.univ _ _ fun a _ ↦ ha j k a).const_mul ρ
  have hfun :
      (fun t : ℝ ↦
        ambientHadamardRegularizer ρ
          (Ω.toAmbient + t • SGMMTangent.toProdLinearEquiv Ds K J A Λ)) =
      fun t : ℝ ↦
        ρ * ∑ j : Fin J, ∑ k : Fin K, ∑ a : A, (Ω.upsilon j k a + t * Λ.dUpsilon j k a) ^ 2 := by
    ext t
    rw [ambientHadamardRegularizer_def, SGMMParams.toAmbient_def,
      SGMMTangent.toProdLinearEquiv_apply]
    simp only [frobeniusNormSq_def]
    rfl
  have hinner :
      affineInvariantSGMMInner Ω (gradRegularizer ρ Ω) Λ =
      ρ * ∑ j : Fin J, ∑ k : Fin K, ∑ a : A, (2 : ℝ) * Ω.upsilon j k a * Λ.dUpsilon j k a := by
    rw [affineInvariantSGMMInner_def]
    simp only [gradRegularizer_dUpsilon, gradRegularizer_dMeans, gradRegularizer_dCovs,
      weightInner_def, meanInner_def, affineInvariantCovInner_def, Pi.zero_apply, PiLp.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, Matrix.smul_apply, smul_eq_mul,
      ZeroMemClass.coe_zero, Matrix.mul_zero, Matrix.trace_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hfun, hinner]
  exact hreg

/-- Exact directional derivative of the regularized objective $\mathscr{L}_\mu = L_\mu +
\mathscr{R}$ along any tangent direction $\boldsymbol{\Lambda} \in
T_{\boldsymbol{\Omega}}\mathfrak{M}_K$:
$\left.\frac{d}{dt}\right|_{t=0} \mathscr{L}_\mu(\boldsymbol{\Omega} + t\boldsymbol{\Lambda};
\overline{Q}, \mathcal{D}) = \langle \mathrm{grad}\,\mathscr{L}_\mu(\boldsymbol{\Omega};
\overline{Q}, \mathcal{D}) \mid \boldsymbol{\Lambda} \rangle_{\boldsymbol{\Omega}}$. -/
theorem hasDerivAt_ambientRegularizedParamLoss {Ds K J T : ℕ} {A : Type*} [Fintype A]
    [DecidableEq A] (ρ : ℝ) (Ω : SGMMParams Ds K J A) (Qbar : StateVec Ds × A → ℝ)
    (μ : Policy (StateVec Ds) A) (α : ℝ) (D : Fin T → ExperienceTuple Ds A)
    (Λ : SGMMTangent Ds K J A) :
    HasDerivAt
      (fun t : ℝ ↦
        ambientRegularizedParamLoss ρ
          (Ω.toAmbient + t • SGMMTangent.toProdLinearEquiv Ds K J A Λ) Qbar μ α D)
      (affineInvariantSGMMInner Ω (gradRegularizedLoss ρ Ω Qbar μ α D) Λ) 0 := by
  have hfun :
      (fun t : ℝ ↦
        ambientRegularizedParamLoss ρ
          (Ω.toAmbient + t • SGMMTangent.toProdLinearEquiv Ds K J A Λ) Qbar μ α D) =
      fun t : ℝ ↦
        ambientEmpiricalParamLoss
          (Ω.toAmbient + t • SGMMTangent.toProdLinearEquiv Ds K J A Λ) Qbar μ α D +
        ambientHadamardRegularizer ρ
          (Ω.toAmbient + t • SGMMTangent.toProdLinearEquiv Ds K J A Λ) :=
    funext fun t ↦ ambientRegularizedParamLoss_def ρ _ Qbar μ α D
  have hinner :
      affineInvariantSGMMInner Ω (gradRegularizedLoss ρ Ω Qbar μ α D) Λ =
      affineInvariantSGMMInner Ω (gradEmpiricalLoss Ω Qbar μ α D) Λ +
        affineInvariantSGMMInner Ω (gradRegularizer ρ Ω) Λ := by
    rw [gradRegularizedLoss_eq_add, affineInvariantSGMMInner_add_left]
  rw [hfun, hinner]
  exact (hasDerivAt_ambientEmpiricalParamLoss Ω Qbar μ α D Λ).add
    (hasDerivAt_ambientHadamardRegularizer ρ Ω Λ)

/-! ### Riesz Uniqueness of Riemannian Gradients -/

/-- Riesz uniqueness of $\mathrm{grad}\,L_\mu(\boldsymbol{\Omega}; \overline{Q}, \mathcal{D})$:
any tangent vector $\boldsymbol{G} \in T_{\boldsymbol{\Omega}}\mathfrak{M}_K$ representing the
directional derivative of $L_\mu$ at $\boldsymbol{\Omega}$ under the affine-invariant metric
coincides with `gradEmpiricalLoss Ω Qbar μ α D`. -/
theorem eq_gradEmpiricalLoss_of_hasDerivAt {Ds K J T : ℕ} {A : Type*} [Fintype A]
    [DecidableEq A] (Ω : SGMMParams Ds K J A) (Qbar : StateVec Ds × A → ℝ)
    (μ : Policy (StateVec Ds) A) (α : ℝ) (D : Fin T → ExperienceTuple Ds A)
    {G : SGMMTangent Ds K J A}
    (hG : ∀ Λ : SGMMTangent Ds K J A,
      HasDerivAt
        (fun t : ℝ ↦
          ambientEmpiricalParamLoss
            (Ω.toAmbient + t • SGMMTangent.toProdLinearEquiv Ds K J A Λ) Qbar μ α D)
        (affineInvariantSGMMInner Ω G Λ) 0) :
    G = gradEmpiricalLoss Ω Qbar μ α D :=
  (canonicalSGMMRiemannianStructure Ds K J A).eq_of_inner_eq Ω fun Λ ↦ by
    simp only [canonicalSGMMRiemannianStructure_inner]
    exact (hG Λ).unique (hasDerivAt_ambientEmpiricalParamLoss Ω Qbar μ α D Λ)

/-- Riesz uniqueness of $\mathrm{grad}\,\mathscr{R}(\boldsymbol{\Omega})$: any tangent vector
$\boldsymbol{G} \in T_{\boldsymbol{\Omega}}\mathfrak{M}_K$ representing the directional
derivative of $\mathscr{R}$ at $\boldsymbol{\Omega}$ under the affine-invariant metric coincides
with `gradRegularizer ρ Ω`. -/
theorem eq_gradRegularizer_of_hasDerivAt {Ds K J : ℕ} {A : Type*} [Fintype A]
    (ρ : ℝ) (Ω : SGMMParams Ds K J A) {G : SGMMTangent Ds K J A}
    (hG : ∀ Λ : SGMMTangent Ds K J A,
      HasDerivAt
        (fun t : ℝ ↦
          ambientHadamardRegularizer ρ
            (Ω.toAmbient + t • SGMMTangent.toProdLinearEquiv Ds K J A Λ))
        (affineInvariantSGMMInner Ω G Λ) 0) :
    G = gradRegularizer ρ Ω :=
  (canonicalSGMMRiemannianStructure Ds K J A).eq_of_inner_eq Ω fun Λ ↦ by
    simp only [canonicalSGMMRiemannianStructure_inner]
    exact (hG Λ).unique (hasDerivAt_ambientHadamardRegularizer ρ Ω Λ)

/-- Riesz uniqueness of $\mathrm{grad}\,\mathscr{L}_\mu(\boldsymbol{\Omega}; \overline{Q},
\mathcal{D})$: any tangent vector $\boldsymbol{G} \in T_{\boldsymbol{\Omega}}\mathfrak{M}_K$
representing the directional derivative of $\mathscr{L}_\mu$ at $\boldsymbol{\Omega}$ under the
affine-invariant metric coincides with `gradRegularizedLoss ρ Ω Qbar μ α D`. -/
theorem eq_gradRegularizedLoss_of_hasDerivAt {Ds K J T : ℕ} {A : Type*} [Fintype A]
    [DecidableEq A] (ρ : ℝ) (Ω : SGMMParams Ds K J A) (Qbar : StateVec Ds × A → ℝ)
    (μ : Policy (StateVec Ds) A) (α : ℝ) (D : Fin T → ExperienceTuple Ds A)
    {G : SGMMTangent Ds K J A}
    (hG : ∀ Λ : SGMMTangent Ds K J A,
      HasDerivAt
        (fun t : ℝ ↦
          ambientRegularizedParamLoss ρ
            (Ω.toAmbient + t • SGMMTangent.toProdLinearEquiv Ds K J A Λ) Qbar μ α D)
        (affineInvariantSGMMInner Ω G Λ) 0) :
    G = gradRegularizedLoss ρ Ω Qbar μ α D :=
  (canonicalSGMMRiemannianStructure Ds K J A).eq_of_inner_eq Ω fun Λ ↦ by
    simp only [canonicalSGMMRiemannianStructure_inner]
    exact (hG Λ).unique (hasDerivAt_ambientRegularizedParamLoss ρ Ω Qbar μ α D Λ)

/-! ### Retraction Taylor Identity and Descent-Direction Nonpositivity -/

/-- Exact quadratic Taylor identity for the Hadamard regularizer under `canonicalSGMMRetraction`:
$\mathscr{R}(R_{\boldsymbol{\Omega}}(\boldsymbol{\Lambda})) - \mathscr{R}(\boldsymbol{\Omega}) =
\langle \mathrm{grad}\,\mathscr{R}(\boldsymbol{\Omega}) \mid \boldsymbol{\Lambda}
\rangle_{\boldsymbol{\Omega}} + \rho \sum_{j=1}^J \|\boldsymbol{\Theta}_j\|_{\mathrm{F}}^2$.
-/
theorem hadamardRegularizer_retraction_sub {Ds K J : ℕ} {A : Type*} [Fintype A]
    (ρ : ℝ) (Ω : SGMMParams Ds K J A) (Λ : SGMMTangent Ds K J A) :
    hadamardRegularizer ρ (canonicalSGMMRetraction Ω Λ) - hadamardRegularizer ρ Ω =
      affineInvariantSGMMInner Ω (gradRegularizer ρ Ω) Λ +
        ρ * ∑ j : Fin J, frobeniusNormSq (Λ.dUpsilon j) := by
  rw [hadamardRegularizer_def, hadamardRegularizer_def, affineInvariantSGMMInner_def]
  simp only [canonicalSGMMRetraction_upsilon, Pi.add_apply, frobeniusNormSq_def,
    gradRegularizer_dUpsilon, gradRegularizer_dMeans, gradRegularizer_dCovs, weightInner_def,
    meanInner_def, affineInvariantCovInner_def, Pi.zero_apply, PiLp.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    ZeroMemClass.coe_zero, Matrix.mul_zero, Matrix.trace_zero]
  simp only [← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun a _ ↦ by ring

/-- Nonpositivity of the Riemannian directional derivative along the negative gradient step
$-\eta\,\mathrm{grad}\,\mathscr{L}_\mu(\boldsymbol{\Omega}; \overline{Q}, \mathcal{D})$ for
any learning rate $\eta \ge 0$. -/
theorem affineInvariantSGMMInner_gradRegularizedLoss_neg_smul_nonpos {Ds K J T : ℕ} {A : Type*}
    [Fintype A] [DecidableEq A] (ρ : ℝ) (Ω : SGMMParams Ds K J A)
    (Qbar : StateVec Ds × A → ℝ) (μ : Policy (StateVec Ds) A) (α : ℝ)
    (D : Fin T → ExperienceTuple Ds A) {η : ℝ} (hη : 0 ≤ η) :
    affineInvariantSGMMInner Ω (gradRegularizedLoss ρ Ω Qbar μ α D)
      ((-η) • gradRegularizedLoss ρ Ω Qbar μ α D) ≤ 0 := by
  let G := gradRegularizedLoss ρ Ω Qbar μ α D
  change affineInvariantSGMMInner Ω G ((-η) • G) ≤ 0
  rw [← canonicalSGMMRiemannianStructure_inner Ds K J A,
    (canonicalSGMMRiemannianStructure Ds K J A).inner_smul_right,
    canonicalSGMMRiemannianStructure_inner]
  have hnonneg : 0 ≤ affineInvariantSGMMInner Ω G G := affineInvariantSGMMInner_self_nonneg Ω G
  nlinarith

end Papers.arxiv_2509_14585
