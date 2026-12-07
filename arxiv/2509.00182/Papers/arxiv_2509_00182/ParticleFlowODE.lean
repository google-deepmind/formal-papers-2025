module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe D. Hanebeck, "Newton-Flow Particle
   Filters based on Generalized Cramér Distance", arXiv:2509.00182 (v2),
   https://arxiv.org/abs/2509.00182. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2509_00182.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Papers.arxiv_2509_00182.CramerCalculus

/-!
# Iterative and Recursive Particle Flow ODEs

Formalization of Section 5 of Uwe D. Hanebeck, *Newton-Flow Particle Filters based on Generalized
Cramér Distance* (`arXiv:2509.00182v2`, `DistanceMeasure.tex` and `NewtonFlow.tex`):

- **Subsection 5.1**: Progressive reference likelihood normalization (`totalLikelihood`,
  `flowRefWeight`), relation to uniform-prior Bayesian posterior weights, and initial optimality
  at `γ = 0` (`generalizedCramerDist_initial_eq_zero`, `cramerGradBlock_initial_eq_zero`).
- **Subsection 5.2**: Time derivative of the generalized Cramér distance gradient (`iterFlowJBlock`,
  `hasDerivAt_cramerGradBlock_gamma`, `hasDerivAt_flowRefWeight`) and the implicit and explicit
  iterative particle flow ODEs (`IsIterativeParticleFlowODE`).
- **Subsection 5.3**: Instantaneous effective likelihood reset (`recFlowWeightDeriv`,
  `hasDerivAt_effectiveRefWeight_self`), specializations to generalized power and Gaussian
  progressive likelihoods, simplified recursive gradient time derivative (`recFlowJBlock`) and
  Hessian (`recHessDiagBlock`, `recHessBlock`, `recHessMatrix`), and equivalence between the
  recursive particle flow ODE (`IsRecursiveParticleFlowODE`) and the iterative particle flow ODE
  under continuous reference replacement.
-/

namespace Papers.arxiv_2509_00182

open scoped BigOperators InnerProductSpace

public section

/-! ### Subsection 5.1: Adaptation of General Distance Measure to Particle Flow -/

/-- Total progressive likelihood `F_L(x̃, γ) = ∑_{i=1}^L f_L(x̃_i, γ)` across the reference
particle locations (`DistanceMeasure.tex`, Eq. `Eq_totalLikelihood`). -/
@[expose] noncomputable def totalLikelihood {N L : ℕ}
    (f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x_tilde : Fin L → EuclideanSpace ℝ (Fin N)) (γ : ℝ) : ℝ :=
  ∑ i : Fin L, f_L_prog (x_tilde i) γ

theorem totalLikelihood_def {N L : ℕ}
    (f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x_tilde : Fin L → EuclideanSpace ℝ (Fin N)) (γ : ℝ) :
    totalLikelihood f_L_prog x_tilde γ = ∑ i : Fin L, f_L_prog (x_tilde i) γ := rfl

/-- Normalized reference particle weight `w̃_i(γ) = f_L(x̃_i, γ) / F_L(x̃, γ)` induced by the
progressive likelihood (`DistanceMeasure.tex`, Eq. `Eq_normalizedWeightfromLikelihood`). -/
@[expose] noncomputable def flowRefWeight {N L : ℕ}
    (f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x_tilde : Fin L → EuclideanSpace ℝ (Fin N)) (γ : ℝ) (i : Fin L) : ℝ :=
  f_L_prog (x_tilde i) γ / totalLikelihood f_L_prog x_tilde γ

@[simp]
theorem flowRefWeight_apply {N L : ℕ}
    (f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x_tilde : Fin L → EuclideanSpace ℝ (Fin N)) (γ : ℝ) (i : Fin L) :
    flowRefWeight f_L_prog x_tilde γ i =
      f_L_prog (x_tilde i) γ / totalLikelihood f_L_prog x_tilde γ := rfl

/-- For a prior Dirac mixture with uniform weights `1 / L`, `flowRefWeight` coincides with the
normalized one-shot posterior weight `normPosteriorWeight` at progressive likelihood
`f_L(·, γ)`
(`DistanceMeasure.tex`, Eqs. `Eq_normalizedWeightfromLikelihood`–`Eq_totalLikelihood`). -/
theorem flowRefWeight_eq_normPosteriorWeight {N L : ℕ}
    (f_p : DiracMixture N L) (f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (hunif : ∀ i, f_p.weights i = 1 / (L : ℝ)) (hL : (L : ℝ) ≠ 0)
    (γ : ℝ) (i : Fin L) :
    flowRefWeight f_L_prog f_p.locations γ i =
      normPosteriorWeight f_p (fun x => f_L_prog x γ) i := by
  rw [flowRefWeight_apply, totalLikelihood_def,
    normPosteriorWeight_of_uniform f_p (fun x => f_L_prog x γ) hunif hL i]

/-- Positivity of the total progressive likelihood when every particle likelihood is positive. -/
theorem totalLikelihood_pos {N L : ℕ} [Nonempty (Fin L)]
    {f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {x_tilde : Fin L → EuclideanSpace ℝ (Fin N)} {γ : ℝ}
    (hpos : ∀ i, 0 < f_L_prog (x_tilde i) γ) :
    0 < totalLikelihood f_L_prog x_tilde γ :=
  Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty

/-- Positivity of every normalized reference particle weight `w̃_i(γ) > 0` when all particle
likelihoods are strictly positive. -/
theorem flowRefWeight_pos {N L : ℕ} [Nonempty (Fin L)]
    {f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {x_tilde : Fin L → EuclideanSpace ℝ (Fin N)} {γ : ℝ}
    (hpos : ∀ i, 0 < f_L_prog (x_tilde i) γ) (i : Fin L) :
    0 < flowRefWeight f_L_prog x_tilde γ i :=
  div_pos (hpos i) (totalLikelihood_pos hpos)

/-- Normalization `∑_{i=1}^L w̃_i(γ) = 1` of the progressive reference weights whenever the total
likelihood is nonzero. -/
theorem sum_flowRefWeight_eq_one {N L : ℕ}
    {f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {x_tilde : Fin L → EuclideanSpace ℝ (Fin N)} {γ : ℝ}
    (hF : totalLikelihood f_L_prog x_tilde γ ≠ 0) :
    ∑ i : Fin L, flowRefWeight f_L_prog x_tilde γ i = 1 := by
  simp only [flowRefWeight_apply, ← Finset.sum_div, ← totalLikelihood_def]
  exact div_self hF

/-- At `γ = 0`, where `f_L(x, 0) = 1`, the reference weights equal the uniform weights `1 / L`
(`DistanceMeasure.tex`, line 117). -/
theorem flowRefWeight_zero {N L : ℕ}
    {f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (h0 : ∀ x, f_L_prog x 0 = 1)
    (x_tilde : Fin L → EuclideanSpace ℝ (Fin N)) (i : Fin L) :
    flowRefWeight f_L_prog x_tilde 0 i = 1 / (L : ℝ) := by
  simp only [flowRefWeight_apply, totalLikelihood_def, h0, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Initial optimality of the generalized Cramér distance at `γ = 0`: when `f_L(x, 0) = 1`,
`w_i = 1 / L`, and `x_init = x_tilde`, the distance is zero (`DistanceMeasure.tex`, line 117). -/
theorem generalizedCramerDist_initial_eq_zero {N L : ℕ} (K d_min : ℝ)
    {f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (h0 : ∀ x, f_L_prog x 0 = 1)
    (x_tilde x_init : Fin L → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (hw : ∀ i, w i = 1 / (L : ℝ))
    (hx : x_init = x_tilde) :
    generalizedCramerDist K d_min (flowRefWeight f_L_prog x_tilde 0) x_tilde w x_init = 0 := by
  have hw_eq : flowRefWeight f_L_prog x_tilde 0 = w := by
    ext i
    rw [flowRefWeight_zero h0, hw]
  rw [hw_eq, hx, generalizedCramerDist_self]

/-- Initial stationarity of every gradient block `G_k` at `γ = 0`: when `f_L(x, 0) = 1`,
`w_i = 1 / L`, and `x_init = x_tilde`, `G_k = 0` for all `k` (`DistanceMeasure.tex`, line 117). -/
theorem cramerGradBlock_initial_eq_zero {N L : ℕ} (K d_min : ℝ)
    {f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (h0 : ∀ x, f_L_prog x 0 = 1)
    (x_tilde x_init : Fin L → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (hw : ∀ i, w i = 1 / (L : ℝ))
    (hx : x_init = x_tilde) (k : Fin L) :
    cramerGradBlock K d_min (flowRefWeight f_L_prog x_tilde 0) x_tilde w x_init k = 0 := by
  have hw_eq : flowRefWeight f_L_prog x_tilde 0 = w := by
    ext i
    rw [flowRefWeight_zero h0, hw]
  rw [hw_eq, hx, cramerGradBlock_self]

/-! ### Subsection 5.2: ODE for Iterative Particle Flow -/

/-- For equal component counts `M = L`, the `k`-th gradient block `G_k` combines the two mean
sums into `∑_{i=1}^L (w_i x_i - w̃_i x̃_i)` (`DistanceMeasure.tex`, Eqs. (132)–(140)). -/
theorem cramerGradBlock_eq_sub {N L : ℕ} (K d_min : ℝ)
    (w_ref : Fin L → ℝ) (x_ref : Fin L → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (k : Fin L) :
    cramerGradBlock K d_min w_ref x_ref w x k =
      (4 * w k) •
          ((∑ i ∈ Finset.univ.erase k, w i • cramerKernelGrad d_min (x k - x i)) -
            (∑ i : Fin L, w_ref i • cramerKernelGrad d_min (x k - x_ref i))) +
        (2 * K * w k) • ∑ i : Fin L, (w i • x i - w_ref i • x_ref i) := by
  rw [cramerGradBlock_def, Finset.sum_sub_distrib]

/-- `k`-th block `J_k(γ) = ∂G_k(γ) / ∂γ` of the partial derivative of the gradient vector with
respect to artificial time `γ` in the iterative particle flow (`DistanceMeasure.tex`,
Eqs. (164)–(171)). -/
@[expose] noncomputable def iterFlowJBlock {N L : ℕ} (K d_min : ℝ)
    (x_tilde : Fin L → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (tildeW' : Fin L → ℝ) (k : Fin L) : EuclideanSpace ℝ (Fin N) :=
  -(w k) • ∑ i : Fin L,
    ((4 * tildeW' i) • cramerKernelGrad d_min (x k - x_tilde i) +
      (2 * K * tildeW' i) • x_tilde i)

theorem iterFlowJBlock_def {N L : ℕ} (K d_min : ℝ)
    (x_tilde : Fin L → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (tildeW' : Fin L → ℝ) (k : Fin L) :
    iterFlowJBlock K d_min x_tilde w x tildeW' k =
      -(w k) • ∑ i : Fin L,
        ((4 * tildeW' i) • cramerKernelGrad d_min (x k - x_tilde i) +
          (2 * K * tildeW' i) • x_tilde i) := rfl

/-- Partial derivative with respect to `γ` of the `k`-th gradient block `G_k` when the reference
weights `w̃_i(γ)` have derivatives `w̃'_i` (`DistanceMeasure.tex`, Eqs. (164)–(171)). -/
theorem hasDerivAt_cramerGradBlock_gamma {N L : ℕ} (K d_min : ℝ)
    (x_tilde : Fin L → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    {tildeW : ℝ → Fin L → ℝ} {tildeW' : Fin L → ℝ} {γ : ℝ}
    (htildeW : ∀ i, HasDerivAt (fun t => tildeW t i) (tildeW' i) γ)
    (k : Fin L) :
    HasDerivAt (fun t => cramerGradBlock K d_min (tildeW t) x_tilde w x k)
      (iterFlowJBlock K d_min x_tilde w x tildeW' k) γ := by
  have h1 :
      HasDerivAt
        (fun t => ∑ j : Fin L, tildeW t j • cramerKernelGrad d_min (x k - x_tilde j))
        (∑ j : Fin L, tildeW' j • cramerKernelGrad d_min (x k - x_tilde j)) γ := by
    convert HasDerivAt.sum fun j _ =>
      (htildeW j).smul_const (cramerKernelGrad d_min (x k - x_tilde j)) using 1
    ext t
    simp
  have h2 :
      HasDerivAt (fun t => ∑ j : Fin L, tildeW t j • x_tilde j)
        (∑ j : Fin L, tildeW' j • x_tilde j) γ := by
    convert HasDerivAt.sum fun j _ => (htildeW j).smul_const (x_tilde j) using 1
    ext t
    simp
  have h_tot :
      HasDerivAt
        (fun t =>
          (4 * w k) •
              ((∑ i ∈ Finset.univ.erase k, w i • cramerKernelGrad d_min (x k - x i)) -
                ∑ j : Fin L, tildeW t j • cramerKernelGrad d_min (x k - x_tilde j)) +
            (2 * K * w k) • ((∑ i : Fin L, w i • x i) - ∑ j : Fin L, tildeW t j • x_tilde j))
        ((4 * w k) • (0 - ∑ j : Fin L, tildeW' j • cramerKernelGrad d_min (x k - x_tilde j)) +
          (2 * K * w k) • (0 - ∑ j : Fin L, tildeW' j • x_tilde j)) γ :=
    (((hasDerivAt_const γ _).sub h1).const_smul (4 * w k)).add
      (((hasDerivAt_const γ _).sub h2).const_smul (2 * K * w k))
  convert h_tot using 1
  · ext t
    rw [cramerGradBlock_def]
  · rw [iterFlowJBlock_def]
    simp only [zero_sub, Finset.sum_add_distrib, Finset.smul_sum, smul_add, smul_neg, smul_smul]
    congr 1 <;>
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← neg_smul]
      congr 1
      ring

/-- Time derivative of the total progressive likelihood `Ḟ_L(x̃, γ) = ∑_{i=1}^L ḟ_L(x̃_i, γ)`
(`DistanceMeasure.tex`, Eq. (192)). -/
theorem hasDerivAt_totalLikelihood {N L : ℕ}
    {f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {x_tilde : Fin L → EuclideanSpace ℝ (Fin N)}
    {f_L_prog' : Fin L → ℝ} {γ : ℝ}
    (hf : ∀ i, HasDerivAt (f_L_prog (x_tilde i)) (f_L_prog' i) γ) :
    HasDerivAt (totalLikelihood f_L_prog x_tilde) (∑ i : Fin L, f_L_prog' i) γ := by
  convert HasDerivAt.sum fun i _ => hf i using 1
  ext t
  simp [totalLikelihood_def]

/-- Quotient-rule derivative of the normalized progressive reference weights `w̃_i(γ)`
(`DistanceMeasure.tex`, Eq. (185)). -/
theorem hasDerivAt_flowRefWeight {N L : ℕ}
    {f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {x_tilde : Fin L → EuclideanSpace ℝ (Fin N)}
    {f_L_prog' : Fin L → ℝ} {γ : ℝ}
    (hf : ∀ j, HasDerivAt (f_L_prog (x_tilde j)) (f_L_prog' j) γ)
    (hF : totalLikelihood f_L_prog x_tilde γ ≠ 0) (i : Fin L) :
    HasDerivAt (fun t => flowRefWeight f_L_prog x_tilde t i)
      ((f_L_prog' i * totalLikelihood f_L_prog x_tilde γ -
          f_L_prog (x_tilde i) γ * ∑ j : Fin L, f_L_prog' j) /
        totalLikelihood f_L_prog x_tilde γ ^ 2) γ :=
  (hf i).div (hasDerivAt_totalLikelihood hf) hF

/-- Concatenation `η = [x_1^T, ..., x_L^T]^T ∈ ℝ^{L × N}` of `L` particle vectors in `ℝ^N`
(`DistanceMeasure.tex`, Eq. (83)). -/
@[expose] noncomputable def packParticles {N L : ℕ}
    (x : Fin L → EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin L × Fin N) :=
  WithLp.toLp 2 fun p : Fin L × Fin N => x p.1 p.2

@[simp]
theorem packParticles_apply {N L : ℕ}
    (x : Fin L → EuclideanSpace ℝ (Fin N)) (p : Fin L × Fin N) :
    packParticles x p = x p.1 p.2 := rfl

/-- Extraction of the `k`-th `N`-dimensional particle vector `x_k` from a stacked state vector
`η ∈ ℝ^{L × N}`. -/
@[expose] noncomputable def unpackParticles {N L : ℕ}
    (η : EuclideanSpace ℝ (Fin L × Fin N)) (k : Fin L) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun n : Fin N => η (k, n)

@[simp]
theorem unpackParticles_apply {N L : ℕ}
    (η : EuclideanSpace ℝ (Fin L × Fin N)) (k : Fin L) (n : Fin N) :
    unpackParticles η k n = η (k, n) := rfl

@[simp]
theorem unpackParticles_packParticles {N L : ℕ}
    (x : Fin L → EuclideanSpace ℝ (Fin N)) (k : Fin L) :
    unpackParticles (packParticles x) k = x k := by ext n; rfl

@[simp]
theorem packParticles_unpackParticles {N L : ℕ}
    (η : EuclideanSpace ℝ (Fin L × Fin N)) :
    packParticles (unpackParticles η) = η := by ext ⟨k, n⟩; rfl

@[simp]
theorem packParticles_zero {N L : ℕ} :
    packParticles (0 : Fin L → EuclideanSpace ℝ (Fin N)) = 0 := by ext ⟨k, n⟩; rfl

@[simp]
theorem unpackParticles_zero {N L : ℕ} (k : Fin L) :
    unpackParticles (0 : EuclideanSpace ℝ (Fin L × Fin N)) k = 0 := by ext n; rfl

@[simp]
theorem packParticles_add {N L : ℕ}
    (x y : Fin L → EuclideanSpace ℝ (Fin N)) :
    packParticles (x + y) = packParticles x + packParticles y := by ext ⟨k, n⟩; rfl

@[simp]
theorem packParticles_eq_zero_iff {N L : ℕ}
    (x : Fin L → EuclideanSpace ℝ (Fin N)) :
    packParticles x = 0 ↔ ∀ k, x k = 0 := by
  constructor
  · intro h k
    simpa using congrArg (fun η => unpackParticles η k) h
  · intro h
    ext ⟨k, n⟩
    simp [h k]

/-- Action of the full `(L * N) × (L * N)` block Hessian matrix `cramerHessMatrix` on a stacked
velocity vector `packParticles v` equals the packed blockwise matrix-vector products. -/
theorem toEuclideanLin_cramerHessMatrix_packParticles {N L M : ℕ} (K d_min : ℝ)
    (w_ref : Fin M → ℝ) (x_ref : Fin M → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ) (x v : Fin L → EuclideanSpace ℝ (Fin N)) :
    Matrix.toEuclideanLin (cramerHessMatrix K d_min w_ref x_ref w x) (packParticles v) =
      packParticles fun k =>
        ∑ l : Fin L, Matrix.toEuclideanLin (cramerHessBlock K d_min w_ref x_ref w x k l) (v l) := by
  ext ⟨k, n⟩
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, cramerHessMatrix_apply,
    packParticles_apply, WithLp.ofLp_sum, Finset.sum_apply]
  rw [Fintype.sum_prod_type]

/-- Implicit ODE system `H(η(γ), γ) η̇(γ) + J(η(γ), γ) = 0` for the iterative particle flow
at artificial time `γ`, written blockwise for `k = 1, ..., L` (`NewtonFlow.tex`,
Eq. `Eq_ImplicitODE`; `DistanceMeasure.tex`, §5.2). -/
def IsIterativeParticleFlowODE {N L : ℕ} (K d_min : ℝ)
    (f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x_tilde : Fin L → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ)
    (x x' : ℝ → Fin L → EuclideanSpace ℝ (Fin N))
    (tildeW' : Fin L → ℝ) (γ : ℝ) : Prop :=
  ∀ k : Fin L,
    ∑ l : Fin L,
        Matrix.toEuclideanLin
          (cramerHessBlock K d_min (flowRefWeight f_L_prog x_tilde γ) x_tilde w (x γ) k l)
          (x' γ l) +
      iterFlowJBlock K d_min x_tilde w (x γ) tildeW' k = 0

@[simp]
theorem isIterativeParticleFlowODE_iff {N L : ℕ} (K d_min : ℝ)
    (f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x_tilde : Fin L → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ)
    (x x' : ℝ → Fin L → EuclideanSpace ℝ (Fin N))
    (tildeW' : Fin L → ℝ) (γ : ℝ) :
    IsIterativeParticleFlowODE K d_min f_L_prog x_tilde w x x' tildeW' γ ↔
      ∀ k : Fin L,
        ∑ l : Fin L,
            Matrix.toEuclideanLin
              (cramerHessBlock K d_min (flowRefWeight f_L_prog x_tilde γ) x_tilde w (x γ) k l)
              (x' γ l) +
          iterFlowJBlock K d_min x_tilde w (x γ) tildeW' k = 0 := Iff.rfl

/-- Equivalence between the blockwise iterative particle flow ODE and the stacked matrix equation
`H(η(γ), γ) η̇(γ) + J(η(γ), γ) = 0` on `EuclideanSpace ℝ (Fin L × Fin N)` (`NewtonFlow.tex`,
Eq. `Eq_ImplicitODE`). -/
theorem isIterativeParticleFlowODE_iff_matrix {N L : ℕ} (K d_min : ℝ)
    (f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x_tilde : Fin L → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ)
    (x x' : ℝ → Fin L → EuclideanSpace ℝ (Fin N))
    (tildeW' : Fin L → ℝ) (γ : ℝ) :
    IsIterativeParticleFlowODE K d_min f_L_prog x_tilde w x x' tildeW' γ ↔
      Matrix.toEuclideanLin
          (cramerHessMatrix K d_min (flowRefWeight f_L_prog x_tilde γ) x_tilde w (x γ))
          (packParticles (x' γ)) +
        packParticles (iterFlowJBlock K d_min x_tilde w (x γ) tildeW') = 0 := by
  rw [isIterativeParticleFlowODE_iff, ← packParticles_eq_zero_iff]
  change (packParticles (_ + _)) = 0 ↔ _
  rw [packParticles_add, toEuclideanLin_cramerHessMatrix_packParticles]

private theorem toEuclideanLin_add_eq_zero_iff_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : IsUnit H.det) (u w : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanLin H u + w = 0 ↔ u = -Matrix.toEuclideanLin H⁻¹ w := by
  constructor
  · intro h
    have hu : Matrix.toEuclideanLin H u = -w := eq_neg_of_add_eq_zero_left h
    calc
      u = Matrix.toEuclideanLin (1 : Matrix ι ι ℝ) u := by simp [Matrix.toLpLin_one]
      _ = Matrix.toEuclideanLin (H⁻¹ * H) u := by rw [Matrix.nonsing_inv_mul H hH]
      _ = Matrix.toEuclideanLin H⁻¹ (Matrix.toEuclideanLin H u) := by
          rw [Matrix.toLpLin_mul_same (p := 2), LinearMap.comp_apply]
      _ = Matrix.toEuclideanLin H⁻¹ (-w) := by rw [hu]
      _ = -Matrix.toEuclideanLin H⁻¹ w := map_neg _ _
  · intro h
    rw [h]
    calc
      Matrix.toEuclideanLin H (-Matrix.toEuclideanLin H⁻¹ w) + w =
          -(Matrix.toEuclideanLin H (Matrix.toEuclideanLin H⁻¹ w)) + w := by rw [map_neg]
      _ = -(Matrix.toEuclideanLin (H * H⁻¹) w) + w := by
          rw [Matrix.toLpLin_mul_same (p := 2), LinearMap.comp_apply]
      _ = -(Matrix.toEuclideanLin (1 : Matrix ι ι ℝ) w) + w := by rw [Matrix.mul_nonsing_inv H hH]
      _ = -w + w := by simp [Matrix.toLpLin_one]
      _ = 0 := neg_add_cancel w

/-- Explicit inverted form `η̇(γ) = -H⁻¹(η(γ), γ) J(η(γ), γ)` of the iterative particle flow ODE
when the Hessian matrix `H` is nonsingular (`NewtonFlow.tex`, Eq. `Eq_ExplicitODE`). -/
theorem isIterativeParticleFlowODE_iff_explicit {N L : ℕ} (K d_min : ℝ)
    (f_L_prog : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x_tilde : Fin L → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ)
    (x x' : ℝ → Fin L → EuclideanSpace ℝ (Fin N))
    (tildeW' : Fin L → ℝ) (γ : ℝ)
    (hH : IsUnit
      (cramerHessMatrix K d_min (flowRefWeight f_L_prog x_tilde γ) x_tilde w (x γ)).det) :
    IsIterativeParticleFlowODE K d_min f_L_prog x_tilde w x x' tildeW' γ ↔
      packParticles (x' γ) =
        -Matrix.toEuclideanLin
          (cramerHessMatrix K d_min (flowRefWeight f_L_prog x_tilde γ) x_tilde w (x γ))⁻¹
          (packParticles (iterFlowJBlock K d_min x_tilde w (x γ) tildeW')) := by
  rw [isIterativeParticleFlowODE_iff_matrix]
  exact toEuclideanLin_add_eq_zero_iff_inv _ hH _ _

/-! ### Subsection 5.3: ODE for Recursive Particle Flow -/

/-- Instantaneous weight derivative
`ẇ_i(γ) = (1 / L) * (ḟ_L(x_i, γ) / f_L(x_i, γ) - (1 / L) * ∑_{j=1}^L ḟ_L(x_j, γ) / f_L(x_j, γ))`
for the recursive particle flow (`DistanceMeasure.tex`, Eq. (223)). -/
@[expose] noncomputable def recFlowWeightDeriv {N L : ℕ}
    (f_L_prog f_L_prog' : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : Fin L → EuclideanSpace ℝ (Fin N)) (γ : ℝ) (i : Fin L) : ℝ :=
  (1 / (L : ℝ)) *
    (f_L_prog' (x i) γ / f_L_prog (x i) γ -
      (1 / (L : ℝ)) * ∑ j : Fin L, f_L_prog' (x j) γ / f_L_prog (x j) γ)

theorem recFlowWeightDeriv_def {N L : ℕ}
    (f_L_prog f_L_prog' : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : Fin L → EuclideanSpace ℝ (Fin N)) (γ : ℝ) (i : Fin L) :
    recFlowWeightDeriv f_L_prog f_L_prog' x γ i =
      (1 / (L : ℝ)) *
        (f_L_prog' (x i) γ / f_L_prog (x i) γ -
          (1 / (L : ℝ)) * ∑ j : Fin L, f_L_prog' (x j) γ / f_L_prog (x j) γ) := rfl

/-- Algebraic derivation of `recFlowWeightDeriv` (`DistanceMeasure.tex`, Eq. (223)) from the
quotient-rule derivative (`DistanceMeasure.tex`, Eq. (185)) at an instantaneous reference reset
where `f_eff(x_i, γ) = 1`, `F_eff = L`, and `ḟ_eff(x_i, γ) = ḟ_L(x_i, γ) / f_L(x_i, γ)`. -/
theorem recFlowWeightDeriv_of_effective_reset {N L : ℕ}
    (f_L_prog f_L_prog' : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : Fin L → EuclideanSpace ℝ (Fin N)) (γ : ℝ)
    {f_eff f_eff' : Fin L → ℝ} {F_eff : ℝ}
    (hL : (L : ℝ) ≠ 0)
    (hfeff : ∀ i, f_eff i = 1)
    (hFeff : F_eff = (L : ℝ))
    (hfeff' : ∀ i, f_eff' i = f_L_prog' (x i) γ / f_L_prog (x i) γ)
    (i : Fin L) :
    (f_eff' i * F_eff - f_eff i * ∑ j : Fin L, f_eff' j) / F_eff ^ 2 =
      recFlowWeightDeriv f_L_prog f_L_prog' x γ i := by
  simp only [recFlowWeightDeriv_def, hfeff, hFeff, hfeff']
  field_simp

/-- Analytic derivative of the normalized weight induced by the effective likelihood
`f_L^eff(z, t) = f_L(z, t) / f_L(z, γ_*)` (`NewtonFlow.tex`, Eq. (219)) evaluated at `t = γ_*`
equals `recFlowWeightDeriv` (`DistanceMeasure.tex`, Eq. (223)). -/
theorem hasDerivAt_effectiveRefWeight_self {N L : ℕ}
    (f_L_prog f_L_prog' : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : Fin L → EuclideanSpace ℝ (Fin N)) (γ_star : ℝ)
    (hL : (L : ℝ) ≠ 0)
    (hne : ∀ j, f_L_prog (x j) γ_star ≠ 0)
    (hf : ∀ j, HasDerivAt (f_L_prog (x j)) (f_L_prog' (x j) γ_star) γ_star)
    (i : Fin L) :
    HasDerivAt
      (fun t => flowRefWeight (fun z s => f_L_prog z s / f_L_prog z γ_star) x t i)
      (recFlowWeightDeriv f_L_prog f_L_prog' x γ_star i) γ_star := by
  let f_eff : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun z s => f_L_prog z s / f_L_prog z γ_star
  let f_eff' : Fin L → ℝ := fun j => f_L_prog' (x j) γ_star / f_L_prog (x j) γ_star
  have hfeff_deriv : ∀ j, HasDerivAt (f_eff (x j)) (f_eff' j) γ_star :=
    fun j => (hf j).div_const (f_L_prog (x j) γ_star)
  have hfeff_val : ∀ j, f_eff (x j) γ_star = 1 :=
    fun j => div_self (hne j)
  have hFeff_val : totalLikelihood f_eff x γ_star = (L : ℝ) := by
    simp only [totalLikelihood_def, hfeff_val, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hFeff_ne : totalLikelihood f_eff x γ_star ≠ 0 := by
    rw [hFeff_val]
    exact hL
  have h_quot := hasDerivAt_flowRefWeight hfeff_deriv hFeff_ne i
  have h_eq :
      (f_eff' i * totalLikelihood f_eff x γ_star -
          f_eff (x i) γ_star * ∑ j : Fin L, f_eff' j) /
        totalLikelihood f_eff x γ_star ^ 2 =
      recFlowWeightDeriv f_L_prog f_L_prog' x γ_star i :=
    recFlowWeightDeriv_of_effective_reset f_L_prog f_L_prog' x γ_star hL hfeff_val
      hFeff_val (fun _ => rfl) i
  rwa [h_eq] at h_quot

/-- The instantaneous recursive particle weight derivatives sum to zero: `∑_{i=1}^L ẇ_i(γ) = 0`,
preserving total probability mass. -/
theorem sum_recFlowWeightDeriv_eq_zero {N L : ℕ}
    (f_L_prog f_L_prog' : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x : Fin L → EuclideanSpace ℝ (Fin N)) (γ : ℝ)
    (hL : (L : ℝ) ≠ 0) :
    ∑ i : Fin L, recFlowWeightDeriv f_L_prog f_L_prog' x γ i = 0 := by
  simp only [recFlowWeightDeriv_def, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- Specialization of `recFlowWeightDeriv` to the generalized power progression
`f_L(x, γ) = f_L(x)^{g(γ)}` (`Homotopy.tex`, Eq. (64)). -/
theorem recFlowWeightDeriv_generalizedPower {N L : ℕ}
    (f_L : EuclideanSpace ℝ (Fin N) → ℝ) (g : ℝ → ℝ) (g' : ℝ)
    (x : Fin L → EuclideanSpace ℝ (Fin N)) (γ : ℝ)
    (hfL : ∀ j, 0 < f_L (x j)) (i : Fin L) :
    recFlowWeightDeriv (generalizedPowerLikelihood f_L g)
        (fun z t => Real.log (f_L z) * g' * generalizedPowerLikelihood f_L g z t) x γ i =
      (g' / (L : ℝ)) *
        (Real.log (f_L (x i)) - (1 / (L : ℝ)) * ∑ j : Fin L, Real.log (f_L (x j))) := by
  have h_ratio : ∀ j : Fin L,
      (Real.log (f_L (x j)) * g' * generalizedPowerLikelihood f_L g (x j) γ) /
        generalizedPowerLikelihood f_L g (x j) γ = Real.log (f_L (x j)) * g' := by
    intro j
    rw [generalizedPowerLikelihood_apply]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos (hfL j) (g γ))]
  simp only [recFlowWeightDeriv_def, h_ratio, ← Finset.sum_mul]
  ring

/-- Specialization of `recFlowWeightDeriv` to the additive Gaussian measurement likelihood
`gaussianProgressiveLikelihood h C_inv y` (`Homotopy.tex`, Eq. (91)). -/
theorem recFlowWeightDeriv_gaussian {N M L : ℕ}
    (h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (C_inv : Matrix (Fin M) (Fin M) ℝ)
    (y : EuclideanSpace ℝ (Fin M))
    (x : Fin L → EuclideanSpace ℝ (Fin N)) (γ : ℝ) (i : Fin L) :
    let r : Fin L → ℝ := fun j =>
      inner ℝ (y - h (x j)) (Matrix.toEuclideanLin C_inv (y - h (x j)))
    recFlowWeightDeriv (gaussianProgressiveLikelihood h C_inv y)
        (fun z t => -(1 / 2) * inner ℝ (y - h z) (Matrix.toEuclideanLin C_inv (y - h z)) *
          gaussianProgressiveLikelihood h C_inv y z t) x γ i =
      -(1 / (2 * (L : ℝ))) * (r i - (1 / (L : ℝ)) * ∑ j : Fin L, r j) := by
  intro r
  simp only [recFlowWeightDeriv_def, r]
  have h_ratio : ∀ j : Fin L,
      (-(1 / 2) * inner ℝ (y - h (x j)) (Matrix.toEuclideanLin C_inv (y - h (x j))) *
          gaussianProgressiveLikelihood h C_inv y (x j) γ) /
        gaussianProgressiveLikelihood h C_inv y (x j) γ =
        -(1 / 2) * inner ℝ (y - h (x j)) (Matrix.toEuclideanLin C_inv (y - h (x j))) := by
    intro j
    rw [gaussianProgressiveLikelihood_apply]
    exact mul_div_cancel_right₀ _ (Real.exp_ne_zero _)
  simp only [h_ratio, ← Finset.mul_sum]
  ring

/-- `k`-th block `J_k(γ)` of the partial derivative of the gradient with respect to artificial time
`γ` in the recursive particle flow (`DistanceMeasure.tex`, Eq. (210)). -/
@[expose] noncomputable def recFlowJBlock {N L : ℕ} (K d_min : ℝ)
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (w' : Fin L → ℝ) (k : Fin L) : EuclideanSpace ℝ (Fin N) :=
  -(w k) • ∑ i : Fin L,
    ((4 * w' i) • cramerKernelGrad d_min (x k - x i) + (2 * K * w' i) • x i)

theorem recFlowJBlock_def {N L : ℕ} (K d_min : ℝ)
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (w' : Fin L → ℝ) (k : Fin L) :
    recFlowJBlock K d_min w x w' k =
      -(w k) • ∑ i : Fin L,
        ((4 * w' i) • cramerKernelGrad d_min (x k - x i) + (2 * K * w' i) • x i) := rfl

/-- `recFlowJBlock` equals `iterFlowJBlock` evaluated at the instantaneous reference
`x_tilde = x`. -/
theorem recFlowJBlock_eq_iterFlowJBlock_self {N L : ℕ} (K d_min : ℝ)
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (w' : Fin L → ℝ) (k : Fin L) :
    recFlowJBlock K d_min w x w' k = iterFlowJBlock K d_min x w x w' k := rfl

/-- In `recFlowJBlock`, the diagonal summand `i = k` drops out because `𝒢(x_k - x_k) = 𝒢(0) = 0`. -/
theorem recFlowJBlock_erase_diag {N L : ℕ} (K d_min : ℝ)
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (w' : Fin L → ℝ) (k : Fin L) :
    recFlowJBlock K d_min w x w' k =
      -(w k) •
        ((∑ i ∈ Finset.univ.erase k, (4 * w' i) • cramerKernelGrad d_min (x k - x i)) +
          ∑ i : Fin L, (2 * K * w' i) • x i) := by
  rw [recFlowJBlock_def, Finset.sum_add_distrib]
  congr 2
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), sub_self,
    cramerKernelGrad_zero, smul_zero, zero_add]

/-- Simplified `k`-th diagonal Hessian block `H_{kk} = 2 w_k^2 (K - 2 log(d_min^2)) I_N` for the
recursive particle flow (`DistanceMeasure.tex`, Eq. (242)). -/
@[expose] noncomputable def recHessDiagBlock {N : ℕ} (K d_min w_k : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (2 * w_k ^ 2 * (K - 2 * Real.log (d_min ^ 2))) • (1 : Matrix (Fin N) (Fin N) ℝ)

theorem recHessDiagBlock_def {N : ℕ} (K d_min w_k : ℝ) :
    recHessDiagBlock K d_min w_k =
      (2 * w_k ^ 2 * (K - 2 * Real.log (d_min ^ 2))) • (1 : Matrix (Fin N) (Fin N) ℝ) := rfl

/-- When the reference particle set coincides with the current particle set
`(w_ref, x_ref) = (w, x)`, the `k`-th diagonal Hessian block simplifies to
`recHessDiagBlock K d_min (w k)` (`DistanceMeasure.tex`, Eq. (242)). -/
theorem cramerHessDiagBlock_self_eq_recHessDiagBlock {N L : ℕ} (K d_min : ℝ)
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) (k : Fin L) :
    cramerHessDiagBlock K d_min w x w x k = recHessDiagBlock K d_min (w k) := by
  rw [cramerHessDiagBlock_def, recHessDiagBlock_def]
  have hsum :
      ∑ j : Fin L, w j • cramerKernelHess d_min (x k - x j) =
        w k • cramerKernelHess d_min (0 : EuclideanSpace ℝ (Fin N)) +
          ∑ i ∈ Finset.univ.erase k, w i • cramerKernelHess d_min (x k - x i) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), sub_self]
  rw [hsum, sub_add_eq_sub_sub, sub_right_comm, sub_self, zero_sub, cramerKernelHess_zero,
    smul_neg, smul_smul, smul_smul, ← neg_smul, ← add_smul]
  congr 1; ring

/-- `(k, l)`-th `N × N` block of the recursive particle flow Hessian matrix
(`DistanceMeasure.tex`, Eqs. (242) and (252)). -/
@[expose] noncomputable def recHessBlock {N L : ℕ} (K d_min : ℝ)
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (k l : Fin L) : Matrix (Fin N) (Fin N) ℝ :=
  if k = l then recHessDiagBlock K d_min (w k)
  else cramerHessOffDiagBlock K d_min w x k l

@[simp]
theorem recHessBlock_self {N L : ℕ} (K d_min : ℝ)
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) (k : Fin L) :
    recHessBlock K d_min w x k k = recHessDiagBlock K d_min (w k) := by simp [recHessBlock]

@[simp]
theorem recHessBlock_of_ne {N L : ℕ} (K d_min : ℝ)
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    {k l : Fin L} (hkl : k ≠ l) :
    recHessBlock K d_min w x k l = cramerHessOffDiagBlock K d_min w x k l := by
  simp [recHessBlock, hkl]

/-- Full `(L * N) × (L * N)` block Hessian matrix `H` for the recursive particle flow
(`DistanceMeasure.tex`, Eqs. (242) and (252)). -/
@[expose] noncomputable def recHessMatrix {N L : ℕ} (K d_min : ℝ)
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin L × Fin N) (Fin L × Fin N) ℝ :=
  Matrix.of fun p q => recHessBlock K d_min w x p.1 q.1 p.2 q.2

@[simp]
theorem recHessMatrix_apply {N L : ℕ} (K d_min : ℝ)
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    (p q : Fin L × Fin N) :
    recHessMatrix K d_min w x p q = recHessBlock K d_min w x p.1 q.1 p.2 q.2 := rfl

/-- Blockwise coincidence `cramerHessBlock K d_min w x w x k l = recHessBlock K d_min w x k l`
when `(w_ref, x_ref) = (w, x)` (`DistanceMeasure.tex`, Eqs. (242) and (252)). -/
theorem cramerHessBlock_self_eq_recHessBlock {N L : ℕ} (K d_min : ℝ)
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) (k l : Fin L) :
    cramerHessBlock K d_min w x w x k l = recHessBlock K d_min w x k l := by
  by_cases hkl : k = l
  · subst hkl
    rw [cramerHessBlock_self, recHessBlock_self, cramerHessDiagBlock_self_eq_recHessDiagBlock]
  · rw [cramerHessBlock_of_ne K d_min w x w x hkl, recHessBlock_of_ne K d_min w x hkl]

/-- Full matrix identity `cramerHessMatrix K d_min w x w x = recHessMatrix K d_min w x` under
instantaneous reference replacement `(w_ref, x_ref) = (w, x)` (`DistanceMeasure.tex`,
Eqs. (242) and (252)). -/
theorem cramerHessMatrix_self_eq_recHessMatrix {N L : ℕ} (K d_min : ℝ)
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) :
    cramerHessMatrix K d_min w x w x = recHessMatrix K d_min w x := by
  ext ⟨k, m⟩ ⟨l, n⟩
  simp only [cramerHessMatrix_apply, recHessMatrix_apply, cramerHessBlock_self_eq_recHessBlock]

/-- Implicit ODE system `H_rec(η(γ)) η̇(γ) + J_rec(η(γ), γ) = 0` for the recursive particle flow
at artificial time `γ` (`DistanceMeasure.tex`, §5.3; `NewtonFlow.tex`, Eq. (237)). -/
def IsRecursiveParticleFlowODE {N L : ℕ} (K d_min : ℝ)
    (f_L_prog f_L_prog' : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (w : Fin L → ℝ)
    (x x' : ℝ → Fin L → EuclideanSpace ℝ (Fin N)) (γ : ℝ) : Prop :=
  ∀ k : Fin L,
    ∑ l : Fin L,
        Matrix.toEuclideanLin (recHessBlock K d_min w (x γ) k l) (x' γ l) +
      recFlowJBlock K d_min w (x γ) (recFlowWeightDeriv f_L_prog f_L_prog' (x γ) γ) k = 0

@[simp]
theorem isRecursiveParticleFlowODE_iff {N L : ℕ} (K d_min : ℝ)
    (f_L_prog f_L_prog' : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (w : Fin L → ℝ)
    (x x' : ℝ → Fin L → EuclideanSpace ℝ (Fin N)) (γ : ℝ) :
    IsRecursiveParticleFlowODE K d_min f_L_prog f_L_prog' w x x' γ ↔
      ∀ k : Fin L,
        ∑ l : Fin L,
            Matrix.toEuclideanLin (recHessBlock K d_min w (x γ) k l) (x' γ l) +
          recFlowJBlock K d_min w (x γ) (recFlowWeightDeriv f_L_prog f_L_prog' (x γ) γ) k = 0 :=
  Iff.rfl

/-- Equivalence between `IsRecursiveParticleFlowODE` and `IsIterativeParticleFlowODE` under the
instantaneous reference replacement `x_tilde = x γ`, `flowRefWeight ... = w`, and
`tildeW' = recFlowWeightDeriv ...` (`NewtonFlow.tex`, Eq. (237); `DistanceMeasure.tex`, §5.3). -/
theorem isRecursiveParticleFlowODE_iff_iterative {N L : ℕ} (K d_min : ℝ)
    (f_L_prog f_L_prog' : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (x_tilde : Fin L → EuclideanSpace ℝ (Fin N))
    (w : Fin L → ℝ)
    (x x' : ℝ → Fin L → EuclideanSpace ℝ (Fin N)) (γ : ℝ)
    (hx_ref : x_tilde = x γ)
    (hw_ref : flowRefWeight f_L_prog x_tilde γ = w) :
    IsRecursiveParticleFlowODE K d_min f_L_prog f_L_prog' w x x' γ ↔
      IsIterativeParticleFlowODE K d_min f_L_prog x_tilde w x x'
        (recFlowWeightDeriv f_L_prog f_L_prog' (x γ) γ) γ := by
  subst hx_ref
  simp only [isRecursiveParticleFlowODE_iff, isIterativeParticleFlowODE_iff, hw_ref,
    cramerHessBlock_self_eq_recHessBlock, recFlowJBlock_eq_iterFlowJBlock_self]

/-- Stacked matrix form `H_rec(η(γ)) η̇(γ) + J_rec(η(γ), γ) = 0` of the recursive particle flow
ODE on `EuclideanSpace ℝ (Fin L × Fin N)`. -/
theorem isRecursiveParticleFlowODE_iff_matrix {N L : ℕ} (K d_min : ℝ)
    (f_L_prog f_L_prog' : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (w : Fin L → ℝ)
    (x x' : ℝ → Fin L → EuclideanSpace ℝ (Fin N)) (γ : ℝ) :
    IsRecursiveParticleFlowODE K d_min f_L_prog f_L_prog' w x x' γ ↔
      Matrix.toEuclideanLin (recHessMatrix K d_min w (x γ)) (packParticles (x' γ)) +
        packParticles
          (recFlowJBlock K d_min w (x γ) (recFlowWeightDeriv f_L_prog f_L_prog' (x γ) γ)) = 0 := by
  rw [isRecursiveParticleFlowODE_iff, ← packParticles_eq_zero_iff]
  change (packParticles (_ + _)) = 0 ↔ _
  rw [packParticles_add]
  have hmul :
      (packParticles fun k =>
          ∑ l : Fin L, Matrix.toEuclideanLin (recHessBlock K d_min w (x γ) k l) (x' γ l)) =
        Matrix.toEuclideanLin (recHessMatrix K d_min w (x γ)) (packParticles (x' γ)) := by
    rw [← cramerHessMatrix_self_eq_recHessMatrix]
    ext ⟨k, n⟩
    simp only [toEuclideanLin_cramerHessMatrix_packParticles, packParticles_apply,
      cramerHessBlock_self_eq_recHessBlock]
  rw [hmul]

/-- Explicit inverted form `η̇(γ) = -H_rec⁻¹(η(γ)) J_rec(η(γ), γ)` of the recursive particle flow
ODE when `recHessMatrix` is nonsingular (`NewtonFlow.tex`, Eq. (237)). -/
theorem isRecursiveParticleFlowODE_iff_explicit {N L : ℕ} (K d_min : ℝ)
    (f_L_prog f_L_prog' : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (w : Fin L → ℝ)
    (x x' : ℝ → Fin L → EuclideanSpace ℝ (Fin N)) (γ : ℝ)
    (hH : IsUnit (recHessMatrix K d_min w (x γ)).det) :
    IsRecursiveParticleFlowODE K d_min f_L_prog f_L_prog' w x x' γ ↔
      packParticles (x' γ) =
        -Matrix.toEuclideanLin (recHessMatrix K d_min w (x γ))⁻¹
          (packParticles
            (recFlowJBlock K d_min w (x γ) (recFlowWeightDeriv f_L_prog f_L_prog' (x γ) γ))) := by
  rw [isRecursiveParticleFlowODE_iff_matrix]
  exact toEuclideanLin_add_eq_zero_iff_inv _ hH _ _

/-- Equal-weights specialization (`w_k = 1 / L`) of the recursive particle flow ODE, where the
common positive factor `1 / L` cancels across every particle equation (`DistanceMeasure.tex`,
line 80 & §5.3). -/
theorem isRecursiveParticleFlowODE_of_uniform {N L : ℕ} (K d_min : ℝ)
    (f_L_prog f_L_prog' : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (w : Fin L → ℝ) (hw : ∀ k, w k = 1 / (L : ℝ)) (hL : (L : ℝ) ≠ 0)
    (x x' : ℝ → Fin L → EuclideanSpace ℝ (Fin N)) (γ : ℝ) :
    IsRecursiveParticleFlowODE K d_min f_L_prog f_L_prog' w x x' γ ↔
      ∀ k : Fin L,
        ((2 / (L : ℝ)) * (K - 2 * Real.log (d_min ^ 2))) • x' γ k +
            ∑ l ∈ Finset.univ.erase k,
              (2 / (L : ℝ)) •
                Matrix.toEuclideanLin
                  (K • (1 : Matrix (Fin N) (Fin N) ℝ) -
                    2 • cramerKernelHess d_min (x γ k - x γ l))
                  (x' γ l) -
            ∑ i : Fin L,
              ((4 * recFlowWeightDeriv f_L_prog f_L_prog' (x γ) γ i) •
                  cramerKernelGrad d_min (x γ k - x γ i) +
                (2 * K * recFlowWeightDeriv f_L_prog f_L_prog' (x γ) γ i) • x γ i) = 0 := by
  rw [isRecursiveParticleFlowODE_iff]
  refine forall_congr' fun k => ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), recHessBlock_self,
    recHessDiagBlock_def, hw k, recFlowJBlock_def, hw k]
  have h_off :
      ∑ l ∈ Finset.univ.erase k,
          Matrix.toEuclideanLin (recHessBlock K d_min w (x γ) k l) (x' γ l) =
        (1 / (L : ℝ)) •
          ∑ l ∈ Finset.univ.erase k,
            (2 / (L : ℝ)) •
              Matrix.toEuclideanLin
                (K • (1 : Matrix (Fin N) (Fin N) ℝ) -
                  2 • cramerKernelHess d_min (x γ k - x γ l))
                (x' γ l) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hkl : k ≠ l := (Finset.ne_of_mem_erase hl).symm
    rw [recHessBlock_of_ne K d_min w (x γ) hkl, cramerHessOffDiagBlock_def, hw k, hw l,
      map_smul, LinearMap.smul_apply, smul_smul]
    congr 1; ring
  have h_diag :
      Matrix.toEuclideanLin
          ((2 * (1 / (L : ℝ)) ^ 2 * (K - 2 * Real.log (d_min ^ 2))) •
            (1 : Matrix (Fin N) (Fin N) ℝ)) (x' γ k) =
        (1 / (L : ℝ)) •
          (((2 / (L : ℝ)) * (K - 2 * Real.log (d_min ^ 2))) • x' γ k) := by
    rw [map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply, smul_smul]
    congr 1; ring
  rw [h_diag, h_off, neg_smul, ← sub_eq_add_neg, ← smul_add, ← smul_sub, smul_eq_zero]
  simp [hL]

end

end Papers.arxiv_2509_00182
