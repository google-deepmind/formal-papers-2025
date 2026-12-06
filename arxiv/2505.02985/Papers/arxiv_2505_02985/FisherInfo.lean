module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Partohaghighi, Roummel Marcia,
   YangQuan Chen, "More Optimal Fractional-Order Stochastic Gradient Descent for Non-Convex
   Optimization Problems", arXiv:2505.02985 (v1), https://arxiv.org/abs/2505.02985. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.StrongLaw

/-!
# Fisher Information, Empirical Fisher, and Normalized Fisher Matrices

Formalization of Section II-A from `arXiv:2505.02985v1` under standard Lean axioms.

## Source correspondence (`nonconvex-cdc25.tex`)

- Definition 1, Eq. (1): `logLikelihood`, `vecOuterProd`,
  `isHermitian_vecOuterProd`, `dotProduct_vecOuterProd_mulVec`, `posSemidef_vecOuterProd`,
  `trace_vecOuterProd`, `fisherInfoMatrix`, `isHermitian_fisherInfoMatrix`,
  `trace_fisherInfoMatrix`, `trace_fisherInfoMatrix_nonneg`, `dotProduct_fisherInfoMatrix_mulVec`,
  `posSemidef_fisherInfoMatrix`, `fisherInfoMatrix_eq_informationTheory_fisherMatrix`,
  `coordPartialDeriv`, `logLikelihoodScore`, `logLikelihoodHessian`, `logLikelihoodScore_eq_div`,
  `neg_logLikelihoodHessian_mul_eq`, `fisherInfo_eq_neg_hessian_integral`,
  `fisherInfoMatrix_withDensity_eq_neg_hessian`.
- Definition 2, Eq. (2): `empiricalFisherMatrix`,
  `isHermitian_empiricalFisherMatrix`, `posSemidef_empiricalFisherMatrix`,
  `trace_empiricalFisherMatrix`, `integral_empiricalFisherMatrix_eq_fisherInfoMatrix`,
  `tendsto_empiricalFisherMatrix_ae_fisherInfoMatrix`,
  `tendsto_empiricalFisherMatrix_ae_fisherInfoMatrix_matrix`.
- Definition 3, Eq. (3): `normalizedFisherMatrix`,
  `normalizedFisherMatrix_of_pos`, `normalizedFisherMatrix_of_nonpos`,
  `integral_trace_normalizedFisherMatrix_eq_dim`, `posSemidef_normalizedFisherMatrix`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_02985

open Filter Finset Function Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix ProbabilityTheory Topology

/-! ### Log-Likelihood and Score Outer Product -/

section OuterProdAndLogLikelihood

variable {Θ Ω : Type*}

/-- Log-likelihood $\ell_\vartheta(\omega) = \log p_\vartheta(\omega)$ of a statistical model
density $p : \Theta \to \Omega \to \mathbb{R}$. -/
@[nolint defsWithUnderscore]
def logLikelihood (p : Θ → Ω → ℝ) (ϑ : Θ) (ω : Ω) : ℝ :=
  Real.log (p ϑ ω)

/-- Definitional expansion of `logLikelihood`. -/
theorem logLikelihood_def (p : Θ → Ω → ℝ) (ϑ : Θ) (ω : Ω) :
    logLikelihood p ϑ ω = Real.log (p ϑ ω) := by rfl

/-- Rank-one outer product $v \otimes v \in \mathrm{Matrix}\ (\mathrm{Fin}\ d)\ (\mathrm{Fin}\ d)\
\mathbb{R}$ of a gradient vector $v : \mathrm{Fin}\ d \to \mathbb{R}$, with
$(v \otimes v)_{i, k} = v_i v_k$. -/
@[nolint defsWithUnderscore]
def vecOuterProd {d : ℕ} (v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec v v

/-- Definitional expansion of `vecOuterProd`. -/
theorem vecOuterProd_def {d : ℕ} (v : Fin d → ℝ) :
    vecOuterProd v = Matrix.vecMulVec v v := by rfl

/-- Entrywise evaluation of `vecOuterProd`. -/
@[simp, grind =]
theorem vecOuterProd_apply {d : ℕ} (v : Fin d → ℝ) (i k : Fin d) :
    vecOuterProd v i k = v i * v k := by rfl

/-- The outer product $v \otimes v$ is symmetric (`Matrix.IsHermitian`). -/
theorem isHermitian_vecOuterProd {d : ℕ} (v : Fin d → ℝ) :
    (vecOuterProd v).IsHermitian := by
  ext i k
  simp [vecOuterProd_apply, mul_comm]

/-- Quadratic form of the outer product: $u^\top (v \otimes v) u = (u \cdot v)^2$. -/
theorem dotProduct_vecOuterProd_mulVec {d : ℕ} (v u : Fin d → ℝ) :
    u ⬝ᵥ (vecOuterProd v *ᵥ u) = (u ⬝ᵥ v) ^ 2 := by
  simp only [dotProduct, mulVec, vecOuterProd_apply, sq, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The outer product $v \otimes v$ of any real vector is positive semi-definite. -/
theorem posSemidef_vecOuterProd {d : ℕ} (v : Fin d → ℝ) :
    (vecOuterProd v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_vecOuterProd v, fun u ↦ ?_⟩
  rw [star_trivial, dotProduct_vecOuterProd_mulVec]
  exact sq_nonneg (u ⬝ᵥ v)

/-- The trace of $v \otimes v$ equals the sum of squared coordinates $\sum_i v_i^2$. -/
@[simp, grind =]
theorem trace_vecOuterProd {d : ℕ} (v : Fin d → ℝ) :
    (vecOuterProd v).trace = ∑ i : Fin d, (v i) ^ 2 := by
  simp [Matrix.trace, Matrix.diag, sq]

end OuterProdAndLogLikelihood

/-! ### Coordinate Partial Derivatives, Log-Likelihood Score, and Hessian -/

section LogLikelihoodDerivs

variable {Ω : Type*}

/-- Coordinate partial derivative
$\partial_i f(\vartheta) = \frac{d}{dt}\big|_{t = \vartheta_i} f(\vartheta[i \mapsto t])$
along coordinate $i \in \mathrm{Fin}\ d$ on parameter space $\mathrm{Fin}\ d \to \mathbb{R}$. -/
@[nolint defsWithUnderscore]
def coordPartialDeriv {d : ℕ} (i : Fin d) (f : (Fin d → ℝ) → ℝ) (ϑ : Fin d → ℝ) : ℝ :=
  deriv (fun t ↦ f (Function.update ϑ i t)) (ϑ i)

/-- Definitional expansion of `coordPartialDeriv`. -/
theorem coordPartialDeriv_def {d : ℕ} (i : Fin d) (f : (Fin d → ℝ) → ℝ) (ϑ : Fin d → ℝ) :
    coordPartialDeriv i f ϑ = deriv (fun t ↦ f (Function.update ϑ i t)) (ϑ i) := by rfl

/-- Score vector $\nabla_\vartheta \ell_\vartheta(\omega)$ of the log-likelihood
$\ell_\vartheta(\omega) = \log p_\vartheta(\omega)$. -/
@[nolint defsWithUnderscore]
def logLikelihoodScore {d : ℕ} (p : (Fin d → ℝ) → Ω → ℝ) (ϑ : Fin d → ℝ) (ω : Ω)
    (i : Fin d) : ℝ :=
  coordPartialDeriv i (fun θ ↦ logLikelihood p θ ω) ϑ

/-- Definitional expansion of `logLikelihoodScore`. -/
theorem logLikelihoodScore_def {d : ℕ} (p : (Fin d → ℝ) → Ω → ℝ) (ϑ : Fin d → ℝ) (ω : Ω)
    (i : Fin d) :
    logLikelihoodScore p ϑ ω i = coordPartialDeriv i (fun θ ↦ logLikelihood p θ ω) ϑ := by rfl

/-- Hessian matrix entry $\partial_i \partial_k \ell_\vartheta(\omega)$ of the log-likelihood
$\ell_\vartheta(\omega) = \log p_\vartheta(\omega)$. -/
@[nolint defsWithUnderscore]
def logLikelihoodHessian {d : ℕ} (p : (Fin d → ℝ) → Ω → ℝ) (ϑ : Fin d → ℝ) (ω : Ω)
    (i k : Fin d) : ℝ :=
  coordPartialDeriv i (fun θ ↦ logLikelihoodScore p θ ω k) ϑ

/-- Definitional expansion of `logLikelihoodHessian`. -/
theorem logLikelihoodHessian_def {d : ℕ} (p : (Fin d → ℝ) → Ω → ℝ) (ϑ : Fin d → ℝ) (ω : Ω)
    (i k : Fin d) :
    logLikelihoodHessian p ϑ ω i k =
      coordPartialDeriv i (fun θ ↦ logLikelihoodScore p θ ω k) ϑ := by rfl

/-- First-derivative chain rule for the log-likelihood: when $p_\vartheta(\omega) \ne 0$ and
$t \mapsto p(\vartheta[k \mapsto t], \omega)$ is differentiable at $\vartheta_k$,
$$\partial_k \ell_\vartheta(\omega) =
\frac{\partial_k p_\vartheta(\omega)}{p_\vartheta(\omega)}.$$ -/
theorem logLikelihoodScore_eq_div {d : ℕ} (p : (Fin d → ℝ) → Ω → ℝ)
    (ϑ : Fin d → ℝ) (ω : Ω) (k : Fin d)
    (hdiff : DifferentiableAt ℝ (fun t ↦ p (Function.update ϑ k t) ω) (ϑ k))
    (hp : p ϑ ω ≠ 0) :
    logLikelihoodScore p ϑ ω k =
      coordPartialDeriv k (fun θ ↦ p θ ω) ϑ / p ϑ ω := by
  rw [logLikelihoodScore_def, coordPartialDeriv_def, coordPartialDeriv_def]
  simp_rw [logLikelihood_def]
  have hup : Function.update ϑ k (ϑ k) = ϑ := Function.update_eq_self k ϑ
  have hp_up : p (Function.update ϑ k (ϑ k)) ω ≠ 0 := by rwa [hup]
  have hd : HasDerivAt (fun t ↦ Real.log (p (Function.update ϑ k t) ω))
      (deriv (fun t ↦ p (Function.update ϑ k t) ω) (ϑ k) /
        p (Function.update ϑ k (ϑ k)) ω) (ϑ k) :=
    hdiff.hasDerivAt.log hp_up
  rw [hup] at hd
  exact hd.deriv

/-- Second-derivative quotient rule for the log-likelihood: when $p_\vartheta(\omega) \ne 0$, the
coordinate slices of $p$ and $\partial_k p$ are differentiable at $\vartheta_i$, and $p$ is
differentiable in coordinate $k$ and non-vanishing along the $i$-th coordinate slice near
$\vartheta_i$,
$$-\bigl(\partial_i \partial_k \ell_\vartheta(\omega)\bigr) p_\vartheta(\omega) =
\bigl(\partial_i \ell_\vartheta(\omega) \cdot \partial_k \ell_\vartheta(\omega)\bigr)
p_\vartheta(\omega) - \partial_i \partial_k p_\vartheta(\omega).$$ -/
theorem neg_logLikelihoodHessian_mul_eq {d : ℕ} (p : (Fin d → ℝ) → Ω → ℝ)
    (ϑ : Fin d → ℝ) (ω : Ω) (i k : Fin d)
    (hp : p ϑ ω ≠ 0)
    (hdiff_i : DifferentiableAt ℝ (fun t ↦ p (Function.update ϑ i t) ω) (ϑ i))
    (hdiff_k : DifferentiableAt ℝ (fun s ↦ p (Function.update ϑ k s) ω) (ϑ k))
    (hdiff_ik : DifferentiableAt ℝ
      (fun t ↦ coordPartialDeriv k (fun θ ↦ p θ ω) (Function.update ϑ i t)) (ϑ i))
    (hloc : ∀ᶠ t in 𝓝 (ϑ i),
      DifferentiableAt ℝ (fun s ↦ p (Function.update (Function.update ϑ i t) k s) ω)
        (Function.update ϑ i t k) ∧
      p (Function.update ϑ i t) ω ≠ 0) :
    -(logLikelihoodHessian p ϑ ω i k) * p ϑ ω =
      (logLikelihoodScore p ϑ ω i * logLikelihoodScore p ϑ ω k) * p ϑ ω -
        coordPartialDeriv i (fun θ ↦ coordPartialDeriv k (fun θ' ↦ p θ' ω) θ) ϑ := by
  have hup : Function.update ϑ i (ϑ i) = ϑ := Function.update_eq_self i ϑ
  have hev :
      (fun t ↦ logLikelihoodScore p (Function.update ϑ i t) ω k) =ᶠ[𝓝 (ϑ i)]
        fun t ↦ coordPartialDeriv k (fun θ ↦ p θ ω) (Function.update ϑ i t) /
          p (Function.update ϑ i t) ω := by
    filter_upwards [hloc] with t ht
    exact logLikelihoodScore_eq_div p (Function.update ϑ i t) ω k ht.1 ht.2
  have hderiv_eq :
      logLikelihoodHessian p ϑ ω i k =
        deriv (fun t ↦ coordPartialDeriv k (fun θ ↦ p θ ω) (Function.update ϑ i t) /
          p (Function.update ϑ i t) ω) (ϑ i) := by
    rw [logLikelihoodHessian_def, coordPartialDeriv_def]
    exact hev.deriv_eq
  have hp_up : p (Function.update ϑ i (ϑ i)) ω ≠ 0 := by rwa [hup]
  have hquot :
      HasDerivAt (fun t ↦ coordPartialDeriv k (fun θ ↦ p θ ω) (Function.update ϑ i t) /
          p (Function.update ϑ i t) ω)
        ((deriv (fun t ↦ coordPartialDeriv k (fun θ ↦ p θ ω) (Function.update ϑ i t)) (ϑ i) *
            p (Function.update ϑ i (ϑ i)) ω -
          coordPartialDeriv k (fun θ ↦ p θ ω) (Function.update ϑ i (ϑ i)) *
            deriv (fun t ↦ p (Function.update ϑ i t) ω) (ϑ i)) /
          (p (Function.update ϑ i (ϑ i)) ω) ^ 2) (ϑ i) :=
    hdiff_ik.hasDerivAt.div hdiff_i.hasDerivAt hp_up
  rw [hup] at hquot
  rw [hderiv_eq, hquot.deriv,
    ← coordPartialDeriv_def i (fun θ ↦ coordPartialDeriv k (fun θ' ↦ p θ' ω) θ) ϑ,
    ← coordPartialDeriv_def i (fun θ ↦ p θ ω) ϑ,
    logLikelihoodScore_eq_div p ϑ ω i hdiff_i hp,
    logLikelihoodScore_eq_div p ϑ ω k hdiff_k hp]
  field_simp [hp]
  ring

end LogLikelihoodDerivs

/-! ### Population Fisher Information Matrix and Hessian Equivalence -/

section PopulationFisher

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    {μ : Measure Ω} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    {μ : Measure Ω} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int hs_int, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Population Fisher Information Matrix
$F(\vartheta) = \mathbb{E}_{\omega \sim \mu}[(\nabla_\vartheta \ell_\vartheta(\omega)) \otimes
(\nabla_\vartheta \ell_\vartheta(\omega))]$. -/
@[nolint defsWithUnderscore]
def fisherInfoMatrix {d : ℕ} (μ : Measure Ω) (score : Ω → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i k ↦ ∫ ω, score ω i * score ω k ∂μ

/-- Definitional expansion of `fisherInfoMatrix`. -/
theorem fisherInfoMatrix_def {d : ℕ} (μ : Measure Ω) (score : Ω → Fin d → ℝ) :
    fisherInfoMatrix μ score = Matrix.of fun i k ↦ ∫ ω, score ω i * score ω k ∂μ := by rfl

/-- Entrywise evaluation of `fisherInfoMatrix`. -/
@[simp, grind =]
theorem fisherInfoMatrix_apply {d : ℕ} (μ : Measure Ω) (score : Ω → Fin d → ℝ) (i k : Fin d) :
    fisherInfoMatrix μ score i k = ∫ ω, score ω i * score ω k ∂μ := by rfl

/-- The population Fisher Information Matrix is symmetric (`Matrix.IsHermitian`). -/
theorem isHermitian_fisherInfoMatrix {d : ℕ} (μ : Measure Ω) (score : Ω → Fin d → ℝ) :
    (fisherInfoMatrix μ score).IsHermitian := by
  ext i k
  simp [fisherInfoMatrix_apply, mul_comm]

/-- Trace of the population Fisher Information Matrix:
$\mathrm{Tr}\,F(\vartheta) =
\sum_{i=1}^d \int (\nabla_i \ell_\vartheta(\omega))^2\,d\mu(\omega)$. -/
theorem trace_fisherInfoMatrix {d : ℕ} (μ : Measure Ω) (score : Ω → Fin d → ℝ) :
    (fisherInfoMatrix μ score).trace = ∑ i : Fin d, ∫ ω, (score ω i) ^ 2 ∂μ := by
  simp [Matrix.trace, Matrix.diag, sq]

/-- Nonnegativity of the trace of the population Fisher Information Matrix. -/
theorem trace_fisherInfoMatrix_nonneg {d : ℕ} (μ : Measure Ω) (score : Ω → Fin d → ℝ) :
    0 ≤ (fisherInfoMatrix μ score).trace := by
  rw [trace_fisherInfoMatrix]
  exact Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (score ω i)

/-- Quadratic form identity for `fisherInfoMatrix`: under pairwise integrability of score products,
$u^\top F(\vartheta) u = \int (\sum_i u_i s_i(\omega))^2\,d\mu(\omega)$. -/
theorem dotProduct_fisherInfoMatrix_mulVec {d : ℕ} (μ : Measure Ω) (score : Ω → Fin d → ℝ)
    (hint : ∀ i k : Fin d, Integrable (fun ω ↦ score ω i * score ω k) μ)
    (u : Fin d → ℝ) :
    u ⬝ᵥ (fisherInfoMatrix μ score *ᵥ u) =
      ∫ ω, (∑ i : Fin d, u i * score ω i) ^ 2 ∂μ := by
  have hquad :
      u ⬝ᵥ (fisherInfoMatrix μ score *ᵥ u) =
        ∑ i : Fin d, ∑ k : Fin d, ∫ ω, (u i * u k) * (score ω i * score ω k) ∂μ := by
    simp only [dotProduct, mulVec, fisherInfoMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul :
        u i * ((∫ ω, score ω i * score ω k ∂μ) * u k) =
          (u i * u k) * ∫ ω, score ω i * score ω k ∂μ := by ring
    rw [hmul, ← integral_const_mul]
  rw [hquad]
  have hinner : ∀ i : Fin d,
      (∑ k : Fin d, ∫ ω, (u i * u k) * (score ω i * score ω k) ∂μ) =
        ∫ ω, (∑ k : Fin d, (u i * u k) * (score ω i * score ω k)) ∂μ := fun i ↦
    (integral_finset_sum_real Finset.univ fun k _ ↦ (hint i k).const_mul (u i * u k)).symm
  simp_rw [hinner]
  rw [← integral_finset_sum_real Finset.univ fun i _ ↦
    integrable_finset_sum_real Finset.univ fun k _ ↦ (hint i k).const_mul (u i * u k)]
  congr 1
  ext ω
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The population Fisher Information Matrix is positive semi-definite whenever all pairwise
score products are integrable. -/
theorem posSemidef_fisherInfoMatrix {d : ℕ} (μ : Measure Ω) (score : Ω → Fin d → ℝ)
    (hint : ∀ i k : Fin d, Integrable (fun ω ↦ score ω i * score ω k) μ) :
    (fisherInfoMatrix μ score).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_fisherInfoMatrix μ score, fun u ↦ ?_⟩
  rw [star_trivial, dotProduct_fisherInfoMatrix_mulVec μ score hint u]
  exact integral_nonneg fun ω ↦ sq_nonneg _

/-- Exact identification of `fisherInfoMatrix` with the canonical multivariate Fisher matrix
`InformationTheory.fisherMatrix` when the coordinate score functions represent the continuous
linear score operator `S : (Fin d → ℝ) →L[ℝ] Lp ℝ 2 μ` on standard basis vectors. -/
theorem fisherInfoMatrix_eq_informationTheory_fisherMatrix {d : ℕ} (μ : Measure Ω)
    (S : (Fin d → ℝ) →L[ℝ] Lp ℝ 2 μ) (score : Ω → Fin d → ℝ)
    (hS : ∀ i : Fin d, (S (Pi.single i 1) : Ω → ℝ) =ᵐ[μ] fun ω ↦ score ω i) :
    fisherInfoMatrix μ score = InformationTheory.fisherMatrix S := by
  ext i k
  rw [fisherInfoMatrix_apply, InformationTheory.fisherMatrix_apply_eq_integral]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hS i, hS k] with ω hi hk
  rw [hi, hk]

/-- Equivalence of the weighted score-product integral with the weighted negative Hessian integral
of the log-likelihood under standard second-derivative regularity: when $p_\vartheta(\omega) \ne 0$
and $\int_\Omega \partial_i \partial_k p_\vartheta(\omega)\,d\nu(\omega) = 0$,
$$\int_\Omega \bigl(\partial_i \ell_\vartheta(\omega) \cdot \partial_k \ell_\vartheta(\omega)\bigr)
p_\vartheta(\omega)\,d\nu(\omega) =
\int_\Omega \bigl(-\partial_i \partial_k \ell_\vartheta(\omega)\bigr)
p_\vartheta(\omega)\,d\nu(\omega).$$ -/
theorem fisherInfo_eq_neg_hessian_integral {d : ℕ} (ν : Measure Ω)
    (p : (Fin d → ℝ) → Ω → ℝ) (ϑ : Fin d → ℝ) (i k : Fin d)
    (hp : ∀ ω, p ϑ ω ≠ 0)
    (hdiff_i : ∀ ω, DifferentiableAt ℝ (fun t ↦ p (Function.update ϑ i t) ω) (ϑ i))
    (hdiff_k : ∀ ω, DifferentiableAt ℝ (fun s ↦ p (Function.update ϑ k s) ω) (ϑ k))
    (hdiff_ik : ∀ ω, DifferentiableAt ℝ
      (fun t ↦ coordPartialDeriv k (fun θ ↦ p θ ω) (Function.update ϑ i t)) (ϑ i))
    (hloc : ∀ ω, ∀ᶠ t in 𝓝 (ϑ i),
      DifferentiableAt ℝ (fun s ↦ p (Function.update (Function.update ϑ i t) k s) ω)
        (Function.update ϑ i t k) ∧
      p (Function.update ϑ i t) ω ≠ 0)
    (hint_score : Integrable
      (fun ω ↦ (logLikelihoodScore p ϑ ω i * logLikelihoodScore p ϑ ω k) * p ϑ ω) ν)
    (hint_hess : Integrable
      (fun ω ↦ coordPartialDeriv i (fun θ ↦ coordPartialDeriv k (fun θ' ↦ p θ' ω) θ) ϑ) ν)
    (hzero : (∫ ω, coordPartialDeriv i (fun θ ↦ coordPartialDeriv k (fun θ' ↦ p θ' ω) θ) ϑ ∂ν) =
      0) :
    (∫ ω, (logLikelihoodScore p ϑ ω i * logLikelihoodScore p ϑ ω k) * p ϑ ω ∂ν) =
      ∫ ω, -(logLikelihoodHessian p ϑ ω i k) * p ϑ ω ∂ν := by
  have hcongr :
      (fun ω ↦ -(logLikelihoodHessian p ϑ ω i k) * p ϑ ω) =
        fun ω ↦ (logLikelihoodScore p ϑ ω i * logLikelihoodScore p ϑ ω k) * p ϑ ω -
          coordPartialDeriv i (fun θ ↦ coordPartialDeriv k (fun θ' ↦ p θ' ω) θ) ϑ :=
    funext fun ω ↦
      neg_logLikelihoodHessian_mul_eq p ϑ ω i k (hp ω) (hdiff_i ω) (hdiff_k ω)
        (hdiff_ik ω) (hloc ω)
  rw [hcongr, integral_sub hint_score hint_hess, hzero, sub_zero]

/-- Density-measure Hessian identity for the population Fisher Information Matrix: for a strictly
positive density $p_\vartheta$ with model measure $\mu = p_\vartheta\,\nu$,
$$F(\vartheta)_{i, k} = \int_\Omega \bigl(-\partial_i \partial_k \ell_\vartheta(\omega)\bigr)
\,d\mu(\omega).$$ -/
theorem fisherInfoMatrix_withDensity_eq_neg_hessian {d : ℕ} (ν : Measure Ω)
    (p : (Fin d → ℝ) → Ω → ℝ) (ϑ : Fin d → ℝ) (i k : Fin d)
    (hp : ∀ ω, 0 < p ϑ ω)
    (hp_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal (p ϑ ω)) ν)
    (hdiff_i : ∀ ω, DifferentiableAt ℝ (fun t ↦ p (Function.update ϑ i t) ω) (ϑ i))
    (hdiff_k : ∀ ω, DifferentiableAt ℝ (fun s ↦ p (Function.update ϑ k s) ω) (ϑ k))
    (hdiff_ik : ∀ ω, DifferentiableAt ℝ
      (fun t ↦ coordPartialDeriv k (fun θ ↦ p θ ω) (Function.update ϑ i t)) (ϑ i))
    (hloc : ∀ ω, ∀ᶠ t in 𝓝 (ϑ i),
      DifferentiableAt ℝ (fun s ↦ p (Function.update (Function.update ϑ i t) k s) ω)
        (Function.update ϑ i t k) ∧
      p (Function.update ϑ i t) ω ≠ 0)
    (hint_score : Integrable
      (fun ω ↦ (logLikelihoodScore p ϑ ω i * logLikelihoodScore p ϑ ω k) * p ϑ ω) ν)
    (hint_hess : Integrable
      (fun ω ↦ coordPartialDeriv i (fun θ ↦ coordPartialDeriv k (fun θ' ↦ p θ' ω) θ) ϑ) ν)
    (hzero : (∫ ω, coordPartialDeriv i (fun θ ↦ coordPartialDeriv k (fun θ' ↦ p θ' ω) θ) ϑ ∂ν) =
      0) :
    fisherInfoMatrix (ν.withDensity (fun ω ↦ ENNReal.ofReal (p ϑ ω)))
      (logLikelihoodScore p ϑ) i k =
      ∫ ω, -(logLikelihoodHessian p ϑ ω i k)
        ∂(ν.withDensity (fun ω ↦ ENNReal.ofReal (p ϑ ω))) := by
  have hfin : ∀ᵐ ω ∂ν, ENNReal.ofReal (p ϑ ω) < ∞ :=
    Filter.Eventually.of_forall fun ω ↦ ENNReal.ofReal_lt_top
  rw [fisherInfoMatrix_apply,
    integral_withDensity_eq_integral_toReal_smul₀ hp_meas hfin,
    integral_withDensity_eq_integral_toReal_smul₀ hp_meas hfin]
  have hEqL :
      (fun ω ↦ (ENNReal.ofReal (p ϑ ω)).toReal •
          (logLikelihoodScore p ϑ ω i * logLikelihoodScore p ϑ ω k)) =
        fun ω ↦ (logLikelihoodScore p ϑ ω i * logLikelihoodScore p ϑ ω k) * p ϑ ω := by
    ext ω
    rw [ENNReal.toReal_ofReal (hp ω).le, smul_eq_mul, mul_comm]
  have hEqR :
      (fun ω ↦ (ENNReal.ofReal (p ϑ ω)).toReal • -(logLikelihoodHessian p ϑ ω i k)) =
        fun ω ↦ -(logLikelihoodHessian p ϑ ω i k) * p ϑ ω := by
    ext ω
    rw [ENNReal.toReal_ofReal (hp ω).le, smul_eq_mul, mul_comm]
  rw [hEqL, hEqR]
  exact fisherInfo_eq_neg_hessian_integral ν p ϑ i k (fun ω ↦ (hp ω).ne')
    hdiff_i hdiff_k hdiff_ik hloc hint_score hint_hess hzero

end PopulationFisher

/-! ### Empirical Fisher Information Matrix and Strong Law of Large Numbers -/

section EmpiricalFisher

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Empirical Fisher Information Matrix
$F_N(\vartheta) = \frac{1}{N} \sum_{n=1}^N (\nabla_\vartheta \ell_\vartheta(X_n, Y_n)) \otimes
(\nabla_\vartheta \ell_\vartheta(X_n, Y_n))$. -/
@[nolint defsWithUnderscore]
def empiricalFisherMatrix {d : ℕ} (N : ℕ) (sampleScore : Fin N → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((N : ℝ)⁻¹) • ∑ n : Fin N, vecOuterProd (sampleScore n)

/-- Definitional expansion of `empiricalFisherMatrix`. -/
theorem empiricalFisherMatrix_def {d : ℕ} (N : ℕ) (sampleScore : Fin N → Fin d → ℝ) :
    empiricalFisherMatrix N sampleScore =
      ((N : ℝ)⁻¹) • ∑ n : Fin N, vecOuterProd (sampleScore n) := by rfl

/-- Entrywise evaluation of `empiricalFisherMatrix`. -/
@[simp, grind =]
theorem empiricalFisherMatrix_apply {d : ℕ} (N : ℕ) (sampleScore : Fin N → Fin d → ℝ)
    (i k : Fin d) :
    empiricalFisherMatrix N sampleScore i k =
      ((N : ℝ)⁻¹) * ∑ n : Fin N, sampleScore n i * sampleScore n k := by
  rw [empiricalFisherMatrix_def]
  simp [Matrix.sum_apply]

/-- The empirical Fisher Information Matrix is symmetric (`Matrix.IsHermitian`). -/
theorem isHermitian_empiricalFisherMatrix {d : ℕ} (N : ℕ) (sampleScore : Fin N → Fin d → ℝ) :
    (empiricalFisherMatrix N sampleScore).IsHermitian := by
  ext i k
  simp [empiricalFisherMatrix_apply, mul_comm]

/-- The empirical Fisher Information Matrix is positive semi-definite. -/
theorem posSemidef_empiricalFisherMatrix {d : ℕ} (N : ℕ) (sampleScore : Fin N → Fin d → ℝ) :
    (empiricalFisherMatrix N sampleScore).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_empiricalFisherMatrix N sampleScore, fun u ↦ ?_⟩
  rw [star_trivial]
  have hquad :
      u ⬝ᵥ (empiricalFisherMatrix N sampleScore *ᵥ u) =
        ((N : ℝ)⁻¹) * ∑ n : Fin N, (u ⬝ᵥ sampleScore n) ^ 2 := by
    rw [empiricalFisherMatrix_def]
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    have hsum :
        u ⬝ᵥ ((∑ n : Fin N, vecOuterProd (sampleScore n)) *ᵥ u) =
          ∑ n : Fin N, u ⬝ᵥ (vecOuterProd (sampleScore n) *ᵥ u) := by
      simp only [dotProduct, mulVec, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hsum]
    exact Finset.sum_congr rfl fun n _ ↦ dotProduct_vecOuterProd_mulVec (sampleScore n) u
  rw [hquad]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun n _ ↦ sq_nonneg _)

/-- Trace of the empirical Fisher Information Matrix:
$\mathrm{Tr}\,F_N(\vartheta) = \frac{1}{N} \sum_{n=1}^N \sum_{i=1}^d (s_{n, i})^2$. -/
theorem trace_empiricalFisherMatrix {d : ℕ} (N : ℕ) (sampleScore : Fin N → Fin d → ℝ) :
    (empiricalFisherMatrix N sampleScore).trace =
      ((N : ℝ)⁻¹) * ∑ n : Fin N, ∑ i : Fin d, (sampleScore n i) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, empiricalFisherMatrix_apply, sq]
  rw [← Finset.mul_sum, Finset.sum_comm]

/-- Unbiasedness of the empirical Fisher Information Matrix: if each sample score
$S_n : \Omega \to \mathrm{Fin}\ d \to \mathbb{R}$ ($n \in \mathrm{Fin}\ N$, $N \ge 1$) has
population Fisher matrix $F(\vartheta)$, then
$\mathbb{E}[F_N(\vartheta)_{i, k}] = F(\vartheta)_{i, k}$. -/
theorem integral_empiricalFisherMatrix_eq_fisherInfoMatrix {d N : ℕ} (hN : 0 < N)
    (μ : Measure Ω) (S : Fin N → Ω → Fin d → ℝ) (score : Ω → Fin d → ℝ)
    (hint : ∀ n : Fin N, ∀ i k : Fin d, Integrable (fun ω ↦ S n ω i * S n ω k) μ)
    (hid : ∀ n : Fin N, ∀ i k : Fin d,
      (∫ ω, S n ω i * S n ω k ∂μ) = fisherInfoMatrix μ score i k)
    (i k : Fin d) :
    (∫ ω, empiricalFisherMatrix N (fun n ↦ S n ω) i k ∂μ) =
      fisherInfoMatrix μ score i k := by
  simp_rw [empiricalFisherMatrix_apply]
  rw [integral_const_mul, integral_finset_sum_real Finset.univ fun n _ ↦ hint n i k]
  simp_rw [hid]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]

/-- Strong Law of Large Numbers for each entry of the empirical Fisher Information Matrix: for a
pairwise independent identically distributed sequence of score products with integrable
marginals, $F_N(\vartheta)_{i, k} \to F(\vartheta)_{i, k}$ almost surely as $N \to \infty$. -/
theorem tendsto_empiricalFisherMatrix_ae_fisherInfoMatrix {d : ℕ}
    (P : Measure Ω) (S : ℕ → Ω → Fin d → ℝ) (i k : Fin d)
    (hint : Integrable (fun ω ↦ S 0 ω i * S 0 ω k) P)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on fun n ω ↦ S n ω i * S n ω k))
    (hident : ∀ n, IdentDistrib (fun ω ↦ S n ω i * S n ω k) (fun ω ↦ S 0 ω i * S 0 ω k) P P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ ↦ empiricalFisherMatrix N (fun n : Fin N ↦ S n ω) i k)
        atTop (𝓝 (fisherInfoMatrix P (S 0) i k)) := by
  have hlln := ProbabilityTheory.strong_law_ae_real
    (fun n ω ↦ S n ω i * S n ω k) hint hindep hident
  filter_upwards [hlln] with ω hω
  have hfun :
      (fun N : ℕ ↦ empiricalFisherMatrix N (fun n : Fin N ↦ S n ω) i k) =
        fun N : ℕ ↦ (∑ n ∈ Finset.range N, S n ω i * S n ω k) / (N : ℝ) := by
    ext N
    rw [empiricalFisherMatrix_apply, Fin.sum_univ_eq_sum_range (fun n ↦ S n ω i * S n ω k) N,
      div_eq_inv_mul]
  rw [hfun, fisherInfoMatrix_apply]
  exact hω

/-- Matrix-valued Strong Law of Large Numbers for the empirical Fisher Information Matrix: if all
entries satisfy the pairwise i.i.d. integrability assumptions, then
$F_N(\vartheta) \to F(\vartheta)$ almost surely as $N \to \infty$. -/
theorem tendsto_empiricalFisherMatrix_ae_fisherInfoMatrix_matrix {d : ℕ}
    (P : Measure Ω) (S : ℕ → Ω → Fin d → ℝ)
    (hint : ∀ i k : Fin d, Integrable (fun ω ↦ S 0 ω i * S 0 ω k) P)
    (hindep : ∀ i k : Fin d, Pairwise ((· ⟂ᵢ[P] ·) on fun n ω ↦ S n ω i * S n ω k))
    (hident : ∀ i k : Fin d, ∀ n,
      IdentDistrib (fun ω ↦ S n ω i * S n ω k) (fun ω ↦ S 0 ω i * S 0 ω k) P P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ ↦ empiricalFisherMatrix N (fun n : Fin N ↦ S n ω))
        atTop (𝓝 (fisherInfoMatrix P (S 0))) := by
  have hall : ∀ᵐ ω ∂P, ∀ i k : Fin d,
      Tendsto (fun N : ℕ ↦ empiricalFisherMatrix N (fun n : Fin N ↦ S n ω) i k)
        atTop (𝓝 (fisherInfoMatrix P (S 0) i k)) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro k
    exact tendsto_empiricalFisherMatrix_ae_fisherInfoMatrix P S i k
      (hint i k) (hindep i k) (hident i k)
  filter_upwards [hall] with ω hω
  exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun k ↦ hω i k

end EmpiricalFisher

/-! ### Normalized Fisher Information Matrix -/

section NormalizedFisher

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Normalized Fisher Information Matrix $\widehat{F}(\vartheta)$ rescaling $F(\vartheta)$ so that
$\mathbb{E}_\vartheta[\mathrm{Tr}\,\widehat{F}(\vartheta)] = d$ whenever
$\mathbb{E}_\vartheta[\mathrm{Tr}\,F(\vartheta)] > 0$, and $0$ otherwise. -/
@[nolint defsWithUnderscore]
def normalizedFisherMatrix {d : ℕ} (ν : Measure Θ)
    (F : Θ → Matrix (Fin d) (Fin d) ℝ) (ϑ : Θ) : Matrix (Fin d) (Fin d) ℝ :=
  let expectedTrace := ∫ θ, (F θ).trace ∂ν
  if 0 < expectedTrace then ((d : ℝ) / expectedTrace) • F ϑ else 0

/-- Definitional expansion of `normalizedFisherMatrix`. -/
theorem normalizedFisherMatrix_def {d : ℕ} (ν : Measure Θ)
    (F : Θ → Matrix (Fin d) (Fin d) ℝ) (ϑ : Θ) :
    normalizedFisherMatrix ν F ϑ =
      if 0 < ∫ θ, (F θ).trace ∂ν then ((d : ℝ) / ∫ θ, (F θ).trace ∂ν) • F ϑ else 0 := by rfl

/-- Positive-trace evaluation of `normalizedFisherMatrix`. -/
theorem normalizedFisherMatrix_of_pos {d : ℕ} (ν : Measure Θ)
    (F : Θ → Matrix (Fin d) (Fin d) ℝ) (hpos : 0 < ∫ θ, (F θ).trace ∂ν) (ϑ : Θ) :
    normalizedFisherMatrix ν F ϑ = ((d : ℝ) / ∫ θ, (F θ).trace ∂ν) • F ϑ := by
  rw [normalizedFisherMatrix_def, ite_eq_left_iff.mpr fun h ↦ absurd hpos h]

/-- Nonpositive-trace fallback of `normalizedFisherMatrix`. -/
theorem normalizedFisherMatrix_of_nonpos {d : ℕ} (ν : Measure Θ)
    (F : Θ → Matrix (Fin d) (Fin d) ℝ) (hnp : ∫ θ, (F θ).trace ∂ν ≤ 0) (ϑ : Θ) :
    normalizedFisherMatrix ν F ϑ = 0 := by
  rw [normalizedFisherMatrix_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hnp)]

/-- Exact expected-trace normalization identity: when
$\mathbb{E}_\vartheta[\mathrm{Tr}\,F(\vartheta)] > 0$,
$\mathbb{E}_\vartheta[\mathrm{Tr}\,\widehat{F}(\vartheta)] = d$. -/
theorem integral_trace_normalizedFisherMatrix_eq_dim {d : ℕ}
    (ν : Measure Θ) (F : Θ → Matrix (Fin d) (Fin d) ℝ)
    (hpos : 0 < ∫ θ, (F θ).trace ∂ν) :
    (∫ ϑ, (normalizedFisherMatrix ν F ϑ).trace ∂ν) = (d : ℝ) := by
  simp_rw [normalizedFisherMatrix_of_pos ν F hpos, Matrix.trace_smul, smul_eq_mul]
  rw [integral_const_mul, div_mul_cancel₀ _ hpos.ne']

/-- If $F(\vartheta)$ is positive semi-definite, then its normalized Fisher matrix
$\widehat{F}(\vartheta)$ is positive semi-definite. -/
theorem posSemidef_normalizedFisherMatrix {d : ℕ} (ν : Measure Θ)
    (F : Θ → Matrix (Fin d) (Fin d) ℝ) {ϑ : Θ} (hF : (F ϑ).PosSemidef) :
    (normalizedFisherMatrix ν F ϑ).PosSemidef := by
  rw [normalizedFisherMatrix_def]
  split_ifs with hpos
  · exact hF.smul (div_nonneg (Nat.cast_nonneg d) hpos.le)
  · exact Matrix.PosSemidef.zero

end NormalizedFisher

end Papers.arxiv_2505_02985
