module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufeng Yang, Yi Zhou, Zhaosong Lu, "Nested
   Stochastic Algorithm for Generalized Sinkhorn distance-Regularized Distributionally Robust
   Optimization", arXiv:2503.22923v2, https://arxiv.org/abs/2503.22923v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.InformationTheory.FDivergence.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Definitions, Regularity Assumptions, and Support-Mismatch Properties for Generalized Sinkhorn DRO

Core mathematical definitions and standing assumptions for the generalized Sinkhorn
distance-regularized distributionally robust optimization (DRO) problem and its contextual nested
dual formulation, following `arXiv:2503.22923v2`.

## Main declarations

* `Papers.arxiv_2503_22923.generalizedSinkhornDist`: generalized Sinkhorn distance
  $W_\beta(\mathbb{P}, \mathbb{Q})$ between probability distributions via couplings and
  `InformationTheory.fDiv`.
* `Papers.arxiv_2503_22923.sinkhornPrimalObj`,
  `Papers.arxiv_2503_22923.sinkhornPrimalValue`: primal regularized DRO objective and supremum
  over shifted distributions $\mathbb{Q}$.
* `Papers.arxiv_2503_22923.nonnegExt`, `Papers.arxiv_2503_22923.fenchelConjNonneg`:
  extended-real restriction to $[0, \infty)$ and its Legendre–Fenchel conjugate via
  `TauCeti.fenchelConjugate`.
* `Papers.arxiv_2503_22923.dualSampleObj`, `Papers.arxiv_2503_22923.dualInnerObj`,
  `Papers.arxiv_2503_22923.dualPsi`, `Papers.arxiv_2503_22923.dualOuterObj`:
  single-sample, inner, inner-minimum, and outer objectives of the dual formulation.
* `Papers.arxiv_2503_22923.innerGradSample`, `Papers.arxiv_2503_22923.innerMiniBatchGrad`,
  `Papers.arxiv_2503_22923.outerGradSample`, `Papers.arxiv_2503_22923.outerMiniBatchGrad`:
  single-sample and mini-batch stochastic gradient estimators.
* `Papers.arxiv_2503_22923.HasLipschitzSmoothLoss`,
  `Papers.arxiv_2503_22923.HasSmoothMonotoneConj`, `Papers.arxiv_2503_22923.Assumption1`,
  `Papers.arxiv_2503_22923.Assumption2`: standing smoothness and bounded-variance assumptions.
* `Papers.arxiv_2503_22923.generalizedSinkhornDist_lt_top_of_not_ac`,
  `Papers.arxiv_2503_22923.exists_bool_sinkhorn_lt_top_of_fDiv_eq_top`: support-mismatch
  separation showing $W_\beta(\mathbb{P}, \mathbb{Q}) < \infty$ when
  $\mathbb{Q} \not\ll \mathbb{P}$ and $D_f(\mathbb{Q} \mid \mathbb{P}) = \infty$.

## Source correspondence

From `main.tex` (`arXiv:2503.22923v2`):

* Eq. `\eqref{primal1}`, `\eqref{primal1-0}`: `sinkhornPrimalObj`, `sinkhornPrimalValue`.
* Examples `\ref{ex: 1}`, `\ref{ex: 2}`: `generalizedSinkhornDist_lt_top_of_not_ac`,
  `exists_bool_sinkhorn_lt_top_of_fDiv_eq_top`.
* Definition `\ref{gSinkhorn}`: `generalizedSinkhornDist`.
* Eq. `\eqref{dual2}`, `\eqref{eq: inner problem}`: `dualSampleObj`, `dualInnerObj`,
  `dualPsi`, `dualOuterObj`.
* Assumption `\ref{assum1}`: `Assumption1`.
* Assumption `\ref{assum2}`: `Assumption2`.
* Eq. `\eqref{gradient2}`, `\eqref{gradient3}`: `innerGradSample`, `innerMiniBatchGrad`,
  `outerGradSample`, `outerMiniBatchGrad`.

## Formalization Notes

None in this module (the corrected factor $\lambda c(\zeta, \xi)$ is used consistently in
`innerGradSample`, `innerMiniBatchGrad`, `outerGradSample`, and `outerMiniBatchGrad`, matching
`\eqref{dual2}`, `\eqref{eq: inner problem}`, and the variance bounds).
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2503_22923

/-! ### Generalized Sinkhorn distance and primal DRO formulation -/

section Primal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The coupling objective `E_γ[c] + β * D_f(γ ∣ P ⊗ ν)` evaluated in `EReal` for a coupling `γ`
with `γ`-integrable cost `c`. -/
def couplingSinkhornObj (P ν : Measure Ω) (beta : ℝ) (c : Ω → Ω → ℝ)
    (f : ℝ → ℝ) (γ : Measure (Ω × Ω)) : EReal :=
  ((∫ p, c p.1 p.2 ∂γ : ℝ) : EReal) + (beta : EReal) * (fDiv f γ (P.prod ν)).toEReal

/-- Definitional unfolding of `couplingSinkhornObj`. -/
theorem couplingSinkhornObj_def (P ν : Measure Ω) (beta : ℝ) (c : Ω → Ω → ℝ)
    (f : ℝ → ℝ) (γ : Measure (Ω × Ω)) :
    couplingSinkhornObj P ν beta c f γ =
      ((∫ p, c p.1 p.2 ∂γ : ℝ) : EReal) +
        (beta : EReal) * (fDiv f γ (P.prod ν)).toEReal := by rfl

/-- The generalized Sinkhorn distance `W_β(P, Q)` regularized by an `f`-divergence against `P ⊗ ν`,
defined as the infimum of `E_γ[c] + β * D_f(γ ∣ P ⊗ ν)` over couplings `γ ∈ Γ(P, Q)` for which
`c` is `γ`-integrable. -/
def generalizedSinkhornDist (P Q ν : Measure Ω) (beta : ℝ) (c : Ω → Ω → ℝ)
    (f : ℝ → ℝ) : EReal :=
  sInf {r : EReal | ∃ γ : Measure (Ω × Ω), IsCoupling γ P Q ∧
    Integrable (fun p : Ω × Ω ↦ c p.1 p.2) γ ∧
    r = couplingSinkhornObj P ν beta c f γ}

/-- Definitional unfolding of `generalizedSinkhornDist`. -/
theorem generalizedSinkhornDist_def (P Q ν : Measure Ω) (beta : ℝ) (c : Ω → Ω → ℝ)
    (f : ℝ → ℝ) :
    generalizedSinkhornDist P Q ν beta c f =
      sInf {r : EReal | ∃ γ : Measure (Ω × Ω), IsCoupling γ P Q ∧
        Integrable (fun p : Ω × Ω ↦ c p.1 p.2) γ ∧
        r = couplingSinkhornObj P ν beta c f γ} := by rfl

/-- For any coupling `γ` of `P` and `Q` with `γ`-integrable cost `c`, `generalizedSinkhornDist` is
at most `couplingSinkhornObj P ν beta c f γ`. -/
theorem generalizedSinkhornDist_le {P Q ν : Measure Ω} {beta : ℝ} {c : Ω → Ω → ℝ}
    {f : ℝ → ℝ} {γ : Measure (Ω × Ω)} (hγ : IsCoupling γ P Q)
    (hc : Integrable (fun p : Ω × Ω ↦ c p.1 p.2) γ) :
    generalizedSinkhornDist P Q ν beta c f ≤ couplingSinkhornObj P ν beta c f γ := by
  rw [generalizedSinkhornDist_def]
  exact sInf_le ⟨γ, hγ, hc, rfl⟩

/-- The primal regularized DRO objective at candidate model `x` and distribution `Q`:
`E_Q[ℓ(x; ξ)] - λ * W_β(P, Q)`. -/
def sinkhornPrimalObj {E : Type*} (P ν : Measure Ω) (lam beta : ℝ) (ell : E → Ω → ℝ)
    (c : Ω → Ω → ℝ) (f : ℝ → ℝ) (x : E) (Q : Measure Ω) : EReal :=
  ((∫ ξ, ell x ξ ∂Q : ℝ) : EReal) -
    (lam : EReal) * generalizedSinkhornDist P Q ν beta c f

/-- Definitional unfolding of `sinkhornPrimalObj`. -/
theorem sinkhornPrimalObj_def {E : Type*} (P ν : Measure Ω) (lam beta : ℝ) (ell : E → Ω → ℝ)
    (c : Ω → Ω → ℝ) (f : ℝ → ℝ) (x : E) (Q : Measure Ω) :
    sinkhornPrimalObj P ν lam beta ell c f x Q =
      ((∫ ξ, ell x ξ ∂Q : ℝ) : EReal) -
        (lam : EReal) * generalizedSinkhornDist P Q ν beta c f := by rfl

/-- The primal worst-case DRO value at `x`: the supremum of `E_Q[ℓ(x; ξ)] - λ * W_β(P, Q)` over
probability measures `Q ≪ ν` for which `ℓ(x; ·)` is `Q`-integrable and `W_β(P, Q) < ⊤`. -/
def sinkhornPrimalValue {E : Type*} (P ν : Measure Ω) (lam beta : ℝ) (ell : E → Ω → ℝ)
    (c : Ω → Ω → ℝ) (f : ℝ → ℝ) (x : E) : EReal :=
  sSup {r : EReal | ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ ν ∧
    Integrable (fun ξ ↦ ell x ξ) Q ∧
    generalizedSinkhornDist P Q ν beta c f < ⊤ ∧
    r = sinkhornPrimalObj P ν lam beta ell c f x Q}

/-- Definitional unfolding of `sinkhornPrimalValue`. -/
theorem sinkhornPrimalValue_def {E : Type*} (P ν : Measure Ω) (lam beta : ℝ) (ell : E → Ω → ℝ)
    (c : Ω → Ω → ℝ) (f : ℝ → ℝ) (x : E) :
    sinkhornPrimalValue P ν lam beta ell c f x =
      sSup {r : EReal | ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ ν ∧
        Integrable (fun ξ ↦ ell x ξ) Q ∧
        generalizedSinkhornDist P Q ν beta c f < ⊤ ∧
        r = sinkhornPrimalObj P ν lam beta ell c f x Q} := by rfl

end Primal

/-! ### Nonnegative extension, convex conjugate, and nested dual objectives -/

section Dual

/-- Extended-real extension of a divergence generator `f : ℝ → ℝ` restricted to `[0, ∞)`, taking
the value `⊤` on `(-∞, 0)`. -/
def nonnegExt (f : ℝ → ℝ) (r : ℝ) : EReal :=
  if 0 ≤ r then (f r : EReal) else ⊤

/-- Definitional unfolding of `nonnegExt`. -/
theorem nonnegExt_def (f : ℝ → ℝ) (r : ℝ) :
    nonnegExt f r = if 0 ≤ r then (f r : EReal) else ⊤ := by rfl

@[simp]
theorem nonnegExt_of_nonneg (f : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    nonnegExt f r = (f r : EReal) := by
  rw [nonnegExt_def, ite_eq_left hr]

@[simp]
theorem nonnegExt_of_neg (f : ℝ → ℝ) {r : ℝ} (hr : r < 0) :
    nonnegExt f r = ⊤ := by
  rw [nonnegExt_def, ite_eq_right (not_le.mpr hr)]

/-- Restricted Legendre–Fenchel conjugate `f*(v) = sup_{r ≥ 0} (v * r - f r)` expressed via
`TauCeti.fenchelConjugate` on `ℝ`. -/
def fenchelConjNonneg (f : ℝ → ℝ) (v : ℝ) : EReal :=
  fenchelConjugate (innerₗ ℝ) (nonnegExt f) v

/-- Definitional unfolding of `fenchelConjNonneg`. -/
theorem fenchelConjNonneg_def (f : ℝ → ℝ) (v : ℝ) :
    fenchelConjNonneg f v = fenchelConjugate (innerₗ ℝ) (nonnegExt f) v := by rfl

/-- Characterization of `fenchelConjNonneg f v` as `⨆ r : {r : ℝ // 0 ≤ r}, ((v * r - f r : ℝ))`. -/
theorem fenchelConjNonneg_eq_iSup (f : ℝ → ℝ) (v : ℝ) :
    fenchelConjNonneg f v = ⨆ r : Set.Ici (0 : ℝ), ((v * r.1 - f r.1 : ℝ) : EReal) := by
  rw [fenchelConjNonneg_def, fenchelConjugate_apply]
  apply le_antisymm
  · refine iSup_le fun r ↦ ?_
    rcases le_or_gt 0 r with hr | hr
    · rw [nonnegExt_of_nonneg f hr, innerₗ_apply_apply, real_inner_eq_re_inner,
        RCLike.inner_apply, conj_trivial, RCLike.re_to_real, ← EReal.coe_sub]
      exact le_iSup (fun s : Set.Ici (0 : ℝ) ↦ ((v * s.1 - f s.1 : ℝ) : EReal)) ⟨r, hr⟩
    · rw [nonnegExt_of_neg f hr]
      simp
  · refine iSup_le fun r ↦ ?_
    refine le_iSup_of_le r.1 ?_
    rw [nonnegExt_of_nonneg f r.2, innerₗ_apply_apply, real_inner_eq_re_inner,
      RCLike.inner_apply, conj_trivial, RCLike.re_to_real, ← EReal.coe_sub]

/-- Single-sample dual integrand
`ℒ_{ζ,ξ}(x, η) = λ * β * f*((ℓ(x; ξ) - λ c(ζ, ξ) - η)/(λ β)) + η`. -/
def dualSampleObj {E Ω : Type*} (lam beta : ℝ) (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ)
    (fStar : ℝ → ℝ) (ζ ξ : Ω) (x : E) (η : ℝ) : ℝ :=
  lam * beta * fStar ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) + η

/-- Definitional unfolding of `dualSampleObj`. -/
theorem dualSampleObj_def {E Ω : Type*} (lam beta : ℝ) (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ)
    (fStar : ℝ → ℝ) (ζ ξ : Ω) (x : E) (η : ℝ) :
    dualSampleObj lam beta ell c fStar ζ ξ x η =
      lam * beta * fStar ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) + η := by rfl

/-- Inner dual objective `ℒ_ζ(x, η) = E_{ξ ~ ν}[ℒ_{ζ,ξ}(x, η)]`. -/
def dualInnerObj {E Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (lam beta : ℝ)
    (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ) (fStar : ℝ → ℝ) (ζ : Ω) (x : E) (η : ℝ) : ℝ :=
  (∫ ξ, lam * beta * fStar ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) ∂ν) + η

/-- Definitional unfolding of `dualInnerObj`. -/
theorem dualInnerObj_def {E Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (lam beta : ℝ)
    (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ) (fStar : ℝ → ℝ) (ζ : Ω) (x : E) (η : ℝ) :
    dualInnerObj ν lam beta ell c fStar ζ x η =
      (∫ ξ, lam * beta * fStar ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) ∂ν) + η := by rfl

/-- When `ν` is a probability measure, `dualInnerObj` equals the integral of `dualSampleObj`. -/
theorem dualInnerObj_eq_integral_dualSampleObj {E Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] (lam beta : ℝ) (ell : E → Ω → ℝ)
    (c : Ω → Ω → ℝ) (fStar : ℝ → ℝ) (ζ : Ω) (x : E) (η : ℝ)
    (hint : Integrable
      (fun ξ ↦ lam * beta * fStar ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))) ν) :
    dualInnerObj ν lam beta ell c fStar ζ x η =
      ∫ ξ, dualSampleObj lam beta ell c fStar ζ ξ x η ∂ν := by
  rw [dualInnerObj_def]
  simp_rw [dualSampleObj_def]
  rw [integral_add hint (integrable_const η), integral_const]
  simp

/-- Optimal inner dual value `Ψ_ζ(x) = inf_{η ∈ ℝ} ℒ_ζ(x, η)`. -/
def dualPsi {E Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (lam beta : ℝ)
    (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ) (fStar : ℝ → ℝ) (ζ : Ω) (x : E) : ℝ :=
  sInf (Set.range (dualInnerObj ν lam beta ell c fStar ζ x))

/-- Definitional unfolding of `dualPsi`. -/
theorem dualPsi_def {E Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (lam beta : ℝ)
    (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ) (fStar : ℝ → ℝ) (ζ : Ω) (x : E) :
    dualPsi ν lam beta ell c fStar ζ x =
      sInf (Set.range (dualInnerObj ν lam beta ell c fStar ζ x)) := by rfl

/-- Whenever `ηStar` minimizes `dualInnerObj ν lam beta ell c fStar ζ x`, `dualPsi` equals
`dualInnerObj ν lam beta ell c fStar ζ x ηStar`. -/
theorem dualPsi_eq_of_isMinOn {E Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {lam beta : ℝ} {ell : E → Ω → ℝ} {c : Ω → Ω → ℝ} {fStar : ℝ → ℝ} {ζ : Ω} {x : E}
    {ηStar : ℝ} (hmin : IsMinOn (dualInnerObj ν lam beta ell c fStar ζ x) univ ηStar) :
    dualPsi ν lam beta ell c fStar ζ x = dualInnerObj ν lam beta ell c fStar ζ x ηStar := by
  rw [dualPsi_def]
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨dualInnerObj ν lam beta ell c fStar ζ x ηStar,
      by rintro _ ⟨η, rfl⟩; exact hmin (mem_univ η)⟩ ⟨ηStar, rfl⟩
  · exact le_csInf ⟨_, ⟨ηStar, rfl⟩⟩ (by rintro _ ⟨η, rfl⟩; exact hmin (mem_univ η))

/-- Outer dual objective `E_{ζ ~ P}[Ψ_ζ(x)]`. -/
def dualOuterObj {E Ω : Type*} [MeasurableSpace Ω] (P ν : Measure Ω) (lam beta : ℝ)
    (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ) (fStar : ℝ → ℝ) (x : E) : ℝ :=
  ∫ ζ, dualPsi ν lam beta ell c fStar ζ x ∂P

/-- Definitional unfolding of `dualOuterObj`. -/
theorem dualOuterObj_def {E Ω : Type*} [MeasurableSpace Ω] (P ν : Measure Ω) (lam beta : ℝ)
    (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ) (fStar : ℝ → ℝ) (x : E) :
    dualOuterObj P ν lam beta ell c fStar x =
      ∫ ζ, dualPsi ν lam beta ell c fStar ζ x ∂P := by rfl

end Dual

/-! ### Stochastic gradient estimators for inner and outer problems -/

section Estimators

/-- Single-sample inner gradient
`∇₂ ℒ_{ζ,ξ}(x, η) = 1 - (f*)'((ℓ(x; ξ) - λ c(ζ, ξ) - η)/(λ β))`. -/
def innerGradSample {E Ω : Type*} (lam beta : ℝ) (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ)
    (fStarDeriv : ℝ → ℝ) (x : E) (ζ ξ : Ω) (η : ℝ) : ℝ :=
  1 - fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))

/-- Definitional unfolding of `innerGradSample`. -/
theorem innerGradSample_def {E Ω : Type*} (lam beta : ℝ) (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ)
    (fStarDeriv : ℝ → ℝ) (x : E) (ζ ξ : Ω) (η : ℝ) :
    innerGradSample lam beta ell c fStarDeriv x ζ ξ η =
      1 - fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) := by rfl

/-- Exact inner gradient
`∇₂ ℒ_ζ(x, η) = 1 - E_{ξ ~ ν}[(f*)'((ℓ(x; ξ) - λ c(ζ, ξ) - η)/(λ β))]`. -/
def innerGradExact {E Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (lam beta : ℝ)
    (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ) (fStarDeriv : ℝ → ℝ) (x : E) (ζ : Ω) (η : ℝ) : ℝ :=
  1 - ∫ ξ, fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) ∂ν

/-- Definitional unfolding of `innerGradExact`. -/
theorem innerGradExact_def {E Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (lam beta : ℝ)
    (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ) (fStarDeriv : ℝ → ℝ) (x : E) (ζ : Ω) (η : ℝ) :
    innerGradExact ν lam beta ell c fStarDeriv x ζ η =
      1 - ∫ ξ, fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) ∂ν := by rfl

/-- When `ν` is a probability measure, `innerGradExact` equals the `ν`-expectation of
`innerGradSample`. -/
theorem innerGradExact_eq_integral {E Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] (lam beta : ℝ) (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ)
    (fStarDeriv : ℝ → ℝ) (x : E) (ζ : Ω) (η : ℝ)
    (hint : Integrable (fun ξ ↦ fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))) ν) :
    innerGradExact ν lam beta ell c fStarDeriv x ζ η =
      ∫ ξ, innerGradSample lam beta ell c fStarDeriv x ζ ξ η ∂ν := by
  rw [innerGradExact_def]
  simp_rw [innerGradSample_def]
  rw [integral_sub (integrable_const 1) hint, integral_const]
  simp

/-- Mini-batch stochastic inner gradient estimator `v^{B̃}_{x,ζ}(η)` over `B'` samples of `ξ`. -/
def innerMiniBatchGrad {E Ω : Type*} (lam beta : ℝ) (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ)
    (fStarDeriv : ℝ → ℝ) (x : E) (ζ : Ω) (η : ℝ) {B' : ℕ} (ξs : Fin B' → Ω) : ℝ :=
  1 - (B' : ℝ)⁻¹ * ∑ i : Fin B', fStarDeriv ((ell x (ξs i) - lam * c ζ (ξs i) - η) / (lam * beta))

/-- Definitional unfolding of `innerMiniBatchGrad`. -/
theorem innerMiniBatchGrad_def {E Ω : Type*} (lam beta : ℝ) (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ)
    (fStarDeriv : ℝ → ℝ) (x : E) (ζ : Ω) (η : ℝ) {B' : ℕ} (ξs : Fin B' → Ω) :
    innerMiniBatchGrad lam beta ell c fStarDeriv x ζ η ξs =
      1 - (B' : ℝ)⁻¹ *
        ∑ i : Fin B', fStarDeriv ((ell x (ξs i) - lam * c ζ (ξs i) - η) / (lam * beta)) := by rfl

/-- When `0 < B'`, `innerMiniBatchGrad` equals the empirical average of `innerGradSample`. -/
theorem innerMiniBatchGrad_eq_average {E Ω : Type*} (lam beta : ℝ) (ell : E → Ω → ℝ)
    (c : Ω → Ω → ℝ) (fStarDeriv : ℝ → ℝ) (x : E) (ζ : Ω) (η : ℝ) {B' : ℕ}
    (hB' : 0 < B') (ξs : Fin B' → Ω) :
    innerMiniBatchGrad lam beta ell c fStarDeriv x ζ η ξs =
      (B' : ℝ)⁻¹ * ∑ i : Fin B', innerGradSample lam beta ell c fStarDeriv x ζ (ξs i) η := by
  rw [innerMiniBatchGrad_def]
  simp_rw [innerGradSample_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_one, mul_sub]
  have hne : (B' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB'.ne'
  rw [inv_mul_cancel₀ hne]

/-- Single-sample outer gradient
`∇₁ ℒ_{ζ,ξ}(x, η) = (f*)'((ℓ(x; ξ) - λ c(ζ, ξ) - η)/(λ β)) • ∇ℓ(x; ξ)`. -/
def outerGradSample {E Ω : Type*} [SMul ℝ E] (lam beta : ℝ) (ell : E → Ω → ℝ)
    (gradEll : E → Ω → E) (c : Ω → Ω → ℝ) (fStarDeriv : ℝ → ℝ)
    (x : E) (ζ ξ : Ω) (η : ℝ) : E :=
  fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) • gradEll x ξ

/-- Definitional unfolding of `outerGradSample`. -/
theorem outerGradSample_def {E Ω : Type*} [SMul ℝ E] (lam beta : ℝ) (ell : E → Ω → ℝ)
    (gradEll : E → Ω → E) (c : Ω → Ω → ℝ) (fStarDeriv : ℝ → ℝ)
    (x : E) (ζ ξ : Ω) (η : ℝ) :
    outerGradSample lam beta ell gradEll c fStarDeriv x ζ ξ η =
      fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) • gradEll x ξ := by rfl

/-- Exact conditional outer gradient `∇₁ ℒ_ζ(x, η) = E_{ξ ~ ν}[∇₁ ℒ_{ζ,ξ}(x, η)]`. -/
def outerGradExact {E Ω : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure Ω) (lam beta : ℝ) (ell : E → Ω → ℝ) (gradEll : E → Ω → E)
    (c : Ω → Ω → ℝ) (fStarDeriv : ℝ → ℝ) (x : E) (ζ : Ω) (η : ℝ) : E :=
  ∫ ξ, outerGradSample lam beta ell gradEll c fStarDeriv x ζ ξ η ∂ν

/-- Definitional unfolding of `outerGradExact`. -/
theorem outerGradExact_def {E Ω : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ν : Measure Ω) (lam beta : ℝ) (ell : E → Ω → ℝ) (gradEll : E → Ω → E)
    (c : Ω → Ω → ℝ) (fStarDeriv : ℝ → ℝ) (x : E) (ζ : Ω) (η : ℝ) :
    outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ η =
      ∫ ξ, outerGradSample lam beta ell gradEll c fStarDeriv x ζ ξ η ∂ν := by rfl

/-- Mini-batch stochastic outer gradient estimator `ĝ^B(x; ζ; ξ_{1:B}; η)` using a single `ζ`
and `B` samples `ξ₁, ..., ξ_B`. -/
def outerMiniBatchGrad {E Ω : Type*} [AddCommMonoid E] [Module ℝ E] (lam beta : ℝ)
    (ell : E → Ω → ℝ) (gradEll : E → Ω → E) (c : Ω → Ω → ℝ) (fStarDeriv : ℝ → ℝ)
    (x : E) (ζ : Ω) (η : ℝ) {B : ℕ} (ξs : Fin B → Ω) : E :=
  (B : ℝ)⁻¹ • ∑ i : Fin B, outerGradSample lam beta ell gradEll c fStarDeriv x ζ (ξs i) η

/-- Definitional unfolding of `outerMiniBatchGrad`. -/
theorem outerMiniBatchGrad_def {E Ω : Type*} [AddCommMonoid E] [Module ℝ E] (lam beta : ℝ)
    (ell : E → Ω → ℝ) (gradEll : E → Ω → E) (c : Ω → Ω → ℝ) (fStarDeriv : ℝ → ℝ)
    (x : E) (ζ : Ω) (η : ℝ) {B : ℕ} (ξs : Fin B → Ω) :
    outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x ζ η ξs =
      (B : ℝ)⁻¹ • ∑ i : Fin B,
        outerGradSample lam beta ell gradEll c fStarDeriv x ζ (ξs i) η := by rfl

end Estimators

/-! ### Standing assumptions (Assumptions 1 and 2) -/

section Assumptions

/-- Uniform `G`-Lipschitz continuity and `L`-smoothness of `ell(·; ξ)` for all `ξ : Ω`. -/
def HasLipschitzSmoothLoss {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G L : ℝ) (ell : E → Ω → ℝ) (gradEll : E → Ω → E) : Prop :=
  0 < G ∧ 0 ≤ L ∧
  (∀ ξ x y, |ell x ξ - ell y ξ| ≤ G * ‖x - y‖) ∧
  (∀ ξ, HasLipschitzGrad L (fun z ↦ ell z ξ) (fun z ↦ gradEll z ξ))

/-- Definitional unfolding of `HasLipschitzSmoothLoss`. -/
theorem hasLipschitzSmoothLoss_def {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G L : ℝ) (ell : E → Ω → ℝ) (gradEll : E → Ω → E) :
    HasLipschitzSmoothLoss G L ell gradEll =
      (0 < G ∧ 0 ≤ L ∧
      (∀ ξ x y, |ell x ξ - ell y ξ| ≤ G * ‖x - y‖) ∧
      (∀ ξ, HasLipschitzGrad L (fun z ↦ ell z ξ) (fun z ↦ gradEll z ξ))) := by rfl

/-- Characterization of `HasLipschitzSmoothLoss`. -/
@[simp]
theorem hasLipschitzSmoothLoss_iff {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G L : ℝ} {ell : E → Ω → ℝ} {gradEll : E → Ω → E} :
    HasLipschitzSmoothLoss G L ell gradEll ↔
      0 < G ∧ 0 ≤ L ∧
      (∀ ξ x y, |ell x ξ - ell y ξ| ≤ G * ‖x - y‖) ∧
      (∀ ξ, HasLipschitzGrad L (fun z ↦ ell z ξ) (fun z ↦ gradEll z ξ)) := Iff.rfl

/-- From `G`-Lipschitzness and Fréchet differentiability of `ell(·; ξ)`, its gradient norm is
uniformly bounded by `G`. -/
theorem norm_gradEll_le {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G L : ℝ} {ell : E → Ω → ℝ} {gradEll : E → Ω → E}
    (h : HasLipschitzSmoothLoss G L ell gradEll) (x : E) (ξ : Ω) :
    ‖gradEll x ξ‖ ≤ G := by
  have hG : 0 ≤ G := h.1.le
  have hlip : LipschitzOnWith (Real.toNNReal G) (fun z ↦ ell z ξ) univ := by
    refine LipschitzOnWith.of_dist_le_mul fun y _ z _ ↦ ?_
    simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal G hG] using h.2.2.1 ξ y z
  have hd : HasFDerivAt (fun z ↦ ell z ξ) (innerSL ℝ (gradEll x ξ)) x :=
    (h.2.2.2 ξ).hasFDerivAt x
  have hnorm : ‖innerSL ℝ (gradEll x ξ)‖ ≤ Real.toNNReal G :=
    hd.le_of_lipschitzOn Filter.univ_mem hlip
  rw [innerSL_apply_norm, Real.coe_toNNReal G hG] at hnorm
  exact hnorm

/-- `C^1`, `M`-smooth, monotone, and convex conjugate `f* : ℝ → ℝ`. -/
def HasSmoothMonotoneConj (M : ℝ) (fStar fStarDeriv : ℝ → ℝ) : Prop :=
  0 < M ∧
  ConvexOn ℝ univ fStar ∧
  (∀ u, HasDerivAt fStar (fStarDeriv u) u) ∧
  (∀ u v, |fStarDeriv u - fStarDeriv v| ≤ M * |u - v|) ∧
  (∀ u, 0 ≤ fStarDeriv u)

/-- Definitional unfolding of `HasSmoothMonotoneConj`. -/
theorem hasSmoothMonotoneConj_def (M : ℝ) (fStar fStarDeriv : ℝ → ℝ) :
    HasSmoothMonotoneConj M fStar fStarDeriv =
      (0 < M ∧ ConvexOn ℝ univ fStar ∧ (∀ u, HasDerivAt fStar (fStarDeriv u) u) ∧
      (∀ u v, |fStarDeriv u - fStarDeriv v| ≤ M * |u - v|) ∧
      (∀ u, 0 ≤ fStarDeriv u)) := by rfl

/-- Characterization of `HasSmoothMonotoneConj`. -/
@[simp]
theorem hasSmoothMonotoneConj_iff {M : ℝ} {fStar fStarDeriv : ℝ → ℝ} :
    HasSmoothMonotoneConj M fStar fStarDeriv ↔
      0 < M ∧ ConvexOn ℝ univ fStar ∧ (∀ u, HasDerivAt fStar (fStarDeriv u) u) ∧
      (∀ u v, |fStarDeriv u - fStarDeriv v| ≤ M * |u - v|) ∧
      (∀ u, 0 ≤ fStarDeriv u) := Iff.rfl

/-- For `HasSmoothMonotoneConj`, `fStarDeriv` is monotone nondecreasing (since `fStar` is convex
and differentiable). -/
theorem monotone_fStarDeriv {M : ℝ} {fStar fStarDeriv : ℝ → ℝ}
    (hf : HasSmoothMonotoneConj M fStar fStarDeriv) : Monotone fStarDeriv := by
  intro u v huv
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  have hf_fderiv : ∀ z : ℝ, HasFDerivAt fStar (innerSL ℝ (fStarDeriv z)) z := by
    intro z
    have hdz := (hf.2.2.1 z).hasFDerivAt
    convert hdz using 1
    ext
    simp [innerSL_apply_apply, mul_comm]
  have h1 := hf.2.1.add_inner_le_of_hasFDerivAt (hf_fderiv u) v
  have h2 := hf.2.1.add_inner_le_of_hasFDerivAt (hf_fderiv v) u
  simp only [RCLike.inner_apply, conj_trivial] at h1 h2
  have hmul : 0 ≤ (v - u) * (fStarDeriv v - fStarDeriv u) := by linarith
  have hpos : 0 < v - u := sub_pos.mpr hlt
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul hpos)

/-- Regularity conditions for nonconvex `G`-Lipschitz `L`-smooth loss `ell`, `C^1` `M`-smooth
monotone convex conjugate `f*`, integrability/interchange regularity, attainment of inner minima,
and boundedness below of `E_ζ[Ψ_ζ(x)]`. -/
def Assumption1 {E Ω : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P ν : Measure Ω) (lam beta G L M : ℝ)
    (ell : E → Ω → ℝ) (gradEll : E → Ω → E) (c : Ω → Ω → ℝ)
    (fStar fStarDeriv : ℝ → ℝ) : Prop :=
  0 < lam ∧ 0 < beta ∧
  HasLipschitzSmoothLoss G L ell gradEll ∧
  HasSmoothMonotoneConj M fStar fStarDeriv ∧
  (∀ x ζ η, Integrable
    (fun ξ ↦ lam * beta * fStar ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))) ν) ∧
  (∀ x ζ η, Integrable (fun ξ ↦ fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))) ν) ∧
  (∀ x, AEStronglyMeasurable (fun ξ ↦ gradEll x ξ) ν) ∧
  (∀ x ζ, ∃ ηStar, IsMinOn (dualInnerObj ν lam beta ell c fStar ζ x) univ ηStar) ∧
  (∀ x, Integrable (fun ζ ↦ dualPsi ν lam beta ell c fStar ζ x) P) ∧
  BddBelow (Set.range (dualOuterObj P ν lam beta ell c fStar))

/-- Definitional unfolding of `Assumption1`. -/
theorem assumption1_def {E Ω : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P ν : Measure Ω) (lam beta G L M : ℝ)
    (ell : E → Ω → ℝ) (gradEll : E → Ω → E) (c : Ω → Ω → ℝ)
    (fStar fStarDeriv : ℝ → ℝ) :
    Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv =
      (0 < lam ∧ 0 < beta ∧
      HasLipschitzSmoothLoss G L ell gradEll ∧
      HasSmoothMonotoneConj M fStar fStarDeriv ∧
      (∀ x ζ η, Integrable
        (fun ξ ↦ lam * beta * fStar ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))) ν) ∧
      (∀ x ζ η, Integrable
        (fun ξ ↦ fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))) ν) ∧
      (∀ x, AEStronglyMeasurable (fun ξ ↦ gradEll x ξ) ν) ∧
      (∀ x ζ, ∃ ηStar, IsMinOn (dualInnerObj ν lam beta ell c fStar ζ x) univ ηStar) ∧
      (∀ x, Integrable (fun ζ ↦ dualPsi ν lam beta ell c fStar ζ x) P) ∧
      BddBelow (Set.range (dualOuterObj P ν lam beta ell c fStar))) := by rfl

/-- Characterization of `Assumption1`. -/
@[simp]
theorem assumption1_iff {E Ω : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P ν : Measure Ω} {lam beta G L M : ℝ}
    {ell : E → Ω → ℝ} {gradEll : E → Ω → E} {c : Ω → Ω → ℝ}
    {fStar fStarDeriv : ℝ → ℝ} :
    Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv ↔
      0 < lam ∧ 0 < beta ∧
      HasLipschitzSmoothLoss G L ell gradEll ∧
      HasSmoothMonotoneConj M fStar fStarDeriv ∧
      (∀ x ζ η, Integrable
        (fun ξ ↦ lam * beta * fStar ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))) ν) ∧
      (∀ x ζ η, Integrable
        (fun ξ ↦ fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))) ν) ∧
      (∀ x, AEStronglyMeasurable (fun ξ ↦ gradEll x ξ) ν) ∧
      (∀ x ζ, ∃ ηStar, IsMinOn (dualInnerObj ν lam beta ell c fStar ζ x) univ ηStar) ∧
      (∀ x, Integrable (fun ζ ↦ dualPsi ν lam beta ell c fStar ζ x) P) ∧
      BddBelow (Set.range (dualOuterObj P ν lam beta ell c fStar)) := Iff.rfl

/-- Bounded second moments (`L²` measurability and variance bounds) for `ℓ(x; ξ)` over `ξ ~ ν`
and for `c(ζ, ξ)` over both `ξ ~ ν` and `ζ ~ P`. -/
def Assumption2 {E Ω : Type*} [MeasurableSpace Ω] (P ν : Measure Ω)
    (sigma delta : ℝ) (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ) : Prop :=
  0 < sigma ∧ 0 < delta ∧
  (∀ x, MemLp (fun ξ ↦ ell x ξ) 2 ν ∧ variance (fun ξ ↦ ell x ξ) ν ≤ sigma ^ 2) ∧
  (∀ ζ, MemLp (fun ξ ↦ c ζ ξ) 2 ν ∧ variance (fun ξ ↦ c ζ ξ) ν ≤ delta ^ 2) ∧
  (∀ ξ, MemLp (fun ζ ↦ c ζ ξ) 2 P ∧ variance (fun ζ ↦ c ζ ξ) P ≤ delta ^ 2)

/-- Definitional unfolding of `Assumption2`. -/
theorem assumption2_def {E Ω : Type*} [MeasurableSpace Ω] (P ν : Measure Ω)
    (sigma delta : ℝ) (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ) :
    Assumption2 P ν sigma delta ell c =
      (0 < sigma ∧ 0 < delta ∧
      (∀ x, MemLp (fun ξ ↦ ell x ξ) 2 ν ∧ variance (fun ξ ↦ ell x ξ) ν ≤ sigma ^ 2) ∧
      (∀ ζ, MemLp (fun ξ ↦ c ζ ξ) 2 ν ∧ variance (fun ξ ↦ c ζ ξ) ν ≤ delta ^ 2) ∧
      (∀ ξ, MemLp (fun ζ ↦ c ζ ξ) 2 P ∧ variance (fun ζ ↦ c ζ ξ) P ≤ delta ^ 2)) := by rfl

/-- Characterization of `Assumption2`. -/
@[simp]
theorem assumption2_iff {E Ω : Type*} [MeasurableSpace Ω] {P ν : Measure Ω}
    {sigma delta : ℝ} {ell : E → Ω → ℝ} {c : Ω → Ω → ℝ} :
    Assumption2 P ν sigma delta ell c ↔
      0 < sigma ∧ 0 < delta ∧
      (∀ x, MemLp (fun ξ ↦ ell x ξ) 2 ν ∧ variance (fun ξ ↦ ell x ξ) ν ≤ sigma ^ 2) ∧
      (∀ ζ, MemLp (fun ξ ↦ c ζ ξ) 2 ν ∧ variance (fun ξ ↦ c ζ ξ) ν ≤ delta ^ 2) ∧
      (∀ ξ, MemLp (fun ζ ↦ c ζ ξ) 2 P ∧ variance (fun ζ ↦ c ζ ξ) P ≤ delta ^ 2) := Iff.rfl

end Assumptions

/-! ### Support mismatch property (Examples 1 and 2) -/

section SupportMismatch

/-- Unlike ordinary `f`-divergence `D_f(Q ∣ P)` (which equals `⊤` whenever `Q ≪̸ P`), the
generalized Sinkhorn distance `W_β(P, Q)` remains finite whenever `Q ≪ ν`, `D_f(Q ∣ ν) < ⊤`,
and `c` is integrable under the independent coupling `P ⊗ Q`. -/
theorem generalizedSinkhornDist_lt_top_of_not_ac {Ω : Type*} [MeasurableSpace Ω]
    {P Q ν : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure ν] {beta : ℝ} {c : Ω → Ω → ℝ}
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hc : Integrable (fun p : Ω × Ω ↦ c p.1 p.2) (P.prod Q))
    (hfDiv : fDiv f Q ν < ⊤) :
    generalizedSinkhornDist P Q ν beta c f < ⊤ := by
  have hPQ_coup : IsCoupling (P.prod Q) P Q := ⟨Measure.fst_prod, Measure.snd_prod⟩
  have hle : generalizedSinkhornDist P Q ν beta c f ≤
      couplingSinkhornObj P ν beta c f (P.prod Q) :=
    generalizedSinkhornDist_le hPQ_coup hc
  have hswap_le : fDiv f (P.prod Q) (P.prod ν) ≤ fDiv f Q ν := by
    have h1 : (Q.prod P).map Prod.swap = P.prod Q := Measure.prod_swap
    have h2 : (ν.prod P).map Prod.swap = P.prod ν := Measure.prod_swap
    rw [← h1, ← h2]
    refine (fDiv_map_le hf hf1 (Q.prod P) (ν.prod P) measurable_swap).trans_eq ?_
    rw [← Measure.compProd_const (μ := Q) (ν := P),
      ← Measure.compProd_const (μ := ν) (ν := P)]
    exact fDiv_compProd_left hf Q ν (Kernel.const Ω P)
  have hfDiv_prod : fDiv f (P.prod Q) (P.prod ν) < ⊤ := lt_of_le_of_lt hswap_le hfDiv
  refine lt_of_le_of_lt hle ?_
  rw [couplingSinkhornObj_def, ← EReal.coe_ennreal_toReal hfDiv_prod.ne, ← EReal.coe_mul,
    ← EReal.coe_add]
  exact EReal.coe_lt_top _

/-- Concrete witness on `Bool` of disjoint supports (`Q ≪̸ P`): for `P = δ_false`, `Q = δ_true`,
and `ν` uniform on `Bool`, `fDiv (fun t ↦ (t - 1)^2) Q P = ⊤` while
`generalizedSinkhornDist P Q ν 1 c (fun t ↦ (t - 1)^2) < ⊤`. -/
theorem exists_bool_sinkhorn_lt_top_of_fDiv_eq_top :
    let P : Measure Bool := Measure.dirac false
    let Q : Measure Bool := Measure.dirac true
    let ν : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let c : Bool → Bool → ℝ := fun a b ↦ if a = b then 0 else 1
    let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
    ¬ Q ≪ P ∧ fDiv f Q P = ⊤ ∧ generalizedSinkhornDist P Q ν 1 c f < ⊤ := by
  intro P Q ν c f
  have hnot : ¬ Q ≪ P := by
    intro h
    have hP0 : P {true} = 0 := by simp [P]
    have hQ0 : Q {true} = 0 := h hP0
    simp [Q] at hQ0
  have hfDiv_top : fDiv f Q P = ⊤ := fDiv_of_not_ac f hnot
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp [ν, ENNReal.inv_two_add_inv_two]
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f := by
    refine ⟨convex_Ioi 0, fun x _ y _ u v hu hv huv ↦ ?_⟩
    have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ univ (fun z : ℝ ↦ z ^ 2)).2
      (mem_univ (x - 1)) (mem_univ (y - 1)) hu hv huv
    simp only [smul_eq_mul] at h ⊢
    rwa [show u * (x - 1) + v * (y - 1) = u * x + v * y - 1 by linarith] at h
  have hQν : Q ≪ ν := by
    refine TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun b ↦ ?_
    cases b <;> simp [ν]
  have hfDiv_lt : fDiv f Q ν < ⊤ := by
    rw [fDiv_sub_one_sq, chiSqDiv_of_ac hQν, lintegral_fintype, Fintype.sum_bool]
    have hfin : ∀ b : Bool, ENNReal.ofReal (((Q.rnDeriv ν b).toReal - 1) ^ 2) * ν {b} < ⊤ :=
      fun b ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν {b})
    exact ENNReal.add_lt_top.mpr ⟨hfin true, hfin false⟩
  have hc_int : Integrable (fun p : Bool × Bool ↦ c p.1 p.2) (P.prod Q) :=
    Integrable.of_finite
  exact ⟨hnot, hfDiv_top,
    generalizedSinkhornDist_lt_top_of_not_ac hcvx (by simp [f]) hc_int hfDiv_lt⟩

end SupportMismatch

end Papers.arxiv_2503_22923
