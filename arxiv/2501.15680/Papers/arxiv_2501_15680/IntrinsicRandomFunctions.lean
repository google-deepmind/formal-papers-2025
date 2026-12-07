/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongwook Kim, "Random Processes with
   Stationary Increments and Intrinsic Random Functions on the Real Line", arXiv:2501.15680,
   https://arxiv.org/abs/2501.15680, DOI: https://doi.org/10.1002/sta4.70128. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2501_15680.AllowableMeasures

import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Stationary Processes, Stationary-Increment Processes, and Intrinsic Random Functions

This module formalizes the stochastic-process foundations, stationarity hierarchy, structure
functions, intrinsic covariance functions, and forward equivalence theorems on `ℝ` for Jongwook Kim,
*Random Processes with Stationary Increments and Intrinsic Random Functions on the Real Line*
(`arXiv:2501.15680v2`, `arXiv:2501.15680`):

1. **Mean-square process embedding and signed-measure pairing**: the canonical `L²(P)` curve
   `processToL2 P X : ℝ → Lp ℝ 2 P` of a real-valued random process `X : ℝ → Ω → ℝ`, continuity
   in quadratic mean (`ContinuousInQM`), Banach-space vector-measure pairing `processIntegral P X μ`
   realizing `X(λ) = ∫ X(t) λ(dt)` in `Lp ℝ 2 P`, finite-difference specialization, and Hilbert
   continuous-linear-map expectation, inner-product, and covariance interchange theorems.
2. **Weak stationarity (`IsWeaklyStationary`)**: shift invariance of mean and covariance on `ℝ`,
   lag representation `cov[X t, X s; P] = cov[X (t - s), X 0; P]`, evenness, and continuity of the
   autocovariance function under quadratic-mean continuity.
3. **Random processes with stationary increments (`IsRPSI`) and structure functions**: `I(d)`
   processes whose `d`-th backward differences `backDiff d ι X` are weakly stationary, base case
   `I(0)` equivalence with weak stationarity, order-raising `I(d) → I(d + 1)`, the structure
   function `structureFnAt` / `structureFn`, variogram and first-order specializations, and Gram
   positive semi-definiteness.
4. **Intrinsic random functions (`IsIRF`) and intrinsic covariance functions
   (`IsIntrinsicCovarianceFn`)**: `IRF(d)` shift invariance of mean and covariance across allowable
   signed measures `Λ_d`, order monotonicity `d₁ ≤ d₂ → IRF(d₁) → IRF(d₂)`, continuous ICF
   integrability criterion, and polynomial non-uniqueness modulo degree `< d`.
5. **Difference-measure allowability, stationarity lifting, `IRF(d) → I(d)`, and ICF-structure
   function identities**: allowability and `L²` / a.e. evaluation of `diffAllowableMeasure`,
   stationarity of `Y(λ)` for weakly stationary quadratic-mean continuous `Y`, equivalence
   `IRF(0) ↔ IsWeaklyStationary`, the forward implication `IsIRF P X d → IsRPSI P X d` together with
   cross-step shift invariance of `structureFnAt`, and the centered vs. uncentered ICF difference
   identities together with a Gaussian counterexample refuting the uncentered formula under nonzero
   polynomial drift.

## Main declarations

* `Papers.arxiv_2501_15680.processToL2`: canonical `L²(P)` curve associated to
  `X : ℝ → Ω → ℝ`.
* `Papers.arxiv_2501_15680.ContinuousInQM`: second-order processes whose `L²(P)` curve
  is continuous.
* `Papers.arxiv_2501_15680.processIntegral`: `L²(P)` vector-measure integral
  `X(μ) = signedIntegral μ (processToL2 P X)`.
* `Papers.arxiv_2501_15680.integral_processIntegral`,
  `Papers.arxiv_2501_15680.inner_processIntegral`,
  `Papers.arxiv_2501_15680.covariance_processIntegral`: expectation, `L²` inner-product,
  and covariance interchange with `processIntegral`.
* `Papers.arxiv_2501_15680.IsWeaklyStationary`: weak (second-order) stationarity on `ℝ`.
* `Papers.arxiv_2501_15680.IsRPSI`: random processes with stationary `d`-th increments
  `I(d)`.
* `Papers.arxiv_2501_15680.structureFnAt`,
  `Papers.arxiv_2501_15680.structureFn`: `d`-th order structure function and its
  positive semi-definiteness (`posSemidef_structureFnAt`, `IsRPSI.posSemidef_structureFn_diag`).
* `Papers.arxiv_2501_15680.IsIRF`: intrinsic random functions `IRF(d)` on `ℝ`.
* `Papers.arxiv_2501_15680.IsIntrinsicCovarianceFn`: intrinsic (generalized) covariance
  functions of order `d`.
* `Papers.arxiv_2501_15680.IsWeaklyStationary.isIRF`,
  `Papers.arxiv_2501_15680.IsWeaklyStationary.isIntrinsicCovarianceFn`: lifting of
  weakly stationary quadratic-mean continuous processes to `IRF(d)` with ICF `h ↦ cov[Y h, Y 0; P]`.
* `Papers.arxiv_2501_15680.isIRF_zero_iff_isWeaklyStationary`: equivalence of `IRF(0)`
  and weak stationarity under quadratic-mean continuity.
* `Papers.arxiv_2501_15680.IsIRF.isRPSI`,
  `Papers.arxiv_2501_15680.IsIRF.structureFnAt_eq_structureFn`: every `IRF(d)` process is
  `I(d)` with shift-invariant cross-step structure function.
* `Papers.arxiv_2501_15680.icfBackDiffSum`,
  `Papers.arxiv_2501_15680.IsIntrinsicCovarianceFn.cov_backDiff_eq`,
  `Papers.arxiv_2501_15680.IsIntrinsicCovarianceFn.expect_backDiff_mul_eq_iff`,
  `Papers.arxiv_2501_15680.exists_irf_one_icf_not_expect_backDiff_mul_eq`: centered ICF
  identity for differenced covariances, exact zero-mean characterization of the uncentered second
  moment identity, and compiling Gaussian counterexample with nonzero linear drift.

## Source correspondence

* `\label{def:random_process_stationary_increment}` (Section 2.1, lines 110–120): `IsRPSI`,
  `isRPSI_zero_iff`, `IsRPSI.succ`, `structureFnAt`, `structureFn`, `IsRPSI.structureFnAt_diag_eq`,
  `structureFnAt_one_zero_lag`, `structureFnAt_one_variogram`, `posSemidef_structureFnAt`,
  `IsRPSI.posSemidef_structureFn_diag`.
* `\label{def:irf_temporal}` (Section 2.2, lines 266–272): `processToL2`, `processIntegral`,
  `IsIRF`, `IsIRF.mono`.
* Unlabelled remark on `IRF(0)` (Section 2.2, lines 276–278): `IsIRF.isWeaklyStationary_of_zero`,
  `isIRF_zero_iff_isWeaklyStationary`.
* `\label{def:icf}` (Section 2.2, lines 282–288): `IsIntrinsicCovarianceFn`,
  `IsIntrinsicCovarianceFn.of_continuous`, `IsIntrinsicCovarianceFn.add_poly_sub`.
* `\label{lemm:allowable_measure_delta}` (Section 3, lines 320–336):
  `allowable_and_processIntegral_diffAllowableMeasure`.
* `\label{def:Stationarity}` (Section 3, lines 353–360): `IsWeaklyStationary`,
  `IsWeaklyStationary.mean_eq_zero_at`, `IsWeaklyStationary.cov_eq_sub`,
  `IsWeaklyStationary.cov_neg`, `IsWeaklyStationary.continuous_cov_of_continuousInQM`.
* `\label{lemm:stationary}` (Section 3, lines 364–397):
  `IsWeaklyStationary.mean_processIntegral_shift`, `IsWeaklyStationary.cov_processIntegral_shift`,
  `IsWeaklyStationary.isIRF`, `IsWeaklyStationary.isIntrinsicCovarianceFn`.
* `\label{thm:irf_rpsi}` forward implication `(\Rightarrow)` (Section 3, lines 414–430):
  `IsIRF.isRPSI`, `IsIRF.structureFnAt_eq_structureFn`, `IsIRF.posSemidef_structureFn`.
* `\label{rmk:structure_fn_and_ICF}` (Section 3, lines 463–472): `icfBackDiffSum`,
  `icfBackDiffSum_one_unit`, `IsIntrinsicCovarianceFn.cov_backDiff_eq`,
  `IsIntrinsicCovarianceFn.expect_backDiff_mul_eq_iff`,
  `IsIntrinsicCovarianceFn.expect_backDiff_mul_eq_of_mean_zero`.

## Formalization Notes

* **Discrepancy in `\label{rmk:structure_fn_and_ICF}` (lines 463–472)**: the source equates the
  uncentered structure-function expectation `E[Δ_{ι₁}^d X(t) · Δ_{ι₂}^d X(s)]` directly with the
  alternating binomial sum of the intrinsic covariance function `K((t - k₁ ι₁) - (s - k₂ ι₂))`.
  Because `K` governs the centered covariance `Cov(X(λ₁), X(λ₂))` and allowable
  measures of order `d` annihilate polynomials only of degree strictly less than `d` while
  `Δ_ι^d (t ↦ t ^ d) = d! · ι ^ d ≠ 0`, an `IRF(d)` process with a deterministic degree-`d`
  polynomial drift `c · t ^ d` (`c ≠ 0`) has nonzero increment mean `E[Δ_ι^d X(t)] = c · d! · ι ^ d`
  unchanged covariance/ICF, and satisfies
  `E[Δ_{ι₁}^d X(t) · Δ_{ι₂}^d X(s)] = Cov(...) + E[Δ_{ι₁}^d X(t)] · E[Δ_{ι₂}^d X(s)]`.
  We prove the unconditional centered identity (`IsIntrinsicCovarianceFn.cov_backDiff_eq`), the
  exact zero-mean equivalence (`IsIntrinsicCovarianceFn.expect_backDiff_mul_eq_iff`), and a
  compiling non-degenerate Gaussian counterexample at `d = 1`
  (`exists_irf_one_icf_not_expect_backDiff_mul_eq`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_15680

open MeasureTheory ProbabilityTheory Polynomial
open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory

/-! ### 1. Mean-square process embedding and signed-measure pairing -/

section ProcessEmbedding

/-- Pointwise evaluation of `backDiff d ι X t` at `ω : Ω` commutes with `backDiff`. -/
@[simp] theorem backDiff_pi_apply {Ω : Type*} (d : ℕ) (ι : ℝ) (X : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    backDiff d ι X t ω = backDiff d ι (fun s ↦ X s ω) t := by
  let evalω : (Ω → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ f ω, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact map_backDiff evalω d ι X t

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Canonical `L²(P)` curve associated to a real-valued stochastic process `X : ℝ → Ω → ℝ`, mapping
`t` to `(h : MemLp (X t) 2 P).toLp (X t)` when `X t` is square-integrable and `0` otherwise. -/
def processToL2 (P : Measure Ω) (X : ℝ → Ω → ℝ) (t : ℝ) : Lp ℝ 2 P := by
  classical exact if h : MemLp (X t) 2 P then h.toLp (X t) else 0

theorem processToL2_def (P : Measure Ω) (X : ℝ → Ω → ℝ) (t : ℝ) :
    processToL2 P X t = by classical exact if h : MemLp (X t) 2 P then h.toLp (X t) else 0 := rfl

/-- When `X t` belongs to `L²(P)`, `processToL2 P X t` is `(h.toLp (X t))`. -/
theorem processToL2_of_memLp {P : Measure Ω} {X : ℝ → Ω → ℝ} {t : ℝ} (h : MemLp (X t) 2 P) :
    processToL2 P X t = h.toLp (X t) := by
  simp [processToL2, h]

/-- When `X t` belongs to `L²(P)`, `processToL2 P X t` agrees `P`-almost everywhere with `X t`. -/
theorem coeFn_processToL2 {P : Measure Ω} {X : ℝ → Ω → ℝ} {t : ℝ} (h : MemLp (X t) 2 P) :
    ⇑(processToL2 P X t) =ᵐ[P] X t := by
  rw [processToL2_of_memLp h]
  exact h.coeFn_toLp

/-- Expectation of `processToL2 P X t` agrees with the Bochner integral `P[X t]` whenever
`MemLp (X t) 2 P`. -/
theorem integral_processToL2 {P : Measure Ω} {X : ℝ → Ω → ℝ} {t : ℝ} (h : MemLp (X t) 2 P) :
    P[processToL2 P X t] = P[X t] :=
  integral_congr_ae (coeFn_processToL2 h)

/-- The `L²(P)` inner product of `processToL2 P X t` and `processToL2 P Y s` equals the second
cross-moment `∫ ω, X t ω * Y s ω ∂P`. -/
theorem inner_processToL2_pair {P : Measure Ω} {X Y : ℝ → Ω → ℝ} {t s : ℝ}
    (ht : MemLp (X t) 2 P) (hs : MemLp (Y s) 2 P) :
    ⟪processToL2 P X t, processToL2 P Y s⟫_ℝ = ∫ ω, X t ω * Y s ω ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_processToL2 ht, coeFn_processToL2 hs] with ω hωt hωs
  simp [hωt, hωs, mul_comm]

/-- The `L²(P)` inner product of `processToL2 P X t` and `processToL2 P X s` equals the second
cross-moment `∫ ω, X t ω * X s ω ∂P`. -/
theorem inner_processToL2 {P : Measure Ω} {X : ℝ → Ω → ℝ} {t s : ℝ}
    (ht : MemLp (X t) 2 P) (hs : MemLp (X s) 2 P) :
    ⟪processToL2 P X t, processToL2 P X s⟫_ℝ = ∫ ω, X t ω * X s ω ∂P :=
  inner_processToL2_pair ht hs

/-- Covariance of `processToL2 P X` at `t` and `s` agrees with `cov[X t, X s; P]`. -/
theorem covariance_processToL2 {P : Measure Ω} {X : ℝ → Ω → ℝ} {t s : ℝ}
    (ht : MemLp (X t) 2 P) (hs : MemLp (X s) 2 P) :
    cov[processToL2 P X t, processToL2 P X s; P] = cov[X t, X s; P] := by
  rw [ProbabilityTheory.covariance, ProbabilityTheory.covariance,
    integral_processToL2 ht, integral_processToL2 hs]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_processToL2 ht, coeFn_processToL2 hs] with ω hωt hωs
  rw [hωt, hωs]

/-- Squared `L²(P)` distance between `processToL2 P X t` and `processToL2 P X s` equals the
mean-square increment `∫ ω, (X t ω - X s ω) ^ 2 ∂P`. -/
theorem norm_processToL2_sub_sq {P : Measure Ω} {X : ℝ → Ω → ℝ} {t s : ℝ}
    (ht : MemLp (X t) 2 P) (hs : MemLp (X s) 2 P) :
    ‖processToL2 P X t - processToL2 P X s‖ ^ 2 = ∫ ω, (X t ω - X s ω) ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (processToL2 P X t) (processToL2 P X s),
    coeFn_processToL2 ht, coeFn_processToL2 hs] with ω hsub hωt hωs
  rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, hωt, hωs, sq]

/-- A real-valued stochastic process `X : ℝ → Ω → ℝ` is continuous in quadratic mean with respect to
`P` if every marginal `X t` belongs to `L²(P)` and the induced map `processToL2 P X : ℝ → Lp ℝ 2 P`
is continuous. -/
def ContinuousInQM (P : Measure Ω) (X : ℝ → Ω → ℝ) : Prop :=
  (∀ t : ℝ, MemLp (X t) 2 P) ∧ Continuous (processToL2 P X)

theorem continuousInQM_def (P : Measure Ω) (X : ℝ → Ω → ℝ) :
    ContinuousInQM P X = ((∀ t : ℝ, MemLp (X t) 2 P) ∧ Continuous (processToL2 P X)) := rfl

@[simp, grind =] theorem continuousInQM_iff {P : Measure Ω} {X : ℝ → Ω → ℝ} :
    ContinuousInQM P X ↔ (∀ t : ℝ, MemLp (X t) 2 P) ∧ Continuous (processToL2 P X) := Iff.rfl

/-- Every quadratic-mean continuous process has `L²(P)` marginals at all times. -/
theorem ContinuousInQM.memLp {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : ContinuousInQM P X) (t : ℝ) :
    MemLp (X t) 2 P :=
  hX.1 t

/-- Every quadratic-mean continuous process defines a continuous curve in `Lp ℝ 2 P`. -/
theorem ContinuousInQM.continuous_processToL2 {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX : ContinuousInQM P X) : Continuous (processToL2 P X) :=
  hX.2

/-- If `X` is continuous in quadratic mean and `μ` has compact support, then `processToL2 P X` is
vector-measure integrable against `μ`. -/
theorem ContinuousInQM.integrable_of_hasCompactSupport {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX : ContinuousInQM P X) {μ : SignedMeasure ℝ} (hμ : HasCompactSupportSignedMeasure μ) :
    μ.Integrable (processToL2 P X) :=
  hμ.integrable_of_continuous hX.2

/-- Pairing `X(μ)` of a second-order stochastic process `X` with a real signed measure `μ` on `ℝ`,
defined as the `Lp ℝ 2 P`-valued vector-measure integral `signedIntegral μ (processToL2 P X)`. -/
def processIntegral (P : Measure Ω) (X : ℝ → Ω → ℝ) (μ : SignedMeasure ℝ) : Lp ℝ 2 P :=
  signedIntegral μ (processToL2 P X)

theorem processIntegral_def (P : Measure Ω) (X : ℝ → Ω → ℝ) (μ : SignedMeasure ℝ) :
    processIntegral P X μ = signedIntegral μ (processToL2 P X) := rfl

@[simp] theorem processIntegral_zero_measure (P : Measure Ω) (X : ℝ → Ω → ℝ) :
    processIntegral P X 0 = 0 :=
  signedIntegral_zero_left _

/-- Additivity of `processIntegral` in the signed measure argument. -/
theorem processIntegral_add_measure {P : Measure Ω} {X : ℝ → Ω → ℝ} {μ ν : SignedMeasure ℝ}
    (hμ : μ.Integrable (processToL2 P X)) (hν : ν.Integrable (processToL2 P X)) :
    processIntegral P X (μ + ν) = processIntegral P X μ + processIntegral P X ν :=
  signedIntegral_add_measure hμ hν

@[simp] theorem processIntegral_neg_measure (P : Measure Ω) (X : ℝ → Ω → ℝ) (μ : SignedMeasure ℝ) :
    processIntegral P X (-μ) = -processIntegral P X μ :=
  signedIntegral_neg_measure μ _

/-- Subtraction compatibility of `processIntegral` in the signed measure argument. -/
theorem processIntegral_sub_measure {P : Measure Ω} {X : ℝ → Ω → ℝ} {μ ν : SignedMeasure ℝ}
    (hμ : μ.Integrable (processToL2 P X)) (hν : ν.Integrable (processToL2 P X)) :
    processIntegral P X (μ - ν) = processIntegral P X μ - processIntegral P X ν :=
  signedIntegral_sub_measure hμ hν

@[simp] theorem processIntegral_smul_measure (P : Measure Ω) (X : ℝ → Ω → ℝ) (c : ℝ)
    (μ : SignedMeasure ℝ) :
    processIntegral P X (c • μ) = c • processIntegral P X μ :=
  signedIntegral_smul_measure c μ _

/-- Finite-sum linearity of `processIntegral` in the signed measure argument. -/
theorem processIntegral_finsetSum_measure {ι : Type*} {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (s : Finset ι) {μ : ι → SignedMeasure ℝ}
    (hμ : ∀ i ∈ s, (μ i).Integrable (processToL2 P X)) :
    processIntegral P X (∑ i ∈ s, μ i) = ∑ i ∈ s, processIntegral P X (μ i) :=
  signedIntegral_finsetSum_measure s hμ

@[simp] theorem processIntegral_dirac (P : Measure Ω) (X : ℝ → Ω → ℝ) (t v : ℝ) :
    processIntegral P X (VectorMeasure.dirac t v) = v • processToL2 P X t :=
  signedIntegral_dirac t v _

@[simp] theorem processIntegral_discreteSignedMeasure {ι : Type*} (P : Measure Ω) (X : ℝ → Ω → ℝ)
    (s : Finset ι) (w : ι → ℝ) (x : ι → ℝ) :
    processIntegral P X (discreteSignedMeasure s w x) =
      ∑ i ∈ s, w i • processToL2 P X (x i) :=
  signedIntegral_discreteSignedMeasure s w x _

@[simp] theorem processIntegral_diffAllowableMeasure (P : Measure Ω) (X : ℝ → Ω → ℝ) (d : ℕ)
    (ι t : ℝ) :
    processIntegral P X (diffAllowableMeasure d ι t) = backDiff d ι (processToL2 P X) t :=
  signedIntegral_diffAllowableMeasure d ι t _

/-- Pairing `X` with a shifted signed measure `shiftSignedMeasure h μ` integrates the time-shifted
`L²(P)` curve `t ↦ processToL2 P X (t + h)` against `μ`. -/
theorem processIntegral_shiftSignedMeasure (P : Measure Ω) (X : ℝ → Ω → ℝ) (h : ℝ)
    (μ : SignedMeasure ℝ) :
    processIntegral P X (shiftSignedMeasure h μ) =
      signedIntegral μ (fun t ↦ processToL2 P X (t + h)) :=
  signedIntegral_shiftSignedMeasure h μ _

/-- Backward differences preserve square-integrability of marginals. -/
theorem memLp_backDiff {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : ∀ t : ℝ, MemLp (X t) 2 P)
    (d : ℕ) (ι t : ℝ) : MemLp (backDiff d ι X t) 2 P := by
  rw [backDiff_apply]
  exact memLp_finsetSum' _ fun k _ ↦ (hX (t - (k : ℝ) * ι)).const_smul _

/-- Almost-everywhere evaluation of `processIntegral P X (discreteSignedMeasure s w x)` as a finite
weighted sum of marginals. -/
theorem coeFn_processIntegral_discreteSignedMeasure {ι : Type*} {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX : ∀ t : ℝ, MemLp (X t) 2 P) (s : Finset ι) (w : ι → ℝ) (x : ι → ℝ) :
    ⇑(processIntegral P X (discreteSignedMeasure s w x)) =ᵐ[P]
      fun ω ↦ ∑ i ∈ s, w i * X (x i) ω := by
  rw [processIntegral_discreteSignedMeasure]
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
    rw [hω, Pi.zero_apply]
    rfl
  | insert i s his ih =>
    rw [Finset.sum_insert his]
    filter_upwards [Lp.coeFn_add (w i • processToL2 P X (x i))
        (∑ j ∈ s, w j • processToL2 P X (x j)),
      Lp.coeFn_smul (w i) (processToL2 P X (x i)),
      coeFn_processToL2 (hX (x i)), ih] with ω hadd hsmul hω hsum
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hω, hsum, Finset.sum_insert his]

/-- Almost-everywhere evaluation of `processIntegral P X (diffAllowableMeasure d ι t)` as the
pointwise backward difference `backDiff d ι X t`. -/
theorem coeFn_processIntegral_diffAllowableMeasure {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX : ∀ t : ℝ, MemLp (X t) 2 P) (d : ℕ) (ι t : ℝ) :
    ⇑(processIntegral P X (diffAllowableMeasure d ι t)) =ᵐ[P] backDiff d ι X t := by
  rw [diffAllowableMeasure_def]
  refine (coeFn_processIntegral_discreteSignedMeasure hX _ _ _).trans
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [backDiff_pi_apply, backDiff_apply]
  simp [smul_eq_mul]

/-- The `L²(P)` embedding commutes with `backDiff` whenever all marginals belong to `L²(P)`. -/
theorem processToL2_backDiff {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : ∀ t : ℝ, MemLp (X t) 2 P)
    (d : ℕ) (ι t : ℝ) :
    processToL2 P (backDiff d ι X) t = backDiff d ι (processToL2 P X) t := by
  rw [Lp.ext_iff, ← processIntegral_diffAllowableMeasure]
  exact (coeFn_processToL2 (memLp_backDiff hX d ι t)).trans
    (coeFn_processIntegral_diffAllowableMeasure hX d ι t).symm

/-- Expectation of `processIntegral P X (diffAllowableMeasure d ι t)` agrees with
`P[backDiff d ι X t]`. -/
theorem integral_processIntegral_diffAllowableMeasure {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX : ∀ t : ℝ, MemLp (X t) 2 P) (d : ℕ) (ι t : ℝ) :
    P[processIntegral P X (diffAllowableMeasure d ι t)] = P[backDiff d ι X t] :=
  integral_congr_ae (coeFn_processIntegral_diffAllowableMeasure hX d ι t)

/-- Covariance between two finite-difference signed-measure pairings agrees with the covariance
between the corresponding pointwise backward differences. -/
theorem covariance_processIntegral_diffAllowableMeasure {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX : ∀ t : ℝ, MemLp (X t) 2 P) (d : ℕ) (ι₁ ι₂ t₁ t₂ : ℝ) :
    cov[processIntegral P X (diffAllowableMeasure d ι₁ t₁),
        processIntegral P X (diffAllowableMeasure d ι₂ t₂); P] =
      cov[backDiff d ι₁ X t₁, backDiff d ι₂ X t₂; P] := by
  rw [ProbabilityTheory.covariance, ProbabilityTheory.covariance,
    integral_processIntegral_diffAllowableMeasure hX,
    integral_processIntegral_diffAllowableMeasure hX]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_processIntegral_diffAllowableMeasure hX d ι₁ t₁,
    coeFn_processIntegral_diffAllowableMeasure hX d ι₂ t₂] with ω h₁ h₂
  rw [h₁, h₂]

/-- For each `s`, if `processToL2 P X` is `μ₁`-integrable, then the second cross-moment
`t ↦ ∫ ω, X t ω * X s ω ∂P` is `μ₁`-integrable. -/
theorem integrable_second_moment_left {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX : ∀ t : ℝ, MemLp (X t) 2 P) {μ₁ : SignedMeasure ℝ}
    (hμ₁ : μ₁.Integrable (processToL2 P X)) (s : ℝ) :
    μ₁.Integrable (fun t ↦ ∫ ω, X t ω * X s ω ∂P) := by
  have hcomp : μ₁.Integrable (fun t ↦ innerSL ℝ (processToL2 P X s) (processToL2 P X t)) :=
    (innerSL ℝ (processToL2 P X s)).integrable_comp hμ₁
  refine hcomp.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  change ⟪processToL2 P X s, processToL2 P X t⟫_ℝ = ∫ ω, X t ω * X s ω ∂P
  rw [real_inner_comm, inner_processToL2 (hX t) (hX s)]

/-- If `processToL2 P X` is integrable against both `μ₁` and `μ₂`, then the inner integral
`s ↦ signedIntegral μ₁ (fun t ↦ ∫ ω, X t ω * X s ω ∂P)` is `μ₂`-integrable. -/
theorem integrable_signedIntegral_second_moment {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX : ∀ t : ℝ, MemLp (X t) 2 P) {μ₁ μ₂ : SignedMeasure ℝ}
    (hμ₁ : μ₁.Integrable (processToL2 P X)) (hμ₂ : μ₂.Integrable (processToL2 P X)) :
    μ₂.Integrable (fun s ↦ signedIntegral μ₁ (fun t ↦ ∫ ω, X t ω * X s ω ∂P)) := by
  have hcomp : μ₂.Integrable (fun s ↦ innerSL ℝ (processIntegral P X μ₁) (processToL2 P X s)) :=
    (innerSL ℝ (processIntegral P X μ₁)).integrable_comp hμ₂
  refine hcomp.congr (Filter.Eventually.of_forall fun s ↦ ?_)
  change ⟪processIntegral P X μ₁, processToL2 P X s⟫_ℝ =
    signedIntegral μ₁ (fun t ↦ ∫ ω, X t ω * X s ω ∂P)
  rw [real_inner_comm]
  have hL := clm_apply_signedIntegral (innerSL ℝ (processToL2 P X s)) hμ₁
  change ⟪processToL2 P X s, processIntegral P X μ₁⟫_ℝ =
    signedIntegral μ₁ (fun t ↦ ⟪processToL2 P X s, processToL2 P X t⟫_ℝ) at hL
  rw [hL]
  congr 1; ext t
  rw [real_inner_comm, inner_processToL2 (hX t) (hX s)]

/-- Hilbert-space Fubini identity for `processIntegral`: the `L²(P)` inner product of `X(μ₁)` and
`X(μ₂)` equals the iterated signed integral of the second cross-moment `∫ ω, X t ω * X s ω ∂P`
with `μ₁` inner and `μ₂` outer. -/
theorem inner_processIntegral {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX : ∀ t : ℝ, MemLp (X t) 2 P) {μ₁ μ₂ : SignedMeasure ℝ}
    (hμ₁ : μ₁.Integrable (processToL2 P X)) (hμ₂ : μ₂.Integrable (processToL2 P X)) :
    ⟪processIntegral P X μ₁, processIntegral P X μ₂⟫_ℝ =
      signedIntegral μ₂ (fun s ↦ signedIntegral μ₁ (fun t ↦ ∫ ω, X t ω * X s ω ∂P)) := by
  have hL₂ := clm_apply_signedIntegral (innerSL ℝ (processIntegral P X μ₁)) hμ₂
  change ⟪processIntegral P X μ₁, processIntegral P X μ₂⟫_ℝ =
    signedIntegral μ₂ (fun s ↦ ⟪processIntegral P X μ₁, processToL2 P X s⟫_ℝ) at hL₂
  rw [hL₂]
  congr 1; ext s
  rw [real_inner_comm]
  have hL₁ := clm_apply_signedIntegral (innerSL ℝ (processToL2 P X s)) hμ₁
  change ⟪processToL2 P X s, processIntegral P X μ₁⟫_ℝ =
    signedIntegral μ₁ (fun t ↦ ⟪processToL2 P X s, processToL2 P X t⟫_ℝ) at hL₁
  rw [hL₁]
  congr 1; ext t
  rw [real_inner_comm, inner_processToL2 (hX t) (hX s)]

/-- Symmetric iterated-integral order (`μ₁` outer, `μ₂` inner) for the `L²(P)` inner product of
`processIntegral P X μ₁` and `processIntegral P X μ₂`. -/
theorem inner_processIntegral_symmOrder {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX : ∀ t : ℝ, MemLp (X t) 2 P) {μ₁ μ₂ : SignedMeasure ℝ}
    (hμ₁ : μ₁.Integrable (processToL2 P X)) (hμ₂ : μ₂.Integrable (processToL2 P X)) :
    ⟪processIntegral P X μ₁, processIntegral P X μ₂⟫_ℝ =
      signedIntegral μ₁ (fun t ↦ signedIntegral μ₂ (fun s ↦ ∫ ω, X t ω * X s ω ∂P)) := by
  rw [real_inner_comm, inner_processIntegral hX hμ₂ hμ₁]
  congr 1; ext t; congr 1; ext s; congr 1; ext ω; ring

end ProcessEmbedding

section ProcessMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private def expectationCLM : Lp ℝ 2 P →L[ℝ] ℝ :=
  innerSL ℝ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ))

private lemma expectationCLM_apply (Z : Lp ℝ 2 P) : expectationCLM (P := P) Z = P[Z] := by
  change ⟪indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ), Z⟫_ℝ = P[Z]
  rw [L2.inner_indicatorConstLp_one, Measure.restrict_univ]

private lemma integrable_const_mul_signed {μ : SignedMeasure ℝ} {f : ℝ → ℝ} (c : ℝ)
    (hf : μ.Integrable f) : μ.Integrable (fun t ↦ c * f t) :=
  MeasureTheory.Integrable.const_mul hf c

private lemma signedIntegral_const_mul (μ : SignedMeasure ℝ) (c : ℝ) (f : ℝ → ℝ) :
    signedIntegral μ (fun t ↦ c * f t) = c * signedIntegral μ f :=
  signedIntegral_smul μ c f

/-- On a probability space, integrability of `processToL2 P X` against a signed measure `μ` implies
integrability of the mean function `t ↦ P[X t]` against `μ`. -/
theorem integrable_mean_of_processToL2 {X : ℝ → Ω → ℝ} (hX : ∀ t : ℝ, MemLp (X t) 2 P)
    {μ : SignedMeasure ℝ} (hμ : μ.Integrable (processToL2 P X)) :
    μ.Integrable (fun t ↦ P[X t]) := by
  refine ((expectationCLM (P := P)).integrable_comp hμ).congr
    (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [expectationCLM_apply, integral_processToL2 (hX t)]

/-- Expectation commutes with `processIntegral`: `P[X(μ)] = ∫ P[X t] dμ(t)`. -/
theorem integral_processIntegral {X : ℝ → Ω → ℝ} (hX : ∀ t : ℝ, MemLp (X t) 2 P)
    {μ : SignedMeasure ℝ} (hμ : μ.Integrable (processToL2 P X)) :
    P[processIntegral P X μ] = signedIntegral μ (fun t ↦ P[X t]) := by
  rw [← expectationCLM_apply, processIntegral_def,
    clm_apply_signedIntegral (expectationCLM (P := P)) hμ]
  congr 1; ext t
  rw [expectationCLM_apply, integral_processToL2 (hX t)]

/-- On a probability space, if `processToL2 P X` is `μ₁`-integrable, then for each `s` the
covariance section `t ↦ cov[X t, X s; P]` is `μ₁`-integrable. -/
theorem integrable_covariance_left {X : ℝ → Ω → ℝ} (hX : ∀ t : ℝ, MemLp (X t) 2 P)
    {μ₁ : SignedMeasure ℝ} (hμ₁ : μ₁.Integrable (processToL2 P X)) (s : ℝ) :
    μ₁.Integrable (fun t ↦ cov[X t, X s; P]) := by
  have h1 := integrable_second_moment_left hX hμ₁ s
  have h2 := integrable_const_mul_signed (P[X s]) (integrable_mean_of_processToL2 hX hμ₁)
  refine (h1.sub h2).congr (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [Pi.sub_apply, covariance_eq_sub (hX t) (hX s)]
  simp only [Pi.mul_apply]
  ring

/-- Covariance commutes with `processIntegral`: `cov[X(μ₁), X(μ₂); P]` equals the iterated signed
integral of `cov[X t, X s; P]` with `μ₁` inner and `μ₂` outer. -/
theorem covariance_processIntegral {X : ℝ → Ω → ℝ} (hX : ∀ t : ℝ, MemLp (X t) 2 P)
    {μ₁ μ₂ : SignedMeasure ℝ} (hμ₁ : μ₁.Integrable (processToL2 P X))
    (hμ₂ : μ₂.Integrable (processToL2 P X)) :
    cov[processIntegral P X μ₁, processIntegral P X μ₂; P] =
      signedIntegral μ₂ (fun s ↦ signedIntegral μ₁ (fun t ↦ cov[X t, X s; P])) := by
  have hZ₁ : MemLp (processIntegral P X μ₁) 2 P := Lp.memLp _
  have hZ₂ : MemLp (processIntegral P X μ₂) 2 P := Lp.memLp _
  have hmean₁ := integrable_mean_of_processToL2 hX hμ₁
  have hmean₂ := integrable_mean_of_processToL2 hX hμ₂
  have hinner_eq (s : ℝ) :
      signedIntegral μ₁ (fun t ↦ cov[X t, X s; P]) =
        signedIntegral μ₁ (fun t ↦ ∫ ω, X t ω * X s ω ∂P) -
          P[processIntegral P X μ₁] * P[X s] := by
    have hsmul₁ := integrable_const_mul_signed (P[X s]) hmean₁
    have hcov_fn :
        (fun t ↦ cov[X t, X s; P]) =
          fun t ↦ (∫ ω, X t ω * X s ω ∂P) - P[X s] * P[X t] := by
      ext t
      rw [covariance_eq_sub (hX t) (hX s)]
      simp only [Pi.mul_apply]
      ring
    rw [hcov_fn, signedIntegral_sub (integrable_second_moment_left hX hμ₁ s) hsmul₁,
      signedIntegral_const_mul, integral_processIntegral hX hμ₁, mul_comm]
  have hsmul₂ := integrable_const_mul_signed (P[processIntegral P X μ₁]) hmean₂
  have houter_fn :
      (fun s ↦ signedIntegral μ₁ (fun t ↦ cov[X t, X s; P])) =
        fun s ↦ signedIntegral μ₁ (fun t ↦ ∫ ω, X t ω * X s ω ∂P) -
          P[processIntegral P X μ₁] * P[X s] := by
    ext s; exact hinner_eq s
  rw [houter_fn,
    signedIntegral_sub (integrable_signedIntegral_second_moment hX hμ₁ hμ₂) hsmul₂,
    signedIntegral_const_mul, ← inner_processIntegral hX hμ₁ hμ₂,
    ← integral_processIntegral hX hμ₂, covariance_eq_sub hZ₁ hZ₂, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial, Pi.mul_apply]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- Symmetric iterated-integral order (`μ₁` outer, `μ₂` inner) for the covariance of
`processIntegral P X μ₁` and `processIntegral P X μ₂`. -/
theorem covariance_processIntegral_symmOrder {X : ℝ → Ω → ℝ} (hX : ∀ t : ℝ, MemLp (X t) 2 P)
    {μ₁ μ₂ : SignedMeasure ℝ} (hμ₁ : μ₁.Integrable (processToL2 P X))
    (hμ₂ : μ₂.Integrable (processToL2 P X)) :
    cov[processIntegral P X μ₁, processIntegral P X μ₂; P] =
      signedIntegral μ₁ (fun t ↦ signedIntegral μ₂ (fun s ↦ cov[X t, X s; P])) := by
  rw [covariance_comm, covariance_processIntegral hX hμ₂ hμ₁]
  congr 1; ext t; congr 1; ext s
  exact covariance_comm _ _

end ProcessMoments

/-! ### 2. Weak stationarity on the real line -/

section WeakStationarity

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real-valued stochastic process `X : ℝ → Ω → ℝ` is weakly (second-order) stationary under `P`
if all marginals belong to `L²(P)` and its expectation and covariance are invariant under all time
shifts `h : ℝ`. -/
structure IsWeaklyStationary (P : Measure Ω) (X : ℝ → Ω → ℝ) : Prop where
  /-- Every marginal `X t` is square-integrable with respect to `P`. -/
  memLp : ∀ t : ℝ, MemLp (X t) 2 P
  /-- Shift invariance of the mean function: `P[X t] = P[X (t + h)]`. -/
  mean_shift : ∀ t h : ℝ, P[X t] = P[X (t + h)]
  /-- Simultaneous shift invariance of the covariance:
  `cov[X t, X s; P] = cov[X (t + h), X (s + h); P]`. -/
  cov_shift : ∀ t s h : ℝ, cov[X t, X s; P] = cov[X (t + h), X (s + h); P]

@[grind =] theorem isWeaklyStationary_iff {P : Measure Ω} {X : ℝ → Ω → ℝ} :
    IsWeaklyStationary P X ↔
      (∀ t : ℝ, MemLp (X t) 2 P) ∧
        (∀ t h : ℝ, P[X t] = P[X (t + h)]) ∧
          (∀ t s h : ℝ, cov[X t, X s; P] = cov[X (t + h), X (s + h); P]) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- The expectation of a weakly stationary process is constant and equal to `P[X 0]`. -/
theorem IsWeaklyStationary.mean_eq_zero_at {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX : IsWeaklyStationary P X) (t : ℝ) : P[X t] = P[X 0] := by
  have h := hX.mean_shift 0 t
  rwa [zero_add, eq_comm] at h

/-- Covariance of a weakly stationary process depends only on the time lag `t - s`. -/
theorem IsWeaklyStationary.cov_eq_sub {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX : IsWeaklyStationary P X) (t s : ℝ) :
    cov[X t, X s; P] = cov[X (t - s), X 0; P] := by
  simpa [sub_eq_add_neg] using hX.cov_shift t s (-s)

/-- Evenness of the lag autocovariance function `h ↦ cov[X h, X 0; P]` of a weakly stationary
process. -/
theorem IsWeaklyStationary.cov_neg {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX : IsWeaklyStationary P X) (h : ℝ) :
    cov[X (-h), X 0; P] = cov[X h, X 0; P] := by
  calc
    cov[X (-h), X 0; P] = cov[X (-h + h), X (0 + h); P] := hX.cov_shift (-h) 0 h
    _ = cov[X 0, X h; P] := by simp
    _ = cov[X h, X 0; P] := covariance_comm _ _

/-- On a probability space, the lag autocovariance `h ↦ cov[X h, X 0; P]` of a weakly stationary,
quadratic-mean continuous process is continuous on `ℝ`. -/
theorem IsWeaklyStationary.continuous_cov_of_continuousInQM {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} (hstat : IsWeaklyStationary P X)
    (hcont : ContinuousInQM P X) :
    Continuous (fun h ↦ cov[X h, X 0; P]) := by
  have heq : (fun h ↦ cov[X h, X 0; P]) =
      fun h ↦ ⟪processToL2 P X h, processToL2 P X 0⟫_ℝ - P[X 0] * P[X 0] := by
    ext h
    rw [covariance_eq_sub (hstat.memLp h) (hstat.memLp 0),
      inner_processToL2 (hstat.memLp h) (hstat.memLp 0), hstat.mean_eq_zero_at h]
    rfl
  rw [heq]
  exact (hcont.2.inner continuous_const).sub continuous_const

end WeakStationarity

/-! ### 3. Random processes with stationary increments `I(d)` and structure functions -/

section StationaryIncrements

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real-valued stochastic process `X : ℝ → Ω → ℝ` is a random process with stationary increments
of order `d` (`I(d)`) under `P` if every marginal `X t` belongs to `L²(P)` and, for every step
`ι : ℝ`, the `d`-th backward difference process `backDiff d ι X` is weakly stationary. -/
structure IsRPSI (P : Measure Ω) (X : ℝ → Ω → ℝ) (d : ℕ) : Prop where
  /-- Every marginal `X t` is square-integrable with respect to `P`. -/
  memLp : ∀ t : ℝ, MemLp (X t) 2 P
  /-- For every step `ι : ℝ`, the `d`-th backward difference `backDiff d ι X` is weakly
  stationary. -/
  stationary_backDiff : ∀ ι : ℝ, IsWeaklyStationary P (backDiff d ι X)

@[grind =] theorem isRPSI_iff {P : Measure Ω} {X : ℝ → Ω → ℝ} {d : ℕ} :
    IsRPSI P X d ↔
      (∀ t : ℝ, MemLp (X t) 2 P) ∧ ∀ ι : ℝ, IsWeaklyStationary P (backDiff d ι X) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Stationary increments of order `0` coincide with weak stationarity. -/
@[simp] theorem isRPSI_zero_iff {P : Measure Ω} {X : ℝ → Ω → ℝ} :
    IsRPSI P X 0 ↔ IsWeaklyStationary P X := by
  have hbd : ∀ ι : ℝ, backDiff 0 ι X = X := fun ι ↦ funext fun t ↦ backDiff_zero ι X t
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨h.memLp, fun ι ↦ by rw [hbd ι]; exact h⟩⟩
  have h0 := h.stationary_backDiff 0
  rwa [hbd 0] at h0

/-- On a probability space, every `I(d)` process is also an `I(d + 1)` process. -/
theorem IsRPSI.succ {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} {d : ℕ}
    (hX : IsRPSI P X d) : IsRPSI P X (d + 1) := by
  refine ⟨hX.memLp, fun ι ↦ ?_⟩
  have hY := hX.stationary_backDiff ι
  refine ⟨memLp_backDiff hX.memLp (d + 1) ι, fun t h ↦ ?_, fun t s h ↦ ?_⟩
  · rw [backDiff_succ, backDiff_succ]
    simp_rw [Pi.sub_apply]
    rw [integral_sub ((hY.memLp t).integrable one_le_two)
        ((hY.memLp (t - ι)).integrable one_le_two),
      integral_sub ((hY.memLp (t + h)).integrable one_le_two)
        ((hY.memLp (t + h - ι)).integrable one_le_two),
      hY.mean_shift t h, hY.mean_shift (t - ι) h, sub_add_eq_add_sub]
  · rw [backDiff_succ, backDiff_succ, backDiff_succ, backDiff_succ,
      covariance_sub_sub (hY.memLp t) (hY.memLp (t - ι)) (hY.memLp s) (hY.memLp (s - ι)),
      covariance_sub_sub (hY.memLp (t + h)) (hY.memLp (t + h - ι))
        (hY.memLp (s + h)) (hY.memLp (s + h - ι)),
      hY.cov_shift t s h, hY.cov_shift t (s - ι) h,
      hY.cov_shift (t - ι) s h, hY.cov_shift (t - ι) (s - ι) h]
    simp_rw [sub_add_eq_add_sub]

/-- Uncentered `d`-th order structure-function moment
`E[Δ_{ι₁}^d X(t + h) · Δ_{ι₂}^d X(t)]` anchored at base time `t`. -/
def structureFnAt (P : Measure Ω) (X : ℝ → Ω → ℝ) (d : ℕ) (t h ι₁ ι₂ : ℝ) : ℝ :=
  ∫ ω, backDiff d ι₁ X (t + h) ω * backDiff d ι₂ X t ω ∂P

theorem structureFnAt_def (P : Measure Ω) (X : ℝ → Ω → ℝ) (d : ℕ) (t h ι₁ ι₂ : ℝ) :
    structureFnAt P X d t h ι₁ ι₂ =
      ∫ ω, backDiff d ι₁ X (t + h) ω * backDiff d ι₂ X t ω ∂P := rfl

/-- Canonical `d`-th order structure function `D^d(h; ι₁, ι₂)` evaluated at base time `t = 0`. -/
def structureFn (P : Measure Ω) (X : ℝ → Ω → ℝ) (d : ℕ) (h ι₁ ι₂ : ℝ) : ℝ :=
  structureFnAt P X d 0 h ι₁ ι₂

theorem structureFn_def (P : Measure Ω) (X : ℝ → Ω → ℝ) (d : ℕ) (h ι₁ ι₂ : ℝ) :
    structureFn P X d h ι₁ ι₂ = structureFnAt P X d 0 h ι₁ ι₂ := rfl

/-- For an `I(d)` process on a probability space, the equal-step structure function
`structureFnAt P X d t h ι ι` is independent of the base time `t`. -/
theorem IsRPSI.structureFnAt_diag_eq {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ}
    {d : ℕ} (hX : IsRPSI P X d) (t h ι : ℝ) :
    structureFnAt P X d t h ι ι = structureFn P X d h ι ι := by
  have hY := hX.stationary_backDiff ι
  have hmul (u v : ℝ) :
      (∫ ω, backDiff d ι X u ω * backDiff d ι X v ω ∂P) =
        cov[backDiff d ι X u, backDiff d ι X v; P] + P[backDiff d ι X u] * P[backDiff d ι X v] := by
    have hcov := covariance_eq_sub (hY.memLp u) (hY.memLp v)
    change cov[backDiff d ι X u, backDiff d ι X v; P] =
      (∫ ω, backDiff d ι X u ω * backDiff d ι X v ω ∂P) -
        P[backDiff d ι X u] * P[backDiff d ι X v] at hcov
    linarith
  rw [structureFn_def, structureFnAt_def, structureFnAt_def, hmul (t + h) t, hmul (0 + h) 0]
  have hcov_eq :
      cov[backDiff d ι X (t + h), backDiff d ι X t; P] =
        cov[backDiff d ι X (0 + h), backDiff d ι X 0; P] := by
    simpa [add_comm t h, add_assoc] using hY.cov_shift (t + h) t (-t)
  rw [hcov_eq, hY.mean_eq_zero_at (t + h), hY.mean_eq_zero_at (0 + h), hY.mean_eq_zero_at t]

/-- At order `1` and zero lag `h = 0`, `structureFnAt` evaluates the cross-increment second moment
`∫ ω, (X t ω - X (t - ι₁) ω) * (X t ω - X (t - ι₂) ω) ∂P`. -/
theorem structureFnAt_one_zero_lag (P : Measure Ω) (X : ℝ → Ω → ℝ) (t ι₁ ι₂ : ℝ) :
    structureFnAt P X 1 t 0 ι₁ ι₂ =
      ∫ ω, (X t ω - X (t - ι₁) ω) * (X t ω - X (t - ι₂) ω) ∂P := by
  rw [structureFnAt_def, add_zero]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [backDiff_one]

/-- Variogram specialization: at order `1`, zero lag `h = 0`, and equal steps `ι₁ = ι₂ = ι`,
`structureFnAt` equals `∫ ω, (X t ω - X (t - ι) ω) ^ 2 ∂P`. -/
theorem structureFnAt_one_variogram (P : Measure Ω) (X : ℝ → Ω → ℝ) (t ι : ℝ) :
    structureFnAt P X 1 t 0 ι ι = ∫ ω, (X t ω - X (t - ι) ω) ^ 2 ∂P := by
  rw [structureFnAt_one_zero_lag]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  ring

private lemma posSemidef_gram_any {I E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : I → E) : (Matrix.gram ℝ v).PosSemidef := by
  refine ⟨Matrix.isHermitian_gram ℝ v, fun x ↦ ?_⟩
  have hsum :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (Matrix.gram ℝ v) i j * xj) =
        ⟪∑ i ∈ x.support, x i • v i, ∑ j ∈ x.support, x j • v j⟫_ℝ := by
    simp only [Finsupp.sum, star_trivial, Matrix.gram_apply, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (v j) (v i)]
    ring
  rw [hsum]
  exact real_inner_self_nonneg

/-- Gram positive semi-definiteness of the `d`-th order structure-function kernel across arbitrary
time nodes `u : I → ℝ` and steps `ι : I → ℝ` whenever `X` has `L²(P)` marginals. -/
theorem posSemidef_structureFnAt {I : Type*} {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX : ∀ t : ℝ, MemLp (X t) 2 P) (d : ℕ) (u ι : I → ℝ) :
    (Matrix.of fun i j : I ↦ structureFnAt P X d (u j) (u i - u j) (ι i) (ι j)).PosSemidef := by
  have heq :
      (Matrix.of fun i j : I ↦ structureFnAt P X d (u j) (u i - u j) (ι i) (ι j)) =
        Matrix.gram ℝ (fun i : I ↦ processToL2 P (backDiff d (ι i) X) (u i)) := by
    ext i j
    rw [Matrix.of_apply, Matrix.gram_apply,
      inner_processToL2_pair (memLp_backDiff hX d (ι i) (u i)) (memLp_backDiff hX d (ι j) (u j)),
      structureFnAt_def, add_sub_cancel]
  rw [heq]
  exact posSemidef_gram_any _

/-- Positive semi-definiteness of the stationary equal-step structure-function matrix
`(i, j) ↦ structureFn P X d (u i - u j) ι ι` of an `I(d)` process on a probability space. -/
theorem IsRPSI.posSemidef_structureFn_diag {I : Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} {d : ℕ} (hX : IsRPSI P X d) (u : I → ℝ) (ι : ℝ) :
    (Matrix.of fun i j : I ↦ structureFn P X d (u i - u j) ι ι).PosSemidef := by
  have heq :
      (Matrix.of fun i j : I ↦ structureFn P X d (u i - u j) ι ι) =
        Matrix.of fun i j : I ↦ structureFnAt P X d (u j) (u i - u j) ι ι := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, hX.structureFnAt_diag_eq (u j) (u i - u j) ι]
  rw [heq]
  exact posSemidef_structureFnAt hX.memLp d u (fun _ ↦ ι)

end StationaryIncrements

/-! ### 4. Intrinsic random functions `IRF(d)` and intrinsic covariance functions -/

section IntrinsicRandomFunctions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real-valued stochastic process `X : ℝ → Ω → ℝ` is an intrinsic random function of order `d`
(`IRF(d)`) under `P` if all marginals belong to `L²(P)`, `processToL2 P X` is integrable against
every allowable signed measure `μ ∈ Λ_d`, and the expectations and covariances of allowable pairings
`X(μ)` are invariant under all shifts `shiftSignedMeasure h`. -/
structure IsIRF (P : Measure Ω) (X : ℝ → Ω → ℝ) (d : ℕ) : Prop where
  /-- Every marginal `X t` belongs to `L²(P)`. -/
  memLp : ∀ t : ℝ, MemLp (X t) 2 P
  /-- `processToL2 P X` is integrable against every allowable signed measure of order `d`. -/
  integrable : ∀ ⦃μ : SignedMeasure ℝ⦄, IsAllowableMeasure d μ → μ.Integrable (processToL2 P X)
  /-- Shift invariance of expectations across `Λ_d`:
  `P[X(μ)] = P[X(τ_h μ)]` for all `μ ∈ Λ_d` and `h : ℝ`. -/
  mean_shift : ∀ ⦃μ : SignedMeasure ℝ⦄, IsAllowableMeasure d μ → ∀ h : ℝ,
    P[processIntegral P X μ] = P[processIntegral P X (shiftSignedMeasure h μ)]
  /-- Shift invariance of covariances across `Λ_d`:
  `cov[X(μ₁), X(μ₂); P] = cov[X(τ_h μ₁), X(τ_h μ₂); P]` for all `μ₁, μ₂ ∈ Λ_d` and `h : ℝ`. -/
  cov_shift : ∀ ⦃μ₁ μ₂ : SignedMeasure ℝ⦄, IsAllowableMeasure d μ₁ → IsAllowableMeasure d μ₂ →
    ∀ h : ℝ, cov[processIntegral P X μ₁, processIntegral P X μ₂; P] =
      cov[processIntegral P X (shiftSignedMeasure h μ₁),
        processIntegral P X (shiftSignedMeasure h μ₂); P]

@[grind =] theorem isIRF_iff {P : Measure Ω} {X : ℝ → Ω → ℝ} {d : ℕ} :
    IsIRF P X d ↔
      (∀ t : ℝ, MemLp (X t) 2 P) ∧
        (∀ ⦃μ : SignedMeasure ℝ⦄, IsAllowableMeasure d μ → μ.Integrable (processToL2 P X)) ∧
          (∀ ⦃μ : SignedMeasure ℝ⦄, IsAllowableMeasure d μ → ∀ h : ℝ,
            P[processIntegral P X μ] = P[processIntegral P X (shiftSignedMeasure h μ)]) ∧
            (∀ ⦃μ₁ μ₂ : SignedMeasure ℝ⦄, IsAllowableMeasure d μ₁ → IsAllowableMeasure d μ₂ →
              ∀ h : ℝ, cov[processIntegral P X μ₁, processIntegral P X μ₂; P] =
                cov[processIntegral P X (shiftSignedMeasure h μ₁),
                  processIntegral P X (shiftSignedMeasure h μ₂); P]) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Order monotonicity: every `IRF(d₁)` process is an `IRF(d₂)` process for `d₁ ≤ d₂`, since
`Λ_{d₂} ⊆ Λ_{d₁}`. -/
theorem IsIRF.mono {P : Measure Ω} {X : ℝ → Ω → ℝ} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (hX : IsIRF P X d₁) : IsIRF P X d₂ :=
  ⟨hX.memLp,
    fun _ hμ ↦ hX.integrable (hμ.mono hd),
    fun _ hμ ↦ hX.mean_shift (hμ.mono hd),
    fun _ _ hμ₁ hμ₂ ↦ hX.cov_shift (hμ₁.mono hd) (hμ₂.mono hd)⟩

/-- A function `K : ℝ → ℝ` is an intrinsic covariance function (generalized covariance function) of
order `d` for `X` under `P` if `K(x - y)` is iteratively integrable against all pairs of allowable
signed measures `μ₁, μ₂ ∈ Λ_d` and represents `cov[X(μ₁), X(μ₂); P]`. -/
structure IsIntrinsicCovarianceFn (P : Measure Ω) (X : ℝ → Ω → ℝ) (d : ℕ) (K : ℝ → ℝ) : Prop where
  /-- Inner integrability of `x ↦ K (x - y)` against every `μ₁ ∈ Λ_d`. -/
  integrable_inner : ∀ ⦃μ₁ : SignedMeasure ℝ⦄, IsAllowableMeasure d μ₁ → ∀ y : ℝ,
    μ₁.Integrable (fun x ↦ K (x - y))
  /-- Outer integrability of `y ↦ signedIntegral μ₁ (fun x ↦ K (x - y))` against every
  `μ₂ ∈ Λ_d`. -/
  integrable_outer : ∀ ⦃μ₁ μ₂ : SignedMeasure ℝ⦄,
    IsAllowableMeasure d μ₁ → IsAllowableMeasure d μ₂ →
      μ₂.Integrable (fun y ↦ signedIntegral μ₁ (fun x ↦ K (x - y)))
  /-- Bilinear covariance representation across allowable signed measures of order `d`. -/
  cov_eq : ∀ ⦃μ₁ μ₂ : SignedMeasure ℝ⦄, IsAllowableMeasure d μ₁ → IsAllowableMeasure d μ₂ →
    cov[processIntegral P X μ₁, processIntegral P X μ₂; P] =
      signedIntegral μ₂ (fun y ↦ signedIntegral μ₁ (fun x ↦ K (x - y)))

@[grind =] theorem isIntrinsicCovarianceFn_iff {P : Measure Ω} {X : ℝ → Ω → ℝ} {d : ℕ}
    {K : ℝ → ℝ} :
    IsIntrinsicCovarianceFn P X d K ↔
      (∀ ⦃μ₁ : SignedMeasure ℝ⦄, IsAllowableMeasure d μ₁ → ∀ y : ℝ,
        μ₁.Integrable (fun x ↦ K (x - y))) ∧
        (∀ ⦃μ₁ μ₂ : SignedMeasure ℝ⦄, IsAllowableMeasure d μ₁ → IsAllowableMeasure d μ₂ →
          μ₂.Integrable (fun y ↦ signedIntegral μ₁ (fun x ↦ K (x - y)))) ∧
          (∀ ⦃μ₁ μ₂ : SignedMeasure ℝ⦄, IsAllowableMeasure d μ₁ → IsAllowableMeasure d μ₂ →
            cov[processIntegral P X μ₁, processIntegral P X μ₂; P] =
              signedIntegral μ₂ (fun y ↦ signedIntegral μ₁ (fun x ↦ K (x - y)))) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

private lemma continuous_signedIntegral_sub_of_hasCompactSupport {μ : SignedMeasure ℝ}
    (hμ : HasCompactSupportSignedMeasure μ) {K : ℝ → ℝ} (hK : Continuous K) :
    Continuous (fun y : ℝ ↦ signedIntegral μ (fun x ↦ K (x - y))) := by
  rcases (hasCompactSupportSignedMeasure_def μ).mp hμ with ⟨C, hC, hv⟩
  have hfin : IsFiniteMeasure μ.variation :=
    SignedMeasure.totalVariation_eq_variation μ ▸ inferInstance
  have haeC : ∀ᵐ x ∂μ.variation, x ∈ C := mem_ae_iff.mpr hv
  rw [continuous_iff_continuousAt]
  intro y₀
  let B : Set ℝ := Metric.closedBall y₀ 1
  have hB : IsCompact B := isCompact_closedBall y₀ 1
  have hcont_prod : ContinuousOn (fun p : ℝ × ℝ ↦ K (p.2 - p.1)) (B ×ˢ C) :=
    (hK.comp (continuous_snd.sub continuous_fst)).continuousOn
  obtain ⟨M, hM⟩ := (hB.prod hC).exists_bound_of_continuousOn hcont_prod
  have hcontOn : ContinuousOn (fun y ↦ signedIntegral μ (fun x ↦ K (x - y))) B := by
    simp_rw [signedIntegral_def]
    refine VectorMeasure.continuousOn_of_dominated (bound := fun _ ↦ M)
      (fun y _ ↦ (hK.comp (continuous_sub_right y)).aestronglyMeasurable)
      (fun y hy ↦ haeC.mono fun x hx ↦ hM (y, x) ⟨hy, hx⟩)
      (integrable_const M)
      (Filter.Eventually.of_forall fun x ↦
        (hK.comp (continuous_const.sub continuous_id)).continuousOn)
  exact hcontOn.continuousAt (Metric.closedBall_mem_nhds y₀ zero_lt_one)

/-- Any continuous kernel `K : ℝ → ℝ` representing `cov[X(μ₁), X(μ₂); P]` on `Λ_d` automatically
satisfies the inner and outer signed-measure integrability conditions of
`IsIntrinsicCovarianceFn`. -/
theorem IsIntrinsicCovarianceFn.of_continuous {P : Measure Ω} {X : ℝ → Ω → ℝ} {d : ℕ}
    {K : ℝ → ℝ} (hK : Continuous K)
    (hcov : ∀ ⦃μ₁ μ₂ : SignedMeasure ℝ⦄, IsAllowableMeasure d μ₁ → IsAllowableMeasure d μ₂ →
      cov[processIntegral P X μ₁, processIntegral P X μ₂; P] =
        signedIntegral μ₂ (fun y ↦ signedIntegral μ₁ (fun x ↦ K (x - y)))) :
    IsIntrinsicCovarianceFn P X d K where
  integrable_inner _ hμ₁ y :=
    ((isAllowableMeasure_def d _).mp hμ₁).1.integrable_of_continuous
      (hK.comp (continuous_sub_right y))
  integrable_outer _ _ hμ₁ hμ₂ :=
    ((isAllowableMeasure_def d _).mp hμ₂).1.integrable_of_continuous
      (continuous_signedIntegral_sub_of_hasCompactSupport
        ((isAllowableMeasure_def d _).mp hμ₁).1 hK)
  cov_eq := hcov

/-- Non-uniqueness of intrinsic covariance functions of order `d` modulo polynomials of degree
strictly less than `d`: if `K` is an ICF of order `d` and `p.degree < d`, then `h ↦ K h + p.eval h`
is also an ICF of order `d`. -/
theorem IsIntrinsicCovarianceFn.add_poly_sub {P : Measure Ω} {X : ℝ → Ω → ℝ} {d : ℕ}
    {K : ℝ → ℝ} (hK : IsIntrinsicCovarianceFn P X d K) {p : ℝ[X]}
    (hp : p.degree < (d : WithBot ℕ)) :
    IsIntrinsicCovarianceFn P X d (fun h ↦ K h + p.eval h) := by
  have hpoly_deg (y : ℝ) : (p.comp (Polynomial.X - Polynomial.C y)).degree < (d : WithBot ℕ) := by
    by_cases hp0 : p = 0
    · subst hp0; simp
    · refine Polynomial.degree_le_natDegree.trans_lt ?_
      have hnd : (p.comp (Polynomial.X - Polynomial.C y)).natDegree ≤ p.natDegree := by
        have hcomp := Polynomial.natDegree_comp_le (p := p) (q := Polynomial.X - Polynomial.C y)
        rwa [Polynomial.natDegree_X_sub_C, mul_one] at hcomp
      refine (WithBot.coe_le_coe.mpr hnd).trans_lt ?_
      rwa [Polynomial.degree_eq_natDegree hp0] at hp
  have hpoly_int {μ₁ : SignedMeasure ℝ} (hμ₁ : IsAllowableMeasure d μ₁) (y : ℝ) :
      μ₁.Integrable (fun x ↦ p.eval (x - y)) :=
    ((isAllowableMeasure_def d μ₁).mp hμ₁).1.integrable_of_continuous
      (p.continuous.comp (continuous_sub_right y))
  have hpoly_zero {μ₁ : SignedMeasure ℝ} (hμ₁ : IsAllowableMeasure d μ₁) (y : ℝ) :
      signedIntegral μ₁ (fun x ↦ p.eval (x - y)) = 0 := by
    have heval : (fun x : ℝ ↦ p.eval (x - y)) = (p.comp (Polynomial.X - Polynomial.C y)).eval :=
      funext fun x ↦ by simp [Polynomial.eval_comp]
    rw [heval]
    exact ((isAllowableMeasure_def d μ₁).mp hμ₁).2 _ (hpoly_deg y)
  have hinner_eq {μ₁ : SignedMeasure ℝ} (hμ₁ : IsAllowableMeasure d μ₁) (y : ℝ) :
      signedIntegral μ₁ (fun x ↦ K (x - y) + p.eval (x - y)) =
        signedIntegral μ₁ (fun x ↦ K (x - y)) := by
    rw [signedIntegral_add (hK.integrable_inner hμ₁ y) (hpoly_int hμ₁ y), hpoly_zero hμ₁ y,
      add_zero]
  refine ⟨fun _ hμ₁ y ↦ (hK.integrable_inner hμ₁ y).add (hpoly_int hμ₁ y),
    fun _ _ hμ₁ hμ₂ ↦ ?_, fun _ _ hμ₁ hμ₂ ↦ ?_⟩
  · simp_rw [hinner_eq hμ₁]
    exact hK.integrable_outer hμ₁ hμ₂
  · simp_rw [hinner_eq hμ₁]
    exact hK.cov_eq hμ₁ hμ₂

end IntrinsicRandomFunctions

/-! ### 5. Stationarity lifting, `IRF(d) → I(d)`, and ICF-structure function relations -/

section EquivalenceAndStructureICF

variable {Ω : Type*} [MeasurableSpace Ω]

/-- If `X` is continuous in quadratic mean and `μ` is an allowable signed measure of order `d`,
then `processToL2 P X` is vector-measure integrable against `μ`. -/
theorem ContinuousInQM.integrable_of_isAllowableMeasure {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX : ContinuousInQM P X) {d : ℕ} {μ : SignedMeasure ℝ} (hμ : IsAllowableMeasure d μ) :
    μ.Integrable (processToL2 P X) :=
  hX.integrable_of_hasCompactSupport ((isAllowableMeasure_def d μ).mp hμ).1

/-- For any `IRF(d)` process `X`, the `d`-th finite-difference signed measure
`diffAllowableMeasure d ι t` belongs to `Λ_d` and its pairing `processIntegral` realizes the `d`-th
backward difference both in `Lp ℝ 2 P` and `P`-almost everywhere. -/
theorem allowable_and_processIntegral_diffAllowableMeasure {P : Measure Ω} {X : ℝ → Ω → ℝ}
    {d : ℕ} (hX : IsIRF P X d) (ι t : ℝ) :
    IsAllowableMeasure d (diffAllowableMeasure d ι t) ∧
      processIntegral P X (diffAllowableMeasure d ι t) = backDiff d ι (processToL2 P X) t ∧
      (⇑(processIntegral P X (diffAllowableMeasure d ι t)) =ᵐ[P] backDiff d ι X t) :=
  ⟨isAllowableMeasure_diffAllowableMeasure d ι t,
    processIntegral_diffAllowableMeasure P X d ι t,
    coeFn_processIntegral_diffAllowableMeasure hX.memLp d ι t⟩

/-- If `Y` is weakly stationary and continuous in quadratic mean on a probability space, then
`P[Y(μ)]` is shift-invariant for every allowable signed measure `μ ∈ Λ_d`. -/
theorem IsWeaklyStationary.mean_processIntegral_shift {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ → Ω → ℝ} (hstat : IsWeaklyStationary P Y) (hcont : ContinuousInQM P Y)
    {d : ℕ} {μ : SignedMeasure ℝ} (hμ : IsAllowableMeasure d μ) (h : ℝ) :
    P[processIntegral P Y μ] = P[processIntegral P Y (shiftSignedMeasure h μ)] := by
  rw [integral_processIntegral hstat.memLp (hcont.integrable_of_isAllowableMeasure hμ),
    integral_processIntegral hstat.memLp (hcont.integrable_of_isAllowableMeasure (hμ.shift h)),
    signedIntegral_shiftSignedMeasure]
  congr 1; ext t
  exact hstat.mean_shift t h

/-- If `Y` is weakly stationary and continuous in quadratic mean on a probability space, then
`cov[Y(μ₁), Y(μ₂); P]` is shift-invariant for all allowable signed measures `μ₁, μ₂ ∈ Λ_d`. -/
theorem IsWeaklyStationary.cov_processIntegral_shift {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ → Ω → ℝ} (hstat : IsWeaklyStationary P Y) (hcont : ContinuousInQM P Y)
    {d : ℕ} {μ₁ μ₂ : SignedMeasure ℝ}
    (hμ₁ : IsAllowableMeasure d μ₁) (hμ₂ : IsAllowableMeasure d μ₂) (h : ℝ) :
    cov[processIntegral P Y μ₁, processIntegral P Y μ₂; P] =
      cov[processIntegral P Y (shiftSignedMeasure h μ₁),
        processIntegral P Y (shiftSignedMeasure h μ₂); P] := by
  rw [covariance_processIntegral hstat.memLp
      (hcont.integrable_of_isAllowableMeasure hμ₁)
      (hcont.integrable_of_isAllowableMeasure hμ₂),
    covariance_processIntegral hstat.memLp
      (hcont.integrable_of_isAllowableMeasure (hμ₁.shift h))
      (hcont.integrable_of_isAllowableMeasure (hμ₂.shift h)),
    signedIntegral_shiftSignedMeasure]
  congr 1; ext s
  rw [signedIntegral_shiftSignedMeasure]
  congr 1; ext t
  exact hstat.cov_shift t s h

/-- Every weakly stationary, quadratic-mean continuous process on a probability space is an
intrinsic random function `IRF(d)` of every order `d : ℕ`. -/
theorem IsWeaklyStationary.isIRF {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℝ → Ω → ℝ}
    (hstat : IsWeaklyStationary P Y) (hcont : ContinuousInQM P Y) (d : ℕ) :
    IsIRF P Y d where
  memLp := hstat.memLp
  integrable _ hμ := hcont.integrable_of_isAllowableMeasure hμ
  mean_shift _ hμ h := hstat.mean_processIntegral_shift hcont hμ h
  cov_shift _ _ hμ₁ hμ₂ h := hstat.cov_processIntegral_shift hcont hμ₁ hμ₂ h

/-- For any weakly stationary, quadratic-mean continuous process `Y` on a probability space, its
lag autocovariance `h ↦ cov[Y h, Y 0; P]` is an intrinsic covariance function of every order
`d : ℕ`. -/
theorem IsWeaklyStationary.isIntrinsicCovarianceFn {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ → Ω → ℝ} (hstat : IsWeaklyStationary P Y) (hcont : ContinuousInQM P Y) (d : ℕ) :
    IsIntrinsicCovarianceFn P Y d (fun h ↦ cov[Y h, Y 0; P]) := by
  refine IsIntrinsicCovarianceFn.of_continuous
    (hstat.continuous_cov_of_continuousInQM hcont) fun μ₁ μ₂ hμ₁ hμ₂ ↦ ?_
  rw [covariance_processIntegral hstat.memLp
    (hcont.integrable_of_isAllowableMeasure hμ₁)
    (hcont.integrable_of_isAllowableMeasure hμ₂)]
  congr 1; ext y; congr 1; ext x
  exact hstat.cov_eq_sub x y

/-- Every `IRF(0)` process is weakly stationary (evaluating `IsIRF` on Dirac masses). -/
theorem IsIRF.isWeaklyStationary_of_zero {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : IsIRF P X 0) :
    IsWeaklyStationary P X where
  memLp := hX.memLp
  mean_shift t h := by
    have hδ : IsAllowableMeasure 0 (VectorMeasure.dirac t 1) :=
      (isAllowableMeasure_zero_iff _).mpr (hasCompactSupportSignedMeasure_dirac t 1)
    have hm := hX.mean_shift hδ h
    simpa [shiftSignedMeasure_dirac, processIntegral_dirac,
      integral_processToL2 (hX.memLp t), integral_processToL2 (hX.memLp (t + h))] using hm
  cov_shift t s h := by
    have hδt : IsAllowableMeasure 0 (VectorMeasure.dirac t 1) :=
      (isAllowableMeasure_zero_iff _).mpr (hasCompactSupportSignedMeasure_dirac t 1)
    have hδs : IsAllowableMeasure 0 (VectorMeasure.dirac s 1) :=
      (isAllowableMeasure_zero_iff _).mpr (hasCompactSupportSignedMeasure_dirac s 1)
    have hc := hX.cov_shift hδt hδs h
    simpa [shiftSignedMeasure_dirac, processIntegral_dirac,
      covariance_processToL2 (hX.memLp t) (hX.memLp s),
      covariance_processToL2 (hX.memLp (t + h)) (hX.memLp (s + h))] using hc

/-- On a probability space, a quadratic-mean continuous process is `IRF(0)` if and only if it is
weakly stationary. -/
theorem isIRF_zero_iff_isWeaklyStationary {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} (hcont : ContinuousInQM P X) :
    IsIRF P X 0 ↔ IsWeaklyStationary P X :=
  ⟨IsIRF.isWeaklyStationary_of_zero, fun h ↦ h.isIRF hcont 0⟩

/-- Every intrinsic random function `IRF(d)` on `ℝ` is a random process with stationary increments
`I(d)` of order `d`. -/
theorem IsIRF.isRPSI {P : Measure Ω} {X : ℝ → Ω → ℝ} {d : ℕ} (hX : IsIRF P X d) :
    IsRPSI P X d where
  memLp := hX.memLp
  stationary_backDiff ι := {
    memLp := memLp_backDiff hX.memLp d ι
    mean_shift t h := by
      rw [← integral_processIntegral_diffAllowableMeasure hX.memLp,
        ← integral_processIntegral_diffAllowableMeasure hX.memLp,
        ← shiftSignedMeasure_diffAllowableMeasure]
      exact hX.mean_shift (isAllowableMeasure_diffAllowableMeasure d ι t) h
    cov_shift t s h := by
      rw [← covariance_processIntegral_diffAllowableMeasure hX.memLp,
        ← covariance_processIntegral_diffAllowableMeasure hX.memLp,
        ← shiftSignedMeasure_diffAllowableMeasure,
        ← shiftSignedMeasure_diffAllowableMeasure]
      exact hX.cov_shift (isAllowableMeasure_diffAllowableMeasure d ι t)
        (isAllowableMeasure_diffAllowableMeasure d ι s) h
  }

/-- For any `IRF(d)` process on a probability space, the cross-step structure function
`structureFnAt P X d t h ι₁ ι₂` is independent of the base time `t` for all steps `ι₁, ι₂ : ℝ`. -/
theorem IsIRF.structureFnAt_eq_structureFn {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} {d : ℕ} (hX : IsIRF P X d) (t h ι₁ ι₂ : ℝ) :
    structureFnAt P X d t h ι₁ ι₂ = structureFn P X d h ι₁ ι₂ := by
  have hrpsi := hX.isRPSI
  have hY₁ := hrpsi.stationary_backDiff ι₁
  have hY₂ := hrpsi.stationary_backDiff ι₂
  have hmul (u v : ℝ) :
      (∫ ω, backDiff d ι₁ X u ω * backDiff d ι₂ X v ω ∂P) =
        cov[backDiff d ι₁ X u, backDiff d ι₂ X v; P] +
          P[backDiff d ι₁ X u] * P[backDiff d ι₂ X v] := by
    have hcov := covariance_eq_sub (hY₁.memLp u) (hY₂.memLp v)
    change cov[backDiff d ι₁ X u, backDiff d ι₂ X v; P] =
      (∫ ω, backDiff d ι₁ X u ω * backDiff d ι₂ X v ω ∂P) -
        P[backDiff d ι₁ X u] * P[backDiff d ι₂ X v] at hcov
    linarith
  have hcov_shift :
      cov[backDiff d ι₁ X (t + h), backDiff d ι₂ X t; P] =
        cov[backDiff d ι₁ X (0 + h), backDiff d ι₂ X 0; P] := by
    rw [← covariance_processIntegral_diffAllowableMeasure hX.memLp,
      ← covariance_processIntegral_diffAllowableMeasure hX.memLp]
    have hc := hX.cov_shift (isAllowableMeasure_diffAllowableMeasure d ι₁ (t + h))
      (isAllowableMeasure_diffAllowableMeasure d ι₂ t) (-t)
    rw [shiftSignedMeasure_diffAllowableMeasure, shiftSignedMeasure_diffAllowableMeasure] at hc
    have ht1 : t + h + -t = 0 + h := by ring
    have ht2 : t + -t = 0 := by ring
    rwa [ht1, ht2] at hc
  rw [structureFn_def, structureFnAt_def, structureFnAt_def, hmul (t + h) t, hmul (0 + h) 0,
    hcov_shift, hY₁.mean_eq_zero_at (t + h), hY₁.mean_eq_zero_at (0 + h), hY₂.mean_eq_zero_at t]

/-- Joint positive semi-definiteness of the cross-step stationary structure function
`structureFn P X d (u i - u j) (ι i) (ι j)` of an `IRF(d)` process on a probability space. -/
theorem IsIRF.posSemidef_structureFn {I : Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} {d : ℕ} (hX : IsIRF P X d) (u ι : I → ℝ) :
    (Matrix.of fun i j : I ↦ structureFn P X d (u i - u j) (ι i) (ι j)).PosSemidef := by
  have heq :
      (Matrix.of fun i j : I ↦ structureFn P X d (u i - u j) (ι i) (ι j)) =
        Matrix.of fun i j : I ↦ structureFnAt P X d (u j) (u i - u j) (ι i) (ι j) := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, hX.structureFnAt_eq_structureFn (u j) (u i - u j)]
  rw [heq]
  exact posSemidef_structureFnAt hX.memLp d u ι

/-- Alternating double binomial sum expressing the `d`-th order finite-difference action on an
intrinsic covariance kernel `K : ℝ → ℝ`:
`∑_{k₁=0}^d (-1)^{k₁} (d.choose k₁) ∑_{k₂=0}^d (-1)^{k₂} (d.choose k₂)`
multiplied by `K((t - k₁ ι₁) - (s - k₂ ι₂))`. -/
def icfBackDiffSum (d : ℕ) (K : ℝ → ℝ) (t s ι₁ ι₂ : ℝ) : ℝ :=
  ∑ k₁ ∈ Finset.range (d + 1), (-1 : ℝ) ^ k₁ * (d.choose k₁ : ℝ) *
    ∑ k₂ ∈ Finset.range (d + 1), (-1 : ℝ) ^ k₂ * (d.choose k₂ : ℝ) *
      K ((t - (k₁ : ℝ) * ι₁) - (s - (k₂ : ℝ) * ι₂))

theorem icfBackDiffSum_def (d : ℕ) (K : ℝ → ℝ) (t s ι₁ ι₂ : ℝ) :
    icfBackDiffSum d K t s ι₁ ι₂ =
      ∑ k₁ ∈ Finset.range (d + 1), (-1 : ℝ) ^ k₁ * (d.choose k₁ : ℝ) *
        ∑ k₂ ∈ Finset.range (d + 1), (-1 : ℝ) ^ k₂ * (d.choose k₂ : ℝ) *
          K ((t - (k₁ : ℝ) * ι₁) - (s - (k₂ : ℝ) * ι₂)) := rfl

/-- At `d = 1` with unit steps `ι₁ = ι₂ = 1`, `icfBackDiffSum 1 K t s 1 1` simplifies to the
second-difference combination `2 * K (t - s) - K (t - s + 1) - K (t - s - 1)`. -/
theorem icfBackDiffSum_one_unit (K : ℝ → ℝ) (t s : ℝ) :
    icfBackDiffSum 1 K t s 1 1 = 2 * K (t - s) - K (t - s + 1) - K (t - s - 1) := by
  rw [icfBackDiffSum_def]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  have h00 : (t - (0 : ℕ) * 1) - (s - (0 : ℕ) * 1) = t - s := by push_cast; ring
  have h01 : (t - (0 : ℕ) * 1) - (s - (1 : ℕ) * 1) = t - s + 1 := by push_cast; ring
  have h10 : (t - (1 : ℕ) * 1) - (s - (0 : ℕ) * 1) = t - s - 1 := by push_cast; ring
  have h11 : (t - (1 : ℕ) * 1) - (s - (1 : ℕ) * 1) = t - s := by push_cast; ring
  rw [h00, h01, h10, h11]
  norm_num
  ring

/-- Unconditional centered covariance identity: if `X` has `L²(P)` marginals and `K` is an
intrinsic covariance function of order `d` for `X`, then `cov[Δ_{ι₁}^d X(t), Δ_{ι₂}^d X(s); P]`
equals `icfBackDiffSum d K t s ι₁ ι₂`. -/
theorem IsIntrinsicCovarianceFn.cov_backDiff_eq {P : Measure Ω} {X : ℝ → Ω → ℝ} {d : ℕ}
    {K : ℝ → ℝ} (hK : IsIntrinsicCovarianceFn P X d K) (hX : ∀ t : ℝ, MemLp (X t) 2 P)
    (t s ι₁ ι₂ : ℝ) :
    cov[backDiff d ι₁ X t, backDiff d ι₂ X s; P] = icfBackDiffSum d K t s ι₁ ι₂ := by
  rw [← covariance_processIntegral_diffAllowableMeasure hX,
    hK.cov_eq (isAllowableMeasure_diffAllowableMeasure d ι₁ t)
      (isAllowableMeasure_diffAllowableMeasure d ι₂ s),
    signedIntegral_diffAllowableMeasure]
  simp_rw [signedIntegral_diffAllowableMeasure, backDiff_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [icfBackDiffSum_def]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  ring

/-- Exact decomposition of the uncentered increment product expectation into the centered ICF
double sum plus the product of increment expectations. -/
theorem IsIntrinsicCovarianceFn.expect_backDiff_mul_eq_add_mean_mul {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} {d : ℕ} {K : ℝ → ℝ}
    (hK : IsIntrinsicCovarianceFn P X d K) (hX : ∀ t : ℝ, MemLp (X t) 2 P) (t s ι₁ ι₂ : ℝ) :
    (∫ ω, backDiff d ι₁ X t ω * backDiff d ι₂ X s ω ∂P) =
      icfBackDiffSum d K t s ι₁ ι₂ + P[backDiff d ι₁ X t] * P[backDiff d ι₂ X s] := by
  have hcov := covariance_eq_sub (memLp_backDiff hX d ι₁ t) (memLp_backDiff hX d ι₂ s)
  change cov[backDiff d ι₁ X t, backDiff d ι₂ X s; P] =
    (∫ ω, backDiff d ι₁ X t ω * backDiff d ι₂ X s ω ∂P) -
      P[backDiff d ι₁ X t] * P[backDiff d ι₂ X s] at hcov
  rw [hK.cov_backDiff_eq hX] at hcov
  linarith

/-- Sharp characterization of the uncentered ICF difference formula: on a probability space, the
uncentered second moment `∫ ω, Δ_{ι₁}^d X(t)(ω) * Δ_{ι₂}^d X(s)(ω) ∂P` equals
`icfBackDiffSum d K t s ι₁ ι₂` if and only if at least one of the two increment expectations
`P[Δ_{ι₁}^d X(t)]` or `P[Δ_{ι₂}^d X(s)]` vanishes. -/
theorem IsIntrinsicCovarianceFn.expect_backDiff_mul_eq_iff {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} {d : ℕ} {K : ℝ → ℝ}
    (hK : IsIntrinsicCovarianceFn P X d K) (hX : ∀ t : ℝ, MemLp (X t) 2 P) (t s ι₁ ι₂ : ℝ) :
    (∫ ω, backDiff d ι₁ X t ω * backDiff d ι₂ X s ω ∂P) = icfBackDiffSum d K t s ι₁ ι₂ ↔
      P[backDiff d ι₁ X t] * P[backDiff d ι₂ X s] = 0 := by
  rw [hK.expect_backDiff_mul_eq_add_mean_mul hX]
  constructor <;> intro h <;> linarith

/-- Mean-zero repair of the uncentered ICF difference formula: when `P[backDiff d ι₁ X t] = 0`,
`∫ ω, backDiff d ι₁ X t ω * backDiff d ι₂ X s ω ∂P = icfBackDiffSum d K t s ι₁ ι₂`. -/
theorem IsIntrinsicCovarianceFn.expect_backDiff_mul_eq_of_mean_zero {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} {d : ℕ} {K : ℝ → ℝ}
    (hK : IsIntrinsicCovarianceFn P X d K) (hX : ∀ t : ℝ, MemLp (X t) 2 P) {t s ι₁ ι₂ : ℝ}
    (hmean : P[backDiff d ι₁ X t] = 0) :
    (∫ ω, backDiff d ι₁ X t ω * backDiff d ι₂ X s ω ∂P) = icfBackDiffSum d K t s ι₁ ι₂ :=
  (hK.expect_backDiff_mul_eq_iff hX t s ι₁ ι₂).mpr (by rw [hmean, zero_mul])

end EquivalenceAndStructureICF

/-! ### 6. Gaussian linear-drift counterexample to the uncentered ICF formula -/

section UncenteredICFCounterexample

private def stdGaussianPair : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

private instance : IsProbabilityMeasure stdGaussianPair := by
  unfold stdGaussianPair; infer_instance

private def harmonicGaussianProcess (t : ℝ) (ω : ℝ × ℝ) : ℝ :=
  Real.cos t * ω.1 + Real.sin t * ω.2

private def harmonicDriftProcess (t : ℝ) (ω : ℝ × ℝ) : ℝ :=
  harmonicGaussianProcess t ω + t

private lemma memLp_fst_stdGaussianPair : MemLp Prod.fst 2 stdGaussianPair :=
  (memLp_id_gaussianReal 2).comp_fst (gaussianReal 0 1)

private lemma memLp_snd_stdGaussianPair : MemLp Prod.snd 2 stdGaussianPair :=
  (memLp_id_gaussianReal 2).comp_snd (gaussianReal 0 1)

private lemma memLp_harmonicGaussianProcess (t : ℝ) :
    MemLp (harmonicGaussianProcess t) 2 stdGaussianPair :=
  (memLp_fst_stdGaussianPair.const_mul (Real.cos t)).add
    (memLp_snd_stdGaussianPair.const_mul (Real.sin t))

private lemma memLp_harmonicDriftProcess (t : ℝ) :
    MemLp (harmonicDriftProcess t) 2 stdGaussianPair :=
  (memLp_harmonicGaussianProcess t).add (memLp_const t)

private lemma continuousInQM_harmonicGaussianProcess :
    ContinuousInQM stdGaussianPair harmonicGaussianProcess := by
  refine ⟨memLp_harmonicGaussianProcess, ?_⟩
  let e₁ : Lp ℝ 2 stdGaussianPair := memLp_fst_stdGaussianPair.toLp Prod.fst
  let e₂ : Lp ℝ 2 stdGaussianPair := memLp_snd_stdGaussianPair.toLp Prod.snd
  have heq : processToL2 stdGaussianPair harmonicGaussianProcess =
      fun t : ℝ ↦ Real.cos t • e₁ + Real.sin t • e₂ := by
    ext1 t
    rw [Lp.ext_iff]
    filter_upwards [coeFn_processToL2 (memLp_harmonicGaussianProcess t),
      Lp.coeFn_add (Real.cos t • e₁) (Real.sin t • e₂),
      Lp.coeFn_smul (Real.cos t) e₁, Lp.coeFn_smul (Real.sin t) e₂,
      memLp_fst_stdGaussianPair.coeFn_toLp, memLp_snd_stdGaussianPair.coeFn_toLp]
      with ω hX hadd hs₁ hs₂ hf₁ hf₂
    rw [hX, hadd, Pi.add_apply, hs₁, hs₂, Pi.smul_apply, Pi.smul_apply, hf₁, hf₂]
    rfl
  rw [heq]
  fun_prop

private lemma continuousInQM_harmonicDriftProcess :
    ContinuousInQM stdGaussianPair harmonicDriftProcess := by
  refine ⟨memLp_harmonicDriftProcess, ?_⟩
  let c₁ : Lp ℝ 2 stdGaussianPair := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have heq : processToL2 stdGaussianPair harmonicDriftProcess =
      fun t : ℝ ↦ processToL2 stdGaussianPair harmonicGaussianProcess t + t • c₁ := by
    ext1 t
    rw [Lp.ext_iff]
    filter_upwards [coeFn_processToL2 (memLp_harmonicDriftProcess t),
      Lp.coeFn_add (processToL2 stdGaussianPair harmonicGaussianProcess t) (t • c₁),
      coeFn_processToL2 (memLp_harmonicGaussianProcess t),
      Lp.coeFn_smul t c₁, (memLp_const (1 : ℝ)).coeFn_toLp]
      with ω hX hadd hY hs hc
    rw [hX, hadd, Pi.add_apply, hY, hs, Pi.smul_apply, hc, smul_eq_mul, mul_one]
    rfl
  rw [heq]
  exact continuousInQM_harmonicGaussianProcess.2.add (continuous_id.smul continuous_const)

private lemma integral_fst_stdGaussianPair : stdGaussianPair[Prod.fst] = 0 := by
  have hmap : stdGaussianPair.map Prod.fst = gaussianReal 0 1 := by
    unfold stdGaussianPair; exact Measure.fst_prod
  have hint : ∫ ω, ω.1 ∂stdGaussianPair = ∫ x, x ∂stdGaussianPair.map Prod.fst :=
    (integral_map measurable_fst.aemeasurable measurable_id.aestronglyMeasurable).symm
  rw [hint, hmap, integral_id_gaussianReal]

private lemma integral_snd_stdGaussianPair : stdGaussianPair[Prod.snd] = 0 := by
  have hmap : stdGaussianPair.map Prod.snd = gaussianReal 0 1 := by
    unfold stdGaussianPair; exact Measure.snd_prod
  have hint : ∫ ω, ω.2 ∂stdGaussianPair = ∫ x, x ∂stdGaussianPair.map Prod.snd :=
    (integral_map measurable_snd.aemeasurable measurable_id.aestronglyMeasurable).symm
  rw [hint, hmap, integral_id_gaussianReal]

private lemma cov_fst_self_stdGaussianPair :
    cov[Prod.fst, Prod.fst; stdGaussianPair] = 1 := by
  have hmap : stdGaussianPair.map Prod.fst = gaussianReal 0 1 := by
    unfold stdGaussianPair; exact Measure.fst_prod
  have hcov : cov[id, id; stdGaussianPair.map Prod.fst] =
      cov[Prod.fst, Prod.fst; stdGaussianPair] :=
    covariance_map measurable_id.aestronglyMeasurable measurable_id.aestronglyMeasurable
      measurable_fst.aemeasurable
  rw [← hcov, hmap, covariance_self measurable_id.aemeasurable, variance_id_gaussianReal]
  norm_num

private lemma cov_snd_self_stdGaussianPair :
    cov[Prod.snd, Prod.snd; stdGaussianPair] = 1 := by
  have hmap : stdGaussianPair.map Prod.snd = gaussianReal 0 1 := by
    unfold stdGaussianPair; exact Measure.snd_prod
  have hcov : cov[id, id; stdGaussianPair.map Prod.snd] =
      cov[Prod.snd, Prod.snd; stdGaussianPair] :=
    covariance_map measurable_id.aestronglyMeasurable measurable_id.aestronglyMeasurable
      measurable_snd.aemeasurable
  rw [← hcov, hmap, covariance_self measurable_id.aemeasurable, variance_id_gaussianReal]
  norm_num

private lemma cov_fst_snd_stdGaussianPair :
    cov[Prod.fst, Prod.snd; stdGaussianPair] = 0 :=
  covariance_fst_snd_prod (memLp_id_gaussianReal 2) (memLp_id_gaussianReal 2)

private lemma integral_harmonicGaussianProcess (t : ℝ) :
    stdGaussianPair[harmonicGaussianProcess t] = 0 := by
  unfold harmonicGaussianProcess
  rw [integral_add
      ((memLp_fst_stdGaussianPair.const_mul (Real.cos t)).integrable one_le_two)
      ((memLp_snd_stdGaussianPair.const_mul (Real.sin t)).integrable one_le_two),
    integral_const_mul, integral_const_mul,
    integral_fst_stdGaussianPair, integral_snd_stdGaussianPair]
  ring

private lemma cov_harmonicGaussianProcess (t s : ℝ) :
    cov[harmonicGaussianProcess t, harmonicGaussianProcess s; stdGaussianPair] =
      Real.cos (t - s) := by
  have hf₁ := memLp_fst_stdGaussianPair
  have hf₂ := memLp_snd_stdGaussianPair
  change cov[(Real.cos t • Prod.fst) + (Real.sin t • Prod.snd),
      (Real.cos s • Prod.fst) + (Real.sin s • Prod.snd); stdGaussianPair] = Real.cos (t - s)
  rw [covariance_add_left (hf₁.const_smul _) (hf₂.const_smul _)
      ((hf₁.const_smul _).add (hf₂.const_smul _)),
    covariance_add_right (hf₁.const_smul _) (hf₁.const_smul _) (hf₂.const_smul _),
    covariance_add_right (hf₂.const_smul _) (hf₁.const_smul _) (hf₂.const_smul _)]
  simp only [covariance_smul_left, covariance_smul_right,
    cov_fst_self_stdGaussianPair, cov_snd_self_stdGaussianPair, cov_fst_snd_stdGaussianPair]
  rw [covariance_comm Prod.snd Prod.fst, cov_fst_snd_stdGaussianPair, Real.cos_sub]
  ring

private lemma cov_harmonicDriftProcess (t s : ℝ) :
    cov[harmonicDriftProcess t, harmonicDriftProcess s; stdGaussianPair] = Real.cos (t - s) := by
  unfold harmonicDriftProcess
  rw [covariance_add_const_left ((memLp_harmonicGaussianProcess t).integrable one_le_two),
    covariance_add_const_right ((memLp_harmonicGaussianProcess s).integrable one_le_two),
    cov_harmonicGaussianProcess]

private lemma integral_harmonicDriftProcess (t : ℝ) :
    stdGaussianPair[harmonicDriftProcess t] = t := by
  unfold harmonicDriftProcess
  rw [integral_add ((memLp_harmonicGaussianProcess t).integrable one_le_two) (integrable_const t),
    integral_harmonicGaussianProcess, integral_const, probReal_univ, one_smul, zero_add]

private lemma isIRF_one_harmonicDriftProcess :
    IsIRF stdGaussianPair harmonicDriftProcess 1 where
  memLp := memLp_harmonicDriftProcess
  integrable _ hμ := continuousInQM_harmonicDriftProcess.integrable_of_isAllowableMeasure hμ
  mean_shift μ hμ h := by
    rw [integral_processIntegral memLp_harmonicDriftProcess
        (continuousInQM_harmonicDriftProcess.integrable_of_isAllowableMeasure hμ),
      integral_processIntegral memLp_harmonicDriftProcess
        (continuousInQM_harmonicDriftProcess.integrable_of_isAllowableMeasure (hμ.shift h)),
      signedIntegral_shiftSignedMeasure]
    simp_rw [integral_harmonicDriftProcess]
    have h_id : μ.Integrable (fun t : ℝ ↦ t) :=
      ((isAllowableMeasure_def 1 μ).mp hμ).1.integrable_of_continuous continuous_id
    have h_const : μ.Integrable (fun _ : ℝ ↦ h) :=
      ((isAllowableMeasure_def 1 μ).mp hμ).1.integrable_of_continuous continuous_const
    rw [signedIntegral_add h_id h_const, signedIntegral_const,
      hμ.apply_univ_eq_zero (le_refl 1), zero_smul, add_zero]
  cov_shift μ₁ μ₂ hμ₁ hμ₂ h := by
    rw [covariance_processIntegral memLp_harmonicDriftProcess
        (continuousInQM_harmonicDriftProcess.integrable_of_isAllowableMeasure hμ₁)
        (continuousInQM_harmonicDriftProcess.integrable_of_isAllowableMeasure hμ₂),
      covariance_processIntegral memLp_harmonicDriftProcess
        (continuousInQM_harmonicDriftProcess.integrable_of_isAllowableMeasure (hμ₁.shift h))
        (continuousInQM_harmonicDriftProcess.integrable_of_isAllowableMeasure (hμ₂.shift h)),
      signedIntegral_shiftSignedMeasure]
    congr 1; ext s
    rw [signedIntegral_shiftSignedMeasure]
    congr 1; ext t
    simp_rw [cov_harmonicDriftProcess]
    congr 1; ring

private lemma isIntrinsicCovarianceFn_harmonicDriftProcess :
    IsIntrinsicCovarianceFn stdGaussianPair harmonicDriftProcess 1 Real.cos := by
  refine IsIntrinsicCovarianceFn.of_continuous Real.continuous_cos fun μ₁ μ₂ hμ₁ hμ₂ ↦ ?_
  rw [covariance_processIntegral memLp_harmonicDriftProcess
    (continuousInQM_harmonicDriftProcess.integrable_of_isAllowableMeasure hμ₁)
    (continuousInQM_harmonicDriftProcess.integrable_of_isAllowableMeasure hμ₂)]
  simp_rw [cov_harmonicDriftProcess]

/-- Non-degenerate Gaussian disproof of the uncentered ICF structure-function formula at order
`d = 1`: there exists a quadratic-mean continuous `IRF(1)` process `X` on a probability space with
intrinsic covariance function `K`, strictly positive increment variance
`0 < Var[backDiff 1 1 X 1; P]`, and non-vanishing drift such that for **every** valid intrinsic
covariance function `K'` of `X` and all `t, s : ℝ`, the uncentered expectation
`∫ ω, backDiff 1 1 X t ω * backDiff 1 1 X s ω ∂P` strictly disagrees with
`icfBackDiffSum 1 K' t s 1 1`. -/
theorem exists_irf_one_icf_not_expect_backDiff_mul_eq :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℝ → Ω → ℝ) (K : ℝ → ℝ),
      ContinuousInQM P X ∧
      IsIRF P X 1 ∧
      IsIntrinsicCovarianceFn P X 1 K ∧
      0 < Var[backDiff 1 1 X 1; P] ∧
      (∀ K' : ℝ → ℝ, IsIntrinsicCovarianceFn P X 1 K' →
        ∀ t s : ℝ,
          (∫ ω, backDiff 1 1 X t ω * backDiff 1 1 X s ω ∂P) ≠ icfBackDiffSum 1 K' t s 1 1) := by
  refine ⟨ℝ × ℝ, inferInstance, stdGaussianPair, inferInstance,
    harmonicDriftProcess, Real.cos,
    continuousInQM_harmonicDriftProcess,
    isIRF_one_harmonicDriftProcess,
    isIntrinsicCovarianceFn_harmonicDriftProcess, ?_, ?_⟩
  · have hmeas : AEMeasurable (backDiff 1 1 harmonicDriftProcess 1) stdGaussianPair :=
      (memLp_backDiff memLp_harmonicDriftProcess 1 1 1).aemeasurable
    rw [← covariance_self hmeas,
      isIntrinsicCovarianceFn_harmonicDriftProcess.cov_backDiff_eq memLp_harmonicDriftProcess,
      icfBackDiffSum_one_unit]
    have hcos_ne : Real.cos 1 ≠ 1 := by
      rw [ne_eq, Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.two_le_pi])
        (by linarith [Real.two_le_pi])]
      exact one_ne_zero
    have hcos_lt : Real.cos 1 < 1 := lt_of_le_of_ne (Real.cos_le_one 1) hcos_ne
    simp only [sub_self, zero_add, zero_sub, Real.cos_zero, Real.cos_neg]
    linarith
  · intro K' hK' t s
    rw [ne_eq, hK'.expect_backDiff_mul_eq_iff memLp_harmonicDriftProcess]
    have hmean (u : ℝ) : stdGaussianPair[backDiff 1 1 harmonicDriftProcess u] = 1 := by
      rw [backDiff_one]
      simp_rw [Pi.sub_apply]
      rw [integral_sub ((memLp_harmonicDriftProcess u).integrable one_le_two)
          ((memLp_harmonicDriftProcess (u - 1)).integrable one_le_two),
        integral_harmonicDriftProcess, integral_harmonicDriftProcess]
      ring
    rw [hmean t, hmean s]
    norm_num

end UncenteredICFCounterexample

end Papers.arxiv_2501_15680

end
