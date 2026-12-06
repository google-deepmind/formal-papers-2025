module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. K. Kazemi, S. M. Taheri, "Entropy of
   spatial network with applications to non-extensive statistical mechanics", arXiv:2502.13225
   (v1), https://arxiv.org/abs/2502.13225. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13225.ConditionalBounds
public import Papers.arxiv_2502_13225.ConnectionModels
public import Papers.arxiv_2502_13225.UnitBall3D
public import Papers.arxiv_2502_13225.VariationalMaximization

import PaperLib.Probability.StochasticGeometry.RandomConnectionDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Spatial Network Applications, Proportionality Invariance, and Non-Vacuity Realizations

Formalization of the proportionality invariance remark in Section 4 (`manu.tex:292–293`) and the
three-dimensional unit-ball spatial network and discrete mean squared error applications in
Section 5 of Kazemi and Taheri, *Entropy of spatial network with applications to non-extensive
statistical mechanics* (`arXiv:2502.13225v1`):

1. **Constraint proportionality invariance (Section 4, Remark 6)**:
   `lagrangePsi_of_proportional` and `maxTsallisConnectionProb_of_proportional` prove that when
   every constraint kernel $\theta_\ell(x) = \alpha_\ell f(x)$ is proportional to the pair-distance
   density $f(x)$, the effective Lagrange multiplier $\psi(x)$ and maximizing connection
   probability $\tilde{g}(x)$ become independent of $f(x)$.
2. **Three-dimensional unit-ball spatial network formulas (Section 5.1, Eq. (28))**:
   `unitBall3DExpectedEdgeProb`, `unitBall3DCondShannonEntropy`, and
   `unitBall3DCondTsallisUpper`, together with both general density-law reductions and direct
   unconditional instantiations on the normalized 3D Lebesgue unit-ball measure `unitBall3DMeasure`
   via `map_dist_unitBall3DMeasure` (`rcmAvgEdgeProb_unitBall3DMeasure`,
   `rcmCondShannonEntropy_unitBall3DMeasure`, `rcmCondTsallisEntropy_unitBall3DMeasure_le`,
   `unitBall3DMeasure_rayleigh_moment_diff_le_condShannon`,
   `unitBall3DMeasure_rayleigh_condTsallis_le_edgeCount`).
3. **Discrete mean squared error criterion (Section 5.2)**:
   `discreteMSE` and its metric/nonnegativity identities (`discreteMSE_nonneg`,
   `discreteMSE_comm`, `discreteMSE_self`, `discreteMSE_eq_zero_iff`).
4. **End-to-end non-vacuity realizations**:
   `spatialRayleighModel_joint_bounds`, `unitBall3DMeasure_spatialRayleigh_joint_bounds`, and
   `integral_binTsallisEntropy_unitBall3D_sublinear_negMul_le` instantiate the main bounds jointly
   on continuous 1D and 3D unit-ball spatial networks and on sublinear `q < 1`, negative-multiplier,
   endpoint-vanishing variational maximization.

## Main declarations

- `Papers.arxiv_2502_13225.lagrangePsi_of_proportional`,
  `Papers.arxiv_2502_13225.maxTsallisConnectionProb_of_proportional`.
- `Papers.arxiv_2502_13225.unitBall3DExpectedEdgeProb`,
  `Papers.arxiv_2502_13225.unitBall3DCondShannonEntropy`,
  `Papers.arxiv_2502_13225.unitBall3DCondTsallisUpper`,
  `Papers.arxiv_2502_13225.rcmAvgEdgeProb_eq_unitBall3DExpectedEdgeProb`,
  `Papers.arxiv_2502_13225.rcmCondShannonEntropy_eq_unitBall3DCondShannonEntropy`,
  `Papers.arxiv_2502_13225.rcmCondTsallisEntropy_le_unitBall3DCondTsallisUpper`,
  `Papers.arxiv_2502_13225.unitBall3D_rayleigh_moment_diff_le_condShannon`,
  `Papers.arxiv_2502_13225.unitBall3D_rayleigh_condTsallis_le_edgeCount`,
  `Papers.arxiv_2502_13225.rcmAvgEdgeProb_unitBall3DMeasure`,
  `Papers.arxiv_2502_13225.rcmCondShannonEntropy_unitBall3DMeasure`,
  `Papers.arxiv_2502_13225.rcmCondTsallisEntropy_unitBall3DMeasure_le`,
  `Papers.arxiv_2502_13225.unitBall3DMeasure_rayleigh_moment_diff_le_condShannon`,
  `Papers.arxiv_2502_13225.unitBall3DMeasure_rayleigh_condTsallis_le_edgeCount`.
- `Papers.arxiv_2502_13225.discreteMSE`,
  `Papers.arxiv_2502_13225.discreteMSE_nonneg`,
  `Papers.arxiv_2502_13225.discreteMSE_comm`,
  `Papers.arxiv_2502_13225.discreteMSE_self`,
  `Papers.arxiv_2502_13225.discreteMSE_eq_zero_iff`.
- `Papers.arxiv_2502_13225.spatialRayleighModel_joint_bounds`,
  `Papers.arxiv_2502_13225.unitBall3DMeasure_spatialRayleigh_joint_bounds`,
  `Papers.arxiv_2502_13225.integral_binTsallisEntropy_unitBall3D_sublinear_negMul_le`.

## Source correspondence

In `manu.tex`:
- Section 4, Remark 6 (`manu.tex:292–293`): `lagrangePsi_of_proportional`,
  `maxTsallisConnectionProb_of_proportional`.
- Section 5.1 (Eqs. (27)–(28)): `unitBall3DExpectedEdgeProb`, `unitBall3DCondShannonEntropy`,
  `unitBall3DCondTsallisUpper`, the `unitBall3DMeasure` specializations via
  `map_dist_unitBall3DMeasure`, and the Rayleigh Theorem 7 bounds.
- Section 5.2: `discreteMSE` and its basic properties.
-/

public section

open scoped BigOperators ENNReal Topology unitInterval
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set SimpleGraph

namespace Papers.arxiv_2502_13225

/-! ### 1. Constraint proportionality invariance (Section 4, Remark 6) -/

section ProportionalityInvariance

/-- **Proportionality invariance of $\psi(x)$ (Section 4, Remark 6)**:
if every constraint kernel $\theta_\ell(x) = \alpha_\ell f(x)$ is a scalar multiple of the
pair-distance density $f(x)$, then $\psi(x) = (\sum_{\ell=1}^L \lambda_\ell \alpha_\ell) / c_N$
is independent of $f(x)$ wherever $c_N \ne 0$ and $f(x) \ne 0$. -/
theorem lagrangePsi_of_proportional {cN : ℝ} (hcN : cN ≠ 0) {f : ℝ → ℝ} {L : ℕ}
    (lam alpha : Fin L → ℝ) (theta : Fin L → ℝ → ℝ) {x : ℝ} (hfx : f x ≠ 0)
    (hprop : ∀ l : Fin L, theta l x = alpha l * f x) :
    lagrangePsi cN f lam theta x = (∑ l : Fin L, lam l * alpha l) / cN := by
  rw [lagrangePsi_def]
  have hsum : (∑ l : Fin L, lam l * theta l x) = (∑ l : Fin L, lam l * alpha l) * f x := by
    calc (∑ l : Fin L, lam l * theta l x)
        = ∑ l : Fin L, (lam l * alpha l) * f x := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hprop l]
            ring
      _ = (∑ l : Fin L, lam l * alpha l) * f x := (Finset.sum_mul _ _ _).symm
  rw [hsum]
  field_simp [hcN, hfx]

/-- **Proportionality invariance of $\tilde{g}(x)$ (Section 4, Remark 6)**:
when $\theta_\ell(x) = \alpha_\ell f(x)$ for all $\ell$, the maximum Tsallis entropy connection
probability $\tilde{g}(x)$ depends only on $q$, $c_N$, and $\sum_\ell \lambda_\ell \alpha_\ell$,
not on the pair-distance density $f(x)$. -/
theorem maxTsallisConnectionProb_of_proportional (q : ℝ) {cN : ℝ} (hcN : cN ≠ 0)
    {f : ℝ → ℝ} {L : ℕ} (lam alpha : Fin L → ℝ) (theta : Fin L → ℝ → ℝ)
    {x : ℝ} (hfx : f x ≠ 0) (hprop : ∀ l : Fin L, theta l x = alpha l * f x) :
    maxTsallisConnectionProb q (lagrangePsi cN f lam theta x) =
      maxTsallisConnectionProb q ((∑ l : Fin L, lam l * alpha l) / cN) := by
  rw [lagrangePsi_of_proportional hcN lam alpha theta hfx hprop]

end ProportionalityInvariance

/-! ### 2. Three-dimensional unit-ball spatial network model (Section 5.1) -/

section UnitBall3DModel

/-- Expected pair connection probability $\bar{p} = \int_0^2 f(x) g(x)\,dx$ for points distributed
in the three-dimensional unit ball with pair-distance density `unitBall3DPairDistDensity`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def unitBall3DExpectedEdgeProb (g : ℝ → ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..2, unitBall3DPairDistDensity r * g r

/-- Definitional unfolding of `unitBall3DExpectedEdgeProb`. -/
lemma unitBall3DExpectedEdgeProb_def (g : ℝ → ℝ) :
    unitBall3DExpectedEdgeProb g = ∫ r in (0 : ℝ)..2, unitBall3DPairDistDensity r * g r :=
  rfl

/-- Conditional Shannon entropy $H^S(\mathcal{G} \mid \mathcal{X}) =
c_n \int_0^2 f(x) H_2^S(g(x))\,dx$ for an $n$-vertex network in the three-dimensional unit ball. -/
@[expose, nolint defsWithUnderscore]
noncomputable def unitBall3DCondShannonEntropy (n : ℕ) (g : ℝ → ℝ) : ℝ :=
  edgeCount n * ∫ r in (0 : ℝ)..2, unitBall3DPairDistDensity r * binShannonEntropy (g r)

/-- Definitional unfolding of `unitBall3DCondShannonEntropy`. -/
lemma unitBall3DCondShannonEntropy_def (n : ℕ) (g : ℝ → ℝ) :
    unitBall3DCondShannonEntropy n g =
      edgeCount n * ∫ r in (0 : ℝ)..2, unitBall3DPairDistDensity r * binShannonEntropy (g r) :=
  rfl

/-- Additive upper bound $c_n \int_0^2 f(x) H_2^T(g(x))\,dx$ on the conditional Tsallis entropy
for an $n$-vertex network in the three-dimensional unit ball. -/
@[expose, nolint defsWithUnderscore]
noncomputable def unitBall3DCondTsallisUpper (n : ℕ) (q : ℝ) (g : ℝ → ℝ) : ℝ :=
  edgeCount n * ∫ r in (0 : ℝ)..2, unitBall3DPairDistDensity r * binTsallisEntropy q (g r)

/-- Definitional unfolding of `unitBall3DCondTsallisUpper`. -/
lemma unitBall3DCondTsallisUpper_def (n : ℕ) (q : ℝ) (g : ℝ → ℝ) :
    unitBall3DCondTsallisUpper n q g =
      edgeCount n * ∫ r in (0 : ℝ)..2, unitBall3DPairDistDensity r * binTsallisEntropy q (g r) :=
  rfl

private lemma continuous_unitBall3DPairDistDensity : Continuous unitBall3DPairDistDensity := by
  have heq : unitBall3DPairDistDensity = fun x ↦ 3 * x ^ 2 * (1 - 3 / 4 * x + 1 / 16 * x ^ 3) :=
    funext unitBall3DPairDistDensity_def
  rw [heq]
  fun_prop

private lemma continuousOn_rayleighConnection_of_pos (beta x0 eta : ℝ) (heta : 0 < eta) :
    ContinuousOn (rayleighConnection beta x0 eta) (Set.Icc 0 2) := by
  have hdiv : ContinuousOn (fun t : ℝ ↦ t / x0) (Set.Icc 0 2) :=
    continuousOn_id.div_const x0
  have hpow : ContinuousOn (fun t : ℝ ↦ (t / x0) ^ eta) (Set.Icc 0 2) :=
    hdiv.rpow_const fun _ _ ↦ Or.inr heta.le
  exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hpow.neg)

private lemma continuous_binShannonEntropy : Continuous binShannonEntropy := by
  have heq : binShannonEntropy = fun p : ℝ ↦ -(p * Real.log p + (1 - p) * Real.log (1 - p)) :=
    funext binShannonEntropy_def
  rw [heq]
  exact (Real.continuous_mul_log.add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).neg

/-- Expected edge probability for any spatial random connection model with the 3D unit-ball
pair-distance density `unitBall3DPairDistDensity` on `[0, 2]`. -/
theorem rcmAvgEdgeProb_eq_unitBall3DExpectedEdgeProb {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {ν : Measure X} [IsProbabilityMeasure ν] {g : ℝ → unitInterval} (hg : Measurable g)
    (hmap : (ν.prod ν).map (fun p : X × X ↦ Dist.dist p.1 p.2) =
      volume.withDensity
        (fun r ↦ ENNReal.ofReal (Set.indicator (Set.Icc 0 2) unitBall3DPairDistDensity r))) :
    (rcmAvgEdgeProb ν g : ℝ) = unitBall3DExpectedEdgeProb (fun r ↦ (g r : ℝ)) :=
  rcmAvgEdgeProb_eq_integral_density hg (by norm_num) measurable_unitBall3DPairDistDensity
    (fun _ hr ↦ unitBall3DPairDistDensity_nonneg hr.1 hr.2) hmap

/-- Exact conditional Shannon entropy for any spatial random connection model with the 3D
unit-ball pair-distance density `unitBall3DPairDistDensity` on `[0, 2]`. -/
theorem rcmCondShannonEntropy_eq_unitBall3DCondShannonEntropy (V : Type*) [Fintype V]
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {ν : Measure X} [IsProbabilityMeasure ν]
    {g : ℝ → unitInterval} (hg : Measurable g)
    (hmap : (ν.prod ν).map (fun p : X × X ↦ Dist.dist p.1 p.2) =
      volume.withDensity
        (fun r ↦ ENNReal.ofReal (Set.indicator (Set.Icc 0 2) unitBall3DPairDistDensity r))) :
    rcmCondShannonEntropy V ν g =
      unitBall3DCondShannonEntropy (Fintype.card V) (fun r ↦ (g r : ℝ)) :=
  rcmCondShannonEntropy_eq_edgeCount_integral V hg (by norm_num)
    measurable_unitBall3DPairDistDensity
    (fun _ hr ↦ unitBall3DPairDistDensity_nonneg hr.1 hr.2) hmap

/-- Conditional Tsallis entropy bound for any spatial random connection model with the 3D
unit-ball pair-distance density `unitBall3DPairDistDensity` on `[0, 2]`. -/
theorem rcmCondTsallisEntropy_le_unitBall3DCondTsallisUpper (V : Type*) [Fintype V]
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {ν : Measure X} [IsProbabilityMeasure ν]
    {g : ℝ → unitInterval} (hg : Measurable g)
    (hmap : (ν.prod ν).map (fun p : X × X ↦ Dist.dist p.1 p.2) =
      volume.withDensity
        (fun r ↦ ENNReal.ofReal (Set.indicator (Set.Icc 0 2) unitBall3DPairDistDensity r)))
    {q : ℝ} (hq : 1 ≤ q) :
    rcmCondTsallisEntropy V ν g q ≤
      unitBall3DCondTsallisUpper (Fintype.card V) q (fun r ↦ (g r : ℝ)) :=
  rcmCondTsallisEntropy_le_edgeCount_integral V hg (by norm_num)
    measurable_unitBall3DPairDistDensity
    (fun _ hr ↦ unitBall3DPairDistDensity_nonneg hr.1 hr.2) hmap hq

/-- **Rayleigh fading 3D unit-ball Shannon moment lower bound (Section 5.1 & Theorem 7)**:
for the Rayleigh fading connection function `g(r) = β exp(-(r/x₀)^η)` (`0 ≤ β ≤ 1`, `x₀ > 0`,
`η > 0`) on the 3D unit ball, $n(n-1)(\mu_1 - \mu_2) \le H^S(\mathcal{G} \mid \mathcal{X})$. -/
theorem unitBall3D_rayleigh_moment_diff_le_condShannon (V : Type*) [Fintype V]
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {ν : Measure X} [IsProbabilityMeasure ν]
    {beta x0 eta : ℝ} (hbeta0 : 0 ≤ beta) (hbeta1 : beta ≤ 1) (hx0 : 0 < x0) (heta : 0 < eta)
    (hmap : (ν.prod ν).map (fun p : X × X ↦ Dist.dist p.1 p.2) =
      volume.withDensity
        (fun r ↦ ENNReal.ofReal (Set.indicator (Set.Icc 0 2) unitBall3DPairDistDensity r))) :
    let g := rayleighConnectionUnit beta x0 eta hbeta0 hbeta1 hx0
    (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
        (connectionMoment unitBall3DPairDistDensity (fun r ↦ (g r : ℝ)) 2 1 -
          connectionMoment unitBall3DPairDistDensity (fun r ↦ (g r : ℝ)) 2 2) ≤
      rcmCondShannonEntropy V ν g := by
  intro g
  have hg_cont : ContinuousOn (fun r ↦ (g r : ℝ)) (Set.uIcc 0 2) := by
    rw [Set.uIcc_of_le (by norm_num)]
    refine (continuousOn_rayleighConnection_of_pos beta x0 eta heta).congr fun r hr ↦ ?_
    exact coe_rayleighConnectionUnit_of_nonneg hr.1
  have hf_cont : ContinuousOn unitBall3DPairDistDensity (Set.uIcc 0 2) :=
    continuous_unitBall3DPairDistDensity.continuousOn
  have hint1 : IntervalIntegrable
      (fun r ↦ unitBall3DPairDistDensity r * (g r : ℝ) ^ (1 : ℝ)) volume 0 2 := by
    refine (hf_cont.mul hg_cont).intervalIntegrable.congr fun r _ ↦ ?_
    rw [Real.rpow_one]
    rfl
  have hint2 : IntervalIntegrable
      (fun r ↦ unitBall3DPairDistDensity r * (g r : ℝ) ^ (2 : ℝ)) volume 0 2 := by
    refine (hf_cont.mul (hg_cont.pow 2)).intervalIntegrable.congr fun r _ ↦ ?_
    rw [Real.rpow_two]
    rfl
  have hintH : IntervalIntegrable
      (fun r ↦ unitBall3DPairDistDensity r * binShannonEntropy (g r : ℝ)) volume 0 2 :=
    (hf_cont.mul (continuous_binShannonEntropy.comp_continuousOn hg_cont)).intervalIntegrable
  exact edgeCount_mul_moment_diff_le_rcmCondShannonEntropy V
    (measurable_rayleighConnectionUnit beta x0 eta hbeta0 hbeta1 hx0) (by norm_num)
    measurable_unitBall3DPairDistDensity
    (fun _ hr ↦ unitBall3DPairDistDensity_nonneg hr.1 hr.2) hmap hint1 hint2 hintH

/-- **Rayleigh fading 3D unit-ball Tsallis upper bound (Section 5.1 & Theorem 7)**:
for every $q \ge 1$ and valid Rayleigh parameters (`0 ≤ β ≤ 1`, `x₀ > 0`, `η`),
$H^T(\mathcal{G} \mid \mathcal{X}) \le c_n$. -/
theorem unitBall3D_rayleigh_condTsallis_le_edgeCount (V : Type*) [Fintype V]
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {ν : Measure X} [IsProbabilityMeasure ν]
    {beta x0 : ℝ} (eta : ℝ) (hbeta0 : 0 ≤ beta) (hbeta1 : beta ≤ 1) (hx0 : 0 < x0)
    {q : ℝ} (hq : 1 ≤ q) :
    rcmCondTsallisEntropy V ν (rayleighConnectionUnit beta x0 eta hbeta0 hbeta1 hx0) q ≤
      edgeCount (Fintype.card V) :=
  rcmCondTsallisEntropy_le_edgeCount V
    (measurable_rayleighConnectionUnit beta x0 eta hbeta0 hbeta1 hx0) hq

/-- Expected edge probability for the normalized 3D Lebesgue unit-ball model `unitBall3DMeasure`,
with the pair-distance density law derived directly from 3D Lebesgue volume via
`map_dist_unitBall3DMeasure`. -/
theorem rcmAvgEdgeProb_unitBall3DMeasure {g : ℝ → unitInterval} (hg : Measurable g) :
    (rcmAvgEdgeProb unitBall3DMeasure g : ℝ) =
      unitBall3DExpectedEdgeProb (fun r ↦ (g r : ℝ)) :=
  rcmAvgEdgeProb_eq_unitBall3DExpectedEdgeProb hg map_dist_unitBall3DMeasure

/-- Exact conditional Shannon entropy for the normalized 3D Lebesgue unit-ball model
`unitBall3DMeasure`, derived directly from 3D Lebesgue volume. -/
theorem rcmCondShannonEntropy_unitBall3DMeasure (V : Type*) [Fintype V]
    {g : ℝ → unitInterval} (hg : Measurable g) :
    rcmCondShannonEntropy V unitBall3DMeasure g =
      unitBall3DCondShannonEntropy (Fintype.card V) (fun r ↦ (g r : ℝ)) :=
  rcmCondShannonEntropy_eq_unitBall3DCondShannonEntropy V hg map_dist_unitBall3DMeasure

/-- Conditional Tsallis entropy bound for the normalized 3D Lebesgue unit-ball model
`unitBall3DMeasure`, derived directly from 3D Lebesgue volume. -/
theorem rcmCondTsallisEntropy_unitBall3DMeasure_le (V : Type*) [Fintype V]
    {g : ℝ → unitInterval} (hg : Measurable g) {q : ℝ} (hq : 1 ≤ q) :
    rcmCondTsallisEntropy V unitBall3DMeasure g q ≤
      unitBall3DCondTsallisUpper (Fintype.card V) q (fun r ↦ (g r : ℝ)) :=
  rcmCondTsallisEntropy_le_unitBall3DCondTsallisUpper V hg map_dist_unitBall3DMeasure hq

/-- **Rayleigh fading 3D unit-ball Shannon moment lower bound on `unitBall3DMeasure`**:
direct instantiation on the 3D unit ball without an assumed `hmap` hypothesis. -/
theorem unitBall3DMeasure_rayleigh_moment_diff_le_condShannon (V : Type*) [Fintype V]
    {beta x0 eta : ℝ} (hbeta0 : 0 ≤ beta) (hbeta1 : beta ≤ 1) (hx0 : 0 < x0) (heta : 0 < eta) :
    let g := rayleighConnectionUnit beta x0 eta hbeta0 hbeta1 hx0
    (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
        (connectionMoment unitBall3DPairDistDensity (fun r ↦ (g r : ℝ)) 2 1 -
          connectionMoment unitBall3DPairDistDensity (fun r ↦ (g r : ℝ)) 2 2) ≤
      rcmCondShannonEntropy V unitBall3DMeasure g :=
  unitBall3D_rayleigh_moment_diff_le_condShannon V hbeta0 hbeta1 hx0 heta
    map_dist_unitBall3DMeasure

/-- **Rayleigh fading 3D unit-ball Tsallis upper bound on `unitBall3DMeasure`**:
for every $q \ge 1$ and valid Rayleigh parameters (`0 ≤ β ≤ 1`, `x₀ > 0`, `η`),
$H^T(\mathcal{G} \mid \mathcal{X}) \le c_n$. -/
theorem unitBall3DMeasure_rayleigh_condTsallis_le_edgeCount (V : Type*) [Fintype V]
    {beta x0 : ℝ} (eta : ℝ) (hbeta0 : 0 ≤ beta) (hbeta1 : beta ≤ 1) (hx0 : 0 < x0)
    {q : ℝ} (hq : 1 ≤ q) :
    rcmCondTsallisEntropy V unitBall3DMeasure
        (rayleighConnectionUnit beta x0 eta hbeta0 hbeta1 hx0) q ≤
      edgeCount (Fintype.card V) :=
  unitBall3D_rayleigh_condTsallis_le_edgeCount V eta hbeta0 hbeta1 hx0 hq

end UnitBall3DModel

/-! ### 3. Discrete mean squared error criterion (Section 5.2) -/

section DiscreteMSE

/-- Discrete mean squared error $MSE(p_1, p_2) = \frac{1}{N} \sum_{i=1}^N (p_1(x_i) - p_2(x_i))^2$
used in Section 5.2 to compare connection probability profiles across a finite sample grid. -/
@[expose, nolint defsWithUnderscore]
noncomputable def discreteMSE {ι : Type*} [Fintype ι] (p1 p2 : ι → ℝ) : ℝ :=
  (∑ i : ι, (p1 i - p2 i) ^ 2) / (Fintype.card ι : ℝ)

/-- Definitional unfolding of `discreteMSE`. -/
lemma discreteMSE_def {ι : Type*} [Fintype ι] (p1 p2 : ι → ℝ) :
    discreteMSE p1 p2 = (∑ i : ι, (p1 i - p2 i) ^ 2) / (Fintype.card ι : ℝ) :=
  rfl

/-- Discrete mean squared error is nonnegative. -/
theorem discreteMSE_nonneg {ι : Type*} [Fintype ι] (p1 p2 : ι → ℝ) :
    0 ≤ discreteMSE p1 p2 :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Discrete mean squared error is symmetric in its two profiles. -/
theorem discreteMSE_comm {ι : Type*} [Fintype ι] (p1 p2 : ι → ℝ) :
    discreteMSE p1 p2 = discreteMSE p2 p1 := by
  simp only [discreteMSE_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Discrete mean squared error of a profile with itself is zero. -/
@[simp]
theorem discreteMSE_self {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    discreteMSE p p = 0 := by
  simp [discreteMSE_def]

/-- On a nonempty grid, `discreteMSE p1 p2 = 0` if and only if `p1 = p2` pointwise. -/
theorem discreteMSE_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] (p1 p2 : ι → ℝ) :
    discreteMSE p1 p2 = 0 ↔ p1 = p2 := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [discreteMSE_def, div_eq_zero_iff]
  simp only [hcard.ne', or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h
    ext i
    have hi : p1 i - p2 i = 0 := sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
    exact sub_eq_zero.mp hi
  · rintro rfl i _
    simp

end DiscreteMSE

/-! ### 4. End-to-end non-vacuity realization on a continuous spatial network -/

section NonVacuityWitness

/-- **Joint non-vacuity witness on a continuous spatial Rayleigh network**:
for 3 vertices (`V = Fin 3`) placed independently and uniformly in `[0, 1]` with Rayleigh fading
connection probability $g(r) = \exp(-(r / (1/2))^2)$ and Tsallis order $q = 2$, all hypotheses of
Theorem 3, Remark 4, and Theorem 7 hold simultaneously on a genuine non-degenerate spatial random
connection model. -/
theorem spatialRayleighModel_joint_bounds :
    let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let g := rayleighConnectionUnit 1 (1 / 2) 2 zero_le_one le_rfl (by norm_num)
    let f : ℝ → ℝ := fun r ↦ 2 * (1 - r)
    have : IsProbabilityMeasure ν :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
    rcmCondTsallisEntropy (Fin 3) ν g 2 ≤ ensembleTsallisEntropy (Fin 3) 2 (rcmLaw (Fin 3) ν g) ∧
      ensembleTsallisEntropy (Fin 3) 2 (rcmLaw (Fin 3) ν g) ≤
        edgeCount 3 * binTsallisEntropy 2 (rcmAvgEdgeProb ν g : ℝ) ∧
      rcmCondTsallisEntropy (Fin 3) ν g 2 ≤
        edgeCount 3 * ∫ r in (0 : ℝ)..1, f r * binTsallisEntropy 2 (g r : ℝ) ∧
      rcmCondShannonEntropy (Fin 3) ν g =
        edgeCount 3 * ∫ r in (0 : ℝ)..1, f r * binShannonEntropy (g r : ℝ) ∧
      (3 : ℝ) * ((3 : ℝ) - 1) *
          (connectionMoment f (fun r ↦ (g r : ℝ)) 1 1 -
            connectionMoment f (fun r ↦ (g r : ℝ)) 1 2) ≤
        rcmCondShannonEntropy (Fin 3) ν g ∧
      rcmCondTsallisEntropy (Fin 3) ν g 2 ≤ edgeCount 3 := by
  intro ν g f _
  have hg_meas : Measurable g :=
    measurable_rayleighConnectionUnit 1 (1 / 2) 2 zero_le_one le_rfl (by norm_num)
  have hf_meas : Measurable f := measurable_const.mul (measurable_const.sub measurable_id)
  have hf_nonneg : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f r := fun r hr ↦ by dsimp [f]; linarith [hr.2]
  have hmap : (ν.prod ν).map (fun p : ℝ × ℝ ↦ Dist.dist p.1 p.2) =
      volume.withDensity (fun r ↦ ENNReal.ofReal (Set.indicator (Set.Icc 0 1) f r)) :=
    map_dist_volume_restrict_Icc_zero_one
  obtain ⟨h1, h2⟩ := rcmCondTsallisEntropy_le_and_le_edgeCount (Fin 3) (ν := ν) hg_meas
    (by norm_num : (1 : ℝ) ≤ 2)
  have h3 := rcmCondTsallisEntropy_le_edgeCount_integral (Fin 3) hg_meas zero_le_one
    hf_meas hf_nonneg hmap (by norm_num : (1 : ℝ) ≤ 2)
  have h4 := rcmCondShannonEntropy_eq_edgeCount_integral (Fin 3) hg_meas zero_le_one
    hf_meas hf_nonneg hmap
  have hg_cont : ContinuousOn (fun r ↦ (g r : ℝ)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine ((continuousOn_rayleighConnection_of_pos 1 (1 / 2) 2 (by norm_num)).mono
      (Set.Icc_subset_Icc_right (by norm_num))).congr fun r hr ↦ ?_
    exact coe_rayleighConnectionUnit_of_nonneg hr.1
  have hf_cont : ContinuousOn f (Set.uIcc 0 1) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
  have hint1 : IntervalIntegrable (fun r ↦ f r * (g r : ℝ) ^ (1 : ℝ)) volume 0 1 := by
    refine (hf_cont.mul hg_cont).intervalIntegrable.congr fun r _ ↦ ?_
    rw [Real.rpow_one]
    rfl
  have hint2 : IntervalIntegrable (fun r ↦ f r * (g r : ℝ) ^ (2 : ℝ)) volume 0 1 := by
    refine (hf_cont.mul (hg_cont.pow 2)).intervalIntegrable.congr fun r _ ↦ ?_
    rw [Real.rpow_two]
    rfl
  have hintH : IntervalIntegrable (fun r ↦ f r * binShannonEntropy (g r : ℝ)) volume 0 1 :=
    (hf_cont.mul (continuous_binShannonEntropy.comp_continuousOn hg_cont)).intervalIntegrable
  have h5 : (3 : ℝ) * ((3 : ℝ) - 1) *
      (connectionMoment f (fun r ↦ (g r : ℝ)) 1 1 -
        connectionMoment f (fun r ↦ (g r : ℝ)) 1 2) ≤
      rcmCondShannonEntropy (Fin 3) ν g := by
    simpa using edgeCount_mul_moment_diff_le_rcmCondShannonEntropy (Fin 3) hg_meas zero_le_one
      hf_meas hf_nonneg hmap hint1 hint2 hintH
  have h6 : rcmCondTsallisEntropy (Fin 3) ν g 2 ≤ edgeCount 3 := by
    simpa using rcmCondTsallisEntropy_le_edgeCount (Fin 3) (ν := ν) hg_meas
      (by norm_num : (1 : ℝ) ≤ 2)
  exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4, h5, h6⟩

/-- **Joint 3D unit-ball Rayleigh witness**:
for 3 vertices (`V = Fin 3`) placed independently and uniformly in the 3D closed unit ball under
`unitBall3DMeasure` with Rayleigh connection probability $g(r) = \exp(-r^2)$ and $q = 2$,
all bounds of Theorem 3, Remark 4, Section 5.1 Eq. (28), and Theorem 7 hold jointly with the
distance-density law derived directly from 3D Lebesgue volume. -/
theorem unitBall3DMeasure_spatialRayleigh_joint_bounds :
    let g := rayleighConnectionUnit 1 1 2 zero_le_one le_rfl zero_lt_one
    rcmCondTsallisEntropy (Fin 3) unitBall3DMeasure g 2 ≤
        ensembleTsallisEntropy (Fin 3) 2 (rcmLaw (Fin 3) unitBall3DMeasure g) ∧
      ensembleTsallisEntropy (Fin 3) 2 (rcmLaw (Fin 3) unitBall3DMeasure g) ≤
        edgeCount 3 * binTsallisEntropy 2 (rcmAvgEdgeProb unitBall3DMeasure g : ℝ) ∧
      rcmCondTsallisEntropy (Fin 3) unitBall3DMeasure g 2 ≤
        unitBall3DCondTsallisUpper 3 2 (fun r ↦ (g r : ℝ)) ∧
      rcmCondShannonEntropy (Fin 3) unitBall3DMeasure g =
        unitBall3DCondShannonEntropy 3 (fun r ↦ (g r : ℝ)) ∧
      (3 : ℝ) * ((3 : ℝ) - 1) *
          (connectionMoment unitBall3DPairDistDensity (fun r ↦ (g r : ℝ)) 2 1 -
            connectionMoment unitBall3DPairDistDensity (fun r ↦ (g r : ℝ)) 2 2) ≤
        rcmCondShannonEntropy (Fin 3) unitBall3DMeasure g ∧
      rcmCondTsallisEntropy (Fin 3) unitBall3DMeasure g 2 ≤ edgeCount 3 := by
  intro g
  have hg_meas : Measurable g :=
    measurable_rayleighConnectionUnit 1 1 2 zero_le_one le_rfl zero_lt_one
  obtain ⟨h1, h2⟩ := rcmCondTsallisEntropy_le_and_le_edgeCount (Fin 3) (ν := unitBall3DMeasure)
    hg_meas (by norm_num : (1 : ℝ) ≤ 2)
  have h3 : rcmCondTsallisEntropy (Fin 3) unitBall3DMeasure g 2 ≤
      unitBall3DCondTsallisUpper 3 2 (fun r ↦ (g r : ℝ)) := by
    simpa using rcmCondTsallisEntropy_unitBall3DMeasure_le (Fin 3) hg_meas
      (by norm_num : (1 : ℝ) ≤ 2)
  have h4 : rcmCondShannonEntropy (Fin 3) unitBall3DMeasure g =
      unitBall3DCondShannonEntropy 3 (fun r ↦ (g r : ℝ)) := by
    simpa using rcmCondShannonEntropy_unitBall3DMeasure (Fin 3) hg_meas
  have h5 := unitBall3DMeasure_rayleigh_moment_diff_le_condShannon (Fin 3)
    zero_le_one le_rfl zero_lt_one (by norm_num : (0 : ℝ) < 2)
  have h6 : rcmCondTsallisEntropy (Fin 3) unitBall3DMeasure g 2 ≤ edgeCount 3 := by
    simpa using unitBall3DMeasure_rayleigh_condTsallis_le_edgeCount (Fin 3) 2
      zero_le_one le_rfl zero_lt_one (by norm_num : (1 : ℝ) ≤ 2)
  exact ⟨by simpa using h1, by simpa using h2, h3, h4, by simpa using h5, h6⟩

/-- **Sublinear (`q = 1 / 2 < 1`), negative-multiplier, endpoint-vanishing optimality witness**:
demonstrates `integral_binTsallisEntropy_le_of_constraints` on the 3D unit-ball density
`unitBall3DPairDistDensity` (which vanishes at both `x = 0` and `x = 2`) with `q = 1 / 2` and
negative Lagrange multiplier `λ₀ = -1` (yielding constant optimizer `gTilde ≡ 9 / 13 > 1 / 2`). -/
theorem integral_binTsallisEntropy_unitBall3D_sublinear_negMul_le
    {g : ℝ → ℝ} (hg_range : ∀ x ∈ Set.Icc (0 : ℝ) 2, g x ∈ Set.Icc (0 : ℝ) 1)
    (hg_constr : ∫ x in (0 : ℝ)..2, unitBall3DPairDistDensity x * g x ^ (1 / 2 : ℝ) =
      (9 / 13 : ℝ) ^ (1 / 2 : ℝ))
    (hint_g : IntervalIntegrable
      (fun x ↦ unitBall3DPairDistDensity x * InformationTheory.binTsallisEntropy (1 / 2) (g x))
      MeasureTheory.volume 0 2)
    (hint_th_g : IntervalIntegrable (fun x ↦ unitBall3DPairDistDensity x * g x ^ (1 / 2 : ℝ))
      MeasureTheory.volume 0 2) :
    ∫ x in (0 : ℝ)..2,
        unitBall3DPairDistDensity x * InformationTheory.binTsallisEntropy (1 / 2) (g x) ≤
      ∫ x in (0 : ℝ)..2,
        unitBall3DPairDistDensity x * InformationTheory.binTsallisEntropy (1 / 2) (9 / 13) := by
  have hf_pos : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 2)),
      0 < unitBall3DPairDistDensity x := by
    have hne0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by
      rw [ae_iff]
      simp [measure_singleton]
    have hne2 : ∀ᵐ x ∂volume, x ≠ (2 : ℝ) := by
      rw [ae_iff]
      simp [measure_singleton]
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_mono Measure.restrict_le_self hne0,
      ae_mono Measure.restrict_le_self hne2] with x hx hx0 hx2
    have hx0' : 0 < x := lt_of_le_of_ne hx.1 hx0.symm
    have hx2' : 0 < 2 - x := sub_pos.mpr (lt_of_le_of_ne hx.2 hx2)
    rw [unitBall3DPairDistDensity_factor]
    positivity
  let lam : Fin 1 → ℝ := fun _ ↦ -1
  let theta : Fin 1 → ℝ → ℝ := fun _ ↦ unitBall3DPairDistDensity
  have hpsi_ae : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 2)),
      lagrangePsi 1 unitBall3DPairDistDensity lam theta x = -1 := by
    filter_upwards [hf_pos] with x hfx
    rw [lagrangePsi_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, lam, theta]
    field_simp [hfx.ne']
  have hpos : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 2)),
      0 < 1 - (1 - (1 / 2 : ℝ)) * lagrangePsi 1 unitBall3DPairDistDensity lam theta x := by
    filter_upwards [hpsi_ae] with x hpsi
    rw [hpsi]
    norm_num
  have hmax_val : maxTsallisConnectionProb (1 / 2 : ℝ) (-1) = 9 / 13 := by
    rw [maxTsallisConnectionProb_of_ne_one (by norm_num : (1 / 2 : ℝ) ≠ 1) (-1)]
    have hbase : 1 - (1 - (1 / 2 : ℝ)) * (-1 : ℝ) = 3 / 2 := by norm_num
    have hexp : (1 : ℝ) / (1 / 2 - 1) = (-2 : ℝ) := by norm_num
    rw [hbase, hexp, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  have hgTilde_eq : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 2)),
      (fun _ : ℝ ↦ (9 / 13 : ℝ)) x =
        maxTsallisConnectionProb (1 / 2) (lagrangePsi 1 unitBall3DPairDistDensity lam theta x) := by
    filter_upwards [hpsi_ae] with x hpsi
    rw [hpsi, hmax_val]
  have hgTilde_constr : ∀ l : Fin 1,
      ∫ x in (0 : ℝ)..2, theta l x * (9 / 13 : ℝ) ^ (1 / 2 : ℝ) = (9 / 13 : ℝ) ^ (1 / 2 : ℝ) := by
    intro _
    simp only [theta]
    rw [intervalIntegral.integral_mul_const, integral_unitBall3DPairDistDensity, one_mul]
  have hint_gTilde : IntervalIntegrable
      (fun x ↦ unitBall3DPairDistDensity x *
        InformationTheory.binTsallisEntropy (1 / 2) (9 / 13))
      MeasureTheory.volume 0 2 :=
    (continuous_unitBall3DPairDistDensity.mul continuous_const).intervalIntegrable 0 2
  have hint_th_gTilde : ∀ l : Fin 1,
      IntervalIntegrable (fun x ↦ theta l x * (9 / 13 : ℝ) ^ (1 / 2 : ℝ))
        MeasureTheory.volume 0 2 := fun _ ↦
    (continuous_unitBall3DPairDistDensity.mul continuous_const).intervalIntegrable 0 2
  have hmain := integral_binTsallisEntropy_le_of_constraints
    (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one (by norm_num : (0 : ℝ) ≤ 2) hf_pos lam theta
    hpos (fun _ ↦ (9 / 13 : ℝ) ^ (1 / 2 : ℝ)) ((ae_restrict_mem measurableSet_Icc).mono hg_range)
    hgTilde_eq (fun _ ↦ hg_constr) hgTilde_constr hint_g hint_gTilde (fun _ ↦ hint_th_g)
    hint_th_gTilde
  simpa only [one_mul] using hmain

end NonVacuityWitness

end Papers.arxiv_2502_13225
