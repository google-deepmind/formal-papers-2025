module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bao Nguyen, Binh Nguyen, Duy Nguyen, Viet
   Anh Nguyen, "Distributional Surgery for Language Model Activations", arXiv:2501.15758 (v2),
   https://arxiv.org/abs/2501.15758v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Stochastic.MomentChance.GaussianHalfspace
public import Papers.arxiv_2501_15758.Architecture
public import Papers.arxiv_2501_15758.Probes
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.GeometricMean
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic
public import TauCeti.Probability.Distributions.Gaussian.PosDefMap
public import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Headwise Optimal Transport Interventions, Chance-Constrained SDP, and Selective Editing

This module formalizes Section 3 and Appendix "Mathematical Proof" of Nguyen et al.,
*Distributional Surgery for Language Model Activations* (`arXiv:2501.15758v2`), in Lean with
standard axioms:

1. **Empirical undesirable-predicted distribution (`undesirablePredFinset`,
   `empiricalUndesirableMeasure`)**: the sample subset classified as undesirable (`1`) by
   `headClassifier`, its empirical probability measure, and pushforward representation.
2. **Gaussian moment divergence, chance constraints, and SDP reformulation**: the moment-based
   divergence `gaussianMomentDivergence`, the semidefinite objective `sdpObjective`, the
   second-order cone feasibility predicate `IsSDPFeasible`, the inverse-error-function formula for
   `ChanceConstrained.gaussianReliabilityIndex`, strict and closed affine intervention feasibility
   (`IsInterventionStrictFeasible`, `IsInterventionClosedFeasible`), the affine Gaussian pushforward
   formula, and the optimal transport map `(optimalInterventionMatrix, optimalInterventionBias)`
   under the standard invertibility assumption `Shat.PosDef` required by `Σhat⁻¹/²`.
3. **Strict-vs-closed halfspace bridges and Loewner kernel inclusion**: equivalence of strict
   (`< 0`) and closed (`≤ 0`) Gaussian halfspaces away from zero-variance directions, Dirac
   evaluation on zero-variance directions, and kernel/definiteness monotonicity under the Loewner
   order.
4. **Optimal headwise intervention theorem and singular boundary analysis**: equivalence between
   closed chance-constrained intervention feasibility and SDP feasibility, global optimality of
   `(optimalInterventionMatrix, optimalInterventionBias)` for closed feasibility, and guarded
   optimality for strict feasibility under the nondegeneracy condition
   `S.toEuclideanLin θ ≠ 0 ∨ ϑ + inner ℝ θ μ < 0`, accompanied by a two-dimensional counterexample
   showing failure of strict feasibility when `S.toEuclideanLin θ = 0` and
   `ϑ + inner ℝ θ μ = 0`.
5. **Loewner lower bound, reliability parameter reparameterization, and selective layerwise
   intervention**: prevention of covariance collapse under `CFC.sqrt Σ₀ ≤ S`, direct
   parameterization `γ = 1 - Φ(Γ)`, and `selectiveLayerIntervention` acting only on heads
   classified undesirable inside layers classified undesirable.
6. **Non-degenerate intended-domain witness**: concrete `Fin 2` witness satisfying undesirable
   input classification, positive definiteness of the optimal square root, global SDP optimality,
   and strict-feasibility optimality.

## Main declarations

- `undesirablePredFinset`, `mem_undesirablePredFinset_iff`, `empiricalUndesirableMeasure`,
  `empiricalUndesirableMeasure_def`, `isProbabilityMeasure_empiricalUndesirableMeasure`,
  `map_empiricalUndesirableMeasure`.
- `gaussianMomentDivergence`, `gaussianMomentDivergence_def`, `gaussianMomentDivergence_nonneg`,
  `gaussianMomentDivergence_self`, `gaussianMomentDivergence_eq_sum_sq`,
  `gaussianMomentDivergence_eq_zero_iff`, `gaussianMomentDivergence_sq_eq_sdpObjective`,
  `sdpObjective`, `sdpObjective_def`, `sdpObjective_nonneg`, `sdpObjective_self`,
  `sdpObjective_eq_sum_sq`, `IsSDPFeasible`, `isSDPFeasible_def`, `isSDPFeasible_iff`,
  `gaussianReliabilityIndex_eq_sqrt_two_mul_erfInv`.
- `IsInterventionStrictFeasible`, `isInterventionStrictFeasible_def`,
  `isInterventionStrictFeasible_iff`, `IsInterventionClosedFeasible`,
  `isInterventionClosedFeasible_def`, `isInterventionClosedFeasible_iff`,
  `IsInterventionStrictFeasible.to_closed`, `map_affineHeadIntervention_multivariateGaussian`.
- `optimalInterventionMatrix`, `optimalInterventionMatrix_def`, `optimalInterventionBias`,
  `optimalInterventionBias_def`, `optimalInterventionMatrix_eq_sqrt_formula`,
  `optimalInterventionMatrix_posSemidef`, `optimalInterventionMatrix_posDef`,
  `optimalInterventionMatrix_mul_mul_transpose`,
  `affineHeadIntervention_optimal_eq_affineGeometricMean`,
  `map_optimalIntervention_multivariateGaussian`,
  `isKantorovichOptimalTransportMap_optimalIntervention`.
- `multivariateGaussian_strict_halfspace_eq_closed`,
  `multivariateGaussian_strict_halfspace_ge_iff`,
  `multivariateGaussian_strict_halfspace_of_sqrt_eq_zero`, `loewner_inner_le`,
  `loewner_toEuclideanLin_ne_zero`, `posDef_of_posDef_le`.
- `sdpFeasible_of_isInterventionClosedFeasible`, `isInterventionClosedFeasible_of_sdpFeasible`,
  `optimalIntervention_isMin_closed`, `isInterventionStrictFeasible_of_sdpFeasible_nondegenerate`,
  `optimalIntervention_isMin_strict`, `exists_sdpMin_not_strictFeasible_fin_two`.
- `loewner_lower_bound_prevents_collapse`, `optimalIntervention_remark_trick_isMin_strict`,
  `gamma_of_gammaParam`, `selectiveLayerIntervention`, `selectiveLayerIntervention_def`,
  `selectiveLayerIntervention_eq_self_of_layer_zero`,
  `norm_headConcatEquiv_selectiveLayerIntervention_sub_sq`.
- `exists_nondegenerate_intervention_witness`.

## Source correspondence

Anchored to `acl.tex` (`arXiv:2501.15758v2`):
- Section `\label{sec:OT-intervene}` (empirical undesirable subset and measure):
  `undesirablePredFinset`, `empiricalUndesirableMeasure`,
  `isProbabilityMeasure_empiricalUndesirableMeasure`, `map_empiricalUndesirableMeasure`.
- Section `\label{sec:OT-intervene}` (problem `\eqref{eq:intervention}`, moment divergence
  `\varphi`, and SDP `\eqref{eq:sdp}`): `gaussianMomentDivergence`, `sdpObjective`,
  `IsSDPFeasible`, `IsInterventionStrictFeasible`, `IsInterventionClosedFeasible`.
- Theorem `\label{thm:intervene}` and Appendix `\label{sec:proof}` (`Proof of Theorem 1`):
  `optimalInterventionMatrix`, `optimalInterventionBias`,
  `optimalInterventionMatrix_eq_sqrt_formula`, `sdpFeasible_of_isInterventionClosedFeasible`,
  `isInterventionClosedFeasible_of_sdpFeasible`, `optimalIntervention_isMin_closed`,
  `isInterventionStrictFeasible_of_sdpFeasible_nondegenerate`, `optimalIntervention_isMin_strict`.
- Remark `\label{remark: exp_trick}`: `loewner_lower_bound_prevents_collapse`,
  `optimalIntervention_remark_trick_isMin_strict`, `gamma_of_gammaParam`.
- Section `\label{sec:OT-intervene}` (selective layerwise intervention):
  `selectiveLayerIntervention`, `selectiveLayerIntervention_eq_self_of_layer_zero`,
  `norm_headConcatEquiv_selectiveLayerIntervention_sub_sq`.

## Formalization Notes

In `arXiv:2501.15758v2`, Section 3 and Appendix `\label{sec:proof}`:
the headwise classifier returns `0` on the open halfspace `ϑ + ⟪θ, a⟫_ℝ < 0`, whereas the
chance-constraint equivalence `1 - γ ≤ P(ϑ + ⟪θ, a⟫_ℝ ≤ 0)` used in `\eqref{eq:sdp}` governs
the closed halfspace `ϑ + ⟪θ, a⟫_ℝ ≤ 0`. On singular optimal square roots `S` with
`S θ = 0` and `ϑ + ⟪θ, μ⟫_ℝ = 0`, the closed-halfspace probability is `1` while the strict
classifier event `{a | ϑ + ⟪θ, a⟫_ℝ < 0}` has probability `0 < 1 - γ`; see
`exists_sdpMin_not_strictFeasible_fin_two` for a global SDP minimizer exhibiting this gap,
and `optimalIntervention_isMin_strict` for the repaired statement under
`S θ ≠ 0 ∨ ϑ + ⟪θ, μ⟫_ℝ < 0`.
-/

@[expose] public section

namespace Papers.arxiv_2501_15758

open MeasureTheory PaperLib ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder

/-! ### Empirical Undesirable-Predicted Distribution -/

section EmpiricalUndesirable

variable {κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Subset of indices in `s` whose activation vectors `a i` are classified as undesirable (`1`) by
`headClassifier θ ϑ`. -/
noncomputable def undesirablePredFinset (s : Finset κ) (θ : E) (ϑ : ℝ) (a : κ → E) : Finset κ :=
  by
    classical
    exact s.filter fun i ↦ headClassifier θ ϑ (a i) = 1

/-- Membership characterization for `undesirablePredFinset`: an index `i` belongs to the
undesirable-predicted subset iff `i ∈ s` and `0 ≤ ϑ + ⟪θ, a i⟫_ℝ`. -/
@[simp, grind =]
theorem mem_undesirablePredFinset_iff (s : Finset κ) (θ : E) (ϑ : ℝ) (a : κ → E) (i : κ) :
    i ∈ undesirablePredFinset s θ ϑ a ↔ i ∈ s ∧ 0 ≤ ϑ + inner ℝ θ (a i) := by
  classical
  simp [undesirablePredFinset, headClassifier_eq_one_iff]

/-- Every element of `undesirablePredFinset s θ ϑ a` belongs to `s`. -/
theorem undesirablePredFinset_subset (s : Finset κ) (θ : E) (ϑ : ℝ) (a : κ → E) :
    undesirablePredFinset s θ ϑ a ⊆ s := by
  intro i hi
  exact ((mem_undesirablePredFinset_iff s θ ϑ a i).mp hi).1

/-- Empirical measure supported on activations classified as undesirable by `headClassifier θ ϑ`,
normalized by the cardinality of `undesirablePredFinset s θ ϑ a`. -/
noncomputable def empiricalUndesirableMeasure [MeasurableSpace E]
    (s : Finset κ) (θ : E) (ϑ : ℝ) (a : κ → E) : Measure E :=
  ((undesirablePredFinset s θ ϑ a).card : ℝ≥0∞)⁻¹ •
    ∑ i ∈ undesirablePredFinset s θ ϑ a, Measure.dirac (a i)

/-- Definitional expansion of `empiricalUndesirableMeasure`. -/
theorem empiricalUndesirableMeasure_def [MeasurableSpace E]
    (s : Finset κ) (θ : E) (ϑ : ℝ) (a : κ → E) :
    empiricalUndesirableMeasure s θ ϑ a =
      ((undesirablePredFinset s θ ϑ a).card : ℝ≥0∞)⁻¹ •
        ∑ i ∈ undesirablePredFinset s θ ϑ a, Measure.dirac (a i) :=
  rfl

private lemma measure_finset_sum_apply {α β : Type*} [MeasurableSpace α]
    (t : Finset β) (ν : β → Measure α) (B : Set α) :
    (∑ i ∈ t, ν i) B = ∑ i ∈ t, ν i B := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, add_apply, ih]

/-- Whenever at least one sample in `s` is classified as undesirable, `empiricalUndesirableMeasure`
is a probability measure. -/
theorem isProbabilityMeasure_empiricalUndesirableMeasure [MeasurableSpace E]
    {s : Finset κ} {θ : E} {ϑ : ℝ} {a : κ → E}
    (hne : (undesirablePredFinset s θ ϑ a).Nonempty) :
    IsProbabilityMeasure (empiricalUndesirableMeasure s θ ϑ a) := by
  refine ⟨?_⟩
  have hpos : 0 < (undesirablePredFinset s θ ϑ a).card := Finset.card_pos.mpr hne
  have hne0 : ((undesirablePredFinset s θ ϑ a).card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr hpos.ne'
  have hnetop : ((undesirablePredFinset s θ ϑ a).card : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  rw [empiricalUndesirableMeasure_def, smul_apply, smul_eq_mul, measure_finset_sum_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel hne0 hnetop

/-- Pushforward of `empiricalUndesirableMeasure` along any measurable map `f : E → F` equals the
normalized empirical Dirac sum at `f (a i)`. -/
theorem map_empiricalUndesirableMeasure [MeasurableSpace E] {F : Type*} [MeasurableSpace F]
    (s : Finset κ) (θ : E) (ϑ : ℝ) (a : κ → E) {f : E → F} (hf : Measurable f) :
    (empiricalUndesirableMeasure s θ ϑ a).map f =
      ((undesirablePredFinset s θ ϑ a).card : ℝ≥0∞)⁻¹ •
        ∑ i ∈ undesirablePredFinset s θ ϑ a, Measure.dirac (f (a i)) := by
  classical
  ext B hB
  rw [Measure.map_apply hf hB, empiricalUndesirableMeasure_def, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, measure_finset_sum_apply, measure_finset_sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.dirac_apply' _ (hf hB), Measure.dirac_apply' _ hB, Set.indicator_apply,
    Set.indicator_apply, Pi.one_apply, Pi.one_apply, Set.mem_preimage]

end EmpiricalUndesirable

/-! ### Moment Divergence, Chance Constraints, SDP, and Optimal Affine Map -/

section MomentDivergenceAndSDP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.Frobenius in
/-- Moment-based Gaussian divergence `‖μ - μhat‖ ^ 2 + ‖CFC.sqrt S₂ - CFC.sqrt Shat‖_F ^ 2`. -/
noncomputable def gaussianMomentDivergence (μhat μ : EuclideanSpace ℝ ι)
    (Shat S₂ : Matrix ι ι ℝ) : ℝ :=
  ‖μ - μhat‖ ^ 2 + ‖CFC.sqrt S₂ - CFC.sqrt Shat‖ ^ 2

open scoped Matrix.Norms.Frobenius in
/-- Definitional expansion of `gaussianMomentDivergence`. -/
theorem gaussianMomentDivergence_def (μhat μ : EuclideanSpace ℝ ι) (Shat S₂ : Matrix ι ι ℝ) :
    gaussianMomentDivergence μhat μ Shat S₂ =
      ‖μ - μhat‖ ^ 2 + ‖CFC.sqrt S₂ - CFC.sqrt Shat‖ ^ 2 :=
  rfl

/-- `gaussianMomentDivergence` is everywhere nonnegative. -/
theorem gaussianMomentDivergence_nonneg (μhat μ : EuclideanSpace ℝ ι) (Shat S₂ : Matrix ι ι ℝ) :
    0 ≤ gaussianMomentDivergence μhat μ Shat S₂ := by
  open scoped Matrix.Norms.Frobenius in
  rw [gaussianMomentDivergence_def]
  positivity

/-- `gaussianMomentDivergence` vanishes when both mean and covariance match. -/
@[simp, grind =]
theorem gaussianMomentDivergence_self (μ : EuclideanSpace ℝ ι) (S₂ : Matrix ι ι ℝ) :
    gaussianMomentDivergence μ μ S₂ S₂ = 0 := by
  open scoped Matrix.Norms.Frobenius in
  rw [gaussianMomentDivergence_def, sub_self, sub_self, norm_zero, norm_zero, zero_pow two_ne_zero,
    add_zero]

/-- Entrywise Frobenius sum-of-squares formula for `gaussianMomentDivergence`. -/
theorem gaussianMomentDivergence_eq_sum_sq (μhat μ : EuclideanSpace ℝ ι)
    (Shat S₂ : Matrix ι ι ℝ) :
    gaussianMomentDivergence μhat μ Shat S₂ =
      ‖μ - μhat‖ ^ 2 + ∑ i : ι, ∑ j : ι, ((CFC.sqrt S₂) i j - (CFC.sqrt Shat) i j) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [gaussianMomentDivergence_def]
  congr 1
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.sub_apply, sq]

open scoped Matrix.Norms.Frobenius in
/-- On positive-semidefinite covariance matrices, `gaussianMomentDivergence` vanishes if and only
if the means and covariances coincide. -/
theorem gaussianMomentDivergence_eq_zero_iff (μhat μ : EuclideanSpace ℝ ι)
    {Shat S₂ : Matrix ι ι ℝ} (hShat : Shat.PosSemidef) (hS2 : S₂.PosSemidef) :
    gaussianMomentDivergence μhat μ Shat S₂ = 0 ↔ μ = μhat ∧ S₂ = Shat := by
  rw [gaussianMomentDivergence_def]
  refine ⟨fun h ↦ ?_, fun ⟨hμ, hS2eq⟩ ↦ ?_⟩
  · have h1 : ‖μ - μhat‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖μ - μhat‖, sq_nonneg ‖CFC.sqrt S₂ - CFC.sqrt Shat‖]
    have h2 : ‖CFC.sqrt S₂ - CFC.sqrt Shat‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖μ - μhat‖, sq_nonneg ‖CFC.sqrt S₂ - CFC.sqrt Shat‖]
    have hμeq : μ = μhat := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))
    have hsqrt : CFC.sqrt S₂ = CFC.sqrt Shat :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h2))
    have hS2eq : S₂ = Shat := by
      rw [← CFC.sqrt_mul_sqrt_self S₂ hS2.nonneg, ← CFC.sqrt_mul_sqrt_self Shat hShat.nonneg, hsqrt]
    exact ⟨hμeq, hS2eq⟩
  · rw [hμ, hS2eq, sub_self, sub_self, norm_zero, norm_zero]
    norm_num

open scoped Matrix.Norms.Frobenius in
/-- Objective function `‖μ - μhat‖ ^ 2 + ‖S - CFC.sqrt Shat‖_F ^ 2` of the semidefinite
program in mean variable `μ` and symmetric square-root covariance variable `S`. -/
noncomputable def sdpObjective (μhat : EuclideanSpace ℝ ι) (Shat : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) : ℝ :=
  ‖μ - μhat‖ ^ 2 + ‖S - CFC.sqrt Shat‖ ^ 2

open scoped Matrix.Norms.Frobenius in
/-- Definitional expansion of `sdpObjective`. -/
theorem sdpObjective_def (μhat : EuclideanSpace ℝ ι) (Shat : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    sdpObjective μhat Shat μ S = ‖μ - μhat‖ ^ 2 + ‖S - CFC.sqrt Shat‖ ^ 2 :=
  rfl

/-- `sdpObjective` is everywhere nonnegative. -/
theorem sdpObjective_nonneg (μhat : EuclideanSpace ℝ ι) (Shat : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    0 ≤ sdpObjective μhat Shat μ S := by
  open scoped Matrix.Norms.Frobenius in
  rw [sdpObjective_def]
  positivity

/-- `sdpObjective` vanishes at `(μ, CFC.sqrt S₂)`. -/
@[simp, grind =]
theorem sdpObjective_self (μ : EuclideanSpace ℝ ι) (S₂ : Matrix ι ι ℝ) :
    sdpObjective μ S₂ μ (CFC.sqrt S₂) = 0 := by
  open scoped Matrix.Norms.Frobenius in
  rw [sdpObjective_def, sub_self, sub_self, norm_zero, norm_zero, zero_pow two_ne_zero, add_zero]

/-- Entrywise Frobenius sum-of-squares formula for `sdpObjective`. -/
theorem sdpObjective_eq_sum_sq (μhat : EuclideanSpace ℝ ι) (Shat : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    sdpObjective μhat Shat μ S =
      ‖μ - μhat‖ ^ 2 + ∑ i : ι, ∑ j : ι, (S i j - (CFC.sqrt Shat) i j) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [sdpObjective_def]
  congr 1
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.sub_apply, sq]

/-- Evaluating `sdpObjective` at `(μ, CFC.sqrt S₂)` equals `gaussianMomentDivergence`. -/
theorem sdpObjective_sqrt_eq_gaussianMomentDivergence (μhat μ : EuclideanSpace ℝ ι)
    (Shat S₂ : Matrix ι ι ℝ) :
    sdpObjective μhat Shat μ (CFC.sqrt S₂) = gaussianMomentDivergence μhat μ Shat S₂ :=
  rfl

/-- For positive-semidefinite `S`, `gaussianMomentDivergence μhat μ Shat (S * S)` coincides with
`sdpObjective μhat Shat μ S`. -/
theorem gaussianMomentDivergence_sq_eq_sdpObjective (μhat μ : EuclideanSpace ℝ ι)
    (Shat : Matrix ι ι ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    gaussianMomentDivergence μhat μ Shat (S * S) = sdpObjective μhat Shat μ S := by
  have hsqrt : CFC.sqrt (S * S) = S := CFC.sqrt_unique rfl hS.nonneg
  rw [← sdpObjective_sqrt_eq_gaussianMomentDivergence, hsqrt]

/-- Feasibility predicate for the headwise chance-constrained semidefinite program in variables
`(μ, S, t)`. -/
def IsSDPFeasible (θ : EuclideanSpace ℝ ι) (ϑ γ : ℝ) (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (t : ℝ) : Prop :=
  S.PosSemidef ∧ 0 ≤ t ∧ ‖S.toEuclideanLin θ‖ ≤ t ∧
    ϑ + inner ℝ θ μ + ChanceConstrained.gaussianReliabilityIndex γ * t ≤ 0

/-- Definitional expansion of `IsSDPFeasible`. -/
theorem isSDPFeasible_def (θ : EuclideanSpace ℝ ι) (ϑ γ : ℝ) (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (t : ℝ) :
    IsSDPFeasible θ ϑ γ μ S t ↔
      S.PosSemidef ∧ 0 ≤ t ∧ ‖S.toEuclideanLin θ‖ ≤ t ∧
        ϑ + inner ℝ θ μ + ChanceConstrained.gaussianReliabilityIndex γ * t ≤ 0 :=
  Iff.rfl

/-- Simplification characterization of `IsSDPFeasible`. -/
@[simp, grind =]
theorem isSDPFeasible_iff {θ : EuclideanSpace ℝ ι} {ϑ γ : ℝ} {μ : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} {t : ℝ} :
    IsSDPFeasible θ ϑ γ μ S t ↔
      S.PosSemidef ∧ 0 ≤ t ∧ ‖S.toEuclideanLin θ‖ ≤ t ∧
        ϑ + inner ℝ θ μ + ChanceConstrained.gaussianReliabilityIndex γ * t ≤ 0 :=
  Iff.rfl

/-- Closed-form inverse-error-function expression for `ChanceConstrained.gaussianReliabilityIndex`
on `Set.Ioo 0 1`. -/
theorem gaussianReliabilityIndex_eq_sqrt_two_mul_erfInv {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ChanceConstrained.gaussianReliabilityIndex γ = √2 * Real.erfInv (2 * (1 - γ) - 1) := by
  have h1γ : 1 - γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hγ.2, sub_lt_self 1 hγ.1⟩
  have hq : (ProbabilityTheory.gaussianReal 0 1).quantile (1 - γ) =
      ChanceConstrained.gaussianReliabilityIndex γ :=
    Measure.quantile_eq_of_cdf_eq (ProbabilityTheory.gaussianReal 0 1)
      ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
      (ChanceConstrained.cdf_gaussianReliabilityIndex hγ) h1γ
  rw [← hq, TauCeti.Probability.quantile_gaussianReal_zero_one h1γ]

/-- Strict classifier-event feasibility of an affine intervention `(G, g)` at tolerance `γ`:
the pushforward Gaussian puts probability at least `1 - γ` on `{a | headClassifier θ ϑ a = 0}`. -/
def IsInterventionStrictFeasible (θ : EuclideanSpace ℝ ι) (ϑ γ : ℝ)
    (μhat : EuclideanSpace ℝ ι) (Shat : Matrix ι ι ℝ)
    (G : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) : Prop :=
  1 - γ ≤ ((ProbabilityTheory.multivariateGaussian μhat Shat).map
    (affineHeadIntervention G g)).real {a | headClassifier θ ϑ a = 0}

/-- Definitional expansion of `IsInterventionStrictFeasible`. -/
theorem isInterventionStrictFeasible_def (θ : EuclideanSpace ℝ ι) (ϑ γ : ℝ)
    (μhat : EuclideanSpace ℝ ι) (Shat : Matrix ι ι ℝ)
    (G : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    IsInterventionStrictFeasible θ ϑ γ μhat Shat G g ↔
      1 - γ ≤ ((ProbabilityTheory.multivariateGaussian μhat Shat).map
        (affineHeadIntervention G g)).real {a | headClassifier θ ϑ a = 0} :=
  Iff.rfl

/-- Characterization of `IsInterventionStrictFeasible` in terms of the open desirable halfspace
`ϑ + ⟪θ, a⟫_ℝ < 0`. -/
theorem isInterventionStrictFeasible_iff (θ : EuclideanSpace ℝ ι) (ϑ γ : ℝ)
    (μhat : EuclideanSpace ℝ ι) (Shat : Matrix ι ι ℝ)
    (G : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    IsInterventionStrictFeasible θ ϑ γ μhat Shat G g ↔
      1 - γ ≤ ((ProbabilityTheory.multivariateGaussian μhat Shat).map
        (affineHeadIntervention G g)).real {a | ϑ + inner ℝ θ a < 0} := by
  have heq : {a : EuclideanSpace ℝ ι | headClassifier θ ϑ a = 0} =
      {a : EuclideanSpace ℝ ι | ϑ + inner ℝ θ a < 0} := by
    ext a
    simp only [Set.mem_ofPred_eq, headClassifier_eq_zero_iff]
  rw [isInterventionStrictFeasible_def, heq]

/-- Closed-halfspace feasibility of an affine intervention `(G, g)` at tolerance `γ`:
the pushforward Gaussian puts probability at least `1 - γ` on `{a | ϑ + ⟪θ, a⟫_ℝ ≤ 0}`. -/
def IsInterventionClosedFeasible (θ : EuclideanSpace ℝ ι) (ϑ γ : ℝ)
    (μhat : EuclideanSpace ℝ ι) (Shat : Matrix ι ι ℝ)
    (G : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) : Prop :=
  1 - γ ≤ ((ProbabilityTheory.multivariateGaussian μhat Shat).map
    (affineHeadIntervention G g)).real {a | ϑ + inner ℝ θ a ≤ 0}

/-- Definitional expansion of `IsInterventionClosedFeasible`. -/
theorem isInterventionClosedFeasible_def (θ : EuclideanSpace ℝ ι) (ϑ γ : ℝ)
    (μhat : EuclideanSpace ℝ ι) (Shat : Matrix ι ι ℝ)
    (G : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    IsInterventionClosedFeasible θ ϑ γ μhat Shat G g ↔
      1 - γ ≤ ((ProbabilityTheory.multivariateGaussian μhat Shat).map
        (affineHeadIntervention G g)).real {a | ϑ + inner ℝ θ a ≤ 0} :=
  Iff.rfl

/-- Simplification characterization of `IsInterventionClosedFeasible`. -/
@[simp, grind =]
theorem isInterventionClosedFeasible_iff (θ : EuclideanSpace ℝ ι) (ϑ γ : ℝ)
    (μhat : EuclideanSpace ℝ ι) (Shat : Matrix ι ι ℝ)
    (G : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    IsInterventionClosedFeasible θ ϑ γ μhat Shat G g ↔
      1 - γ ≤ ((ProbabilityTheory.multivariateGaussian μhat Shat).map
        (affineHeadIntervention G g)).real {a | ϑ + inner ℝ θ a ≤ 0} :=
  Iff.rfl

/-- Strict classifier-event feasibility implies closed-halfspace feasibility. -/
theorem IsInterventionStrictFeasible.to_closed {θ : EuclideanSpace ℝ ι} {ϑ γ : ℝ}
    {μhat : EuclideanSpace ℝ ι} {Shat G : Matrix ι ι ℝ} {g : EuclideanSpace ℝ ι}
    (h : IsInterventionStrictFeasible θ ϑ γ μhat Shat G g) :
    IsInterventionClosedFeasible θ ϑ γ μhat Shat G g := by
  rw [isInterventionStrictFeasible_iff] at h
  rw [isInterventionClosedFeasible_def]
  have hsub : {a : EuclideanSpace ℝ ι | ϑ + inner ℝ θ a < 0} ⊆
      {a : EuclideanSpace ℝ ι | ϑ + inner ℝ θ a ≤ 0} :=
    fun _ (ha : ϑ + inner ℝ θ _ < 0) ↦ (ha.le : ϑ + inner ℝ θ _ ≤ 0)
  exact h.trans (measureReal_mono hsub)

/-- Pushforward of a multivariate Gaussian under `affineHeadIntervention G g` has mean
`G μhat + g` and covariance `G * Shat * Gᵀ`. -/
theorem map_affineHeadIntervention_multivariateGaussian (μhat : EuclideanSpace ℝ ι)
    {Shat : Matrix ι ι ℝ} (hShat : Shat.PosSemidef)
    (G : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    (ProbabilityTheory.multivariateGaussian μhat Shat).map (affineHeadIntervention G g) =
      ProbabilityTheory.multivariateGaussian (G.toEuclideanLin μhat + g) (G * Shat * Gᵀ) := by
  have heq : affineHeadIntervention G g = fun a ↦ G.toEuclideanLin a + g :=
    funext (affineHeadIntervention_def G g)
  rw [heq]
  exact TauCeti.Probability.map_affine_multivariateGaussian μhat hShat G g

/-- Optimal linear transport matrix `G⋆ = geometricMean (Ring.inverse Shat) (S * S)` mapping
covariance `Shat` to `S * S`. -/
noncomputable def optimalInterventionMatrix (Shat S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  TauCeti.geometricMean (Ring.inverse Shat) (S * S)

/-- Definitional expansion of `optimalInterventionMatrix`. -/
theorem optimalInterventionMatrix_def (Shat S : Matrix ι ι ℝ) :
    optimalInterventionMatrix Shat S = TauCeti.geometricMean (Ring.inverse Shat) (S * S) :=
  rfl

/-- Optimal affine intervention translation `g⋆ = μ - G⋆ μhat`. -/
noncomputable def optimalInterventionBias (Shat S : Matrix ι ι ℝ)
    (μhat μ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  μ - (optimalInterventionMatrix Shat S).toEuclideanLin μhat

/-- Definitional expansion of `optimalInterventionBias`. -/
theorem optimalInterventionBias_def (Shat S : Matrix ι ι ℝ)
    (μhat μ : EuclideanSpace ℝ ι) :
    optimalInterventionBias Shat S μhat μ =
      μ - (optimalInterventionMatrix Shat S).toEuclideanLin μhat :=
  rfl

/-- For positive-definite `Shat`, `optimalInterventionMatrix Shat S` equals the symmetric matrix
square-root formula `(CFC.sqrt Shat)⁻¹ * CFC.sqrt (CFC.sqrt Shat * (S * S) * CFC.sqrt Shat) *
(CFC.sqrt Shat)⁻¹`. -/
theorem optimalInterventionMatrix_eq_sqrt_formula {Shat : Matrix ι ι ℝ} (hShat : Shat.PosDef)
    (S : Matrix ι ι ℝ) :
    optimalInterventionMatrix Shat S =
      (CFC.sqrt Shat)⁻¹ * CFC.sqrt (CFC.sqrt Shat * (S * S) * CFC.sqrt Shat) *
        (CFC.sqrt Shat)⁻¹ := by
  rw [optimalInterventionMatrix_def]
  exact hShat.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt

/-- `optimalInterventionMatrix Shat S` is always positive semidefinite. -/
theorem optimalInterventionMatrix_posSemidef (Shat S : Matrix ι ι ℝ) :
    (optimalInterventionMatrix Shat S).PosSemidef := by
  rw [optimalInterventionMatrix_def]
  exact Matrix.LE.le.posSemidef (TauCeti.geometricMean_nonneg (Ring.inverse Shat) (S * S))

omit [DecidableEq ι] in
private lemma posSemidef_mul_self_of_posSemidef {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (S * S).PosSemidef := by
  have hSS : S * S = S * Sᴴ := by rw [hS.isHermitian.eq]
  rw [hSS]
  exact Matrix.posSemidef_self_mul_conjTranspose S

omit [DecidableEq ι] in
private lemma posDef_mul_self_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (S * S).PosDef := by
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (posSemidef_mul_self_of_posSemidef hS.posSemidef).1
    fun x hx ↦ ?_
  have hSx : S *ᵥ x ≠ 0 := fun h ↦ by
    have h0 : star x ⬝ᵥ (S *ᵥ x) = 0 := by rw [h, dotProduct_zero]
    exact (hS.dotProduct_mulVec_pos hx).ne' h0
  have hpos : 0 < star (S *ᵥ x) ⬝ᵥ (1 *ᵥ (S *ᵥ x)) := Matrix.PosDef.one.dotProduct_mulVec_pos hSx
  rw [Matrix.one_mulVec] at hpos
  have heq : star x ⬝ᵥ ((S * S) *ᵥ x) = star (S *ᵥ x) ⬝ᵥ (S *ᵥ x) := by
    have hSt : Sᵀ = S := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSt]
    simp only [star_trivial]
  rwa [heq]

/-- When `Shat` and `S` are positive definite, `optimalInterventionMatrix Shat S` is
positive definite. -/
theorem optimalInterventionMatrix_posDef {Shat S : Matrix ι ι ℝ}
    (hShat : Shat.PosDef) (hS : S.PosDef) :
    (optimalInterventionMatrix Shat S).PosDef := by
  rw [optimalInterventionMatrix_def]
  exact hShat.posDef_geometricMean_ringInverse (posDef_mul_self_of_posDef hS)

/-- Covariance transport identity `G⋆ * Shat * G⋆ᵀ = S * S` for positive-definite `Shat` and
positive-semidefinite `S`. -/
theorem optimalInterventionMatrix_mul_mul_transpose {Shat S : Matrix ι ι ℝ}
    (hShat : Shat.PosDef) (hS : S.PosSemidef) :
    optimalInterventionMatrix Shat S * Shat * (optimalInterventionMatrix Shat S)ᵀ = S * S := by
  rw [optimalInterventionMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hShat.mul_mul_conjTranspose_geometricMean (posSemidef_mul_self_of_posSemidef hS)

/-- The optimal affine intervention `(G⋆, g⋆)` equals `TauCeti.Probability.affineGeometricMean`
between `Shat` and `S * S`. -/
theorem affineHeadIntervention_optimal_eq_affineGeometricMean (Shat S : Matrix ι ι ℝ)
    (μhat μ : EuclideanSpace ℝ ι) :
    affineHeadIntervention (optimalInterventionMatrix Shat S)
        (optimalInterventionBias Shat S μhat μ) =
      TauCeti.Probability.affineGeometricMean Shat (S * S) μhat μ := by
  funext x
  rw [affineHeadIntervention_def, TauCeti.Probability.affineGeometricMean_sub,
    optimalInterventionBias_def, optimalInterventionMatrix_def, map_sub]
  abel

/-- Under positive-definite `Shat` and positive-semidefinite `S`, `(G⋆, g⋆)` pushes
`multivariateGaussian μhat Shat` forward to `multivariateGaussian μ (S * S)`. -/
theorem map_optimalIntervention_multivariateGaussian {Shat S : Matrix ι ι ℝ}
    (hShat : Shat.PosDef) (hS : S.PosSemidef) (μhat μ : EuclideanSpace ℝ ι) :
    (ProbabilityTheory.multivariateGaussian μhat Shat).map
        (affineHeadIntervention (optimalInterventionMatrix Shat S)
          (optimalInterventionBias Shat S μhat μ)) =
      ProbabilityTheory.multivariateGaussian μ (S * S) := by
  rw [affineHeadIntervention_optimal_eq_affineGeometricMean]
  exact TauCeti.Probability.map_affineGeometricMean_multivariateGaussian μhat μ hShat
    (posSemidef_mul_self_of_posSemidef hS)

/-- Under positive-definite `Shat` and positive-semidefinite `S`, `(G⋆, g⋆)` is a Kantorovich
optimal transport map from `multivariateGaussian μhat Shat` to `multivariateGaussian μ (S * S)` for
the half squared-Euclidean cost. -/
theorem isKantorovichOptimalTransportMap_optimalIntervention {Shat S : Matrix ι ι ℝ}
    (hShat : Shat.PosDef) (hS : S.PosSemidef) (μhat μ : EuclideanSpace ℝ ι) :
    TauCeti.IsKantorovichOptimalTransportMap
      (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      (ProbabilityTheory.multivariateGaussian μhat Shat)
      (ProbabilityTheory.multivariateGaussian μ (S * S))
      (affineHeadIntervention (optimalInterventionMatrix Shat S)
        (optimalInterventionBias Shat S μhat μ)) := by
  rw [affineHeadIntervention_optimal_eq_affineGeometricMean]
  exact TauCeti.Probability.isKantorovichOptimalTransportMap_affineGeometricMean
    hShat (posSemidef_mul_self_of_posSemidef hS) μhat μ

end MomentDivergenceAndSDP

/-! ### Strict-vs-Closed Halfspace Bridges and Loewner Kernel Inclusion -/

section StrictClosedAndLoewner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma norm_sqrt_pos_iff_ne_zero {S₂ : Matrix ι ι ℝ} (hS2 : S₂.PosSemidef)
    (θ : EuclideanSpace ℝ ι) :
    0 < inner ℝ θ (S₂.toEuclideanLin θ) ↔ (CFC.sqrt S₂).toEuclideanLin θ ≠ 0 := by
  rw [← ChanceConstrained.norm_sqrt_toEuclideanLin_sq hS2 θ]
  constructor
  · intro h h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at h
    exact lt_irrefl 0 h
  · intro h
    exact sq_pos_iff.mpr (norm_ne_zero_iff.mpr h)

/-- When `S₂` is positive semidefinite and `(CFC.sqrt S₂) θ ≠ 0`, the strict halfspace
`ϑ + ⟪θ, a⟫_ℝ < 0` and closed halfspace `ϑ + ⟪θ, a⟫_ℝ ≤ 0` carry identical multivariate Gaussian
probability. -/
theorem multivariateGaussian_strict_halfspace_eq_closed (μ θ : EuclideanSpace ℝ ι) (ϑ : ℝ)
    {S₂ : Matrix ι ι ℝ} (hS2 : S₂.PosSemidef) (hθ : (CFC.sqrt S₂).toEuclideanLin θ ≠ 0) :
    (ProbabilityTheory.multivariateGaussian μ S₂).real {a | ϑ + inner ℝ θ a < 0} =
      (ProbabilityTheory.multivariateGaussian μ S₂).real {a | ϑ + inner ℝ θ a ≤ 0} := by
  have hvar_pos : 0 < inner ℝ θ (S₂.toEuclideanLin θ) :=
    (norm_sqrt_pos_iff_ne_zero hS2 θ).mpr hθ
  have hv_ne : (inner ℝ θ (S₂.toEuclideanLin θ)).toNNReal ≠ 0 := by
    intro hv0
    have hle : inner ℝ θ (S₂.toEuclideanLin θ) ≤ 0 := Real.toNNReal_eq_zero.mp hv0
    linarith
  have hproj : (ProbabilityTheory.multivariateGaussian μ S₂).map (fun x ↦ inner ℝ θ x) =
      ProbabilityTheory.gaussianReal (inner ℝ θ μ)
        (inner ℝ θ (S₂.toEuclideanLin θ)).toNNReal :=
    TauCeti.Probability.map_inner_multivariateGaussian μ θ hS2
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦ inner ℝ θ x) := by fun_prop
  have hlt_pre : {a : EuclideanSpace ℝ ι | ϑ + inner ℝ θ a < 0} =
      (fun a ↦ inner ℝ θ a) ⁻¹' Set.Iio (-ϑ) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hle_pre : {a : EuclideanSpace ℝ ι | ϑ + inner ℝ θ a ≤ 0} =
      (fun a ↦ inner ℝ θ a) ⁻¹' Set.Iic (-ϑ) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simp only [Measure.real, hlt_pre, hle_pre]
  rw [← Measure.map_apply hmeas measurableSet_Iio,
    ← Measure.map_apply hmeas measurableSet_Iic, hproj]
  have hac := ProbabilityTheory.gaussianReal_absolutelyContinuous (inner ℝ θ μ) hv_ne
  have hnull : ProbabilityTheory.gaussianReal (inner ℝ θ μ)
      (inner ℝ θ (S₂.toEuclideanLin θ)).toNNReal {-ϑ} = 0 :=
    hac Real.volume_singleton
  have hle_eq : ProbabilityTheory.gaussianReal (inner ℝ θ μ)
      (inner ℝ θ (S₂.toEuclideanLin θ)).toNNReal (Set.Iic (-ϑ)) =
      ProbabilityTheory.gaussianReal (inner ℝ θ μ)
        (inner ℝ θ (S₂.toEuclideanLin θ)).toNNReal (Set.Iio (-ϑ)) := by
    calc ProbabilityTheory.gaussianReal (inner ℝ θ μ)
          (inner ℝ θ (S₂.toEuclideanLin θ)).toNNReal (Set.Iic (-ϑ))
        = ProbabilityTheory.gaussianReal (inner ℝ θ μ)
            (inner ℝ θ (S₂.toEuclideanLin θ)).toNNReal (Set.Iio (-ϑ) ∪ {-ϑ}) := by
            rw [Set.Iio_union_right]
      _ = ProbabilityTheory.gaussianReal (inner ℝ θ μ)
            (inner ℝ θ (S₂.toEuclideanLin θ)).toNNReal (Set.Iio (-ϑ)) :=
            le_antisymm ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
              (measure_mono Set.subset_union_left)
  rw [hle_eq]

/-- Exact second-order cone equivalence for the strict halfspace `{a | ϑ + ⟪θ, a⟫_ℝ < 0}`
whenever `S₂` is positive semidefinite and `(CFC.sqrt S₂) θ ≠ 0`. -/
theorem multivariateGaussian_strict_halfspace_ge_iff (μ θ : EuclideanSpace ℝ ι) (ϑ : ℝ)
    {S₂ : Matrix ι ι ℝ} (hS2 : S₂.PosSemidef) (hθ : (CFC.sqrt S₂).toEuclideanLin θ ≠ 0)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - γ ≤ (ProbabilityTheory.multivariateGaussian μ S₂).real {a | ϑ + inner ℝ θ a < 0} ↔
      ϑ + inner ℝ θ μ +
        ChanceConstrained.gaussianReliabilityIndex γ * ‖(CFC.sqrt S₂).toEuclideanLin θ‖ ≤ 0 := by
  rw [multivariateGaussian_strict_halfspace_eq_closed μ θ ϑ hS2 hθ]
  exact ChanceConstrained.multivariateGaussian_halfspace_ge_iff μ θ ϑ hS2 hγ

/-- Along a zero-variance direction `(CFC.sqrt S₂) θ = 0`, the strict halfspace probability
evaluates as the indicator `if ϑ + ⟪θ, μ⟫_ℝ < 0 then 1 else 0`. -/
theorem multivariateGaussian_strict_halfspace_of_sqrt_eq_zero (μ θ : EuclideanSpace ℝ ι) (ϑ : ℝ)
    {S₂ : Matrix ι ι ℝ} (hS2 : S₂.PosSemidef) (hθ : (CFC.sqrt S₂).toEuclideanLin θ = 0) :
    (ProbabilityTheory.multivariateGaussian μ S₂).real {a | ϑ + inner ℝ θ a < 0} =
      if ϑ + inner ℝ θ μ < 0 then 1 else 0 := by
  have hvar0 : inner ℝ θ (S₂.toEuclideanLin θ) = 0 := by
    rw [← ChanceConstrained.norm_sqrt_toEuclideanLin_sq hS2 θ, hθ, norm_zero, zero_pow two_ne_zero]
  have hproj : (ProbabilityTheory.multivariateGaussian μ S₂).map (fun x ↦ inner ℝ θ x) =
      Measure.dirac (inner ℝ θ μ) := by
    rw [TauCeti.Probability.map_inner_multivariateGaussian μ θ hS2, hvar0, Real.toNNReal_zero,
      ProbabilityTheory.gaussianReal_zero_var]
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦ inner ℝ θ x) := by fun_prop
  have hlt_pre : {a : EuclideanSpace ℝ ι | ϑ + inner ℝ θ a < 0} =
      (fun a ↦ inner ℝ θ a) ⁻¹' Set.Iio (-ϑ) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hlt_pre, Measure.real, ← Measure.map_apply hmeas measurableSet_Iio, hproj,
    Measure.dirac_apply' _ measurableSet_Iio]
  by_cases hlt : ϑ + inner ℝ θ μ < 0
  · have hmem : inner ℝ θ μ ∈ Set.Iio (-ϑ) := by simp only [Set.mem_Iio]; linarith
    simp [hlt, hmem]
  · have hnmem : inner ℝ θ μ ∉ Set.Iio (-ϑ) := by simp only [Set.mem_Iio]; linarith
    simp [hlt, hnmem]

/-- Loewner order `A ≤ B` implies quadratic-form domination `⟪v, A v⟫_ℝ ≤ ⟪v, B v⟫_ℝ`. -/
theorem loewner_inner_le {A B : Matrix ι ι ℝ} (hle : A ≤ B) (v : EuclideanSpace ℝ ι) :
    inner ℝ v (A.toEuclideanLin v) ≤ inner ℝ v (B.toEuclideanLin v) := by
  have hBA : (B - A).PosSemidef := Matrix.le_iff.mp hle
  have hnonneg : 0 ≤ inner ℝ v ((B - A).toEuclideanLin v) := by
    simpa only [RCLike.re_to_real] using
      (Matrix.isPositive_toEuclideanLin_iff.mpr hBA).re_inner_nonneg_right v
  have hsub : (B - A).toEuclideanLin v = B.toEuclideanLin v - A.toEuclideanLin v := by
    rw [map_sub, LinearMap.sub_apply]
  rw [hsub, inner_sub_right] at hnonneg
  linarith

/-- For positive-semidefinite matrices `A ≤ B`, nonvanishing of `A v` implies nonvanishing of
`B v`. -/
theorem loewner_toEuclideanLin_ne_zero {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hle : A ≤ B)
    {v : EuclideanSpace ℝ ι} (hv : A.toEuclideanLin v ≠ 0) :
    B.toEuclideanLin v ≠ 0 := by
  have hsqrtA : (CFC.sqrt A).toEuclideanLin v ≠ 0 := by
    rwa [ne_eq, ChanceConstrained.sqrt_toEuclideanLin_eq_zero_iff hA v]
  have hposA : 0 < inner ℝ v (A.toEuclideanLin v) :=
    (norm_sqrt_pos_iff_ne_zero hA v).mpr hsqrtA
  have hposB : 0 < inner ℝ v (B.toEuclideanLin v) :=
    hposA.trans_le (loewner_inner_le hle v)
  intro hBv
  rw [hBv, inner_zero_right] at hposB
  exact lt_irrefl 0 hposB

omit [Fintype ι] [DecidableEq ι] in
/-- Any matrix dominating a positive-definite matrix in the Loewner order is positive definite. -/
theorem posDef_of_posDef_le {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hle : A ≤ B) :
    B.PosDef := by
  have hBA : (B - A).PosSemidef := Matrix.le_iff.mp hle
  have hBeq : B = A + (B - A) := (add_sub_cancel A B).symm
  rw [hBeq]
  refine ⟨hA.isHermitian.add hBA.isHermitian, fun x hx ↦ ?_⟩
  have hexp :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (A + (B - A)) i j * xj) =
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A i j * xj) +
          (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (B - A) i j * xj) := by
    simp only [Matrix.add_apply, mul_add, add_mul, Finsupp.sum, Finset.sum_add_distrib]
  rw [hexp]
  exact add_pos_of_pos_of_nonneg (hA.2 hx) (hBA.2 x)

end StrictClosedAndLoewner

/-! ### Optimal Headwise Intervention Theorem and Singular Boundary Analysis -/

section OptimalIntervention

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any closed-feasible affine intervention `(G, g)` induces a feasible SDP tuple
`(G μhat + g, CFC.sqrt (G * Shat * Gᵀ), ‖(CFC.sqrt (G * Shat * Gᵀ)).toEuclideanLin θ‖)` with
identical objective value. -/
theorem sdpFeasible_of_isInterventionClosedFeasible
    {θ μhat : EuclideanSpace ℝ ι} {ϑ γ : ℝ} {Shat : Matrix ι ι ℝ}
    (hShat : Shat.PosSemidef) (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {G : Matrix ι ι ℝ} {g : EuclideanSpace ℝ ι}
    (hfeas : IsInterventionClosedFeasible θ ϑ γ μhat Shat G g) :
    let μ := G.toEuclideanLin μhat + g
    let S := CFC.sqrt (G * Shat * Gᵀ)
    let t := ‖S.toEuclideanLin θ‖
    IsSDPFeasible θ ϑ γ μ S t ∧
      sdpObjective μhat Shat μ S =
        gaussianMomentDivergence μhat (G.toEuclideanLin μhat + g) Shat (G * Shat * Gᵀ) := by
  intro μ S t
  have hγ01 : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hγ.1, hγ.2.trans (by norm_num)⟩
  have hS2 : (G * Shat * Gᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hShat.mul_mul_conjTranspose_same G
  have hS : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (G * Shat * Gᵀ))
  rw [isInterventionClosedFeasible_def,
    map_affineHeadIntervention_multivariateGaussian μhat hShat G g] at hfeas
  have hsoc :=
    (ChanceConstrained.multivariateGaussian_halfspace_ge_iff μ θ ϑ hS2 hγ01).mp hfeas
  refine ⟨⟨hS, norm_nonneg _, le_rfl, hsoc⟩, ?_⟩
  exact sdpObjective_sqrt_eq_gaussianMomentDivergence μhat μ Shat (G * Shat * Gᵀ)

/-- Every SDP feasible triple `(μ, S, t)` lifts via `(G⋆, g⋆)` to a closed-feasible affine
intervention whenever `Shat` is positive definite and `γ ∈ (0, 1 / 2)`. -/
theorem isInterventionClosedFeasible_of_sdpFeasible
    {θ μhat μ : EuclideanSpace ℝ ι} {ϑ γ t : ℝ} {Shat S : Matrix ι ι ℝ}
    (hShat : Shat.PosDef) (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hfeas : IsSDPFeasible θ ϑ γ μ S t) :
    IsInterventionClosedFeasible θ ϑ γ μhat Shat
      (optimalInterventionMatrix Shat S) (optimalInterventionBias Shat S μhat μ) := by
  rcases hfeas with ⟨hS, _, hnorm, hsoc⟩
  have hγ01 : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hγ.1, hγ.2.trans (by norm_num)⟩
  have hκ_pos : 0 < ChanceConstrained.gaussianReliabilityIndex γ :=
    (ChanceConstrained.gaussianReliabilityIndex_pos_iff hγ01).mpr hγ.2
  have hmul : ChanceConstrained.gaussianReliabilityIndex γ * ‖S.toEuclideanLin θ‖ ≤
      ChanceConstrained.gaussianReliabilityIndex γ * t :=
    mul_le_mul_of_nonneg_left hnorm hκ_pos.le
  have hSS : (S * S).PosSemidef := posSemidef_mul_self_of_posSemidef hS
  have hsqrt : CFC.sqrt (S * S) = S := CFC.sqrt_unique rfl hS.nonneg
  have hsoc' : ϑ + inner ℝ θ μ +
      ChanceConstrained.gaussianReliabilityIndex γ *
        ‖(CFC.sqrt (S * S)).toEuclideanLin θ‖ ≤ 0 := by
    rw [hsqrt]
    linarith
  rw [isInterventionClosedFeasible_def,
    map_optimalIntervention_multivariateGaussian hShat hS μhat μ]
  exact (ChanceConstrained.multivariateGaussian_halfspace_ge_iff μ θ ϑ hSS hγ01).mpr hsoc'

/-- **Optimal headwise intervention (closed-halfspace form)**: for positive-definite `Shat` and
`γ ∈ (0, 1 / 2)`, any global SDP minimizer `(μStar, SStar, tStar)` induces a closed-feasible
affine intervention `(G⋆, g⋆)` minimizing `gaussianMomentDivergence` over all closed-feasible
affine interventions `(G, g)`. -/
theorem optimalIntervention_isMin_closed
    {θ μhat μStar : EuclideanSpace ℝ ι} {ϑ γ tStar : ℝ} {Shat SStar : Matrix ι ι ℝ}
    (hShat : Shat.PosDef) (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hfeasStar : IsSDPFeasible θ ϑ γ μStar SStar tStar)
    (hmin : ∀ (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (t : ℝ),
      IsSDPFeasible θ ϑ γ μ S t → sdpObjective μhat Shat μStar SStar ≤ sdpObjective μhat Shat μ S) :
    let GStar := optimalInterventionMatrix Shat SStar
    let gStar := optimalInterventionBias Shat SStar μhat μStar
    IsInterventionClosedFeasible θ ϑ γ μhat Shat GStar gStar ∧
      ∀ (G : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι),
        IsInterventionClosedFeasible θ ϑ γ μhat Shat G g →
          gaussianMomentDivergence μhat (GStar.toEuclideanLin μhat + gStar) Shat
              (GStar * Shat * GStarᵀ) ≤
            gaussianMomentDivergence μhat (G.toEuclideanLin μhat + g) Shat (G * Shat * Gᵀ) := by
  intro GStar gStar
  have hSStar : SStar.PosSemidef := hfeasStar.1
  have hGStar_closed : IsInterventionClosedFeasible θ ϑ γ μhat Shat GStar gStar :=
    isInterventionClosedFeasible_of_sdpFeasible hShat hγ hfeasStar
  refine ⟨hGStar_closed, fun G g hGg ↦ ?_⟩
  have hmeanStar : GStar.toEuclideanLin μhat + gStar = μStar := by
    dsimp only [GStar, gStar]
    rw [optimalInterventionBias_def, add_sub_cancel]
  have hcovStar : GStar * Shat * GStarᵀ = SStar * SStar :=
    optimalInterventionMatrix_mul_mul_transpose hShat hSStar
  have hobjStar :
      gaussianMomentDivergence μhat (GStar.toEuclideanLin μhat + gStar) Shat
          (GStar * Shat * GStarᵀ) =
        sdpObjective μhat Shat μStar SStar := by
    rw [hmeanStar, hcovStar, gaussianMomentDivergence_sq_eq_sdpObjective μhat μStar Shat hSStar]
  obtain ⟨hfeasGg, hobjGg⟩ :=
    sdpFeasible_of_isInterventionClosedFeasible hShat.posSemidef hγ hGg
  rw [hobjStar, ← hobjGg]
  exact hmin _ _ _ hfeasGg

/-- Under the nondegeneracy condition `S.toEuclideanLin θ ≠ 0 ∨ ϑ + ⟪θ, μ⟫_ℝ < 0`, an SDP
feasible triple `(μ, S, t)` lifts via `(G⋆, g⋆)` to a strict classifier-event feasible
intervention. -/
theorem isInterventionStrictFeasible_of_sdpFeasible_nondegenerate
    {θ μhat μ : EuclideanSpace ℝ ι} {ϑ γ t : ℝ} {Shat S : Matrix ι ι ℝ}
    (hShat : Shat.PosDef) (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hfeas : IsSDPFeasible θ ϑ γ μ S t)
    (hnd : S.toEuclideanLin θ ≠ 0 ∨ ϑ + inner ℝ θ μ < 0) :
    IsInterventionStrictFeasible θ ϑ γ μhat Shat
      (optimalInterventionMatrix Shat S) (optimalInterventionBias Shat S μhat μ) := by
  have hS : S.PosSemidef := hfeas.1
  have hSS : (S * S).PosSemidef := posSemidef_mul_self_of_posSemidef hS
  have hsqrt : CFC.sqrt (S * S) = S := CFC.sqrt_unique rfl hS.nonneg
  rw [isInterventionStrictFeasible_iff,
    map_optimalIntervention_multivariateGaussian hShat hS μhat μ]
  rcases hnd with hSθ | hstrict
  · have hsqrt_ne : (CFC.sqrt (S * S)).toEuclideanLin θ ≠ 0 := by rwa [hsqrt]
    rw [multivariateGaussian_strict_halfspace_eq_closed μ θ ϑ hSS hsqrt_ne]
    have hclosed := isInterventionClosedFeasible_of_sdpFeasible (μhat := μhat) hShat hγ hfeas
    rwa [isInterventionClosedFeasible_def,
      map_optimalIntervention_multivariateGaussian hShat hS μhat μ] at hclosed
  · by_cases hSθ : S.toEuclideanLin θ = 0
    · have hsqrt0 : (CFC.sqrt (S * S)).toEuclideanLin θ = 0 := by rwa [hsqrt]
      rw [multivariateGaussian_strict_halfspace_of_sqrt_eq_zero μ θ ϑ hSS hsqrt0,
        ite_eq_left_iff.mpr fun h ↦ absurd hstrict h]
      linarith [hγ.1]
    · have hsqrt_ne : (CFC.sqrt (S * S)).toEuclideanLin θ ≠ 0 := by rwa [hsqrt]
      rw [multivariateGaussian_strict_halfspace_eq_closed μ θ ϑ hSS hsqrt_ne]
      have hclosed := isInterventionClosedFeasible_of_sdpFeasible (μhat := μhat) hShat hγ hfeas
      rwa [isInterventionClosedFeasible_def,
        map_optimalIntervention_multivariateGaussian hShat hS μhat μ] at hclosed

/-- **Repaired optimal headwise intervention theorem (strict classifier event)**: for
positive-definite `Shat`, `γ ∈ (0, 1 / 2)`, and any global SDP minimizer `(μStar, SStar, tStar)`
satisfying the nondegeneracy condition `SStar.toEuclideanLin θ ≠ 0 ∨ ϑ + ⟪θ, μStar⟫_ℝ < 0`,
`(G⋆, g⋆)` satisfies `IsInterventionStrictFeasible` and minimizes `gaussianMomentDivergence`
among all strict-feasible affine interventions `(G, g)`. -/
theorem optimalIntervention_isMin_strict
    {θ μhat μStar : EuclideanSpace ℝ ι} {ϑ γ tStar : ℝ} {Shat SStar : Matrix ι ι ℝ}
    (hShat : Shat.PosDef) (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hfeasStar : IsSDPFeasible θ ϑ γ μStar SStar tStar)
    (hnd : SStar.toEuclideanLin θ ≠ 0 ∨ ϑ + inner ℝ θ μStar < 0)
    (hmin : ∀ (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (t : ℝ),
      IsSDPFeasible θ ϑ γ μ S t → sdpObjective μhat Shat μStar SStar ≤ sdpObjective μhat Shat μ S) :
    let GStar := optimalInterventionMatrix Shat SStar
    let gStar := optimalInterventionBias Shat SStar μhat μStar
    IsInterventionStrictFeasible θ ϑ γ μhat Shat GStar gStar ∧
      ∀ (G : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι),
        IsInterventionStrictFeasible θ ϑ γ μhat Shat G g →
          gaussianMomentDivergence μhat (GStar.toEuclideanLin μhat + gStar) Shat
              (GStar * Shat * GStarᵀ) ≤
            gaussianMomentDivergence μhat (G.toEuclideanLin μhat + g) Shat (G * Shat * Gᵀ) := by
  intro GStar gStar
  have hclosed := optimalIntervention_isMin_closed hShat hγ hfeasStar hmin
  refine ⟨isInterventionStrictFeasible_of_sdpFeasible_nondegenerate hShat hγ hfeasStar hnd, ?_⟩
  intro G g hGg
  exact hclosed.2 G g hGg.to_closed

private lemma fin_two_entry_abs_le_norm (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |v i| ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp only [Fin.isValue, Real.norm_eq_abs, sq_abs]
  revert i
  rw [Fin.forall_fin_two]
  exact ⟨by linarith [sq_nonneg (v 1)], by linarith [sq_nonneg (v 0)]⟩

/-- **Singular boundary counterexample for the unguarded strict-event claim**: on `Fin 2` with
`θ = e₀`, `ϑ = 0`, `μhat = e₀`, `Shat = 1` (`PosDef`), and `γ = 1 - Φ(1) ∈ (0, 1 / 2)`, the triple
`(μStar = 0, SStar = diag(0, 1), tStar = 0)` is a global minimizer of `sdpObjective` over
`IsSDPFeasible` (achieving `2`), satisfies `IsInterventionClosedFeasible` with probability `1`,
and yet violates `IsInterventionStrictFeasible` (achieving strict probability `0 < 1 - γ`). -/
theorem exists_sdpMin_not_strictFeasible_fin_two :
    let θ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let ϑ : ℝ := 0
    let γ : ℝ := 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1
    let μhat : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let Shat : Matrix (Fin 2) (Fin 2) ℝ := 1
    let μStar : EuclideanSpace ℝ (Fin 2) := 0
    let SStar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    let tStar : ℝ := 0
    let GStar := optimalInterventionMatrix Shat SStar
    let gStar := optimalInterventionBias Shat SStar μhat μStar
    Shat.PosDef ∧ γ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ headClassifier θ ϑ μhat = 1 ∧
      IsSDPFeasible θ ϑ γ μStar SStar tStar ∧
      (∀ (μ : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ),
        IsSDPFeasible θ ϑ γ μ S t →
          sdpObjective μhat Shat μStar SStar ≤ sdpObjective μhat Shat μ S) ∧
      IsInterventionClosedFeasible θ ϑ γ μhat Shat GStar gStar ∧
      ¬ IsInterventionStrictFeasible θ ϑ γ μhat Shat GStar gStar := by
  intro θ ϑ γ μhat Shat μStar SStar tStar GStar gStar
  have hShat : Shat.PosDef := Matrix.PosDef.one
  have hmono := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  have hcdf_gt : (1 / 2 : ℝ) < ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1 := by
    simpa [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] using hmono zero_lt_one
  have hcdf_lt : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1 < 1 :=
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero 1
  have hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨sub_pos.mpr hcdf_lt, by linarith⟩
  have hγ01 : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hγ.1, hγ.2.trans (by norm_num)⟩
  have hκ : ChanceConstrained.gaussianReliabilityIndex γ = 1 := by
    have hcdf_idx := ChanceConstrained.cdf_gaussianReliabilityIndex hγ01
    have hcdf_eq : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        (ChanceConstrained.gaussianReliabilityIndex γ) =
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1 := by
      dsimp only [γ] at hcdf_idx
      linarith
    exact hmono.injective hcdf_eq
  have hμhat_cls : headClassifier θ ϑ μhat = 1 := by
    rw [headClassifier_eq_one_iff]
    have h1 : inner ℝ θ μhat = 1 := by simp [θ, μhat]
    linarith
  have hSStar : SStar.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hSStarθ : SStar.toEuclideanLin θ = 0 := by
    ext i
    fin_cases i <;> simp [SStar, θ, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
  have hfeasStar : IsSDPFeasible θ ϑ γ μStar SStar tStar := by
    refine ⟨hSStar, le_rfl, ?_, ?_⟩
    · rw [hSStarθ, norm_zero]
    · simp [μStar, ϑ, tStar]
  have hvalStar : sdpObjective μhat Shat μStar SStar = 2 := by
    rw [sdpObjective_eq_sum_sq]
    have hnorm : ‖μStar - μhat‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [μStar, μhat]
    have hsqrt1 : CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := CFC.sqrt_one
    rw [hnorm, hsqrt1, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [SStar]
    norm_num
  have hmin : ∀ (μ : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ),
      IsSDPFeasible θ ϑ γ μ S t →
        sdpObjective μhat Shat μStar SStar ≤ sdpObjective μhat Shat μ S := by
    intro μ S t hfeas
    rcases hfeas with ⟨_, ht_nonneg, hnorm_le, hsoc⟩
    rw [hκ, one_mul] at hsoc
    have hθμ : inner ℝ θ μ = μ 0 := by
      dsimp only [θ]
      rw [EuclideanSpace.inner_single_left]
      simp
    have hμ0 : μ 0 ≤ -t := by dsimp only [ϑ] at hsoc; linarith
    have hSθ0 : (S.toEuclideanLin θ) 0 = S 0 0 := by
      simp [θ, Matrix.toEuclideanLin, Matrix.mulVec_single]
    have hS00 : |S 0 0| ≤ t := by
      calc |S 0 0| = |(S.toEuclideanLin θ) 0| := by rw [hSθ0]
        _ ≤ ‖S.toEuclideanLin θ‖ := fin_two_entry_abs_le_norm _ 0
        _ ≤ t := hnorm_le
    have hS00_le : S 0 0 ≤ t := (abs_le.mp hS00).2
    have hobj_lb : (μ 0 - 1) ^ 2 + (S 0 0 - 1) ^ 2 ≤ sdpObjective μhat Shat μ S := by
      rw [sdpObjective_eq_sum_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        CFC.sqrt_one, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have hμhat0 : μhat 0 = 1 := by simp [μhat]
      have hμhat1 : μhat 1 = 0 := by simp [μhat]
      have h1_00 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := by simp
      have h1_01 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by simp
      have h1_10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by simp
      have h1_11 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := by simp
      simp only [PiLp.sub_apply, hμhat0, hμhat1, h1_00, h1_01, h1_10, h1_11,
        Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (μ 1), sq_nonneg (S 0 1), sq_nonneg (S 1 0), sq_nonneg (S 1 1 - 1)]
    have hquad : 2 ≤ (μ 0 - 1) ^ 2 + (S 0 0 - 1) ^ 2 := by
      have h1 : (1 + t) ^ 2 ≤ (μ 0 - 1) ^ 2 := by nlinarith
      by_cases ht1 : t ≤ 1
      · have h2 : (1 - t) ^ 2 ≤ (S 0 0 - 1) ^ 2 := by nlinarith
        nlinarith [sq_nonneg t]
      · have ht1' : 1 < t := lt_of_not_ge ht1
        nlinarith [sq_nonneg (S 0 0 - 1)]
    linarith [hvalStar, hobj_lb, hquad]
  have hclosed : IsInterventionClosedFeasible θ ϑ γ μhat Shat GStar gStar :=
    isInterventionClosedFeasible_of_sdpFeasible hShat hγ hfeasStar
  have hnot_strict : ¬ IsInterventionStrictFeasible θ ϑ γ μhat Shat GStar gStar := by
    rw [isInterventionStrictFeasible_iff,
      map_optimalIntervention_multivariateGaussian hShat hSStar μhat μStar]
    have hSS : (SStar * SStar).PosSemidef := posSemidef_mul_self_of_posSemidef hSStar
    have hsqrt0 : (CFC.sqrt (SStar * SStar)).toEuclideanLin θ = 0 := by
      rwa [CFC.sqrt_unique rfl hSStar.nonneg]
    rw [multivariateGaussian_strict_halfspace_of_sqrt_eq_zero μStar θ ϑ hSS hsqrt0]
    have hzero : ϑ + inner ℝ θ μStar = 0 := by simp [ϑ, μStar]
    simp only [hzero, lt_self_iff_false, ↓reduceIte, not_le]
    linarith [hγ.2]
  exact ⟨hShat, hγ, hμhat_cls, hfeasStar, hmin, hclosed, hnot_strict⟩

end OptimalIntervention

/-! ### Loewner Lower Bound, Reparameterization, and Selective Layerwise Intervention -/

section RemarkAndSelectiveLayer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Adding the Loewner lower bound `CFC.sqrt S₀ ≤ S` preserves nonvanishing along `θ`
(`S₀ θ ≠ 0 → S θ ≠ 0`) and propagates positive definiteness (`S₀.PosDef → S.PosDef ∧
(S * S).PosDef`), preventing covariance collapse along active probe directions. -/
theorem loewner_lower_bound_prevents_collapse {S₀ S : Matrix ι ι ℝ}
    (hS₀ : S₀.PosSemidef) (hS : S.PosSemidef) (hle : CFC.sqrt S₀ ≤ S)
    (θ : EuclideanSpace ℝ ι) :
    (S₀.toEuclideanLin θ ≠ 0 →
      S.toEuclideanLin θ ≠ 0 ∧ 0 < inner ℝ θ (S.toEuclideanLin θ)) ∧
    (S₀.PosDef → S.PosDef ∧ (S * S).PosDef) := by
  refine ⟨fun hS₀θ ↦ ?_, fun hS₀pd ↦ ?_⟩
  · have hsqrt_psd : (CFC.sqrt S₀).PosSemidef :=
      Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S₀)
    have hsqrt_ne : (CFC.sqrt S₀).toEuclideanLin θ ≠ 0 := by
      rwa [ne_eq, ChanceConstrained.sqrt_toEuclideanLin_eq_zero_iff hS₀ θ]
    have hSθ : S.toEuclideanLin θ ≠ 0 :=
      loewner_toEuclideanLin_ne_zero hsqrt_psd hle hsqrt_ne
    have hSsqrt_ne : (CFC.sqrt S).toEuclideanLin θ ≠ 0 := by
      rwa [ne_eq, ChanceConstrained.sqrt_toEuclideanLin_eq_zero_iff hS θ]
    have hpos : 0 < inner ℝ θ (S.toEuclideanLin θ) := by
      rw [← ChanceConstrained.norm_sqrt_toEuclideanLin_sq hS θ]
      exact sq_pos_iff.mpr (norm_ne_zero_iff.mpr hSsqrt_ne)
    exact ⟨hSθ, hpos⟩
  · have hsqrt_psd : (CFC.sqrt S₀).PosSemidef :=
      Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S₀)
    have hdet : 0 < S₀.det := hS₀pd.det_pos
    have hsqrt_pd : (CFC.sqrt S₀).PosDef := by
      refine hsqrt_psd.posDef_iff_isUnit.mpr ?_
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.PosSemidef.det_sqrt hS₀pd.posSemidef,
        RCLike.sqrt_of_nonneg hdet.le]
      exact (Real.sqrt_pos.mpr hdet).ne'.isUnit
    have hSpd : S.PosDef := posDef_of_posDef_le hsqrt_pd hle
    exact ⟨hSpd, posDef_mul_self_of_posDef hSpd⟩

/-- Under the Loewner covariance lower bound `CFC.sqrt S₀ ≤ S` with `S₀ θ ≠ 0`, any constrained
SDP minimizer `(μStar, SStar, tStar)` automatically satisfies strict classifier-event feasibility
and minimizes `gaussianMomentDivergence` over all strict-feasible interventions obeying
`CFC.sqrt S₀ ≤ CFC.sqrt (G * Shat * Gᵀ)`. -/
theorem optimalIntervention_remark_trick_isMin_strict
    {θ μhat μStar : EuclideanSpace ℝ ι} {ϑ γ tStar : ℝ}
    {Shat S₀ SStar : Matrix ι ι ℝ}
    (hShat : Shat.PosDef) (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hS₀ : S₀.PosSemidef) (hθ : S₀.toEuclideanLin θ ≠ 0)
    (hfeasStar : IsSDPFeasible θ ϑ γ μStar SStar tStar)
    (hleStar : CFC.sqrt S₀ ≤ SStar)
    (hmin : ∀ (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (t : ℝ),
      IsSDPFeasible θ ϑ γ μ S t → CFC.sqrt S₀ ≤ S →
        sdpObjective μhat Shat μStar SStar ≤ sdpObjective μhat Shat μ S) :
    let GStar := optimalInterventionMatrix Shat SStar
    let gStar := optimalInterventionBias Shat SStar μhat μStar
    IsInterventionStrictFeasible θ ϑ γ μhat Shat GStar gStar ∧
      CFC.sqrt S₀ ≤ CFC.sqrt (GStar * Shat * GStarᵀ) ∧
      ∀ (G : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι),
        IsInterventionStrictFeasible θ ϑ γ μhat Shat G g →
          CFC.sqrt S₀ ≤ CFC.sqrt (G * Shat * Gᵀ) →
            gaussianMomentDivergence μhat (GStar.toEuclideanLin μhat + gStar) Shat
                (GStar * Shat * GStarᵀ) ≤
              gaussianMomentDivergence μhat (G.toEuclideanLin μhat + g) Shat (G * Shat * Gᵀ) := by
  intro GStar gStar
  have hSStar : SStar.PosSemidef := hfeasStar.1
  have hSStarθ : SStar.toEuclideanLin θ ≠ 0 :=
    ((loewner_lower_bound_prevents_collapse hS₀ hSStar hleStar θ).1 hθ).1
  have hstrictStar : IsInterventionStrictFeasible θ ϑ γ μhat Shat GStar gStar :=
    isInterventionStrictFeasible_of_sdpFeasible_nondegenerate hShat hγ hfeasStar (.inl hSStarθ)
  have hmeanStar : GStar.toEuclideanLin μhat + gStar = μStar := by
    dsimp only [GStar, gStar]
    rw [optimalInterventionBias_def, add_sub_cancel]
  have hcovStar : GStar * Shat * GStarᵀ = SStar * SStar :=
    optimalInterventionMatrix_mul_mul_transpose hShat hSStar
  have hsqrtStar : CFC.sqrt (GStar * Shat * GStarᵀ) = SStar := by
    rw [hcovStar]
    exact CFC.sqrt_unique rfl hSStar.nonneg
  have hleGStar : CFC.sqrt S₀ ≤ CFC.sqrt (GStar * Shat * GStarᵀ) := by rwa [hsqrtStar]
  refine ⟨hstrictStar, hleGStar, fun G g hGg hleGg ↦ ?_⟩
  have hobjStar :
      gaussianMomentDivergence μhat (GStar.toEuclideanLin μhat + gStar) Shat
          (GStar * Shat * GStarᵀ) =
        sdpObjective μhat Shat μStar SStar := by
    rw [hmeanStar, hcovStar, gaussianMomentDivergence_sq_eq_sdpObjective μhat μStar Shat hSStar]
  obtain ⟨hfeasGg, hobjGg⟩ :=
    sdpFeasible_of_isInterventionClosedFeasible hShat.posSemidef hγ hGg.to_closed
  rw [hobjStar, ← hobjGg]
  exact hmin _ _ _ hfeasGg hleGg

/-- For any positive reliability threshold `0 < Γ`, setting `γ = 1 - Φ(Γ)` places `γ` in
`(0, 1 / 2)` and recovers `gaussianReliabilityIndex γ = Γ`. -/
theorem gamma_of_gammaParam {Γ : ℝ} (hΓ : 0 < Γ) :
    let γ := 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) Γ
    γ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ ChanceConstrained.gaussianReliabilityIndex γ = Γ := by
  intro γ
  have hmono := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  have hcdf_gt : (1 / 2 : ℝ) < ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) Γ := by
    simpa [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] using hmono hΓ
  have hcdf_lt : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) Γ < 1 :=
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero Γ
  have hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨sub_pos.mpr hcdf_lt, by linarith⟩
  have hγ01 : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hγ.1, hγ.2.trans (by norm_num)⟩
  have hcdf_eq : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
      (ChanceConstrained.gaussianReliabilityIndex γ) =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) Γ := by
    rw [ChanceConstrained.cdf_gaussianReliabilityIndex hγ01]
    dsimp only [γ]
    ring
  exact ⟨hγ, hmono.injective hcdf_eq⟩

section SelectiveLayer

variable {ιH ιd : Type*} [Fintype ιH] [Fintype ιd] [DecidableEq ιd]

/-- Selective layerwise intervention: applies the affine headwise intervention
`affineHeadIntervention (G h) (g h)` to head `h` if and only if both the headwise classifier
`headClassifier (θ h) (ϑ h) (x h)` and the layerwise voting classifier `layerClassifier θ ϑ τ`
output `1`. -/
noncomputable def selectiveLayerIntervention
    (θ : ιH → EuclideanSpace ℝ ιd) (ϑ : ιH → ℝ) (τ : ℝ)
    (G : ιH → Matrix ιd ιd ℝ) (g : ιH → EuclideanSpace ℝ ιd)
    (x : PiLp 2 fun _ : ιH ↦ EuclideanSpace ℝ ιd) :
    PiLp 2 fun _ : ιH ↦ EuclideanSpace ℝ ιd :=
  WithLp.toLp 2 fun h ↦
    if headClassifier (θ h) (ϑ h) (x h) * layerClassifier θ ϑ τ (fun i ↦ x i) = 1 then
      affineHeadIntervention (G h) (g h) (x h)
    else
      x h

/-- Definitional expansion of `selectiveLayerIntervention`. -/
theorem selectiveLayerIntervention_def
    (θ : ιH → EuclideanSpace ℝ ιd) (ϑ : ιH → ℝ) (τ : ℝ)
    (G : ιH → Matrix ιd ιd ℝ) (g : ιH → EuclideanSpace ℝ ιd)
    (x : PiLp 2 fun _ : ιH ↦ EuclideanSpace ℝ ιd) :
    selectiveLayerIntervention θ ϑ τ G g x =
      WithLp.toLp 2 fun h ↦
        if headClassifier (θ h) (ϑ h) (x h) * layerClassifier θ ϑ τ (fun i ↦ x i) = 1 then
          affineHeadIntervention (G h) (g h) (x h)
        else
          x h :=
  rfl

/-- Headwise evaluation of `selectiveLayerIntervention`. -/
theorem selectiveLayerIntervention_apply
    (θ : ιH → EuclideanSpace ℝ ιd) (ϑ : ιH → ℝ) (τ : ℝ)
    (G : ιH → Matrix ιd ιd ℝ) (g : ιH → EuclideanSpace ℝ ιd)
    (x : PiLp 2 fun _ : ιH ↦ EuclideanSpace ℝ ιd) (h : ιH) :
    selectiveLayerIntervention θ ϑ τ G g x h =
      if headClassifier (θ h) (ϑ h) (x h) * layerClassifier θ ϑ τ (fun i ↦ x i) = 1 then
        affineHeadIntervention (G h) (g h) (x h)
      else
        x h :=
  rfl

/-- Whenever the layerwise voting classifier predicts desirable (`0`), `selectiveLayerIntervention`
leaves the entire layer activation unchanged. -/
theorem selectiveLayerIntervention_eq_self_of_layer_zero
    {θ : ιH → EuclideanSpace ℝ ιd} {ϑ : ιH → ℝ} {τ : ℝ}
    (G : ιH → Matrix ιd ιd ℝ) (g : ιH → EuclideanSpace ℝ ιd)
    {x : PiLp 2 fun _ : ιH ↦ EuclideanSpace ℝ ιd}
    (h0 : layerClassifier θ ϑ τ (fun i ↦ x i) = 0) :
    selectiveLayerIntervention θ ϑ τ G g x = x := by
  ext h j
  rw [selectiveLayerIntervention_apply, h0, mul_zero, ite_eq_right_iff.mpr fun h1 ↦
    absurd h1 zero_ne_one]

/-- Squared Euclidean shift magnitude of `selectiveLayerIntervention` after head concatenation:
only heads with `headClassifier (θ h) (ϑ h) (x h) * layerClassifier θ ϑ τ x = 1` contribute to
the edit norm. -/
theorem norm_headConcatEquiv_selectiveLayerIntervention_sub_sq
    (θ : ιH → EuclideanSpace ℝ ιd) (ϑ : ιH → ℝ) (τ : ℝ)
    (G : ιH → Matrix ιd ιd ℝ) (g : ιH → EuclideanSpace ℝ ιd)
    (x : PiLp 2 fun _ : ιH ↦ EuclideanSpace ℝ ιd) :
    ‖headConcatEquiv (selectiveLayerIntervention θ ϑ τ G g x) - headConcatEquiv x‖ ^ 2 =
      ∑ h : ιH,
        if headClassifier (θ h) (ϑ h) (x h) * layerClassifier θ ϑ τ (fun i ↦ x i) = 1 then
          ‖(G h - 1).toEuclideanLin (x h) + g h‖ ^ 2
        else
          0 := by
  rw [norm_headConcatEquiv_sub_sq]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [selectiveLayerIntervention_apply]
  split_ifs
  · rw [norm_affineHeadIntervention_sub]
  · rw [sub_self, norm_zero, zero_pow two_ne_zero]

end SelectiveLayer

end RemarkAndSelectiveLayer

/-! ### Non-Degenerate Intended-Domain Joint Satisfiability Witness -/

section Witness

/-- Concrete non-degenerate intended-domain witness on `EuclideanSpace ℝ (Fin 2)`: with
`θ = e₀`, `ϑ = 0`, undesirable initial mean `μhat = (1 / 2) • e₀`, `Shat = 1`, and
`γ = 1 - Φ(1) ∈ (0, 1 / 2)`, the triple `(μStar = (-1 / 4) • e₀, SStar = diag(1 / 4, 1),
tStar = 1 / 4)` has positive-definite `SStar`, globally minimizes `sdpObjective μhat Shat` over
`IsSDPFeasible θ ϑ γ`, and satisfies all hypotheses of `optimalIntervention_isMin_strict`. -/
theorem exists_nondegenerate_intervention_witness :
    let θ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let ϑ : ℝ := 0
    let γ : ℝ := 1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1
    let μhat : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
    let Shat : Matrix (Fin 2) (Fin 2) ℝ := 1
    let μStar : EuclideanSpace ℝ (Fin 2) := (-1 / 4 : ℝ) • EuclideanSpace.single 0 1
    let SStar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 4, 1]
    let tStar : ℝ := 1 / 4
    let GStar := optimalInterventionMatrix Shat SStar
    let gStar := optimalInterventionBias Shat SStar μhat μStar
    headClassifier θ ϑ μhat = 1 ∧ Shat.PosDef ∧ γ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      SStar.PosDef ∧ IsSDPFeasible θ ϑ γ μStar SStar tStar ∧
      (∀ (μ : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ),
        IsSDPFeasible θ ϑ γ μ S t →
          sdpObjective μhat Shat μStar SStar ≤ sdpObjective μhat Shat μ S) ∧
      IsInterventionStrictFeasible θ ϑ γ μhat Shat GStar gStar ∧
      (∀ (G : Matrix (Fin 2) (Fin 2) ℝ) (g : EuclideanSpace ℝ (Fin 2)),
        IsInterventionStrictFeasible θ ϑ γ μhat Shat G g →
          gaussianMomentDivergence μhat (GStar.toEuclideanLin μhat + gStar) Shat
              (GStar * Shat * GStarᵀ) ≤
            gaussianMomentDivergence μhat (G.toEuclideanLin μhat + g) Shat (G * Shat * Gᵀ)) := by
  intro θ ϑ γ μhat Shat μStar SStar tStar GStar gStar
  have hShat : Shat.PosDef := Matrix.PosDef.one
  obtain ⟨hγ, hκ⟩ := gamma_of_gammaParam (Γ := 1) zero_lt_one
  have hμhat_cls : headClassifier θ ϑ μhat = 1 := by
    rw [headClassifier_eq_one_iff]
    have h1 : inner ℝ θ μhat = 1 / 2 := by simp [θ, μhat, inner_smul_right]
    linarith
  have hSStar : SStar.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hSStarθ : SStar.toEuclideanLin θ ≠ 0 := by
    intro h0
    have h0' : (SStar.toEuclideanLin θ) 0 = 0 := by rw [h0]; rfl
    simp [SStar, θ, Matrix.toEuclideanLin, Matrix.mulVec_diagonal] at h0'
  have hfeasStar : IsSDPFeasible θ ϑ γ μStar SStar tStar := by
    refine ⟨hSStar.posSemidef, by norm_num, ?_, ?_⟩
    · have hnorm : ‖SStar.toEuclideanLin θ‖ = 1 / 4 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [SStar, θ, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
      dsimp only [tStar]
      linarith
    · rw [hκ]
      have h1 : inner ℝ θ μStar = -1 / 4 := by simp [θ, μStar, inner_smul_right]
      dsimp only [ϑ, tStar]
      linarith
  have hvalStar : sdpObjective μhat Shat μStar SStar = 9 / 8 := by
    rw [sdpObjective_eq_sum_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      CFC.sqrt_one, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [μStar, μhat, SStar]
    norm_num
  have hmin : ∀ (μ : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ),
      IsSDPFeasible θ ϑ γ μ S t →
        sdpObjective μhat Shat μStar SStar ≤ sdpObjective μhat Shat μ S := by
    intro μ S t hfeas
    rcases hfeas with ⟨_, ht_nonneg, hnorm_le, hsoc⟩
    rw [hκ, one_mul] at hsoc
    have hθμ : inner ℝ θ μ = μ 0 := by
      dsimp only [θ]
      rw [EuclideanSpace.inner_single_left]
      simp
    have hμ0 : μ 0 ≤ -t := by dsimp only [ϑ] at hsoc; linarith
    have hSθ0 : (S.toEuclideanLin θ) 0 = S 0 0 := by
      simp [θ, Matrix.toEuclideanLin, Matrix.mulVec_single]
    have hS00 : |S 0 0| ≤ t := by
      calc |S 0 0| = |(S.toEuclideanLin θ) 0| := by rw [hSθ0]
        _ ≤ ‖S.toEuclideanLin θ‖ := fin_two_entry_abs_le_norm _ 0
        _ ≤ t := hnorm_le
    have hS00_le : S 0 0 ≤ t := (abs_le.mp hS00).2
    have hobj_lb : (μ 0 - 1 / 2) ^ 2 + (S 0 0 - 1) ^ 2 ≤ sdpObjective μhat Shat μ S := by
      rw [sdpObjective_eq_sum_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        CFC.sqrt_one, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have hμhat0 : μhat 0 = 1 / 2 := by simp [μhat]
      have hμhat1 : μhat 1 = 0 := by simp [μhat]
      have h1_00 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := by simp
      have h1_01 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by simp
      have h1_10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by simp
      have h1_11 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := by simp
      simp only [PiLp.sub_apply, hμhat0, hμhat1, h1_00, h1_01, h1_10, h1_11,
        Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (μ 1), sq_nonneg (S 0 1), sq_nonneg (S 1 0), sq_nonneg (S 1 1 - 1)]
    have hquad : 9 / 8 ≤ (μ 0 - 1 / 2) ^ 2 + (S 0 0 - 1) ^ 2 := by
      have h1 : (t + 1 / 2) ^ 2 ≤ (μ 0 - 1 / 2) ^ 2 := by nlinarith
      by_cases ht1 : t ≤ 1
      · have h2 : (1 - t) ^ 2 ≤ (S 0 0 - 1) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (t - 1 / 4)]
      · have ht1' : 1 < t := lt_of_not_ge ht1
        nlinarith [sq_nonneg (S 0 0 - 1)]
    linarith [hvalStar, hobj_lb, hquad]
  obtain ⟨hstrict, hopt⟩ :=
    optimalIntervention_isMin_strict hShat hγ hfeasStar (.inl hSStarθ) hmin
  exact ⟨hμhat_cls, hShat, hγ, hSStar, hfeasStar, hmin, hstrict, hopt⟩

end Witness

end Papers.arxiv_2501_15758
