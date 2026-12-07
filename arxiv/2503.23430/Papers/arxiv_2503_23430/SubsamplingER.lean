module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youngjun Song, Youngsik Hwang, Jonghun Lee,
   Heechang Lee, Dong-Young Lim, "DGSAM: Domain Generalization via Individual Sharpness-Aware
   Minimization", arXiv:2503.23430 (v2), https://arxiv.org/abs/2503.23430. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23430.Defs
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Uniform

import PaperLib.Optimization.FirstOrder.PolyakStepsize
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Domain-Wise Subsampling, Smoothness, and the Expected Residual Condition

Formalization of Appendix D.1 (`def:subsampling`, `ass:smoothness`, `ass:ER`, `cor:ER`, and
`Eq:young_ineq_1`–`Eq:young_ineq_4`) of Song, Hwang, Lee, Lee, and Lim,
*DGSAM: Domain Generalization via Individual Sharpness-Aware Minimization*, `arXiv:2503.23430v2`:
Young's and Cauchy–Schwarz inequalities, two-level domain-wise subsampling and permutation symmetry,
equal-domain-size indicator sampling (`v_i^Q`), batch `L`-smoothness (`BatchLSmooth`), Expected
Residual (`ExpectedResidual`), repaired `Corollary \ref{cor:ER}`, and witnesses.

## Formalization Notes
1. In `def:subsampling`, `v_i^Q = (S * 1_{i ∈ B_r}) / τ` omits domain size `m`; for
   `L_s(θ) = (1 / n) ∑_i L^i(θ)` (`n = S * m`), `E[v_i^Q] = 1` needs
   `v_i^Q = (n * 1_{i ∈ B_r}) / τ`.
2. In `cor:ER`, batch `L`-smoothness and unbiasedness alone do not imply `ExpectedResidual`
   without component lower-boundedness (`not_expectedResidual_signed_quad`).
-/

public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2503_23430

/-! ### Young's and sum-of-squares inequalities (`Eq:young_ineq_1`–`Eq:young_ineq_4`) -/

section YoungInequalities

/-- Young's inner-product inequality `|⟪a, b⟫| ≤ (2 * β)⁻¹ * ‖a‖ ^ 2 + (β / 2) * ‖b‖ ^ 2`. -/
theorem abs_real_inner_le_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) {β : ℝ} (hβ : 0 < β) : |⟪a, b⟫| ≤ (2 * β)⁻¹ * ‖a‖ ^ 2 + β / 2 * ‖b‖ ^ 2 := by
  have hsq : 0 ≤ (‖a‖ - β * ‖b‖) ^ 2 := sq_nonneg _
  have hβ0 : β ≠ 0 := hβ.ne'
  have hmul : 2 * β * (‖a‖ * ‖b‖) ≤ 2 * β * ((2 * β)⁻¹ * ‖a‖ ^ 2 + β / 2 * ‖b‖ ^ 2) :=
    (by linarith : 2 * β * (‖a‖ * ‖b‖) ≤ ‖a‖ ^ 2 + β ^ 2 * ‖b‖ ^ 2).trans_eq (by field_simp)
  exact (abs_real_inner_le_norm a b).trans (le_of_mul_le_mul_left hmul (mul_pos two_pos hβ))

/-- Young's norm-squared inequality `‖a + b‖ ^ 2 ≤ (1 + β⁻¹) * ‖a‖ ^ 2 + (1 + β) * ‖b‖ ^ 2`. -/
theorem norm_add_sq_le_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) {β : ℝ} (hβ : 0 < β) : ‖a + b‖ ^ 2 ≤ (1 + β⁻¹) * ‖a‖ ^ 2 + (1 + β) * ‖b‖ ^ 2 := by
  have hβ0 : β ≠ 0 := hβ.ne'
  have hmul := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_young a b hβ))
    zero_le_two
  rw [norm_add_sq_real]
  linarith [show 2 * ((2 * β)⁻¹ * ‖a‖ ^ 2 + β / 2 * ‖b‖ ^ 2) = β⁻¹ * ‖a‖ ^ 2 + β * ‖b‖ ^ 2 by
    field_simp]

/-- Symmetric norm-squared triangle bound `‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2`. -/
theorem norm_add_sq_le_two_mul_sq_add {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Cauchy–Schwarz sum-of-squares bound `‖∑ i ∈ s, x i‖ ^ 2 ≤ s.card * ∑ i ∈ s, ‖x i‖ ^ 2`. -/
theorem norm_sum_sq_le_card_mul_sum_sq {ι E : Type*} [SeminormedAddCommGroup E]
    (s : Finset ι) (x : ι → E) : ‖∑ i ∈ s, x i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖x i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s x) 2).trans
    (by simpa using sq_sum_le_card_mul_sum_sq (s := s) (f := fun i ↦ ‖x i‖))

end YoungInequalities

/-! ### Domain-wise subsampling and permutation symmetry (`def:subsampling`) -/

section DomainSubsampling

variable {S : ℕ} {E : Type*} {ℬ : Fin S → Type*} [∀ r, MeasurableSpace (ℬ r)]

/-- Expected loss of domain `r` under minibatch distribution `Q r`. -/
def domLoss (Q : ∀ r, Measure (ℬ r)) (batchLoss : ∀ r, ℬ r → E → ℝ) (r : Fin S) (θ : E) : ℝ :=
  ∫ b, batchLoss r b θ ∂(Q r)
/-- Defining equation for `domLoss`. -/
theorem domLoss_def (Q : ∀ r, Measure (ℬ r)) (batchLoss : ∀ r, ℬ r → E → ℝ) :
    domLoss Q batchLoss = fun r θ ↦ ∫ b, batchLoss r b θ ∂(Q r) := by rfl
/-- Evaluation formula for `domLoss`. -/
@[simp] theorem domLoss_apply (Q : ∀ r, Measure (ℬ r)) (batchLoss : ∀ r, ℬ r → E → ℝ)
    (r : Fin S) (θ : E) : domLoss Q batchLoss r θ = ∫ b, batchLoss r b θ ∂(Q r) := by rfl

/-- Expected gradient of domain `r` under minibatch distribution `Q r`. -/
def domGrad [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ∀ r, Measure (ℬ r)) (batchGrad : ∀ r, ℬ r → E → E) (r : Fin S) (θ : E) : E :=
  ∫ b, batchGrad r b θ ∂(Q r)
/-- Defining equation for `domGrad`. -/
theorem domGrad_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ∀ r, Measure (ℬ r)) (batchGrad : ∀ r, ℬ r → E → E) :
    domGrad Q batchGrad = fun r θ ↦ ∫ b, batchGrad r b θ ∂(Q r) := by rfl
/-- Evaluation formula for `domGrad`. -/
@[simp] theorem domGrad_apply [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ∀ r, Measure (ℬ r)) (batchGrad : ∀ r, ℬ r → E → E) (r : Fin S) (θ : E) :
    domGrad Q batchGrad r θ = ∫ b, batchGrad r b θ ∂(Q r) := by rfl

/-- Total expected source loss `(1 / S) ∑ r, domLoss Q batchLoss r θ` across `S` domains. -/
def totalDomLoss (Q : ∀ r, Measure (ℬ r)) (batchLoss : ∀ r, ℬ r → E → ℝ) (θ : E) : ℝ :=
  totalLoss (domLoss Q batchLoss) θ
/-- Defining equation for `totalDomLoss`. -/
theorem totalDomLoss_def (Q : ∀ r, Measure (ℬ r)) (batchLoss : ∀ r, ℬ r → E → ℝ) :
    totalDomLoss Q batchLoss = totalLoss (domLoss Q batchLoss) := by rfl
/-- Evaluation formula for `totalDomLoss`. -/
@[simp] theorem totalDomLoss_apply (Q : ∀ r, Measure (ℬ r)) (batchLoss : ∀ r, ℬ r → E → ℝ)
    (θ : E) : totalDomLoss Q batchLoss θ = (S : ℝ)⁻¹ * ∑ r : Fin S, domLoss Q batchLoss r θ := by
  rw [totalDomLoss_def, totalLoss_apply]

/-- Total expected source gradient `(1 / S) • ∑ r, domGrad Q batchGrad r θ` across `S` domains. -/
def totalDomGrad [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ∀ r, Measure (ℬ r)) (batchGrad : ∀ r, ℬ r → E → E) (θ : E) : E :=
  (S : ℝ)⁻¹ • ∑ r : Fin S, domGrad Q batchGrad r θ
/-- Defining equation for `totalDomGrad`. -/
theorem totalDomGrad_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ∀ r, Measure (ℬ r)) (batchGrad : ∀ r, ℬ r → E → E) :
    totalDomGrad Q batchGrad = fun θ ↦ (S : ℝ)⁻¹ • ∑ r : Fin S, domGrad Q batchGrad r θ := by rfl
/-- Evaluation formula for `totalDomGrad`. -/
@[simp] theorem totalDomGrad_apply [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ∀ r, Measure (ℬ r)) (batchGrad : ∀ r, ℬ r → E → E) (θ : E) :
    totalDomGrad Q batchGrad θ = (S : ℝ)⁻¹ • ∑ r : Fin S, domGrad Q batchGrad r θ := by rfl

/-- Uniform distribution over all permutations `Equiv.Perm (Fin S)` of the `S` source domains. -/
def uniformPermMeasure (S : ℕ) [MeasurableSpace (Equiv.Perm (Fin S))] :
    Measure (Equiv.Perm (Fin S)) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin S)))
/-- Defining equation for `uniformPermMeasure`. -/
theorem uniformPermMeasure_def (S : ℕ) [MeasurableSpace (Equiv.Perm (Fin S))] :
    uniformPermMeasure S =
      Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin S))) := by rfl
/-- `uniformPermMeasure S` is a probability measure for every `S : ℕ`. -/
instance instIsProbabilityMeasureUniformPermMeasure (S : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin S))] : IsProbabilityMeasure (uniformPermMeasure S) := by
  constructor; rw [uniformPermMeasure_def, Measure.uniformOfFinset, ← Measure.sum_fintype,
    Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, mul_one, Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Finset.univ_nonempty.card_ne_zero)
    (ENNReal.natCast_ne_top _)

/-- Step-level joint probability measure: uniform domain permutation paired with independent
minibatch draws from each domain `Q r`. -/
def stepMeasure [MeasurableSpace (Equiv.Perm (Fin S))] (Q : ∀ r, Measure (ℬ r)) :
    Measure (Equiv.Perm (Fin S) × (∀ r, ℬ r)) := (uniformPermMeasure S).prod (Measure.pi Q)
/-- Defining equation for `stepMeasure`. -/
theorem stepMeasure_def [MeasurableSpace (Equiv.Perm (Fin S))] (Q : ∀ r, Measure (ℬ r)) :
    stepMeasure Q = (uniformPermMeasure S).prod (Measure.pi Q) := by rfl
/-- `stepMeasure Q` is a probability measure. -/
instance instIsProbabilityMeasureStepMeasure [MeasurableSpace (Equiv.Perm (Fin S))]
    (Q : ∀ r, Measure (ℬ r)) [∀ r, IsProbabilityMeasure (Q r)] :
    IsProbabilityMeasure (stepMeasure Q) := by rw [stepMeasure_def]; infer_instance

/-- Canonical two-level domain-wise subsampling measure on `(r : Fin S) × ℬ r`. -/
def subsamplingMeasure (Q : ∀ r, Measure (ℬ r)) : Measure ((r : Fin S) × ℬ r) :=
  (S : ℝ≥0∞)⁻¹ • ∑ r : Fin S, (Q r).map (Sigma.mk r)
/-- Defining equation for `subsamplingMeasure`. -/
theorem subsamplingMeasure_def (Q : ∀ r, Measure (ℬ r)) :
    subsamplingMeasure Q = (S : ℝ≥0∞)⁻¹ • ∑ r : Fin S, (Q r).map (Sigma.mk r) := by rfl

private lemma measurableEmbedding_sigmaMk (r : Fin S) :
    MeasurableEmbedding (Sigma.mk r : ℬ r → (r' : Fin S) × ℬ r') where
  injective _ _ h := by simpa using h
  measurable s hs := iInf_le (fun a ↦ MeasurableSpace.map (Sigma.mk a) inferInstance) r s hs
  measurableSet_image' s hs := by
    classical
    refine MeasurableSpace.measurableSet_iInf.2 fun a ↦ ?_
    change MeasurableSet (Sigma.mk a ⁻¹' (Sigma.mk r '' s))
    by_cases har : a = r
    · subst har; convert hs; ext b; simp
    · rw [show Sigma.mk a ⁻¹' (Sigma.mk r '' s) = ∅ from by
        ext b; simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false,
          not_exists, not_and]; exact fun _ _ h ↦ har (congrArg Sigma.fst h).symm]
      exact MeasurableSet.empty

/-- `subsamplingMeasure Q` is a probability measure whenever `0 < S`. -/
theorem isProbabilityMeasure_subsamplingMeasure (hS : 0 < S) (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] : IsProbabilityMeasure (subsamplingMeasure Q) := by
  constructor; rw [subsamplingMeasure_def, smul_apply, smul_eq_mul, ← Measure.sum_fintype,
    Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [fun r : Fin S ↦ (by rw [Measure.map_apply (measurableEmbedding_sigmaMk r).measurable
      MeasurableSet.univ, Set.preimage_univ, measure_univ] :
    ((Q r).map (Sigma.mk r)) Set.univ = 1), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hS.ne') (ENNReal.natCast_ne_top _)

/-- `IsProbabilityMeasure` instance for `subsamplingMeasure Q` when `[NeZero S]`. -/
instance instIsProbabilityMeasureSubsamplingMeasure [NeZero S] (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] : IsProbabilityMeasure (subsamplingMeasure Q) :=
  isProbabilityMeasure_subsamplingMeasure (NeZero.pos S) Q

/-- Characterization of integrability against `subsamplingMeasure Q` in terms of each `Q r`. -/
theorem integrable_subsamplingMeasure_iff {F' : Type*} [NormedAddCommGroup F']
    (hS : 0 < S) (Q : ∀ r, Measure (ℬ r)) (F : (r : Fin S) × ℬ r → F') :
    Integrable F (subsamplingMeasure Q) ↔ ∀ r : Fin S, Integrable (fun b ↦ F ⟨r, b⟩) (Q r) := by
  rw [subsamplingMeasure_def, integrable_smul_measure]
  · rw [integrable_finsetSum_measure]; exact
      ⟨fun h r ↦ (measurableEmbedding_sigmaMk r).integrable_map_iff.mp (h r (Finset.mem_univ r)),
       fun h r _ ↦ (measurableEmbedding_sigmaMk r).integrable_map_iff.mpr (h r)⟩
  · simp
  · exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hS.ne')

/-- Integration against `subsamplingMeasure Q` equals the uniform average of per-domain integrals.
-/
theorem integral_subsamplingMeasure {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (Q : ∀ r, Measure (ℬ r)) {F : (r : Fin S) × ℬ r → F'}
    (hF : ∀ r : Fin S, Integrable (fun b ↦ F ⟨r, b⟩) (Q r)) :
    ∫ z, F z ∂(subsamplingMeasure Q) = (S : ℝ)⁻¹ • ∑ r : Fin S, ∫ b, F ⟨r, b⟩ ∂(Q r) := by
  rw [subsamplingMeasure_def, integral_smul_measure, integral_finsetSum_measure
    (fun r _ ↦ (measurableEmbedding_sigmaMk r).integrable_map_iff.mpr (hF r))]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast]; congr 1
  exact Finset.sum_congr rfl fun r _ ↦ by rw [(measurableEmbedding_sigmaMk (ℬ := ℬ) r).integral_map]

private lemma measurable_stepCoord [MeasurableSpace (Equiv.Perm (Fin S))]
    [MeasurableSingletonClass (Equiv.Perm (Fin S))] (j : Fin S) :
    Measurable (fun p : Equiv.Perm (Fin S) × (∀ r, ℬ r) ↦
      (⟨p.1 j, p.2 (p.1 j)⟩ : (r : Fin S) × ℬ r)) := fun s hs ↦ by
  rw [show (fun p : Equiv.Perm (Fin S) × (∀ r, ℬ r) ↦ (⟨p.1 j, p.2 (p.1 j)⟩ : (r : Fin S) × ℬ r))
      ⁻¹' s = ⋃ r : Fin S, {σ : Equiv.Perm (Fin S) | σ j = r} ×ˢ
        (Function.eval r ⁻¹' (Sigma.mk r ⁻¹' s)) from by
    ext ⟨σ, b⟩; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨σ j, rfl, h⟩, fun ⟨r, hr, hbr⟩ ↦ by cases hr; exact hbr⟩]
  exact MeasurableSet.iUnion fun r ↦ (Set.toFinite _).measurableSet.prod
    ((measurable_pi_apply r) ((measurableEmbedding_sigmaMk r).measurable hs))

private lemma card_perm_eval_eq (j r₀ r : Fin S) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin S) ↦ σ j = r).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin S) ↦ σ j = r₀).card :=
  Finset.card_bij (fun σ _ ↦ Equiv.swap r r₀ * σ)
    (fun σ hσ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢; simp [hσ])
    (fun _ _ _ _ h ↦ mul_left_cancel h) fun τ hτ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      exact ⟨Equiv.swap r r₀ * τ, by simp [hτ], by ext x; simp⟩

/-- Pushforward of `stepMeasure Q` by extracting the `j`-th permuted domain and its minibatch
equals `subsamplingMeasure Q`. -/
theorem stepMeasure_map_coord [MeasurableSpace (Equiv.Perm (Fin S))]
    [MeasurableSingletonClass (Equiv.Perm (Fin S))] (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] (j : Fin S) :
    (stepMeasure Q).map (fun p ↦ (⟨p.1 j, p.2 (p.1 j)⟩ : (r : Fin S) × ℬ r)) =
      subsamplingMeasure Q := by
  let φ : Equiv.Perm (Fin S) × (∀ r, ℬ r) → (r : Fin S) × ℬ r := fun p ↦ ⟨p.1 j, p.2 (p.1 j)⟩
  have hφ := measurable_stepCoord (ℬ := ℬ) j
  let c : ℝ≥0∞ := (Fintype.card (Equiv.Perm (Fin S)) : ℝ≥0∞)⁻¹
  have hstep : stepMeasure Q = Measure.sum fun σ : Equiv.Perm (Fin S) ↦
      c • ((Measure.pi Q).map (Prod.mk σ)) := by
    rw [stepMeasure_def, uniformPermMeasure_def, Measure.uniformOfFinset]
    change (∑ σ : Equiv.Perm (Fin S), c • Measure.dirac σ).prod (Measure.pi Q) = _
    rw [← Measure.sum_fintype, Measure.prod_sum_left]; congr 1; ext1 σ
    rw [Measure.prod_smul_left, Measure.dirac_prod]
  have hmap : (stepMeasure Q).map φ =
      ∑ σ : Equiv.Perm (Fin S), c • (Q (σ j)).map (Sigma.mk (σ j)) := by
    rw [hstep, Measure.map_sum hφ.aemeasurable, Measure.sum_fintype]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Measure.map_smul _ hφ.aemeasurable, Measure.map_map hφ measurable_prodMk_left,
      show φ ∘ Prod.mk σ = Sigma.mk (σ j) ∘ Function.eval (σ j) from rfl, ← Measure.map_map
        (measurableEmbedding_sigmaMk (σ j)).measurable (measurable_pi_apply (σ j)),
      (measurePreserving_eval Q (σ j)).map_eq]
  rw [hmap, subsamplingMeasure_def, Finset.smul_sum, ← Finset.sum_fiberwise' Finset.univ
    (fun σ : Equiv.Perm (Fin S) ↦ σ j) (fun r ↦ c • (Q r).map (Sigma.mk r))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul]; congr 1
  let k : ℕ := (Finset.univ.filter fun σ : Equiv.Perm (Fin S) ↦ σ j = r).card
  have hk_ne : (k : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨Equiv.swap j r, by simp⟩).ne'
  have hfib : k * S = Fintype.card (Equiv.Perm (Fin S)) := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin S) ↦ σ j)
      (s := Finset.univ) (t := (Finset.univ : Finset (Fin S))) fun _ _ ↦ Finset.mem_univ _
    rw [Finset.card_univ, Finset.sum_congr rfl fun r' _ ↦ card_perm_eval_eq j r r',
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hsum
    exact hsum.symm
  change (k : ℝ≥0∞) * c = (S : ℝ≥0∞)⁻¹
  rw [show c = (S : ℝ≥0∞)⁻¹ * (k : ℝ≥0∞)⁻¹ from by dsimp [c]; rw [← hfib, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl hk_ne) (Or.inl (ENNReal.natCast_ne_top k)), mul_comm], ← mul_assoc,
    mul_comm (k : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel hk_ne (ENNReal.natCast_ne_top k),
    mul_one]

/-- **Permutation marginal symmetry**: for any step coordinate `j : Fin S`, integrating against
`stepMeasure Q` equals integrating against `subsamplingMeasure Q` and equals the uniform average
across the `S` domains. -/
theorem integral_stepSample_coord_eq_subsampling [MeasurableSpace (Equiv.Perm (Fin S))]
    [MeasurableSingletonClass (Equiv.Perm (Fin S))] {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (Q : ∀ r, Measure (ℬ r)) [∀ r, IsProbabilityMeasure (Q r)] (j : Fin S)
    {F : (r : Fin S) × ℬ r → F'} (hF : ∀ r : Fin S, Integrable (fun b ↦ F ⟨r, b⟩) (Q r)) :
    ∫ p, F ⟨p.1 j, p.2 (p.1 j)⟩ ∂(stepMeasure Q) = ∫ z, F z ∂(subsamplingMeasure Q) ∧
    ∫ z, F z ∂(subsamplingMeasure Q) = (S : ℝ)⁻¹ • ∑ r : Fin S, ∫ b, F ⟨r, b⟩ ∂(Q r) := by
  have hIntSub := (integrable_subsamplingMeasure_iff j.pos Q F).mpr hF
  refine ⟨?_, integral_subsamplingMeasure Q hF⟩
  rw [← stepMeasure_map_coord Q j]
  exact (integral_map (measurable_stepCoord j).aemeasurable
    ((stepMeasure_map_coord Q j).symm ▸ hIntSub.aestronglyMeasurable)).symm

/-- **Unbiasedness of domain-wise subsampling**: both the coordinate-`j` step estimator under
`stepMeasure Q` and the canonical estimator under `subsamplingMeasure Q` are unbiased for
`totalDomGrad Q batchGrad θ`. -/
theorem subsampling_unbiased [MeasurableSpace (Equiv.Perm (Fin S))]
    [MeasurableSingletonClass (Equiv.Perm (Fin S))] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : ∀ r, Measure (ℬ r)) [∀ r, IsProbabilityMeasure (Q r)] (batchGrad : ∀ r, ℬ r → E → E)
    (θ : E) (j : Fin S) (hInt : ∀ r : Fin S, Integrable (fun b ↦ batchGrad r b θ) (Q r)) :
    ∫ p, batchGrad (p.1 j) (p.2 (p.1 j)) θ ∂(stepMeasure Q) = totalDomGrad Q batchGrad θ ∧
    ∫ z, batchGrad z.1 z.2 θ ∂(subsamplingMeasure Q) = totalDomGrad Q batchGrad θ := by
  have hsym := integral_stepSample_coord_eq_subsampling Q j
    (F := fun z ↦ batchGrad z.1 z.2 θ) hInt
  refine ⟨hsym.1.trans (hsym.2.trans ?_), hsym.2.trans ?_⟩ <;> · rw [totalDomGrad_apply]; rfl

end DomainSubsampling

/-! ### Finite equal-domain-size indicator sampling instantiation (`v_i^Q`) -/

section IndicatorSampling

/-- Uniform probability measure over size-`τ` subsets of `Fin m`. -/
def minibatchMeasure (m τ : ℕ) : Measure (Finset (Fin m)) :=
  Measure.uniformOfFinset ((Finset.univ : Finset (Fin m)).powersetCard τ)
/-- Defining equation for `minibatchMeasure`. -/
theorem minibatchMeasure_def (m τ : ℕ) : minibatchMeasure m τ =
    Measure.uniformOfFinset ((Finset.univ : Finset (Fin m)).powersetCard τ) := by rfl

/-- `minibatchMeasure m τ` is a probability measure whenever `τ ≤ m`. -/
theorem isProbabilityMeasure_minibatchMeasure {m τ : ℕ} (hτ : τ ≤ m) :
    IsProbabilityMeasure (minibatchMeasure m τ) := by
  constructor; rw [minibatchMeasure_def, Measure.uniformOfFinset, ← Measure.sum_coe_finset,
    Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hne : ((Finset.univ : Finset (Fin m)).powersetCard τ).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hτ)
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hne.card_ne_zero) (ENNReal.natCast_ne_top _)

/-- Two-level indicator sampling weight `v_i^Q = (n * 1_{i ∈ B_r}) / τ` for equal domain size
`m` (`n = S * m`). -/
def samplingWeight (S m τ : ℕ) (z : (_ : Fin S) × Finset (Fin m)) (i : Fin S × Fin m) : ℝ :=
  if z.1 = i.1 ∧ i.2 ∈ z.2 then ((S * m : ℕ) : ℝ) / (τ : ℝ) else 0
/-- Defining equation for `samplingWeight`. -/
theorem samplingWeight_def (S m τ : ℕ) (z : (_ : Fin S) × Finset (Fin m)) (i : Fin S × Fin m) :
    samplingWeight S m τ z i =
      if z.1 = i.1 ∧ i.2 ∈ z.2 then ((S * m : ℕ) : ℝ) / (τ : ℝ) else 0 := by rfl

private lemma sum_powersetCard_indicator_eq (m τ : ℕ) (k : Fin m) :
    ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard τ, (if k ∈ B then (1 : ℝ) else 0) =
      (τ : ℝ) / (m : ℝ) * ((m.choose τ : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr k.pos
  have hconst (k' : Fin m) : ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard τ,
      (if k' ∈ B then (1 : ℝ) else 0) =
      ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard τ, (if k ∈ B then (1 : ℝ) else 0) := by
    let e : Finset (Fin m) ≃ Finset (Fin m) :=
      { toFun := (·.map (Equiv.swap k k').toEmbedding)
        invFun := (·.map (Equiv.swap k k').toEmbedding)
        left_inv := fun B ↦ by ext x; simp
        right_inv := fun B ↦ by ext x; simp }
    have hmem (B : Finset (Fin m)) : k ∈ e B ↔ k' ∈ B := by
      dsimp [e]; rw [Finset.mem_map]; constructor
      · rintro ⟨x, hx, hxk⟩
        simpa [show x = k' by simpa using congrArg (Equiv.swap k k') hxk] using hx
      · intro hk; exact ⟨k', hk, by simp⟩
    exact Finset.sum_bij (fun B _ ↦ e B) (fun B hB ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by simpa [e] using (Finset.mem_powersetCard.mp hB).2⟩)
      (fun _ _ _ _ h ↦ e.injective h) (fun B hB ↦ ⟨e B, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by simpa [e] using (Finset.mem_powersetCard.mp hB).2⟩,
        by ext x; simp [e]⟩) fun B _ ↦ by simp only [hmem B]
  have hdouble : (m : ℝ) * ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard τ,
      (if k ∈ B then (1 : ℝ) else 0) = ((m.choose τ : ℕ) : ℝ) * (τ : ℝ) := by
    calc _ = ∑ k' : Fin m, ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard τ,
              (if k' ∈ B then (1 : ℝ) else 0) := by
            rw [Finset.sum_congr rfl fun k' _ ↦ hconst k', Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul]
      _ = ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard τ, (τ : ℝ) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun B hB ↦ by
            simp [Finset.sum_ite_mem, (Finset.mem_powersetCard.mp hB).2]
      _ = ((m.choose τ : ℕ) : ℝ) * (τ : ℝ) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hm_pos.ne']; linarith

private lemma integral_minibatchMeasure_eq {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [CompleteSpace F'] {m τ : ℕ} (hτ : τ ≤ m) (f : Finset (Fin m) → F') :
    ∫ B, f B ∂(minibatchMeasure m τ) =
      ((m.choose τ : ℕ) : ℝ)⁻¹ • ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard τ, f B := by
  let s := (Finset.univ : Finset (Fin m)).powersetCard τ
  have hs_ne : s.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hτ)
  have hint : ∀ B ∈ s, Integrable f (((s.card : ℝ≥0∞)⁻¹) • Measure.dirac B) := fun B _ ↦
    (integrable_dirac (by simp)).smul_measure (by simp [hs_ne.card_ne_zero])
  rw [minibatchMeasure_def, Measure.uniformOfFinset, integral_finsetSum_measure hint]
  simp [s, Finset.smul_sum]

/-- Unit expectation `E[v_i^Q] = 1` of the two-level indicator sampling weight for `0 < S` and
`1 ≤ τ ≤ m`. -/
theorem integral_samplingWeight_eq_one {S m τ : ℕ} (hS : 0 < S) (hτ1 : 1 ≤ τ) (hτm : τ ≤ m)
    (i : Fin S × Fin m) :
    ∫ z, samplingWeight S m τ z i ∂(subsamplingMeasure fun _ : Fin S ↦ minibatchMeasure m τ) =
      1 := by
  have : IsProbabilityMeasure (minibatchMeasure m τ) := isProbabilityMeasure_minibatchMeasure hτm
  rw [integral_subsamplingMeasure _ fun _ ↦ Integrable.of_finite]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le hτ1 hτm)
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ1
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hchoose_pos : (0 : ℝ) < (m.choose τ : ℕ) := Nat.cast_pos.mpr (Nat.choose_pos hτm)
  have hdom (r : Fin S) : ∫ B, samplingWeight S m τ ⟨r, B⟩ i ∂(minibatchMeasure m τ) =
      if r = i.1 then (S : ℝ) else 0 := by
    rw [integral_minibatchMeasure_eq hτm]
    by_cases hr : r = i.1
    · subst hr; simp only [↓reduceIte, samplingWeight_def, true_and, smul_eq_mul]
      rw [show ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard τ,
            (if i.2 ∈ B then ((S * m : ℕ) : ℝ) / (τ : ℝ) else 0) =
          (((S * m : ℕ) : ℝ) / (τ : ℝ)) * ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard τ,
            (if i.2 ∈ B then (1 : ℝ) else 0) from by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ ↦ ?_; split_ifs <;> simp,
        sum_powersetCard_indicator_eq m τ i.2, Nat.cast_mul]
      field_simp [hchoose_pos.ne', hm_pos.ne', hτ_pos.ne']
    · simp only [hr, ↓reduceIte, samplingWeight_def, false_and, Finset.sum_const_zero, smul_zero]
  simp [hdom, smul_eq_mul, inv_mul_cancel₀ hS_pos.ne']

/-- Finite second moment `E[(v_i^Q)^2] = n / τ` (`n = S * m`) and square-integrability of the
two-level indicator sampling weight. -/
theorem integral_samplingWeight_sq_eq {S m τ : ℕ} (hS : 0 < S) (hτ1 : 1 ≤ τ) (hτm : τ ≤ m)
    (i : Fin S × Fin m) : Integrable (fun z ↦ (samplingWeight S m τ z i) ^ 2)
        (subsamplingMeasure fun _ : Fin S ↦ minibatchMeasure m τ) ∧
      ∫ z, (samplingWeight S m τ z i) ^ 2
          ∂(subsamplingMeasure fun _ : Fin S ↦ minibatchMeasure m τ) =
        ((S * m : ℕ) : ℝ) / (τ : ℝ) := by
  have : IsProbabilityMeasure (minibatchMeasure m τ) := isProbabilityMeasure_minibatchMeasure hτm
  refine ⟨(integrable_subsamplingMeasure_iff hS _ _).mpr fun _ ↦ Integrable.of_finite, ?_⟩
  rw [show (fun z ↦ (samplingWeight S m τ z i) ^ 2) =
      fun z ↦ (((S * m : ℕ) : ℝ) / (τ : ℝ)) * samplingWeight S m τ z i from by
    ext z; rw [samplingWeight_def]; split_ifs <;> simp [sq], integral_const_mul,
    integral_samplingWeight_eq_one hS hτ1 hτm i, mul_one]

/-- Unbiasedness of the equal-domain-size (`n = S * m`) two-level indicator stochastic gradient
`(1 / n) • ∑ i, v_i^Q • sampleGrad i θ`. -/
theorem minibatch_indicator_grad_unbiased {S m τ : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hS : 0 < S) (hτ1 : 1 ≤ τ) (hτm : τ ≤ m) (sampleGrad : Fin S × Fin m → E → E) (θ : E) :
    ∫ z, ((S * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin S × Fin m, samplingWeight S m τ z i • sampleGrad i θ
        ∂(subsamplingMeasure fun _ : Fin S ↦ minibatchMeasure m τ) =
      ((S * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin S × Fin m, sampleGrad i θ := by
  have : IsProbabilityMeasure (minibatchMeasure m τ) := isProbabilityMeasure_minibatchMeasure hτm
  rw [integral_smul, integral_finsetSum _ fun i _ ↦
    (integrable_subsamplingMeasure_iff hS _ _).mpr fun _ ↦ Integrable.of_finite]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_const, integral_samplingWeight_eq_one hS hτ1 hτm i, one_smul]

end IndicatorSampling

/-! ### Batch `L`-smoothness and the Expected Residual condition -/

section SmoothnessAndER

variable {S : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ℬ : Fin S → Type*}

/-- Batch `L`-smoothness: every minibatch loss `batchLoss r b` has `L`-Lipschitz gradient
`batchGrad r b`. -/
def BatchLSmooth (batchLoss : ∀ r, ℬ r → E → ℝ) (batchGrad : ∀ r, ℬ r → E → E) (L : ℝ) : Prop :=
  ∀ r b, TauCeti.HasLipschitzGrad L (batchLoss r b) (batchGrad r b)
/-- Defining equation for `BatchLSmooth`. -/
theorem batchLSmooth_def (batchLoss : ∀ r, ℬ r → E → ℝ) (batchGrad : ∀ r, ℬ r → E → E) (L : ℝ) :
    BatchLSmooth batchLoss batchGrad L =
      ∀ r b, TauCeti.HasLipschitzGrad L (batchLoss r b) (batchGrad r b) := by rfl
/-- Characterization of `BatchLSmooth`. -/
@[simp] theorem batchLSmooth_iff {batchLoss : ∀ r, ℬ r → E → ℝ} {batchGrad : ∀ r, ℬ r → E → E}
    {L : ℝ} : BatchLSmooth batchLoss batchGrad L ↔
      ∀ r b, TauCeti.HasLipschitzGrad L (batchLoss r b) (batchGrad r b) := by rfl

variable [∀ r, MeasurableSpace (ℬ r)]

private lemma nonempty_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : Nonempty α := by
  by_contra h; have h1 : μ Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h), measure_empty] at h1; exact zero_ne_one h1

/-- Expected domain loss `domLoss Q batchLoss r` inherits `L`-smoothness with gradient
`domGrad Q batchGrad r` from `BatchLSmooth`. -/
theorem BatchLSmooth.domLoss [CompleteSpace E] (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] {batchLoss : ∀ r, ℬ r → E → ℝ}
    {batchGrad : ∀ r, ℬ r → E → E} {L : ℝ} (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (hIntLoss : ∀ r θ, Integrable (fun b ↦ batchLoss r b θ) (Q r))
    (hIntGrad : ∀ r θ, Integrable (fun b ↦ batchGrad r b θ) (Q r)) (r : Fin S) :
    TauCeti.HasLipschitzGrad L
      (Papers.arxiv_2503_23430.domLoss Q batchLoss r) (domGrad Q batchGrad r) := by
  obtain ⟨b₀⟩ := nonempty_of_isProbabilityMeasure (Q r)
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨(hsmooth r b₀).nonneg, fun θ ↦ ?_, fun θ θ' ↦ ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
    have hL1 : (0 : ℝ) < L + 1 := by linarith [(hsmooth r b₀).nonneg]
    refine Metric.eventually_nhds_iff.mpr
      ⟨2 * c / (L + 1), div_pos (mul_pos two_pos hc) hL1, fun h hh ↦ ?_⟩
    rw [dist_zero_right] at hh
    have hIntInner : Integrable (fun b ↦ ⟪batchGrad r b θ, h⟫) (Q r) := by
      simpa [innerSL_apply_apply ℝ, real_inner_comm] using
        (innerSL ℝ h).integrable_comp (hIntGrad r θ)
    have hinnerEq : innerSL ℝ (domGrad Q batchGrad r θ) h = ∫ b, ⟪batchGrad r b θ, h⟫ ∂(Q r) := by
      simpa [domGrad_apply, innerSL_apply_apply ℝ, real_inner_comm] using
        ((innerSL ℝ h).integral_comp_comm (hIntGrad r θ)).symm
    have h12 : Integrable (fun b ↦ batchLoss r b (θ + h) - batchLoss r b θ) (Q r) :=
      (hIntLoss r (θ + h)).sub (hIntLoss r θ)
    have hpt (b : ℬ r) : ‖batchLoss r b (θ + h) - batchLoss r b θ - ⟪batchGrad r b θ, h⟫‖ ≤
        L / 2 * ‖h‖ ^ 2 := by
      rw [Real.norm_eq_abs]
      simpa only [add_sub_cancel_left] using (hsmooth r b).abs_sub_sub_inner_le θ (θ + h)
    have hbound : ‖Papers.arxiv_2503_23430.domLoss Q batchLoss r (θ + h) -
        Papers.arxiv_2503_23430.domLoss Q batchLoss r θ -
        innerSL ℝ (domGrad Q batchGrad r θ) h‖ ≤ L / 2 * ‖h‖ ^ 2 := by
      rw [domLoss_apply, domLoss_apply, hinnerEq,
        ← integral_sub (hIntLoss r (θ + h)) (hIntLoss r θ), ← integral_sub h12 hIntInner]
      exact (norm_integral_le_integral_norm _).trans ((integral_mono (h12.sub hIntInner).norm
        (integrable_const _) hpt).trans_eq (by simp))
    have hmul := mul_le_mul_of_nonneg_left hh.le (by positivity : (0 : ℝ) ≤ (L + 1) / 2)
    have heq : (L + 1) / 2 * (2 * c / (L + 1)) = c := by field_simp [hL1.ne']
    exact hbound.trans (by nlinarith [norm_nonneg h])
  · rw [domGrad_apply, domGrad_apply, ← integral_sub (hIntGrad r θ) (hIntGrad r θ')]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono ((hIntGrad r θ).sub (hIntGrad r θ')).norm (integrable_const _)
        fun b ↦ (hsmooth r b).lipschitz θ θ').trans_eq (by simp))

/-- Total expected source loss `totalDomLoss Q batchLoss` inherits `L`-smoothness with gradient
`totalDomGrad Q batchGrad` from `BatchLSmooth` when `0 < S`. -/
theorem BatchLSmooth.totalDomLoss [CompleteSpace E] (hS : 0 < S) (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] {batchLoss : ∀ r, ℬ r → E → ℝ}
    {batchGrad : ∀ r, ℬ r → E → E} {L : ℝ} (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (hIntLoss : ∀ r θ, Integrable (fun b ↦ batchLoss r b θ) (Q r))
    (hIntGrad : ∀ r θ, Integrable (fun b ↦ batchGrad r b θ) (Q r)) :
    TauCeti.HasLipschitzGrad L
      (Papers.arxiv_2503_23430.totalDomLoss Q batchLoss) (totalDomGrad Q batchGrad) := by
  have hdom := hsmooth.domLoss Q hIntLoss hIntGrad
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨(hdom ⟨0, hS⟩).nonneg, fun θ ↦ ?_, fun θ θ' ↦ ?_⟩
  · have hsum : HasFDerivAt
        (fun x ↦ ∑ r : Fin S, Papers.arxiv_2503_23430.domLoss Q batchLoss r x)
        (∑ r : Fin S, innerSL ℝ (domGrad Q batchGrad r θ)) θ :=
      HasFDerivAt.fun_sum fun r _ ↦ (hdom r).hasFDerivAt θ
    have heq : (fun x ↦ (S : ℝ)⁻¹ * ∑ r : Fin S,
        Papers.arxiv_2503_23430.domLoss Q batchLoss r x) =
        Papers.arxiv_2503_23430.totalDomLoss Q batchLoss := by ext x; rw [totalDomLoss_apply]
    have hscaled : HasFDerivAt (Papers.arxiv_2503_23430.totalDomLoss Q batchLoss)
        ((S : ℝ)⁻¹ • ∑ r : Fin S, innerSL ℝ (domGrad Q batchGrad r θ)) θ := by
      simpa only [heq] using hsum.const_mul (S : ℝ)⁻¹
    exact hscaled.congr_fderiv
      (by ext v; simp [totalDomGrad_apply, innerSL_apply_apply ℝ, Finset.mul_sum])
  · have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
    rw [totalDomGrad_apply, totalDomGrad_apply, ← smul_sub, ← Finset.sum_sub_distrib,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hSpos.le)]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦
      (hdom r).lipschitz θ θ')) (inv_nonneg.mpr hSpos.le)).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hSpos.ne']

/-- Expected Residual condition for `subsamplingMeasure Q` at a global minimizer `θ_star` with
nonnegative constants `M₁, M₂, M₃`. -/
def ExpectedResidual (Q : ∀ r, Measure (ℬ r)) (batchLoss : ∀ r, ℬ r → E → ℝ)
    (batchGrad : ∀ r, ℬ r → E → E) (θ_star : E) (M₁ M₂ M₃ : ℝ) : Prop :=
  0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧ IsMinOn (totalDomLoss Q batchLoss) Set.univ θ_star ∧
    ∀ θ : E, ∫ z, ‖batchGrad z.1 z.2 θ‖ ^ 2 ∂(subsamplingMeasure Q) ≤
      2 * M₁ * (totalDomLoss Q batchLoss θ - totalDomLoss Q batchLoss θ_star) +
        M₂ * ‖totalDomGrad Q batchGrad θ‖ ^ 2 + M₃
/-- Defining equation for `ExpectedResidual`. -/
theorem expectedResidual_def (Q : ∀ r, Measure (ℬ r)) (batchLoss : ∀ r, ℬ r → E → ℝ)
    (batchGrad : ∀ r, ℬ r → E → E) (θ_star : E) (M₁ M₂ M₃ : ℝ) :
    ExpectedResidual Q batchLoss batchGrad θ_star M₁ M₂ M₃ =
      (0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧ IsMinOn (totalDomLoss Q batchLoss) Set.univ θ_star ∧
        ∀ θ : E, ∫ z, ‖batchGrad z.1 z.2 θ‖ ^ 2 ∂(subsamplingMeasure Q) ≤
          2 * M₁ * (totalDomLoss Q batchLoss θ - totalDomLoss Q batchLoss θ_star) +
            M₂ * ‖totalDomGrad Q batchGrad θ‖ ^ 2 + M₃) := by rfl
/-- Characterization of `ExpectedResidual`. -/
@[simp] theorem expectedResidual_iff {Q : ∀ r, Measure (ℬ r)} {batchLoss : ∀ r, ℬ r → E → ℝ}
    {batchGrad : ∀ r, ℬ r → E → E} {θ_star : E} {M₁ M₂ M₃ : ℝ} :
    ExpectedResidual Q batchLoss batchGrad θ_star M₁ M₂ M₃ ↔
      0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧ IsMinOn (totalDomLoss Q batchLoss) Set.univ θ_star ∧
        ∀ θ : E, ∫ z, ‖batchGrad z.1 z.2 θ‖ ^ 2 ∂(subsamplingMeasure Q) ≤
          2 * M₁ * (totalDomLoss Q batchLoss θ - totalDomLoss Q batchLoss θ_star) +
            M₂ * ‖totalDomGrad Q batchGrad θ‖ ^ 2 + M₃ := by rfl

/-- Under `ExpectedResidual`, the second-moment bound transfers to every step coordinate
`j : Fin S` sampled from `stepMeasure Q`. -/
theorem ExpectedResidual.stepSample_bound [MeasurableSpace (Equiv.Perm (Fin S))]
    [MeasurableSingletonClass (Equiv.Perm (Fin S))] {Q : ∀ r, Measure (ℬ r)}
    [∀ r, IsProbabilityMeasure (Q r)] {batchLoss : ∀ r, ℬ r → E → ℝ}
    {batchGrad : ∀ r, ℬ r → E → E} {θ_star : E} {M₁ M₂ M₃ : ℝ}
    (her : ExpectedResidual Q batchLoss batchGrad θ_star M₁ M₂ M₃) (j : Fin S) (θ : E)
    (hIntSq : ∀ r : Fin S, Integrable (fun b ↦ ‖batchGrad r b θ‖ ^ 2) (Q r)) :
    ∫ p, ‖batchGrad (p.1 j) (p.2 (p.1 j)) θ‖ ^ 2 ∂(stepMeasure Q) ≤
      2 * M₁ * (totalDomLoss Q batchLoss θ - totalDomLoss Q batchLoss θ_star) +
        M₂ * ‖totalDomGrad Q batchGrad θ‖ ^ 2 + M₃ := by
  rw [(integral_stepSample_coord_eq_subsampling Q j
    (F := fun z ↦ ‖batchGrad z.1 z.2 θ‖ ^ 2) hIntSq).1]
  exact her.2.2.2.2 θ

/-- Repaired smoothness-to-Expected-Residual implication: batch `L`-smoothness (`0 < L`, `0 < S`)
and an integrable component lower bound `∀ r b θ, fInf r b ≤ batchLoss r b θ` imply
`ExpectedResidual` with `M₁ = L`, `M₂ = 0`, and
`M₃ = 2 * L * (totalDomLoss Q batchLoss θ_star - (S : ℝ)⁻¹ * ∑ r, ∫ b, fInf r b ∂(Q r))`. -/
theorem expectedResidual_of_batchLSmooth_boundedBelow (hS : 0 < S) (Q : ∀ r, Measure (ℬ r))
    {batchLoss : ∀ r, ℬ r → E → ℝ} {batchGrad : ∀ r, ℬ r → E → E} {L : ℝ} (hL : 0 < L)
    (hsmooth : BatchLSmooth batchLoss batchGrad L) {θ_star : E}
    (hmin : IsMinOn (totalDomLoss Q batchLoss) Set.univ θ_star)
    (fInf : ∀ r, ℬ r → ℝ) (hfInf : ∀ r b θ, fInf r b ≤ batchLoss r b θ)
    (hIntInf : ∀ r : Fin S, Integrable (fInf r) (Q r))
    (hIntLoss : ∀ r θ, Integrable (fun b ↦ batchLoss r b θ) (Q r))
    (hIntGradSq : ∀ r θ, Integrable (fun b ↦ ‖batchGrad r b θ‖ ^ 2) (Q r)) :
    ExpectedResidual Q batchLoss batchGrad θ_star L 0
      (2 * L *
        (totalDomLoss Q batchLoss θ_star - (S : ℝ)⁻¹ * ∑ r : Fin S, ∫ b, fInf r b ∂(Q r))) := by
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hM3 : 0 ≤ 2 * L *
      (totalDomLoss Q batchLoss θ_star - (S : ℝ)⁻¹ * ∑ r : Fin S, ∫ b, fInf r b ∂(Q r)) :=
    mul_nonneg (mul_pos two_pos hL).le (sub_nonneg.mpr (by
      rw [totalDomLoss_apply]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦
        integral_mono (hIntInf r) (hIntLoss r θ_star) fun b ↦ hfInf r b θ_star)
        (inv_nonneg.mpr hSpos.le)))
  refine ⟨hL.le, le_rfl, hM3, hmin, fun θ ↦ ?_⟩
  have hdomSq (r : Fin S) : ∫ b, ‖batchGrad r b θ‖ ^ 2 ∂(Q r) ≤
      2 * L * (domLoss Q batchLoss r θ - ∫ b, fInf r b ∂(Q r)) := by
    have hdiff : Integrable (fun b ↦ batchLoss r b θ - fInf r b) (Q r) :=
      (hIntLoss r θ).sub (hIntInf r)
    exact (integral_mono (hIntGradSq r θ) (hdiff.const_mul (2 * L)) fun b ↦
      TauCeti.norm_sq_le_two_mul_sub_of_quad_upper_bound hL
        (fun y ↦ (hsmooth r b).apply_le_add_inner_add_div_norm_sq θ y) (hfInf r b)).trans_eq
      (by rw [integral_const_mul, integral_sub (hIntLoss r θ) (hIntInf r), domLoss_apply])
  rw [integral_subsamplingMeasure Q (F := fun z ↦ ‖batchGrad z.1 z.2 θ‖ ^ 2)
    (fun r ↦ hIntGradSq r θ), smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hdomSq r)
    (inv_nonneg.mpr hSpos.le)).trans_eq ?_
  rw [totalDomLoss_apply, ← Finset.mul_sum, Finset.sum_sub_distrib]; ring

end SmoothnessAndER

/-! ### Intended-domain non-vacuity and counterexample witnesses -/

section Witnesses

/-- Intended-domain non-vacuity witness: `S = 2` domains of equal size `m = 2` with minibatch
size `τ = 1` and distinct quadratic sample losses `(θ - c) ^ 2 / 2`, simultaneously satisfying
`BatchLSmooth`, `BatchLSmooth.totalDomLoss`, and `ExpectedResidual`. -/
theorem exists_subsamplingER_witness :
    ∃ (θ_star M₃ : ℝ),
      let Q : Fin 2 → Measure (Finset (Fin 2)) := fun _ ↦ minibatchMeasure 2 1
      let sampleLoss : Fin 2 → Fin 2 → ℝ → ℝ :=
        fun r k θ ↦ (θ - (if r = 0 then (k : ℝ) else -(k : ℝ))) ^ 2 / 2
      let sampleGrad : Fin 2 → Fin 2 → ℝ → ℝ :=
        fun r k θ ↦ θ - (if r = 0 then (k : ℝ) else -(k : ℝ))
      let batchLoss : (r : Fin 2) → Finset (Fin 2) → ℝ → ℝ :=
        fun r B θ ↦ ∑ k ∈ B, sampleLoss r k θ
      let batchGrad : (r : Fin 2) → Finset (Fin 2) → ℝ → ℝ :=
        fun r B θ ↦ ∑ k ∈ B, sampleGrad r k θ
      BatchLSmooth batchLoss batchGrad 2 ∧
        TauCeti.HasLipschitzGrad 2 (totalDomLoss Q batchLoss) (totalDomGrad Q batchGrad) ∧
        ExpectedResidual Q batchLoss batchGrad θ_star 2 0 M₃ := by
  let Q : Fin 2 → Measure (Finset (Fin 2)) := fun _ ↦ minibatchMeasure 2 1
  have : IsProbabilityMeasure (minibatchMeasure 2 1) :=
    isProbabilityMeasure_minibatchMeasure (by decide)
  let sL : Fin 2 → Fin 2 → ℝ → ℝ :=
    fun r k θ ↦ (θ - (if r = 0 then (k : ℝ) else -(k : ℝ))) ^ 2 / 2
  let sG : Fin 2 → Fin 2 → ℝ → ℝ := fun r k θ ↦ θ - (if r = 0 then (k : ℝ) else -(k : ℝ))
  let bL : (r : Fin 2) → Finset (Fin 2) → ℝ → ℝ := fun r B θ ↦ ∑ k ∈ B, sL r k θ
  let bG : (r : Fin 2) → Finset (Fin 2) → ℝ → ℝ := fun r B θ ↦ ∑ k ∈ B, sG r k θ
  have hsmooth : BatchLSmooth bL bG 2 := fun r B ↦ by
    rw [TauCeti.hasLipschitzGrad_iff]; refine ⟨by norm_num, fun θ ↦ ?_, fun θ θ' ↦ ?_⟩
    · have hder (k : Fin 2) : HasFDerivAt (sL r k) (innerSL ℝ (sG r k θ)) θ :=
        (by simpa [sG] using (((hasDerivAt_id θ).sub_const _).pow 2).div_const 2 :
          HasDerivAt (sL r k) (sG r k θ) θ).hasFDerivAt.congr_fderiv
            (by ext; simp [innerSL_apply_apply ℝ])
      exact (HasFDerivAt.fun_sum fun k _ ↦ hder k).congr_fderiv
        (by ext; simp [bG, innerSL_apply_apply ℝ])
    · rw [show bG r B θ - bG r B θ' = (B.card : ℝ) * (θ - θ') from by
        simp only [bG, sG, ← Finset.sum_sub_distrib, sub_sub_sub_cancel_right, Finset.sum_const,
          nsmul_eq_mul], Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_le_univ B).trans (by simp)) (abs_nonneg _)
  have hIntL : ∀ r θ, Integrable (fun B ↦ bL r B θ) (Q r) := fun _ _ ↦ Integrable.of_finite
  have hIntG : ∀ r θ, Integrable (fun B ↦ bG r B θ) (Q r) := fun _ _ ↦ Integrable.of_finite
  have hpc : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
  have hdisj : ({0} : Finset (Fin 2)) ∉ ({{1}} : Finset (Finset (Fin 2))) := by decide
  have htotEq (θ : ℝ) : totalDomLoss Q bL θ = θ ^ 2 / 2 + 1 / 4 := by
    rw [totalDomLoss_apply, Fin.sum_univ_two]; simp only [domLoss_apply, Q]
    rw [integral_minibatchMeasure_eq (by decide), integral_minibatchMeasure_eq (by decide), hpc]
    simp only [Nat.choose_one_right, Nat.cast_ofNat, Finset.sum_insert hdisj, Finset.sum_singleton]
    simp [bL, sL]; ring
  have hmin : IsMinOn (totalDomLoss Q bL) Set.univ (0 : ℝ) := fun θ _ ↦ by
    change totalDomLoss Q bL 0 ≤ totalDomLoss Q bL θ; rw [htotEq, htotEq]; linarith [sq_nonneg θ]
  exact ⟨0, _, hsmooth, hsmooth.totalDomLoss (by decide : 0 < 2) Q hIntL hIntG,
    expectedResidual_of_batchLSmooth_boundedBelow (by decide : 0 < 2) Q (by norm_num) hsmooth
      hmin (fun _ _ ↦ 0) (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _)
        two_pos.le) (fun _ ↦ Integrable.of_finite) hIntL (fun _ _ ↦ Integrable.of_finite)⟩

/-- Counterexample showing component lower-boundedness is necessary for `BatchLSmooth` to imply
`ExpectedResidual`: with `f₀(θ) = θ ^ 2 / 2` and `f₁(θ) = -θ ^ 2 / 2`, both components are
`1`-smooth and `totalDomLoss ≡ 0` is minimized at `0`, yet `ExpectedResidual` fails. -/
theorem not_expectedResidual_signed_quad :
    let Q : Fin 2 → Measure Unit := fun _ ↦ Measure.dirac ()
    let batchLoss : (r : Fin 2) → Unit → ℝ → ℝ :=
      fun r _ θ ↦ if r = 0 then θ ^ 2 / 2 else -(θ ^ 2 / 2)
    let batchGrad : (r : Fin 2) → Unit → ℝ → ℝ := fun r _ θ ↦ if r = 0 then θ else -θ
    BatchLSmooth batchLoss batchGrad 1 ∧
      IsMinOn (totalDomLoss Q batchLoss) Set.univ 0 ∧
      ¬ ∃ M₁ M₂ M₃ : ℝ, ExpectedResidual Q batchLoss batchGrad 0 M₁ M₂ M₃ := by
  let Q : Fin 2 → Measure Unit := fun _ ↦ Measure.dirac ()
  let bL : (r : Fin 2) → Unit → ℝ → ℝ := fun r _ θ ↦ if r = 0 then θ ^ 2 / 2 else -(θ ^ 2 / 2)
  let bG : (r : Fin 2) → Unit → ℝ → ℝ := fun r _ θ ↦ if r = 0 then θ else -θ
  have hsmooth : BatchLSmooth bL bG 1 := fun r _ ↦ by
    match r with
    | ⟨0, _⟩ =>
      rw [show bL ⟨0, by decide⟩ () = fun x : ℝ ↦ ‖x‖ ^ 2 / 2 from by ext x; simp [bL],
        show bG ⟨0, by decide⟩ () = id from rfl]
      exact TauCeti.hasLipschitzGrad_half_norm_sq
    | ⟨1, _⟩ =>
      rw [show bL ⟨1, by decide⟩ () = -(fun x : ℝ ↦ ‖x‖ ^ 2 / 2) from by ext x; simp [bL],
        show bG ⟨1, by decide⟩ () = -id from rfl]
      exact (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)).neg
  have htot (θ : ℝ) : totalDomLoss Q bL θ = 0 := by
    simp [totalDomLoss_apply, Fin.sum_univ_two, Q, bL]
  refine ⟨hsmooth, fun θ _ ↦ by change totalDomLoss Q bL 0 ≤ totalDomLoss Q bL θ; rw [htot, htot],
    ?_⟩
  rintro ⟨M₁, M₂, M₃, hER⟩
  let θ : ℝ := M₃ + 1
  have hbound := hER.2.2.2.2 θ
  rw [integral_subsamplingMeasure Q (fun _ ↦ Integrable.of_finite), Fin.sum_univ_two, htot θ,
    htot 0, show totalDomGrad Q bG θ = 0 from by
      simp [totalDomGrad_apply, Fin.sum_univ_two, Q, bG]] at hbound
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  simp only [Q, integral_dirac, ↓reduceIte, h10, norm_neg, Real.norm_eq_abs, sq_abs,
    smul_eq_mul, sub_self, mul_zero, norm_zero, zero_pow two_ne_zero] at hbound
  have hM3 : 0 ≤ M₃ := hER.2.2.1
  nlinarith [show (M₃ + 1) ^ 2 ≤ M₃ by
    have : (2 : ℝ)⁻¹ * (θ ^ 2 + θ ^ 2) = (M₃ + 1) ^ 2 := by dsimp [θ]; ring
    linarith]

end Witnesses

end Papers.arxiv_2503_23430

end
