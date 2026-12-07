module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hanyang Peng, Shuang Qin, Yue Yu, Fangqing Jiang, Hui Wang, and Zhouchen Lin, "Simple Convergence
Proof of Adam From a Sign-like Descent Perspective", arXiv:2507.05966 (v1),
https://arxiv.org/abs/2507.05966. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2507_05966.Defs
public import Papers.arxiv_2507_05966.StochasticTrajectories

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Papers.arxiv_2507_05966.DeterministicLemmas

/-!
# Counterexamples for Expected Condition 1 and Effective Noise $\hat{\sigma}$ (`arXiv:2507.05966v1`)

Concrete, compiling counterexamples on `EuclideanSpace ℝ (Fin 1)` and finite product probability
spaces demonstrating why Condition 1 in expectation (`HasExpectedGradNormRatioBound`) is not implied
by pathwise Condition 1 in Appendix B.3, and why the `σ₁` factor in `effectiveNoise σ₀ σ₁ p` is
mathematically required in Section 3 (`README.md#formalization-notes` §§2–3):

1. **`not_hasExpectedGradNormRatioBound_of_pathwise`** (`README.md#formalization-notes` §2):
   Directly refutes Appendix B.3, Eq. (48) step `(x)` (lines 943–944,
   `HasPathwiseGradNormRatioBound → HasExpectedGradNormRatioBound`) on a `T = 4` stochastic Adam
   trajectory with `C₀ = 3/2` (`1 ≤ C₀ < √T = 2`), `σ₀ = 100`, `σ₁ = 1/1000`, `p = 2` (noiseless for
   all `t ≥ 1`, noisy only at deterministic `x₀`), satisfying conditional and unconditional bounded
   and `p`-affine variance (`HasConditionalBoundedVariance`, `HasConditionalPAffineVariance`,
   `HasBoundedVariance`, `HasPAffineVariance`): `HasPathwiseGradNormRatioBound (3/2) 4` holds while
   `HasExpectedGradNormRatioBound (3/2) 4` fails.
2. **`not_momentum_error_avg_le_of_pathwise_condition1`** (`README.md#formalization-notes` §2):
   Under unconditional $p$-affine variance (`HasPAffineVariance`) and literal Section 2.3 pathwise
   Condition 1 (`HasPathwiseGradNormRatioBound`) with `1 ≤ C₀ < √T` (`C₀ = 3/2`, `T = 4`), both
   Lean's `momentum_error_avg_le` bound (with `cfg.beta1`) and the literal Appendix B.3 Eq. (50)
   bound (line 970, without `cfg.beta1`) fail on a `4`-step stochastic trajectory on
   `EuclideanSpace ℝ (Fin 1)` (`LHS ≥ 10000 > 2625 ≥ RHS`), showing that conditional Assumption C.3
   (`HasConditionalPAffineVariance`) is genuinely required when proving Eq. (50) under pathwise
   Condition 1.
3. **`not_adam_convergence_general_paperEffectiveNoise`** (`README.md#formalization-notes` §3):
   Theorem 3.1 (line 441), Corollary 3.3 (line 475), and Section 4 Proof Sketch (line 580) write
   `σ₀ + √((2 - p) / 2)` (`paperEffectiveNoise σ₀ p`), omitting `σ₁` from
   `effectiveNoise σ₀ σ₁ p = σ₀ + √((2 - p) / 2) * σ₁` (which is retained in Eq. (17) line 564,
   Eq. (50) line 970, and Eq. (51) line 981). On a `T = 16` stochastic trajectory with `p = 0`,
   `σ₀ = 1/1000`, `σ₁ = 64 * 40000`, and `C₀ = 3` (`1 ≤ C₀ < √T = 4`), all hypotheses of Theorem 3.1
   hold—including conditional `p`-affine variance and both pathwise and expected Condition 1—while
   the LHS strictly exceeds the RHS evaluated at `paperEffectiveNoise (1/1000) 0 = 1001/1000`.

## Main declarations

- `Papers.arxiv_2507_05966.not_hasExpectedGradNormRatioBound_of_pathwise`
- `Papers.arxiv_2507_05966.not_momentum_error_avg_le_of_pathwise_condition1`
- `Papers.arxiv_2507_05966.not_adam_convergence_general_paperEffectiveNoise`

## Source correspondence

Anchored to `Adam_simple_proof.tex` (`arXiv:2507.05966v1`):
- **Section 2.3, Condition 1 & Appendix B.3, Eq. (48), Eq. (50) (lines 342, 943–945, 970)**:
  `not_hasExpectedGradNormRatioBound_of_pathwise`,
  `not_momentum_error_avg_le_of_pathwise_condition1`.
- **Section 3, Theorem 3.1, Corollary 3.3 & Section 4 Proof Sketch** (lines 441, 475, and 580):
  `not_adam_convergence_general_paperEffectiveNoise`.

## Formalization Notes

See `README.md#formalization-notes` (Items 2 and 3).
-/

public section

open Optimization Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2507_05966

/-! ### Shared shifted-product-noise infrastructure on `EuclideanSpace ℝ (Fin 1)` -/

section SharedInfrastructure

private noncomputable def nccVec (c : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ c)

@[simp]
private lemma nccVec_apply (c : ℝ) (i : Fin 1) : (nccVec c).ofLp i = c := rfl

private lemma norm_nccVec (c : ℝ) : ‖nccVec c‖ = |c| := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma norm_sq_nccVec (c : ℝ) : ‖nccVec c‖ ^ 2 = c ^ 2 := by
  rw [norm_nccVec, sq_abs]

private lemma gradient_half_norm_sq_fin1 (z : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2) z = z := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2) =
      fun y ↦ ((1 : ℝ) / 2) * inner ℝ y y := funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
  have h1 := ((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)).const_mul ((1 : ℝ) / 2)
  have hclm : ((1 : ℝ) / 2) • (fderivInnerCLM ℝ (id z, id z) ∘L
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) z := by
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      id_eq, smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_comm v z]
    ring
  rw [hclm] at h1; dsimp only [id_eq] at h1; rw [← heq] at h1
  simpa [LinearIsometryEquiv.symm_apply_apply] using h1.hasGradientAt.gradient

private lemma isGeneralizedPowerSmooth_half_norm_sq_fin1 :
    IsGeneralizedPowerSmooth 1 0 0
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2) := by
  refine ⟨zero_le_one, le_refl 0, le_refl 0, zero_le_one, ?_, fun x y ↦ ?_⟩
  · have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2) =
        fun y ↦ ((1 : ℝ) / 2) * inner ℝ y y := funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
    rw [heq]; exact (differentiable_id.inner ℝ differentiable_id).const_mul _
  · rw [gradient_half_norm_sq_fin1 y, gradient_half_norm_sq_fin1 x, zero_mul, add_zero, one_mul,
      norm_sub_rev]

private lemma isGeneralizedPowerSmooth_half_norm_sq_fin1_one {L₁ : ℝ} (hL₁ : 0 ≤ L₁) :
    IsGeneralizedPowerSmooth 1 L₁ 1
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2) := by
  refine ⟨zero_le_one, hL₁, zero_le_one, le_rfl,
    isGeneralizedPowerSmooth_half_norm_sq_fin1.differentiable, fun x y ↦ ?_⟩
  have hnn : 0 ≤ L₁ * ‖gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ) / 2) * ‖z‖ ^ 2) x‖ ^
      (1 : ℝ) :=
    mul_nonneg hL₁ (Real.rpow_nonneg (norm_nonneg _) _)
  rw [gradient_half_norm_sq_fin1 x] at hnn
  rw [gradient_half_norm_sq_fin1 y, gradient_half_norm_sq_fin1 x, norm_sub_rev]
  calc ‖x - y‖ = 1 * ‖x - y‖ := (one_mul _).symm
    _ ≤ (1 + L₁ * ‖x‖ ^ (1 : ℝ)) * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hnn) (norm_nonneg _)

private noncomputable def biasedBoolMeasure (pFalse pTrue : ℝ≥0∞) : Measure Bool :=
  pFalse • Measure.dirac false + pTrue • Measure.dirac true

private lemma isProbabilityMeasure_biasedBoolMeasure {pFalse pTrue : ℝ≥0∞}
    (hsum : pFalse + pTrue = 1) : IsProbabilityMeasure (biasedBoolMeasure pFalse pTrue) where
  measure_univ := by
    simp only [biasedBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, hsum]

private lemma integral_biasedBoolMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {pFalse pTrue : ℝ≥0∞} (hfF : pFalse ≠ ⊤) (hfT : pTrue ≠ ⊤) (f : Bool → E) :
    ∫ b, f b ∂(biasedBoolMeasure pFalse pTrue) =
      pFalse.toReal • f false + pTrue.toReal • f true := by
  rw [biasedBoolMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite hfF)
      (Integrable.smul_measure Integrable.of_finite hfT),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]

private noncomputable def shiftedRaw (N : ℕ)
    (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1)) :
    ℕ → (Fin (N + 1) → Bool) → EuclideanSpace ℝ (Fin 1)
  | 0, _ => 0
  | k + 1, ω => if h : k < N then stepFn ⟨k, h⟩ (ω ⟨k + 1, by omega⟩) else 0

private lemma stronglyMeasurable_shiftedRaw (N : ℕ)
    (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1)) (m : ℕ) :
    StronglyMeasurable (shiftedRaw N stepFn m) := by
  cases m with
  | zero => exact stronglyMeasurable_const
  | succ k =>
    by_cases h : k < N
    · have hm : Measurable (shiftedRaw N stepFn (k + 1)) := by
        have heq : shiftedRaw N stepFn (k + 1) =
            stepFn ⟨k, h⟩ ∘ Function.eval ⟨k + 1, by omega⟩ := funext fun ω ↦ by
          simp [shiftedRaw, h]
        rw [heq]
        exact Measurable.of_discrete.comp (measurable_pi_apply _)
      exact hm.stronglyMeasurable
    · have heq : shiftedRaw N stepFn (k + 1) = fun _ ↦ 0 := funext fun ω ↦ by
        simp [shiftedRaw, h]
      rw [heq]; exact stronglyMeasurable_const

private noncomputable def shiftedFiltration (N : ℕ)
    (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1)) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin (N + 1) → Bool)) :=
  Filtration.natural (shiftedRaw N stepFn) (stronglyMeasurable_shiftedRaw N stepFn)

private lemma iIndepFun_shiftedRaw (N : ℕ) (μ : Fin (N + 1) → Measure Bool)
    [∀ i, IsProbabilityMeasure (μ i)] (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1)) :
    iIndepFun (shiftedRaw N stepFn) (Measure.pi μ) := by
  have hpi : iIndepFun (fun (i : Fin (N + 1)) (ω : Fin (N + 1) → Bool) ↦ ω i) (Measure.pi μ) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _; classical
  let active : ℕ → Prop := fun m ↦ 0 < m ∧ m ≤ N
  let S_act := S.filter active
  let S_const := S.filter (¬ active ·)
  have hpart : S = S_act ∪ S_const := by
    ext m; simp only [S_act, S_const, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint S_act S_const := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hconst_eq : ∀ m ∈ S_const, shiftedRaw N stepFn m ⁻¹' sets m =
      if (0 : EuclideanSpace ℝ (Fin 1)) ∈ sets m then Set.univ else ∅ := fun m hm ↦ by
    have hm_not : ¬ (0 < m ∧ m ≤ N) := (Finset.mem_filter.mp hm).2
    cases m with
    | zero => ext ω; simp [shiftedRaw]
    | succ k =>
      have hk : ¬ k < N := by omega
      ext ω; simp [shiftedRaw, hk]
  by_cases hzero : ∃ m ∈ S_const, (0 : EuclideanSpace ℝ (Fin 1)) ∉ sets m
  · obtain ⟨m₀, hm₀, hnot⟩ := hzero
    have hm₀S : m₀ ∈ S := Finset.mem_of_mem_filter m₀ hm₀
    have hempty : ⋂ m ∈ S, shiftedRaw N stepFn m ⁻¹' sets m = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; intro ω hω
      have hωm := (Set.mem_iInter₂.mp hω) m₀ hm₀S; rw [hconst_eq m₀ hm₀] at hωm; simp [hnot] at hωm
    rw [hempty, measure_empty, Finset.prod_eq_zero hm₀S (by rw [hconst_eq m₀ hm₀]; simp [hnot])]
  · push Not at hzero
    have huniv : ∀ m ∈ S_const, shiftedRaw N stepFn m ⁻¹' sets m = Set.univ := fun m hm ↦ by
      rw [hconst_eq m hm]; simp [hzero m hm]
    have hinter_eq : (⋂ m ∈ S, shiftedRaw N stepFn m ⁻¹' sets m) =
        ⋂ m ∈ S_act, shiftedRaw N stepFn m ⁻¹' sets m := by
      ext ω; simp only [Set.mem_iInter]
      refine ⟨fun h m hm ↦ h m (Finset.mem_of_mem_filter m hm), fun h m hm ↦ ?_⟩
      by_cases ha : active m
      · exact h m (Finset.mem_filter.mpr ⟨hm, ha⟩)
      · rw [huniv m (Finset.mem_filter.mpr ⟨hm, ha⟩)]; trivial
    have hprod_const : ∏ m ∈ S_const, (Measure.pi μ) (shiftedRaw N stepFn m ⁻¹' sets m) = 1 :=
      Finset.prod_eq_one fun m hm ↦ by rw [huniv m hm, measure_univ]
    rw [hinter_eq, hpart, Finset.prod_union hdisj, hprod_const, mul_one]
    let emb : ℕ → Fin (N + 1) := fun m ↦ if hm : m ≤ N then ⟨m, by omega⟩ else ⟨0, by omega⟩
    have hinj : Set.InjOn emb S_act := fun a ha b hb hab ↦ by
      have ha' : a ≤ N := ((Finset.mem_filter.mp ha).2).2
      have hb' : b ≤ N := ((Finset.mem_filter.mp hb).2).2
      simpa [emb, ha', hb'] using hab
    let pullSet : ℕ → Set Bool := fun m ↦
      if hm : 0 < m ∧ m ≤ N then stepFn ⟨m - 1, by omega⟩ ⁻¹' sets m else Set.univ
    have hpre : ∀ m ∈ S_act, shiftedRaw N stepFn m ⁻¹' sets m =
        (fun ω : Fin (N + 1) → Bool ↦ ω (emb m)) ⁻¹' pullSet m := fun m hm ↦ by
      have ha : 0 < m ∧ m ≤ N := (Finset.mem_filter.mp hm).2
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.1.ne'
      ext ω; simp [shiftedRaw, show k < N by omega, emb, ha, pullSet]
    have hinter_act : (⋂ m ∈ S_act, shiftedRaw N stepFn m ⁻¹' sets m) =
        ⋂ j ∈ S_act.image emb, (fun ω : Fin (N + 1) → Bool ↦ ω j) ⁻¹'
          (⋃ (m ∈ S_act) (_ : emb m = j), pullSet m) := by
      ext ω
      simp only [Set.mem_iInter, Finset.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, Set.mem_preimage, Set.mem_iUnion, exists_prop]
      refine ⟨fun h m hm ↦ ⟨m, hm, rfl, ?_⟩, fun h m hm ↦ ?_⟩
      · change ω ∈ (fun ω' : Fin (N + 1) → Bool ↦ ω' (emb m)) ⁻¹' pullSet m
        rw [← hpre m hm]; exact h m hm
      · obtain ⟨m', hm', hemb, hmem⟩ := h m hm; have heq := hinj hm' hm hemb; subst heq
        change ω ∈ shiftedRaw N stepFn m' ⁻¹' sets m'; rw [hpre m' hm']; exact hmem
    have hset_im : ∀ m ∈ S_act,
        (⋃ (m' ∈ S_act) (_ : emb m' = emb m), pullSet m') = pullSet m := fun m hm ↦ by
      ext b; simp only [Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨m', hm', heq, hb⟩ ↦ by have := hinj hm' hm heq; subst this; exact hb,
        fun hb ↦ ⟨m, hm, rfl, hb⟩⟩
    have hpi_eq := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hpi (S_act.image emb)
      (sets := fun j ↦ ⋃ (m ∈ S_act) (_ : emb m = j), pullSet m)
      (fun _ _ ↦ MeasurableSet.of_discrete)
    rw [hinter_act, hpi_eq, Finset.prod_image hinj]
    exact Finset.prod_congr rfl fun m hm ↦ by rw [hset_im m hm, hpre m hm]

private lemma integral_eval_pi {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Fin (N + 1) → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)]
    (i : Fin (N + 1)) (φ : Bool → E) :
    ∫ ω : Fin (N + 1) → Bool, φ (ω i) ∂(Measure.pi μ) = ∫ b, φ b ∂(μ i) := by
  have hmp := MeasureTheory.measurePreserving_eval μ i
  have hev : Measurable (Function.eval i : (Fin (N + 1) → Bool) → Bool) := measurable_pi_apply i
  change ∫ ω, φ (Function.eval i ω) ∂(Measure.pi μ) = _
  rw [← MeasureTheory.integral_map hev.aemeasurable
    (by rw [hmp.map_eq]; exact Measurable.of_discrete.aestronglyMeasurable), hmp.map_eq]

private lemma integral_shiftedRaw_succ {N : ℕ} (μ : Fin (N + 1) → Measure Bool)
    [∀ i, IsProbabilityMeasure (μ i)] (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    ∫ ω, shiftedRaw N stepFn (t + 1) ω ∂(Measure.pi μ) =
      if ht : t < N then ∫ b, stepFn ⟨t, ht⟩ b ∂(μ ⟨t + 1, by omega⟩) else 0 := by
  by_cases ht : t < N
  · simp only [ht, ↓reduceDIte]
    have heq : (fun ω ↦ shiftedRaw N stepFn (t + 1) ω) =
        fun ω ↦ stepFn ⟨t, ht⟩ (ω ⟨t + 1, by omega⟩) := funext fun ω ↦ by simp [shiftedRaw, ht]
    rw [heq]; exact integral_eval_pi μ ⟨t + 1, by omega⟩ (stepFn ⟨t, ht⟩)
  · simp only [ht, ↓reduceDIte]
    have heq : shiftedRaw N stepFn (t + 1) = fun _ ↦ 0 := funext fun ω ↦ by simp [shiftedRaw, ht]
    rw [heq, integral_zero]

private lemma integral_norm_sq_shiftedRaw_succ {N : ℕ} (μ : Fin (N + 1) → Measure Bool)
    [∀ i, IsProbabilityMeasure (μ i)] (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    ∫ ω, ‖shiftedRaw N stepFn (t + 1) ω‖ ^ 2 ∂(Measure.pi μ) =
      if ht : t < N then ∫ b, ‖stepFn ⟨t, ht⟩ b‖ ^ 2 ∂(μ ⟨t + 1, by omega⟩) else 0 := by
  by_cases ht : t < N
  · simp only [ht, ↓reduceDIte]
    have heq : (fun ω ↦ ‖shiftedRaw N stepFn (t + 1) ω‖ ^ 2) =
        fun ω ↦ ‖stepFn ⟨t, ht⟩ (ω ⟨t + 1, by omega⟩)‖ ^ 2 := funext fun ω ↦ by
      simp [shiftedRaw, ht]
    rw [heq]; exact integral_eval_pi μ ⟨t + 1, by omega⟩ (fun b ↦ ‖stepFn ⟨t, ht⟩ b‖ ^ 2)
  · simp only [ht, ↓reduceDIte]
    have heq : (fun ω ↦ ‖shiftedRaw N stepFn (t + 1) ω‖ ^ 2) = fun _ ↦ 0 := funext fun ω ↦ by
      have h0 : shiftedRaw N stepFn (t + 1) ω = 0 := by simp [shiftedRaw, ht]
      rw [h0, norm_zero, zero_pow two_ne_zero]
    rw [heq, integral_zero]

private noncomputable def shiftedState (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin 1))
    (N : ℕ) (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1)) :
    ℕ → (Fin (N + 1) → Bool) → AdamState (Fin 1)
  | 0, _ => AdamState.init x₀.ofLp
  | t + 1, ω =>
      let st := shiftedState cfg x₀ N stepFn t ω
      adamUncorrectedStep cfg st (WithLp.toLp 2 st.params + shiftedRaw N stepFn (t + 1) ω)

private noncomputable def shiftedGrad (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin 1))
    (N : ℕ) (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1))
    (t : ℕ) (ω : Fin (N + 1) → Bool) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (shiftedState cfg x₀ N stepFn t ω).params + shiftedRaw N stepFn (t + 1) ω

private lemma adamStateSeq_shifted (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin 1))
    (N : ℕ) (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1))
    (t : ℕ) (ω : Fin (N + 1) → Bool) :
    adamStateSeq cfg x₀ (shiftedGrad cfg x₀ N stepFn) t ω =
      shiftedState cfg x₀ N stepFn t ω := by
  induction t with
  | zero => rfl
  | succ k ih => rw [adamStateSeq_succ, ih]; rfl

private lemma shiftedGrad_eq (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin 1))
    (N : ℕ) (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1))
    (t : ℕ) (ω : Fin (N + 1) → Bool) :
    shiftedGrad cfg x₀ N stepFn t ω =
      adamIterate cfg x₀ (shiftedGrad cfg x₀ N stepFn) t ω + shiftedRaw N stepFn (t + 1) ω := by
  rw [adamIterate_def, adamStateSeq_shifted]; rfl

private lemma stronglyMeasurable_shiftedRaw_filtration (N : ℕ)
    (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1)) (m : ℕ) :
    StronglyMeasurable[shiftedFiltration N stepFn m] (shiftedRaw N stepFn m) := by
  have hm : Measurable[shiftedFiltration N stepFn m] (shiftedRaw N stepFn m) := by
    rw [shiftedFiltration, Filtration.natural_eq_comap]
    have heval : Measurable (fun f : Set.Iic m → EuclideanSpace ℝ (Fin 1) ↦
        f ⟨m, Set.mem_Iic.mpr le_rfl⟩) := measurable_pi_apply _
    exact heval.comp (comap_measurable (fun ω (j : Set.Iic m) ↦ shiftedRaw N stepFn j.1 ω))
  exact hm.stronglyMeasurable

private lemma stronglyMeasurable_shiftedState (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin 1))
    (N : ℕ) (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1)) : ∀ t : ℕ,
    StronglyMeasurable[shiftedFiltration N stepFn t]
      (fun ω ↦ (shiftedState cfg x₀ N stepFn t ω).params 0) ∧
    StronglyMeasurable[shiftedFiltration N stepFn t]
      (fun ω ↦ (shiftedState cfg x₀ N stepFn t ω).firstMoment 0) ∧
    StronglyMeasurable[shiftedFiltration N stepFn t]
      (fun ω ↦ (shiftedState cfg x₀ N stepFn t ω).secondMoment 0) := by
  intro t; induction t with
  | zero => exact ⟨stronglyMeasurable_const, stronglyMeasurable_const, stronglyMeasurable_const⟩
  | succ k ih =>
    obtain ⟨hp, hm, hv⟩ := ih
    have hp' := hp.mono ((shiftedFiltration N stepFn).mono k.le_succ)
    have hm' := hm.mono ((shiftedFiltration N stepFn).mono k.le_succ)
    have hv' := hv.mono ((shiftedFiltration N stepFn).mono k.le_succ)
    have hξ : StronglyMeasurable[shiftedFiltration N stepFn (k + 1)]
        (fun ω ↦ (shiftedRaw N stepFn (k + 1) ω).ofLp 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp_stronglyMeasurable
        (stronglyMeasurable_shiftedRaw_filtration N stepFn (k + 1))
    have hg0 : StronglyMeasurable[shiftedFiltration N stepFn (k + 1)]
        (fun ω ↦ (shiftedState cfg x₀ N stepFn k ω).params 0 +
          (shiftedRaw N stepFn (k + 1) ω).ofLp 0) := hp'.add hξ
    have hm_next : StronglyMeasurable[shiftedFiltration N stepFn (k + 1)]
        (fun ω ↦ (shiftedState cfg x₀ N stepFn (k + 1) ω).firstMoment 0) :=
      (hm'.const_mul cfg.beta1).add (hg0.const_mul (1 - cfg.beta1))
    have hv_next : StronglyMeasurable[shiftedFiltration N stepFn (k + 1)]
        (fun ω ↦ (shiftedState cfg x₀ N stepFn (k + 1) ω).secondMoment 0) :=
      (hv'.const_mul cfg.beta2).add ((hg0.pow 2).const_mul (1 - cfg.beta2))
    have hp_next : StronglyMeasurable[shiftedFiltration N stepFn (k + 1)]
        (fun ω ↦ (shiftedState cfg x₀ N stepFn (k + 1) ω).params 0) :=
      hp'.sub ((hm_next.div ((Real.continuous_sqrt.comp_stronglyMeasurable hv_next).add_const
        cfg.eps)).const_mul cfg.lr)
    exact ⟨hp_next, hm_next, hv_next⟩

private lemma isStochasticGradient_shifted (cfg : AdamParams) (x₀ : EuclideanSpace ℝ (Fin 1))
    (N : ℕ) (μ : Fin (N + 1) → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)]
    (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1))
    (hmean : ∀ i : Fin N, ∫ b, stepFn i b ∂(μ ⟨i.1 + 1, by omega⟩) = 0) :
    let ms : MeasureSpace (Fin (N + 1) → Bool) := ⟨Measure.pi μ⟩
    @IsStochasticGradient 1 (Fin (N + 1) → Bool) ms
      (fun y ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2)
      (adamIterate cfg x₀ (shiftedGrad cfg x₀ N stepFn))
      (shiftedGrad cfg x₀ N stepFn)
      (shiftedFiltration N stepFn) := by
  let ms : MeasureSpace (Fin (N + 1) → Bool) := ⟨Measure.pi μ⟩
  let _ : MeasureSpace (Fin (N + 1) → Bool) := ms
  let _ : IsProbabilityMeasure (@volume (Fin (N + 1) → Bool) ms) := by
    change IsProbabilityMeasure (Measure.pi μ); infer_instance
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2
  have hp_lp_of : ∀ (t : ℕ) (m : MeasurableSpace (Fin (N + 1) → Bool)),
      StronglyMeasurable[m] (fun ω ↦ (shiftedState cfg x₀ N stepFn t ω).params 0) →
      StronglyMeasurable[m]
        (fun ω ↦ (WithLp.toLp 2 (shiftedState cfg x₀ N stepFn t ω).params :
          EuclideanSpace ℝ (Fin 1))) := fun t m hp0 ↦ by
    have heq : (fun ω ↦ (WithLp.toLp 2 (shiftedState cfg x₀ N stepFn t ω).params :
          EuclideanSpace ℝ (Fin 1))) =
        fun ω ↦ (shiftedState cfg x₀ N stepFn t ω).params 0 •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext ω i; fin_cases i; simp [smul_eq_mul]
    rw [heq]; exact hp0.smul_const _
  have hsg_meas : ∀ t : ℕ, StronglyMeasurable[shiftedFiltration N stepFn (t + 1)]
      (shiftedGrad cfg x₀ N stepFn t) := fun t ↦ by
    have hp := (stronglyMeasurable_shiftedState cfg x₀ N stepFn t).1.mono
      ((shiftedFiltration N stepFn).mono t.le_succ)
    exact (hp_lp_of t _ hp).add (stronglyMeasurable_shiftedRaw_filtration N stepFn (t + 1))
  refine ⟨stronglyAdapted_adamIterate cfg x₀ (shiftedGrad cfg x₀ N stepFn)
      (shiftedFiltration N stepFn) hsg_meas, hsg_meas, fun _ ↦ MemLp.of_discrete, fun t ↦ ?_⟩
  have hgx_sm : StronglyMeasurable[shiftedFiltration N stepFn t]
      (fun ω ↦ gradient F (adamIterate cfg x₀ (shiftedGrad cfg x₀ N stepFn) t ω)) := by
    have heq : (fun ω ↦ gradient F (adamIterate cfg x₀ (shiftedGrad cfg x₀ N stepFn) t ω)) =
        fun ω ↦ WithLp.toLp 2 (shiftedState cfg x₀ N stepFn t ω).params :=
      funext fun ω ↦ by rw [gradient_half_norm_sq_fin1, adamIterate_def, adamStateSeq_shifted]
    rw [heq]; exact hp_lp_of t _ (stronglyMeasurable_shiftedState cfg x₀ N stepFn t).1
  have heq_g : shiftedGrad cfg x₀ N stepFn t =
      (fun ω ↦ gradient F (adamIterate cfg x₀ (shiftedGrad cfg x₀ N stepFn) t ω)) +
        shiftedRaw N stepFn (t + 1) := by
    ext ω i; rw [Pi.add_apply, gradient_half_norm_sq_fin1, shiftedGrad_eq]
  rw [heq_g]
  refine (condExp_add (μ := Measure.pi μ) Integrable.of_finite Integrable.of_finite
    (shiftedFiltration N stepFn t)).trans ?_
  have h1 := condExp_of_stronglyMeasurable (μ := Measure.pi μ) ((shiftedFiltration N stepFn).le t)
    hgx_sm Integrable.of_finite
  have h2_raw := (iIndepFun_shiftedRaw N μ stepFn).condExp_natural_ae_eq_of_lt
    (stronglyMeasurable_shiftedRaw N stepFn) (Nat.lt_succ_self t)
  have hint0 : ∫ ω, shiftedRaw N stepFn (t + 1) ω ∂(Measure.pi μ) = 0 := by
    rw [integral_shiftedRaw_succ]
    split_ifs with ht
    · exact hmean ⟨t, ht⟩
    · rfl
  rw [hint0] at h2_raw
  filter_upwards [h2_raw] with ω hω
  change (Measure.pi μ)[shiftedRaw N stepFn (t + 1) | (shiftedFiltration N stepFn) t] ω = 0 at hω
  rw [Pi.add_apply, h1, hω, add_zero]

private lemma condExp_norm_sq_shiftedRaw_succ (N : ℕ) (μ : Fin (N + 1) → Measure Bool)
    [∀ i, IsProbabilityMeasure (μ i)] (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1))
    (t : ℕ) :
    (Measure.pi μ)[fun ω ↦ ‖shiftedRaw N stepFn (t + 1) ω‖ ^ 2 |
        shiftedFiltration N stepFn t] =ᵐ[Measure.pi μ]
      fun _ ↦ ∫ ω, ‖shiftedRaw N stepFn (t + 1) ω‖ ^ 2 ∂(Measure.pi μ) := by
  have _ : IsProbabilityMeasure (Measure.pi μ) := inferInstance
  have hind := (iIndepFun_shiftedRaw N μ stepFn).indep_comap_natural_of_lt
    (stronglyMeasurable_shiftedRaw N stepFn) (Nat.lt_succ_self t)
  have hsm : StronglyMeasurable[MeasurableSpace.comap (shiftedRaw N stepFn (t + 1)) inferInstance]
      (fun ω ↦ ‖shiftedRaw N stepFn (t + 1) ω‖ ^ 2) :=
    (continuous_norm.pow 2).comp_stronglyMeasurable
      (comap_measurable (shiftedRaw N stepFn (t + 1))).stronglyMeasurable
  exact condExp_indep_eq (stronglyMeasurable_shiftedRaw N stepFn (t + 1)).measurable.comap_le
    ((shiftedFiltration N stepFn).le t) hsm hind

private lemma hasConditionalBoundedVariance_shifted (cfg : AdamParams)
    (x₀ : EuclideanSpace ℝ (Fin 1)) (N : ℕ) (μ : Fin (N + 1) → Measure Bool)
    [∀ i, IsProbabilityMeasure (μ i)] (stepFn : Fin N → Bool → EuclideanSpace ℝ (Fin 1))
    (σ₀ : ℝ) (hσ₀ : 0 ≤ σ₀)
    (hbdd : ∀ i : Fin N, ∫ b, ‖stepFn i b‖ ^ 2 ∂(μ ⟨i.1 + 1, by omega⟩) ≤ σ₀ ^ 2) :
    let ms : MeasureSpace (Fin (N + 1) → Bool) := ⟨Measure.pi μ⟩
    @HasConditionalBoundedVariance 1 (Fin (N + 1) → Bool) ms σ₀
      (fun y ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2)
      (adamIterate cfg x₀ (shiftedGrad cfg x₀ N stepFn))
      (shiftedGrad cfg x₀ N stepFn)
      (shiftedFiltration N stepFn) := by
  let ms : MeasureSpace (Fin (N + 1) → Bool) := ⟨Measure.pi μ⟩
  let _ : MeasureSpace (Fin (N + 1) → Bool) := ms
  let _ : IsProbabilityMeasure (@volume (Fin (N + 1) → Bool) ms) := by
    change IsProbabilityMeasure (Measure.pi μ); infer_instance
  refine ⟨hσ₀, fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
  have hdiff_eq :
      (fun ω ↦ ‖shiftedGrad cfg x₀ N stepFn t ω -
          gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2)
            (adamIterate cfg x₀ (shiftedGrad cfg x₀ N stepFn) t ω)‖ ^ 2) =
        fun ω ↦ ‖shiftedRaw N stepFn (t + 1) ω‖ ^ 2 := funext fun ω ↦ by
    rw [gradient_half_norm_sq_fin1, shiftedGrad_eq, add_sub_cancel_left]
  rw [hdiff_eq]
  filter_upwards [condExp_norm_sq_shiftedRaw_succ N μ stepFn t] with ω hω
  change (Measure.pi μ)[fun ω' ↦ ‖shiftedRaw N stepFn (t + 1) ω'‖ ^ 2 |
      shiftedFiltration N stepFn t] ω ≤ σ₀ ^ 2
  rw [hω, integral_norm_sq_shiftedRaw_succ]
  split_ifs with ht
  · exact hbdd ⟨t, ht⟩
  · positivity

end SharedInfrastructure

/-! ### Counterexample 1: Pathwise vs. Expected Condition 1 in Eq. (48) step `(x)` -/

section CexCondition1

private noncomputable def cexCond1Measures : Fin 5 → Measure Bool :=
  fun _ ↦ biasedBoolMeasure (9999 / 10000) (1 / 10000)

private lemma isProbabilityMeasure_cexCond1Measures (i : Fin 5) :
    IsProbabilityMeasure (cexCond1Measures i) := by
  dsimp [cexCond1Measures]
  refine isProbabilityMeasure_biasedBoolMeasure ?_
  rw [← ENNReal.add_div, show (9999 : ℝ≥0∞) + 1 = 10000 by norm_num,
    ENNReal.div_self (by norm_num) (by simp)]

private noncomputable def cexCond1Cfg : AdamParams where
  lr := 1000
  beta1 := 0
  beta2 := 19 / 100
  eps := 10000

private lemma cexCond1_x1_eval (x₀ : EuclideanSpace ℝ (Fin 1))
    (g : ℕ → (Fin 5 → Bool) → EuclideanSpace ℝ (Fin 1))
    (hg0 : ∀ ω, (g 0 ω).ofLp 0 = if ω 1 then 10000 else 0) (ω : Fin 5 → Bool) :
    adamIterate cexCond1Cfg x₀ g 1 ω =
      if ω 1 then nccVec (x₀.ofLp 0 - 10000 / 19) else nccVec (x₀.ofLp 0) := by
  ext j; rw [Subsingleton.elim j 0]
  have hs := adamIterate_sub_eq cexCond1Cfg x₀ g 0 ω 0; rw [adamIterate_zero] at hs
  have hu0 : adamIterateRatio cexCond1Cfg x₀ g 0 ω 0 = if ω 1 then 10 / 19 else 0 := by
    rw [adamIterateRatio_apply, adamFirstMoment_zero, adamSecondMoment_zero_apply,
      PiLp.smul_apply, smul_eq_mul, hg0 ω]
    cases ω 1
    · norm_num [cexCond1Cfg]
    · simp only [↓reduceIte]
      rw [show (1 - cexCond1Cfg.beta2) * (10000 : ℝ) ^ 2 = (9000 : ℝ) ^ 2 by
        norm_num [cexCond1Cfg], Real.sqrt_sq (by norm_num)]
      norm_num [cexCond1Cfg]
  have hmsgn : Real.sign (((1 - cexCond1Cfg.beta1) • g 0 ω) 0) = if ω 1 then 1 else 0 := by
    simp only [PiLp.smul_apply, smul_eq_mul, hg0 ω]
    cases ω 1
    · simp
    · simp only [↓reduceIte]; exact Real.sign_of_pos (by norm_num [cexCond1Cfg])
  rw [adamFirstMoment_zero, hu0, hmsgn] at hs
  have hlr : cexCond1Cfg.lr = 1000 := rfl
  rw [hlr] at hs
  change adamIterate cexCond1Cfg x₀ g 1 ω 0 - x₀.ofLp 0 = _ at hs
  change adamIterate cexCond1Cfg x₀ g 1 ω 0 = _
  cases hω1 : ω 1 <;>
    (rw [hω1] at hs; simp only [Bool.false_eq_true, ↓reduceIte, nccVec_apply] at hs ⊢; linarith)

private lemma cexCond1_hm_eq_x (x₀ : EuclideanSpace ℝ (Fin 1))
    (g : ℕ → (Fin 5 → Bool) → EuclideanSpace ℝ (Fin 1)) {t : ℕ} (ht : 1 ≤ t) (ω : Fin 5 → Bool)
    (hgt : g t ω = adamIterate cexCond1Cfg x₀ g t ω) :
    adamFirstMoment cexCond1Cfg x₀ g t ω 0 = (adamIterate cexCond1Cfg x₀ g t ω).ofLp 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [adamFirstMoment_succ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hb1 : cexCond1Cfg.beta1 = 0 := rfl
  rw [hb1, zero_mul, zero_add, sub_zero, one_smul]
  exact congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hgt

private lemma cexCond1_false_step (x₀ : EuclideanSpace ℝ (Fin 1))
    (g : ℕ → (Fin 5 → Bool) → EuclideanSpace ℝ (Fin 1)) {t : ℕ} (ht : 1 ≤ t) (ω : Fin 5 → Bool)
    (hgt : g t ω = adamIterate cexCond1Cfg x₀ g t ω)
    (hlo : 0 < (adamIterate cexCond1Cfg x₀ g t ω).ofLp 0)
    (hhi : (adamIterate cexCond1Cfg x₀ g t ω).ofLp 0 ≤ 1) :
    (9 / 10 : ℝ) * (adamIterate cexCond1Cfg x₀ g t ω).ofLp 0 ≤
      (adamIterate cexCond1Cfg x₀ g (t + 1) ω).ofLp 0 ∧
    (adamIterate cexCond1Cfg x₀ g t ω).ofLp 0 - 1 / 10 ≤
      (adamIterate cexCond1Cfg x₀ g (t + 1) ω).ofLp 0 ∧
    (adamIterate cexCond1Cfg x₀ g (t + 1) ω).ofLp 0 ≤
      (adamIterate cexCond1Cfg x₀ g t ω).ofLp 0 := by
  have hs := adamIterate_sub_eq cexCond1Cfg x₀ g t ω 0
  have hm := cexCond1_hm_eq_x x₀ g ht ω hgt
  have hsgn : Real.sign (adamFirstMoment cexCond1Cfg x₀ g t ω 0) = 1 := by
    rw [hm]; exact Real.sign_of_pos hlo
  have hu_nn : 0 ≤ adamIterateRatio cexCond1Cfg x₀ g t ω 0 :=
    adamIterateRatio_nonneg _ _ _ _ _ _ (by norm_num [cexCond1Cfg])
  have hu_le : adamIterateRatio cexCond1Cfg x₀ g t ω 0 ≤
      (adamIterate cexCond1Cfg x₀ g t ω).ofLp 0 / 10000 := by
    rw [adamIterateRatio_apply, hm, abs_of_pos hlo]
    have hden : (10000 : ℝ) ≤
        Real.sqrt ((adamSecondMoment cexCond1Cfg x₀ g t ω).ofLp 0) + cexCond1Cfg.eps := by
      have heps : cexCond1Cfg.eps = 10000 := rfl
      linarith [Real.sqrt_nonneg ((adamSecondMoment cexCond1Cfg x₀ g t ω).ofLp 0)]
    exact div_le_div_of_nonneg_left hlo.le (by norm_num) hden
  have hlr : cexCond1Cfg.lr = 1000 := rfl
  rw [hsgn, hlr] at hs
  change (adamIterate cexCond1Cfg x₀ g (t + 1) ω).ofLp 0 -
      (adamIterate cexCond1Cfg x₀ g t ω).ofLp 0 = _ at hs
  refine ⟨by linarith, by linarith, by linarith⟩

private lemma cexCond1_true_step (x₀ : EuclideanSpace ℝ (Fin 1))
    (g : ℕ → (Fin 5 → Bool) → EuclideanSpace ℝ (Fin 1)) {t : ℕ} (ht : 1 ≤ t) (ω : Fin 5 → Bool)
    (hgt : g t ω = adamIterate cexCond1Cfg x₀ g t ω)
    (hlo : -(527 : ℝ) ≤ (adamIterate cexCond1Cfg x₀ g t ω).ofLp 0)
    (hhi : (adamIterate cexCond1Cfg x₀ g t ω).ofLp 0 ≤ -400) :
    (adamIterate cexCond1Cfg x₀ g t ω).ofLp 0 ≤
      (adamIterate cexCond1Cfg x₀ g (t + 1) ω).ofLp 0 ∧
    (adamIterate cexCond1Cfg x₀ g (t + 1) ω).ofLp 0 ≤
      (adamIterate cexCond1Cfg x₀ g t ω).ofLp 0 + 53 := by
  have hs := adamIterate_sub_eq cexCond1Cfg x₀ g t ω 0
  have hm := cexCond1_hm_eq_x x₀ g ht ω hgt
  have hsgn : Real.sign (adamFirstMoment cexCond1Cfg x₀ g t ω 0) = -1 := by
    rw [hm]; exact Real.sign_of_neg (by linarith)
  have hu_nn : 0 ≤ adamIterateRatio cexCond1Cfg x₀ g t ω 0 :=
    adamIterateRatio_nonneg _ _ _ _ _ _ (by norm_num [cexCond1Cfg])
  have hu_le : adamIterateRatio cexCond1Cfg x₀ g t ω 0 ≤ 527 / 10000 := by
    rw [adamIterateRatio_apply, hm, abs_of_neg (by linarith)]
    have hden : (10000 : ℝ) ≤
        Real.sqrt ((adamSecondMoment cexCond1Cfg x₀ g t ω).ofLp 0) + cexCond1Cfg.eps := by
      have heps : cexCond1Cfg.eps = 10000 := rfl
      linarith [Real.sqrt_nonneg ((adamSecondMoment cexCond1Cfg x₀ g t ω).ofLp 0)]
    exact (div_le_div_of_nonneg_left (by linarith) (by norm_num) hden).trans
      (div_le_div_of_nonneg_right (by linarith) (by norm_num))
  have hlr : cexCond1Cfg.lr = 1000 := rfl
  rw [hsgn, hlr] at hs
  change (adamIterate cexCond1Cfg x₀ g (t + 1) ω).ofLp 0 -
      (adamIterate cexCond1Cfg x₀ g t ω).ofLp 0 = _ at hs
  exact ⟨by linarith, by linarith⟩

private lemma cexCond1_sum_grad_norm_le (μ : Fin 5 → Measure Bool)
    [∀ i, IsProbabilityMeasure (μ i)]
    (hμ1 : μ 1 = biasedBoolMeasure (9999 / 10000) (1 / 10000))
    (g : ℕ → (Fin 5 → Bool) → EuclideanSpace ℝ (Fin 1)) (x₀ : EuclideanSpace ℝ (Fin 1))
    {vF vT avg : ℝ} (hbd : ∀ t < 4, ∀ ω : Fin 5 → Bool,
      ‖gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2)
        (adamIterate cexCond1Cfg x₀ g t ω)‖ ≤ if ω 1 then vT else vF)
    (havg : (9999 / 10000 : ℝ) * vF + (1 / 10000 : ℝ) * vT ≤ avg) :
    ∑ t ∈ Finset.range 4, ∫ ω,
      ‖gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2)
        (adamIterate cexCond1Cfg x₀ g t ω)‖ ∂(Measure.pi μ) ≤ 4 * avg := by
  have hint : ∀ t ∈ Finset.range 4, ∫ ω,
      ‖gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2)
        (adamIterate cexCond1Cfg x₀ g t ω)‖ ∂(Measure.pi μ) ≤ avg := fun t ht ↦ by
    have hle := integral_mono (μ := Measure.pi μ) Integrable.of_finite Integrable.of_finite
      (hbd t (Finset.mem_range.mp ht))
    rw [integral_eval_pi μ 1 (fun b ↦ if b then vT else vF), hμ1,
      integral_biasedBoolMeasure (ENNReal.div_ne_top (by simp) (by norm_num))
        (ENNReal.div_ne_top (by simp) (by norm_num))] at hle
    simp only [Bool.false_eq_true, ↓reduceIte, smul_eq_mul, ENNReal.toReal_div,
      ENNReal.toReal_ofNat, ENNReal.toReal_one] at hle
    linarith
  calc ∑ t ∈ Finset.range 4, _ ≤ ∑ _ ∈ Finset.range 4, avg := Finset.sum_le_sum hint
    _ = 4 * avg := by simp

private noncomputable def cexCond1StepFnNoiseless (i : Fin 4) (b : Bool) :
    EuclideanSpace ℝ (Fin 1) :=
  if i.1 = 0 then (if b then nccVec 9999 else nccVec (-1)) else 0

/-- **Direct counterexample to Appendix B.3, Eq. (48) step `(x)`** (lines 943–944;
`README.md#formalization-notes` §2):
pathwise Condition 1 (`HasPathwiseGradNormRatioBound`) with valid `1 ≤ C₀ < √T` (`C₀ = 3/2`,
`T = 4`) does not imply expected Condition 1 (`HasExpectedGradNormRatioBound`), even along a
`4`-step stochastic Adam trajectory on `EuclideanSpace ℝ (Fin 1)` that is noiseless for all
`t ≥ 1` (noisy only at deterministic `x₀`) and satisfies both conditional and unconditional bounded
and `p`-affine variance (`HasConditionalBoundedVariance`, `HasConditionalPAffineVariance`,
`HasBoundedVariance`, `HasPAffineVariance`). -/
theorem not_hasExpectedGradNormRatioBound_of_pathwise :
    ∃ (Ω : Type) (ms : MeasureSpace Ω) (ℱ : Filtration ℕ ms.toMeasurableSpace) (cfg : AdamParams)
      (x₀ : EuclideanSpace ℝ (Fin 1)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (L₀ L₁ q σ₀ σ₁ p C₀ : ℝ) (F : EuclideanSpace ℝ (Fin 1) → ℝ) (T : ℕ),
      IsProbabilityMeasure (@volume Ω ms) ∧
      0 < cfg.lr ∧ 0 ≤ cfg.beta1 ∧ 0 < cfg.beta2 ∧ cfg.beta2 < 1 ∧
      cfg.beta1 ^ 2 < cfg.beta2 ∧ 0 < cfg.eps ∧
      0 < L₀ ∧ 0 < L₁ ∧ 0 < q ∧ q ≤ 1 ∧ 0 < σ₀ ∧ 0 < σ₁ ∧ 0 < p ∧ p ≤ 2 ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), 0 ≤ F x) ∧
      IsGeneralizedPowerSmooth L₀ L₁ q F ∧
      IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ ∧
      (∀ t ≥ 1, ∀ ω : Ω, g t ω = gradient F (adamIterate cfg x₀ g t ω)) ∧
      HasConditionalBoundedVariance σ₀ F (adamIterate cfg x₀ g) g ℱ ∧
      HasConditionalPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ℱ ∧
      HasBoundedVariance σ₀ F (adamIterate cfg x₀ g) g ∧
      HasPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ∧
      1 ≤ C₀ ∧ C₀ < Real.sqrt (T : ℕ) ∧
      HasPathwiseGradNormRatioBound C₀ T F (adamIterate cfg x₀ g) ∧
      0 < T ∧
      ¬ HasExpectedGradNormRatioBound C₀ T F (adamIterate cfg x₀ g) := by
  let _ : ∀ i : Fin 5, IsProbabilityMeasure (cexCond1Measures i) :=
    isProbabilityMeasure_cexCond1Measures
  let ms : MeasureSpace (Fin 5 → Bool) := ⟨Measure.pi cexCond1Measures⟩
  let _ : MeasureSpace (Fin 5 → Bool) := ms
  let _ : IsProbabilityMeasure (@volume (Fin 5 → Bool) ms) := by
    change IsProbabilityMeasure (Measure.pi cexCond1Measures); infer_instance
  let x₀ : EuclideanSpace ℝ (Fin 1) := nccVec 1
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2
  let g : ℕ → (Fin 5 → Bool) → EuclideanSpace ℝ (Fin 1) :=
    shiftedGrad cexCond1Cfg x₀ 4 cexCond1StepFnNoiseless
  let ℱ := shiftedFiltration 4 cexCond1StepFnNoiseless
  have hmean : ∀ i : Fin 4,
      ∫ b, cexCond1StepFnNoiseless i b ∂(cexCond1Measures ⟨i.1 + 1, by omega⟩) = 0 := by
    intro i; fin_cases i
    · change ∫ b, cexCond1StepFnNoiseless 0 b ∂(biasedBoolMeasure (9999 / 10000) (1 / 10000)) = 0
      rw [integral_biasedBoolMeasure (ENNReal.div_ne_top (by simp) (by norm_num))
        (ENNReal.div_ne_top (by simp) (by norm_num))]
      ext j; fin_cases j; simp [cexCond1StepFnNoiseless, ENNReal.toReal_div]; norm_num
    · simp [cexCond1StepFnNoiseless]
    · simp [cexCond1StepFnNoiseless]
    · simp [cexCond1StepFnNoiseless]
  have hsg := isStochasticGradient_shifted cexCond1Cfg x₀ 4 cexCond1Measures
    cexCond1StepFnNoiseless hmean
  have hnoiseless : ∀ t ≥ 1, ∀ ω : Fin 5 → Bool,
      g t ω = gradient F (adamIterate cexCond1Cfg x₀ g t ω) := fun t ht ω ↦ by
    rw [gradient_half_norm_sq_fin1]; dsimp only [g]; rw [shiftedGrad_eq]
    have hraw0 : shiftedRaw 4 cexCond1StepFnNoiseless (t + 1) ω = 0 := by
      dsimp only [shiftedRaw]; split_ifs with hlt
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k + 1 := ⟨t - 1, by omega⟩; simp [cexCond1StepFnNoiseless]
      · rfl
    rw [hraw0, add_zero]
  have hgt_id : ∀ t ≥ 1, ∀ ω : Fin 5 → Bool, g t ω = adamIterate cexCond1Cfg x₀ g t ω :=
    fun t ht ω ↦ by rw [hnoiseless t ht ω, gradient_half_norm_sq_fin1]
  have hx1_eval : ∀ ω : Fin 5 → Bool,
      adamIterate cexCond1Cfg x₀ g 1 ω =
        if ω 1 then nccVec (-9981 / 19) else nccVec 1 := fun ω ↦ by
    have hev := cexCond1_x1_eval x₀ g (fun ω ↦ by
      dsimp only [g]; rw [shiftedGrad_eq, PiLp.add_apply, adamIterate_zero]
      change x₀.ofLp 0 + (shiftedRaw 4 cexCond1StepFnNoiseless 1 ω).ofLp 0 = _
      simp only [x₀, shiftedRaw, Nat.zero_lt_succ, ↓reduceDIte, cexCond1StepFnNoiseless]
      cases hω1 : ω 1
      · simp [hω1]
      · simp [hω1]; norm_num) ω
    rw [hev]; norm_num [x₀]
  have hx_false_bounds : ∀ t < 4, ∀ ω : Fin 5 → Bool, ω 1 = false →
      (4 / 5 : ℝ) ≤ (adamIterate cexCond1Cfg x₀ g t ω).ofLp 0 ∧
      (adamIterate cexCond1Cfg x₀ g t ω).ofLp 0 ≤ 1 := fun t ht ω hω1 ↦ by
    have hx1 : (adamIterate cexCond1Cfg x₀ g 1 ω).ofLp 0 = 1 := by
      rw [hx1_eval, hω1]; simp [nccVec_apply]
    have h12 := cexCond1_false_step x₀ g le_rfl ω (hgt_id 1 le_rfl ω) (by linarith) (by linarith)
    have h23 := cexCond1_false_step x₀ g (by omega) ω (hgt_id 2 (by omega) ω)
      (by linarith) (by linarith)
    obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    · rw [adamIterate_zero]; exact ⟨by norm_num [x₀], by norm_num [x₀]⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hx_true_bounds : ∀ ω : Fin 5 → Bool, ω 1 = true →
      ((adamIterate cexCond1Cfg x₀ g 0 ω).ofLp 0 = 1) ∧
      (-(526 : ℝ) ≤ (adamIterate cexCond1Cfg x₀ g 1 ω).ofLp 0 ∧
        (adamIterate cexCond1Cfg x₀ g 1 ω).ofLp 0 ≤ -525) ∧
      (-(526 : ℝ) ≤ (adamIterate cexCond1Cfg x₀ g 2 ω).ofLp 0 ∧
        (adamIterate cexCond1Cfg x₀ g 2 ω).ofLp 0 ≤ -472) ∧
      (-(526 : ℝ) ≤ (adamIterate cexCond1Cfg x₀ g 3 ω).ofLp 0 ∧
        (adamIterate cexCond1Cfg x₀ g 3 ω).ofLp 0 ≤ -419) := fun ω hω1 ↦ by
    have hx0 : (adamIterate cexCond1Cfg x₀ g 0 ω).ofLp 0 = 1 := by rw [adamIterate_zero]; rfl
    have hx1 : (adamIterate cexCond1Cfg x₀ g 1 ω).ofLp 0 = -9981 / 19 := by
      rw [hx1_eval, hω1]; simp [nccVec_apply]
    have hx1b : -(526 : ℝ) ≤ (adamIterate cexCond1Cfg x₀ g 1 ω).ofLp 0 ∧
        (adamIterate cexCond1Cfg x₀ g 1 ω).ofLp 0 ≤ -525 := by rw [hx1]; norm_num
    have h12 := cexCond1_true_step x₀ g le_rfl ω (hgt_id 1 le_rfl ω) (by linarith) (by linarith)
    have h23 := cexCond1_true_step x₀ g (by omega) ω (hgt_id 2 (by omega) ω)
      (by linarith) (by linarith)
    exact ⟨hx0, hx1b, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hF_pos : IsGeneralizedPowerSmooth 1 (1 / 1000000) 1 F :=
    isGeneralizedPowerSmooth_half_norm_sq_fin1_one (by norm_num)
  have hbdd_cond : HasConditionalBoundedVariance 100 F (adamIterate cexCond1Cfg x₀ g) g ℱ := by
    refine hasConditionalBoundedVariance_shifted cexCond1Cfg x₀ 4 cexCond1Measures
      cexCond1StepFnNoiseless 100 (by norm_num) fun i ↦ ?_
    fin_cases i
    · change ∫ b, ‖cexCond1StepFnNoiseless 0 b‖ ^ 2
        ∂(biasedBoolMeasure (9999 / 10000) (1 / 10000)) ≤ 100 ^ 2
      rw [integral_biasedBoolMeasure (ENNReal.div_ne_top (by simp) (by norm_num))
        (ENNReal.div_ne_top (by simp) (by norm_num))]
      simp [cexCond1StepFnNoiseless, norm_sq_nccVec, ENNReal.toReal_div]; norm_num
    · simp [cexCond1StepFnNoiseless]
    · simp [cexCond1StepFnNoiseless]
    · simp [cexCond1StepFnNoiseless]
  have hpaff_cond :
      HasConditionalPAffineVariance 100 (1 / 1000) 2 F (adamIterate cexCond1Cfg x₀ g) g ℱ := by
    refine ⟨by norm_num, by norm_num, zero_le_two, le_refl 2, hbdd_cond.integrable_noise_sq,
      fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
    filter_upwards [hbdd_cond.condExp_sq_le t] with ω hω
    exact hω.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (norm_nonneg _) _)))
  have hbv : HasBoundedVariance 100 F (adamIterate cexCond1Cfg x₀ g) g :=
    hbdd_cond.hasBoundedVariance
  have hpaff : HasPAffineVariance 100 (1 / 1000) 2 F (adamIterate cexCond1Cfg x₀ g) g :=
    hpaff_cond.hasPAffineVariance
  have hC0_path : HasPathwiseGradNormRatioBound (3 / 2) 4 F (adamIterate cexCond1Cfg x₀ g) := by
    refine ⟨by norm_num, fun ω ↦ ?_⟩
    have hnorm_eq : ∀ t : ℕ, ‖gradient F (adamIterate cexCond1Cfg x₀ g t ω)‖ =
        |(adamIterate cexCond1Cfg x₀ g t ω).ofLp 0| := fun t ↦ by
      rw [gradient_half_norm_sq_fin1, PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs,
        sq_abs, Real.sqrt_sq_eq_abs]
    simp_rw [hnorm_eq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    push_cast; rw [Real.sqrt_le_left (by positivity)]
    cases hω1 : ω 1
    · have hb0 := hx_false_bounds 0 (by omega) ω hω1; have hb1 := hx_false_bounds 1 (by omega) ω hω1
      have hb2 := hx_false_bounds 2 (by omega) ω hω1; have hb3 := hx_false_bounds 3 (by omega) ω hω1
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; nlinarith
    · obtain ⟨hx0, hx1b, hx2b, hx3b⟩ := hx_true_bounds ω hω1
      rw [hx0, abs_one, abs_of_neg (by linarith), abs_of_neg (by linarith),
        abs_of_neg (by linarith)]; nlinarith
  have hC0_lt : (3 / 2 : ℝ) < Real.sqrt (4 : ℕ) := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨Fin 5 → Bool, ms, ℱ, cexCond1Cfg, x₀, g, 1, 1 / 1000000, 1, 100, 1 / 1000, 2, 3 / 2,
    F, 4, inferInstance, by norm_num [cexCond1Cfg], by norm_num [cexCond1Cfg],
    by norm_num [cexCond1Cfg], by norm_num [cexCond1Cfg], by norm_num [cexCond1Cfg],
    by norm_num [cexCond1Cfg], by norm_num, by norm_num, by norm_num, le_rfl,
    by norm_num, by norm_num, by norm_num, le_rfl, fun z ↦ by dsimp [F]; positivity,
    hF_pos, hsg, hnoiseless, hbdd_cond, hpaff_cond, hbv, hpaff, by norm_num, hC0_lt,
    hC0_path, by norm_num, fun hcontra ↦ ?_⟩
  have hbd := hcontra.bound
  have hS1_le : ∑ t ∈ Finset.range 4, ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g t ω)‖ ∂ℙ ≤
      4 * (10525 / 10000 : ℝ) := by
    refine @cexCond1_sum_grad_norm_le cexCond1Measures _ rfl g x₀ 1 526 (10525 / 10000)
      (fun t ht ω ↦ ?_) (by norm_num)
    rw [gradient_half_norm_sq_fin1, PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs,
      sq_abs, Real.sqrt_sq_eq_abs]
    cases hω1 : ω 1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hb := hx_false_bounds t ht ω hω1; rw [abs_of_nonneg (by linarith)]; exact hb.2
    · simp only [↓reduceIte]
      obtain ⟨hx0, hx1b, hx2b, hx3b⟩ := hx_true_bounds ω hω1
      obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      · rw [hx0, abs_one]; norm_num
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
  have hS2_ge : (1 / 10000 : ℝ) * 525 ^ 2 ≤
      ∑ t ∈ Finset.range 4, ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g t ω)‖ ^ 2 ∂ℙ := by
    have hpt1 : ∀ ω : Fin 5 → Bool, (if ω 1 then (525 : ℝ) ^ 2 else 0) ≤
        ‖gradient F (adamIterate cexCond1Cfg x₀ g 1 ω)‖ ^ 2 := fun ω ↦ by
      rw [gradient_half_norm_sq_fin1, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs,
        sq_abs]
      cases hω1 : ω 1
      · simp [sq_nonneg]
      · simp only [↓reduceIte]; have := (hx_true_bounds ω hω1).2.1; nlinarith
    have hint1 : (1 / 10000 : ℝ) * 525 ^ 2 ≤
        ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g 1 ω)‖ ^ 2 ∂ℙ := by
      have hle := integral_mono (μ := Measure.pi cexCond1Measures)
        Integrable.of_finite Integrable.of_finite hpt1
      rw [integral_eval_pi cexCond1Measures 1 (fun b ↦ if b then (525 : ℝ) ^ 2 else 0)] at hle
      change ∫ b, (if b then (525 : ℝ) ^ 2 else 0)
        ∂(biasedBoolMeasure (9999 / 10000) (1 / 10000)) ≤
        ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g 1 ω)‖ ^ 2 ∂ℙ at hle
      rw [integral_biasedBoolMeasure (ENNReal.div_ne_top (by simp) (by norm_num))
        (ENNReal.div_ne_top (by simp) (by norm_num))] at hle
      simp [ENNReal.toReal_div] at hle; linarith
    exact hint1.trans (Finset.single_le_sum (f := fun t ↦
      ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g t ω)‖ ^ 2 ∂ℙ)
      (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (by decide))
  push_cast at hbd
  have hS1_nn : 0 ≤ ∑ t ∈ Finset.range 4,
      ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g t ω)‖ ∂ℙ :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hsq := (Real.sqrt_le_left (by positivity)).mp hbd; nlinarith

private noncomputable def cexMomMeasures : Fin 5 → Measure Bool
  | 4 => biasedBoolMeasure (2⁻¹) (2⁻¹)
  | _ => biasedBoolMeasure (999999 / 1000000) (1 / 1000000)

private lemma isProbabilityMeasure_cexMomMeasures (i : Fin 5) :
    IsProbabilityMeasure (cexMomMeasures i) := by
  fin_cases i <;>
    exact isProbabilityMeasure_biasedBoolMeasure (by
      first | exact ENNReal.inv_two_add_inv_two |
        (rw [← ENNReal.add_div, show (999999 : ℝ≥0∞) + 1 = 1000000 by norm_num,
          ENNReal.div_self (by norm_num) (by simp)]))

private noncomputable def cexMomStepFn : Fin 4 → Bool → EuclideanSpace ℝ (Fin 1)
  | 0, b => if b then nccVec (999999 / 100) else nccVec (-(1 / 100))
  | 1, _ => 0
  | 2, _ => 0
  | 3, b => if b then nccVec 40000 else nccVec (-40000)

private lemma cexCond1RatioBound_eq : adamRatioBound cexCond1Cfg = 10 / 9 := by
  rw [adamRatioBound_apply]
  have h1 : 1 - cexCond1Cfg.beta2 = (9 / 10 : ℝ) ^ 2 := by norm_num [cexCond1Cfg]
  have h2 : 1 - cexCond1Cfg.beta1 ^ 2 / cexCond1Cfg.beta2 = 1 := by norm_num [cexCond1Cfg]
  rw [h1, h2, Real.sqrt_sq (by norm_num), Real.sqrt_one]; norm_num [cexCond1Cfg]

/-- **Counterexample to Pathwise Condition 1 + Unconditional `HasPAffineVariance` in Eq. (50)**
(`README.md#formalization-notes` §2):
under unconditional `HasPAffineVariance` and literal Section 2.3 pathwise Condition 1
(`HasPathwiseGradNormRatioBound` with `1 ≤ C₀ < √T`), both Lean's `momentum_error_avg_le` bound
and literal Appendix B.3 Eq. (50) (line 970, without `cfg.beta1`) fail at `T = 4`, `C₀ = 3/2`. -/
theorem not_momentum_error_avg_le_of_pathwise_condition1 :
    ∃ (Ω : Type) (ms : MeasureSpace Ω) (ℱ : Filtration ℕ ms.toMeasurableSpace) (cfg : AdamParams)
      (x₀ : EuclideanSpace ℝ (Fin 1)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (L₀ L₁ q σ₀ σ₁ p C₀ : ℝ) (F : EuclideanSpace ℝ (Fin 1) → ℝ) (T : ℕ),
      IsProbabilityMeasure (@volume Ω ms) ∧
      0 < cfg.lr ∧ 0 ≤ cfg.beta1 ∧ 0 < cfg.beta2 ∧ cfg.beta2 < 1 ∧
      cfg.beta1 ^ 2 < cfg.beta2 ∧ 0 < cfg.eps ∧
      0 < L₀ ∧ 0 < L₁ ∧ 0 < q ∧ q ≤ 1 ∧ 0 < σ₀ ∧ 0 < σ₁ ∧ 0 < p ∧ p ≤ 2 ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), 0 ≤ F x) ∧
      IsGeneralizedPowerSmooth L₀ L₁ q F ∧
      IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ ∧
      HasPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ∧
      1 ≤ C₀ ∧ C₀ < Real.sqrt (T : ℕ) ∧
      HasPathwiseGradNormRatioBound C₀ T F (adamIterate cfg x₀ g) ∧
      0 < T ∧
      ¬ (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖adamFirstMoment cfg x₀ g t ω - gradient F (adamIterate cfg x₀ g t ω)‖
              ∂(@volume Ω ms) ≤
          ‖gradient F x₀‖ / (T * (1 - cfg.beta1)) +
            Real.sqrt (1 - cfg.beta1) * effectiveNoise σ₀ σ₁ p +
            C₀ * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) *
              (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
                ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂(@volume Ω ms)) +
            (cfg.beta1 * cfg.lr * adamRatioBound cfg * Real.sqrt (1 : ℕ) *
              effectiveSmoothness L₀ L₁ q) / (1 - cfg.beta1) +
            (cfg.beta1 * cfg.lr * adamRatioBound cfg * Real.sqrt (1 : ℕ) * q * L₁) /
              (1 - cfg.beta1) *
              (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
                ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂(@volume Ω ms))) ∧
      ¬ (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖adamFirstMoment cfg x₀ g t ω - gradient F (adamIterate cfg x₀ g t ω)‖
              ∂(@volume Ω ms) ≤
          ‖gradient F x₀‖ / (T * (1 - cfg.beta1)) +
            Real.sqrt (1 - cfg.beta1) * effectiveNoise σ₀ σ₁ p +
            C₀ * σ₁ * Real.sqrt (p * (1 - cfg.beta1)) *
              (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
                ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂(@volume Ω ms)) +
            (cfg.lr * adamRatioBound cfg * Real.sqrt (1 : ℕ) *
              effectiveSmoothness L₀ L₁ q) / (1 - cfg.beta1) +
            (cfg.lr * adamRatioBound cfg * Real.sqrt (1 : ℕ) * q * L₁) / (1 - cfg.beta1) *
              (((1 : ℝ) / T) * ∑ t ∈ Finset.range T,
                ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂(@volume Ω ms))) := by
  let _ : ∀ i : Fin 5, IsProbabilityMeasure (cexMomMeasures i) :=
    isProbabilityMeasure_cexMomMeasures
  let ms : MeasureSpace (Fin 5 → Bool) := ⟨Measure.pi cexMomMeasures⟩
  let _ : MeasureSpace (Fin 5 → Bool) := ms
  let _ : IsProbabilityMeasure (@volume (Fin 5 → Bool) ms) := by
    change IsProbabilityMeasure (Measure.pi cexMomMeasures); infer_instance
  let x₀ : EuclideanSpace ℝ (Fin 1) := nccVec (1 / 100)
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2
  let g : ℕ → (Fin 5 → Bool) → EuclideanSpace ℝ (Fin 1) :=
    shiftedGrad cexCond1Cfg x₀ 4 cexMomStepFn
  let ℱ := shiftedFiltration 4 cexMomStepFn
  have hmean : ∀ i : Fin 4,
      ∫ b, cexMomStepFn i b ∂(cexMomMeasures ⟨i.1 + 1, by omega⟩) = 0 := by
    have h0f : cexMomStepFn 0 false = nccVec (-(1 / 100)) := rfl
    have h0t : cexMomStepFn 0 true = nccVec (999999 / 100) := rfl
    have h3f : cexMomStepFn 3 false = nccVec (-40000) := rfl
    have h3t : cexMomStepFn 3 true = nccVec 40000 := rfl
    intro i; fin_cases i
    · change ∫ b, cexMomStepFn 0 b ∂(biasedBoolMeasure (999999 / 1000000) (1 / 1000000)) = 0
      rw [integral_biasedBoolMeasure (ENNReal.div_ne_top (by simp) (by norm_num))
        (ENNReal.div_ne_top (by simp) (by norm_num)), h0f, h0t]
      ext j; fin_cases j; simp [ENNReal.toReal_div]; norm_num
    · simp [cexMomStepFn]
    · simp [cexMomStepFn]
    · change ∫ b, cexMomStepFn 3 b ∂(biasedBoolMeasure (2⁻¹) (2⁻¹)) = 0
      rw [integral_biasedBoolMeasure (by simp) (by simp), h3f, h3t]
      ext j; fin_cases j; simp [ENNReal.toReal_inv]
  have hsg := isStochasticGradient_shifted cexCond1Cfg x₀ 4 cexMomMeasures cexMomStepFn hmean
  have hgt_id : ∀ t : ℕ, t = 1 ∨ t = 2 → ∀ ω : Fin 5 → Bool,
      g t ω = adamIterate cexCond1Cfg x₀ g t ω := by
    rintro t (rfl | rfl) ω <;>
      (dsimp only [g]; rw [shiftedGrad_eq]; simp [shiftedRaw, cexMomStepFn])
  have hx1_eval : ∀ ω : Fin 5 → Bool,
      adamIterate cexCond1Cfg x₀ g 1 ω =
        if ω 1 then nccVec (-999981 / 1900) else nccVec (1 / 100) := fun ω ↦ by
    have hev := cexCond1_x1_eval x₀ g (fun ω ↦ by
      dsimp only [g]; rw [shiftedGrad_eq, PiLp.add_apply, adamIterate_zero]
      change x₀.ofLp 0 + (shiftedRaw 4 cexMomStepFn 1 ω).ofLp 0 = _
      simp only [x₀, shiftedRaw, Nat.zero_lt_succ, ↓reduceDIte, cexMomStepFn]
      cases hω1 : ω 1
      · simp [hω1]
      · simp [hω1]; norm_num) ω
    rw [hev]; norm_num [x₀]
  have hx_false_bounds : ∀ ω : Fin 5 → Bool, ω 1 = false →
      (adamIterate cexCond1Cfg x₀ g 0 ω).ofLp 0 = 1 / 100 ∧
      (adamIterate cexCond1Cfg x₀ g 1 ω).ofLp 0 = 1 / 100 ∧
      ((9 / 1000 : ℝ) ≤ (adamIterate cexCond1Cfg x₀ g 2 ω).ofLp 0 ∧
        (adamIterate cexCond1Cfg x₀ g 2 ω).ofLp 0 ≤ 1 / 100) ∧
      ((8 / 1000 : ℝ) ≤ (adamIterate cexCond1Cfg x₀ g 3 ω).ofLp 0 ∧
        (adamIterate cexCond1Cfg x₀ g 3 ω).ofLp 0 ≤ 1 / 100) := fun ω hω1 ↦ by
    have hx0 : (adamIterate cexCond1Cfg x₀ g 0 ω).ofLp 0 = 1 / 100 := by rw [adamIterate_zero]; rfl
    have hx1 : (adamIterate cexCond1Cfg x₀ g 1 ω).ofLp 0 = 1 / 100 := by
      rw [hx1_eval, hω1]; simp [nccVec_apply]
    have h12 := cexCond1_false_step x₀ g le_rfl ω (hgt_id 1 (Or.inl rfl) ω)
      (by linarith) (by linarith)
    have h23 := cexCond1_false_step x₀ g (by omega) ω (hgt_id 2 (Or.inr rfl) ω)
      (by linarith) (by linarith)
    exact ⟨hx0, hx1, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hx_true_bounds : ∀ ω : Fin 5 → Bool, ω 1 = true →
      (adamIterate cexCond1Cfg x₀ g 0 ω).ofLp 0 = 1 / 100 ∧
      (-(527 : ℝ) ≤ (adamIterate cexCond1Cfg x₀ g 1 ω).ofLp 0 ∧
        (adamIterate cexCond1Cfg x₀ g 1 ω).ofLp 0 ≤ -526) ∧
      (-(527 : ℝ) ≤ (adamIterate cexCond1Cfg x₀ g 2 ω).ofLp 0 ∧
        (adamIterate cexCond1Cfg x₀ g 2 ω).ofLp 0 ≤ -473) ∧
      (-(527 : ℝ) ≤ (adamIterate cexCond1Cfg x₀ g 3 ω).ofLp 0 ∧
        (adamIterate cexCond1Cfg x₀ g 3 ω).ofLp 0 ≤ -420) := fun ω hω1 ↦ by
    have hx0 : (adamIterate cexCond1Cfg x₀ g 0 ω).ofLp 0 = 1 / 100 := by rw [adamIterate_zero]; rfl
    have hx1 : (adamIterate cexCond1Cfg x₀ g 1 ω).ofLp 0 = -999981 / 1900 := by
      rw [hx1_eval, hω1]; simp [nccVec_apply]
    have hx1b : -(527 : ℝ) ≤ (adamIterate cexCond1Cfg x₀ g 1 ω).ofLp 0 ∧
        (adamIterate cexCond1Cfg x₀ g 1 ω).ofLp 0 ≤ -526 := by rw [hx1]; norm_num
    have h12 := cexCond1_true_step x₀ g le_rfl ω (hgt_id 1 (Or.inl rfl) ω)
      (by linarith) (by linarith)
    have h23 := cexCond1_true_step x₀ g (by omega) ω (hgt_id 2 (Or.inr rfl) ω)
      (by linarith) (by linarith)
    exact ⟨hx0, hx1b, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hF_pos : IsGeneralizedPowerSmooth 1 (1 / 1000000) 1 F :=
    isGeneralizedPowerSmooth_half_norm_sq_fin1_one (by norm_num)
  have hpaff : HasPAffineVariance 100 100000 2 F (adamIterate cexCond1Cfg x₀ g) g := by
    refine ⟨by norm_num, by norm_num, zero_le_two, le_refl 2,
      fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
    have hdiff_eq : (fun ω ↦ ‖g t ω - gradient F (adamIterate cexCond1Cfg x₀ g t ω)‖ ^ 2) =
        fun ω ↦ ‖shiftedRaw 4 cexMomStepFn (t + 1) ω‖ ^ 2 := funext fun ω ↦ by
      rw [gradient_half_norm_sq_fin1]; dsimp only [g]; rw [shiftedGrad_eq, add_sub_cancel_left]
    rw [hdiff_eq]
    change ∫ ω, ‖shiftedRaw 4 cexMomStepFn (t + 1) ω‖ ^ 2 ∂(Measure.pi cexMomMeasures) ≤ _
    rw [integral_norm_sq_shiftedRaw_succ]; simp_rw [Real.rpow_two]
    have hnn : 0 ≤ ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g t ω)‖ ^ 2 ∂ℙ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rcases lt_or_ge t 4 with ht | ht
    · obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      · have h0f : cexMomStepFn 0 false = nccVec (-(1 / 100)) := rfl
        have h0t : cexMomStepFn 0 true = nccVec (999999 / 100) := rfl
        simp only [Nat.zero_lt_succ, ↓reduceDIte]
        change ∫ b, ‖cexMomStepFn 0 b‖ ^ 2 ∂(biasedBoolMeasure (999999 / 1000000) (1 / 1000000)) ≤ _
        rw [integral_biasedBoolMeasure (ENNReal.div_ne_top (by simp) (by norm_num))
          (ENNReal.div_ne_top (by simp) (by norm_num)), h0f, h0t]
        simp [norm_sq_nccVec, ENNReal.toReal_div]; nlinarith
      · calc _ = (0 : ℝ) := by simp [cexMomStepFn]
          _ ≤ _ := by positivity
      · calc _ = (0 : ℝ) := by simp [cexMomStepFn]
          _ ≤ _ := by positivity
      · simp only [show 3 < 4 by omega, ↓reduceDIte]
        have h3f : cexMomStepFn 3 false = nccVec (-40000) := rfl
        have h3t : cexMomStepFn 3 true = nccVec 40000 := rfl
        have hlhs3 : ∫ b, ‖cexMomStepFn ⟨3, by omega⟩ b‖ ^ 2 ∂cexMomMeasures ⟨3 + 1, by omega⟩ =
            40000 ^ 2 := by
          change ∫ b, ‖cexMomStepFn 3 b‖ ^ 2 ∂(biasedBoolMeasure (2⁻¹) (2⁻¹)) = _
          rw [integral_biasedBoolMeasure (by simp) (by simp), h3f, h3t]
          simp [norm_sq_nccVec, ENNReal.toReal_inv]; norm_num
        have hpt3 : ∀ ω : Fin 5 → Bool, (if ω 1 then (420 : ℝ) ^ 2 else 0) ≤
            ‖gradient F (adamIterate cexCond1Cfg x₀ g 3 ω)‖ ^ 2 := fun ω ↦ by
          rw [gradient_half_norm_sq_fin1, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one,
            Real.norm_eq_abs, sq_abs]
          cases hω1 : ω 1
          · simp [sq_nonneg]
          · simp only [↓reduceIte]; have h3 := (hx_true_bounds ω hω1).2.2.2; nlinarith
        have hge3 : (1 / 1000000 : ℝ) * 420 ^ 2 ≤
            ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g 3 ω)‖ ^ 2 ∂ℙ := by
          have hle := integral_mono (μ := Measure.pi cexMomMeasures)
            Integrable.of_finite Integrable.of_finite hpt3
          rw [integral_eval_pi cexMomMeasures 1 (fun b ↦ if b then (420 : ℝ) ^ 2 else 0)] at hle
          change ∫ b, (if b then (420 : ℝ) ^ 2 else 0)
            ∂(biasedBoolMeasure (999999 / 1000000) (1 / 1000000)) ≤
            ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g 3 ω)‖ ^ 2 ∂ℙ at hle
          rw [integral_biasedBoolMeasure (ENNReal.div_ne_top (by simp) (by norm_num))
            (ENNReal.div_ne_top (by simp) (by norm_num))] at hle
          simp [ENNReal.toReal_div] at hle; linarith
        rw [hlhs3]; nlinarith
    · have hnot : ¬ t < 4 := by omega
      simp only [hnot, ↓reduceDIte]; positivity
  have hC0_path : HasPathwiseGradNormRatioBound (3 / 2) 4 F (adamIterate cexCond1Cfg x₀ g) := by
    refine ⟨by norm_num, fun ω ↦ ?_⟩
    have hnorm_eq : ∀ t : ℕ, ‖gradient F (adamIterate cexCond1Cfg x₀ g t ω)‖ =
        |(adamIterate cexCond1Cfg x₀ g t ω).ofLp 0| := fun t ↦ by
      rw [gradient_half_norm_sq_fin1, PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs,
        sq_abs, Real.sqrt_sq_eq_abs]
    simp_rw [hnorm_eq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    push_cast; rw [Real.sqrt_le_left (by positivity)]
    cases hω1 : ω 1
    · obtain ⟨hx0, hx1, hx2, hx3⟩ := hx_false_bounds ω hω1
      rw [hx0, hx1, abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; nlinarith
    · obtain ⟨hx0, hx1b, hx2b, hx3b⟩ := hx_true_bounds ω hω1
      rw [hx0, abs_of_nonneg (by norm_num), abs_of_neg (by linarith), abs_of_neg (by linarith),
        abs_of_neg (by linarith)]; nlinarith
  have hC0_lt : (3 / 2 : ℝ) < Real.sqrt (4 : ℕ) := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hS1_le : ∑ t ∈ Finset.range 4, ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g t ω)‖ ∂ℙ ≤
      4 * (10527 / 1000000 : ℝ) := by
    have hsum : ∑ t ∈ Finset.range 4, ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g t ω)‖ ∂ℙ ≤
        ∑ _ ∈ Finset.range 4, (10527 / 1000000 : ℝ) := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      · have hbd : ∀ ω : Fin 5 → Bool,
            ‖gradient F (adamIterate cexCond1Cfg x₀ g t ω)‖ ≤
              if ω 1 then (527 : ℝ) else 1 / 100 := fun ω ↦ by
          rw [gradient_half_norm_sq_fin1, PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs,
            sq_abs, Real.sqrt_sq_eq_abs]
          have hmem : t < 4 := Finset.mem_range.mp ht
          cases hω1 : ω 1
          · simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hx0, hx1, hx2, hx3⟩ := hx_false_bounds ω hω1
            obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
            · rw [hx0, abs_of_nonneg (by norm_num)]
            · rw [hx1, abs_of_nonneg (by norm_num)]
            · rw [abs_of_nonneg (by linarith)]; exact hx2.2
            · rw [abs_of_nonneg (by linarith)]; exact hx3.2
          · simp only [↓reduceIte]
            obtain ⟨hx0, hx1b, hx2b, hx3b⟩ := hx_true_bounds ω hω1
            obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
            · rw [hx0, abs_of_nonneg (by norm_num)]; norm_num
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_neg (by linarith)]; linarith
        have hle := integral_mono (μ := Measure.pi cexMomMeasures)
          Integrable.of_finite Integrable.of_finite hbd
        rw [integral_eval_pi cexMomMeasures 1 (fun b ↦ if b then (527 : ℝ) else 1 / 100)] at hle
        change ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g t ω)‖ ∂ℙ ≤
            ∫ b, (if b then (527 : ℝ) else 1 / 100)
              ∂(biasedBoolMeasure (999999 / 1000000) (1 / 1000000)) at hle
        rw [integral_biasedBoolMeasure (ENNReal.div_ne_top (by simp) (by norm_num))
          (ENNReal.div_ne_top (by simp) (by norm_num))] at hle
        simp [ENNReal.toReal_div] at hle; linarith
    exact hsum.trans (by simp)
  have hlhs_ge : (10000 : ℝ) ≤ ((1 : ℝ) / (4 : ℕ)) * ∑ t ∈ Finset.range 4,
      ∫ ω, ‖adamFirstMoment cexCond1Cfg x₀ g t ω -
        gradient F (adamIterate cexCond1Cfg x₀ g t ω)‖ ∂ℙ := by
    have hm3 : ∫ ω, ‖adamFirstMoment cexCond1Cfg x₀ g 3 ω -
        gradient F (adamIterate cexCond1Cfg x₀ g 3 ω)‖ ∂ℙ = 40000 := by
      have hpt : ∀ ω, ‖adamFirstMoment cexCond1Cfg x₀ g 3 ω -
          gradient F (adamIterate cexCond1Cfg x₀ g 3 ω)‖ = 40000 := fun ω ↦ by
        have hm3' : adamFirstMoment cexCond1Cfg x₀ g 3 ω = g 3 ω := by
          rw [adamFirstMoment_succ]; have hb1 : cexCond1Cfg.beta1 = 0 := rfl
          rw [hb1, zero_smul, sub_zero, one_smul, zero_add]
        rw [hm3', gradient_half_norm_sq_fin1]
        dsimp only [g]; rw [shiftedGrad_eq, add_sub_cancel_left]
        simp only [shiftedRaw, show 3 < 4 by omega, ↓reduceDIte, cexMomStepFn]
        cases h4 : ω 4 <;> simp [h4, norm_nccVec]
      simp_rw [hpt]; rw [integral_const, probReal_univ, one_smul]
    have hle_sum := Finset.single_le_sum
      (f := fun t ↦ ∫ ω, ‖adamFirstMoment cexCond1Cfg x₀ g t ω -
        gradient F (adamIterate cexCond1Cfg x₀ g t ω)‖ ∂ℙ)
      (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (by decide : 3 ∈ Finset.range 4)
    push_cast; linarith
  have hx0_norm : ‖gradient F x₀‖ = 1 / 100 := by
    rw [gradient_half_norm_sq_fin1, norm_nccVec]; norm_num
  have hShat : effectiveNoise 100 100000 2 = 100 := by rw [effectiveNoise_apply]; norm_num
  have hes : effectiveSmoothness 1 (1 / 1000000) 1 = 1 := by
    rw [effectiveSmoothness_apply]; ring
  have hb1 : cexCond1Cfg.beta1 = 0 := rfl; have hlr : cexCond1Cfg.lr = 1000 := rfl
  have hS1_nn : 0 ≤ ∑ t ∈ Finset.range 4,
      ∫ ω, ‖gradient F (adamIterate cexCond1Cfg x₀ g t ω)‖ ∂ℙ :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  refine ⟨Fin 5 → Bool, ms, ℱ, cexCond1Cfg, x₀, g, 1, 1 / 1000000, 1, 100, 100000, 2, 3 / 2,
    F, 4, inferInstance, by norm_num [cexCond1Cfg], by norm_num [cexCond1Cfg],
    by norm_num [cexCond1Cfg], by norm_num [cexCond1Cfg], by norm_num [cexCond1Cfg],
    by norm_num [cexCond1Cfg], by norm_num, by norm_num, by norm_num, le_rfl,
    by norm_num, by norm_num, by norm_num, le_rfl, fun z ↦ by dsimp [F]; positivity,
    hF_pos, hsg, hpaff, by norm_num, hC0_lt, hC0_path, by norm_num, ?_, ?_⟩ <;>
  · intro hcontra
    rw [hx0_norm, hShat, hes, cexCond1RatioBound_eq, hb1, hlr] at hcontra
    change _ ≤ _ at hcontra; push_cast at hcontra
    simp only [sub_zero, mul_one, zero_mul, zero_div, add_zero, Real.sqrt_one] at hcontra; nlinarith

end CexCondition1

/-! ### Counterexample 2: Omitted `σ₁` in `paperEffectiveNoise` (Theorem 3.1 / Corollary 3.3) -/

section CexEffectiveNoise

private noncomputable def cex1Measures : Fin 17 → Measure Bool :=
  fun _ ↦ biasedBoolMeasure (63 / 64) (1 / 64)

private lemma isProbabilityMeasure_cex1Measures (i : Fin 17) :
    IsProbabilityMeasure (cex1Measures i) :=
  isProbabilityMeasure_biasedBoolMeasure (by
    rw [← ENNReal.add_div, show (63 : ℝ≥0∞) + 1 = 64 by norm_num,
      ENNReal.div_self (by norm_num) (by simp)])

private noncomputable def cex1StepFn : Fin 16 → Bool → EuclideanSpace ℝ (Fin 1) :=
  fun _ b ↦ if b then nccVec (63 * 40000) else nccVec (-40000)

private noncomputable def cex1Cfg : AdamParams := ⟨100, 0, 19 / 100, 100⟩

private lemma cex1RatioBound_eq : adamRatioBound cex1Cfg = 10 / 9 := by
  rw [adamRatioBound_apply]
  have h1 : 1 - cex1Cfg.beta2 = (9 / 10 : ℝ) ^ 2 := by norm_num [cex1Cfg]
  have h2 : 1 - cex1Cfg.beta1 ^ 2 / cex1Cfg.beta2 = 1 := by norm_num [cex1Cfg]
  rw [h1, h2, Real.sqrt_sq (by norm_num), Real.sqrt_one]; norm_num [cex1Cfg]

/-- **Counterexample to omitted `σ₁` in `paperEffectiveNoise`** (`README.md#formalization-notes` §3,
Theorem 3.1, Corollary 3.3, and Section 4 Proof Sketch): replacing `effectiveNoise σ₀ σ₁ p`
(`σ₀ + √((2 - p) / 2) * σ₁`, retained in Eq. (17), Eq. (50), and Eq. (51)) by
`paperEffectiveNoise σ₀ p` (`σ₀ + √((2 - p) / 2)`) violates Theorem 3.1 on a `T = 16` stochastic
trajectory on `EuclideanSpace ℝ (Fin 1)` with `p = 0`, `σ₀ = 1/1000`, `σ₁ = 64 * 40000`, and
`C₀ = 3` (`1 ≤ C₀ < √T = 4`), satisfying conditional and unconditional `p`-affine variance as well
as both pathwise and expected Condition 1. -/
theorem not_adam_convergence_general_paperEffectiveNoise :
    ∃ (Ω : Type) (ms : MeasureSpace Ω) (ℱ : Filtration ℕ ms.toMeasurableSpace) (cfg : AdamParams)
      (x₀ : EuclideanSpace ℝ (Fin 1)) (g : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (L₀ L₁ q σ₀ σ₁ p C₀ F_star : ℝ) (F : EuclideanSpace ℝ (Fin 1) → ℝ) (T : ℕ),
      IsProbabilityMeasure (@volume Ω ms) ∧
      0 < cfg.lr ∧ 0 ≤ cfg.beta1 ∧ 0 < cfg.beta2 ∧ cfg.beta2 < 1 ∧
      cfg.beta1 ^ 2 < cfg.beta2 ∧ 0 < cfg.eps ∧
      0 < L₀ ∧ 0 < L₁ ∧ 0 < q ∧ q ≤ 1 ∧ 0 < σ₀ ∧ 0 < σ₁ ∧ 0 ≤ p ∧ p ≤ 2 ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), F_star ≤ F x) ∧
      IsGeneralizedPowerSmooth L₀ L₁ q F ∧
      IsStochasticGradient F (adamIterate cfg x₀ g) g ℱ ∧
      HasConditionalPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ℱ ∧
      HasPAffineVariance σ₀ σ₁ p F (adamIterate cfg x₀ g) g ∧
      1 ≤ C₀ ∧ C₀ < Real.sqrt (T : ℕ) ∧
      HasPathwiseGradNormRatioBound C₀ T F (adamIterate cfg x₀ g) ∧
      HasExpectedGradNormRatioBound C₀ T F (adamIterate cfg x₀ g) ∧
      0 < T ∧
      ¬ (((1 : ℝ) / T) *
          ((∑ t ∈ Finset.range T,
              ∫ ω, (∑ j : Fin 1, adamIterateRatio cfg x₀ g t ω j *
                |gradient F (adamIterate cfg x₀ g t ω) j|) ∂(@volume Ω ms)) -
            ((cfg.lr * adamRatioBound cfg ^ 2 * (1 : ℕ) * q * L₁) / 2 +
              2 * C₀ * adamRatioBound cfg * Real.sqrt (1 : ℕ) * σ₁ *
                Real.sqrt (p * (1 - cfg.beta1)) +
              (2 * cfg.lr * adamRatioBound cfg ^ 2 * (1 : ℕ) * q * L₁) / (1 - cfg.beta1)) *
              ∑ t ∈ Finset.range T,
                ∫ ω, ‖gradient F (adamIterate cfg x₀ g t ω)‖ ∂(@volume Ω ms)) ≤
        (F x₀ - F_star) / (cfg.lr * T) +
          (2 * adamRatioBound cfg * Real.sqrt (1 : ℕ) * ‖gradient F x₀‖) /
            (T * (1 - cfg.beta1)) +
          2 * Real.sqrt (1 - cfg.beta1) * adamRatioBound cfg * Real.sqrt (1 : ℕ) *
            paperEffectiveNoise σ₀ p +
          (2 * cfg.lr * adamRatioBound cfg ^ 2 * (1 : ℕ) * effectiveSmoothness L₀ L₁ q) /
            (1 - cfg.beta1) +
          (cfg.lr * adamRatioBound cfg ^ 2 * (1 : ℕ) * effectiveSmoothness L₀ L₁ q) /
            (2 * T)) := by
  let _ : ∀ i : Fin 17, IsProbabilityMeasure (cex1Measures i) := isProbabilityMeasure_cex1Measures
  let ms : MeasureSpace (Fin 17 → Bool) := ⟨Measure.pi cex1Measures⟩
  let _ : MeasureSpace (Fin 17 → Bool) := ms
  let _ : IsProbabilityMeasure (@volume (Fin 17 → Bool) ms) := by
    change IsProbabilityMeasure (Measure.pi cex1Measures); infer_instance
  let x₀ : EuclideanSpace ℝ (Fin 1) := nccVec 1800
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ((1 : ℝ) / 2) * ‖y‖ ^ 2
  let g : ℕ → (Fin 17 → Bool) → EuclideanSpace ℝ (Fin 1) :=
    shiftedGrad cex1Cfg x₀ 16 cex1StepFn
  let ℱ := shiftedFiltration 16 cex1StepFn
  have hmean : ∀ i : Fin 16, ∫ b, cex1StepFn i b ∂(cex1Measures ⟨i.1 + 1, by omega⟩) = 0 := by
    intro i
    change ∫ b, cex1StepFn i b ∂(biasedBoolMeasure (63 / 64) (1 / 64)) = 0
    rw [integral_biasedBoolMeasure (ENNReal.div_ne_top (by simp) (by norm_num))
      (ENNReal.div_ne_top (by simp) (by norm_num))]
    ext j; fin_cases j
    simp only [cex1StepFn, Bool.false_eq_true, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, nccVec_apply, PiLp.zero_apply, ENNReal.toReal_div]
    norm_num
  have hsg := isStochasticGradient_shifted cex1Cfg x₀ 16 cex1Measures cex1StepFn hmean
  have hF_pos : IsGeneralizedPowerSmooth 1 (1 / 1000000000) 1 F :=
    isGeneralizedPowerSmooth_half_norm_sq_fin1_one (by norm_num)
  have hpaff_cond :
      HasConditionalPAffineVariance (1 / 1000) (64 * 40000) 0 F (adamIterate cex1Cfg x₀ g) g ℱ := by
    refine ⟨by norm_num, by norm_num, le_refl 0, zero_le_two,
      fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
    have hdiff_eq : (fun ω ↦ ‖g t ω - gradient F (adamIterate cex1Cfg x₀ g t ω)‖ ^ 2) =
        fun ω ↦ ‖shiftedRaw 16 cex1StepFn (t + 1) ω‖ ^ 2 := funext fun ω ↦ by
      rw [gradient_half_norm_sq_fin1]; dsimp only [g]; rw [shiftedGrad_eq, add_sub_cancel_left]
    rw [hdiff_eq]
    filter_upwards [condExp_norm_sq_shiftedRaw_succ 16 cex1Measures cex1StepFn t] with ω hω
    change (Measure.pi cex1Measures)[fun ω' ↦ ‖shiftedRaw 16 cex1StepFn (t + 1) ω'‖ ^ 2 |
        shiftedFiltration 16 cex1StepFn t] ω ≤ _
    rw [hω, integral_norm_sq_shiftedRaw_succ, Real.rpow_zero, mul_one]
    split_ifs with ht
    · change ∫ b, ‖cex1StepFn ⟨t, ht⟩ b‖ ^ 2 ∂(biasedBoolMeasure (63 / 64) (1 / 64)) ≤ _
      rw [integral_biasedBoolMeasure (ENNReal.div_ne_top (by simp) (by norm_num))
        (ENNReal.div_ne_top (by simp) (by norm_num))]
      simp only [cex1StepFn, Bool.false_eq_true, ↓reduceIte, norm_sq_nccVec, smul_eq_mul,
        ENNReal.toReal_div]
      norm_num
    · positivity
  have hpaff : HasPAffineVariance (1 / 1000) (64 * 40000) 0 F (adamIterate cex1Cfg x₀ g) g :=
    hpaff_cond.hasPAffineVariance
  let ω₀ : Fin 17 → Bool := fun _ ↦ false
  have hprob_ω₀ : (3 / 4 : ℝ) ≤ ((ℙ : Measure (Fin 17 → Bool)) {ω₀}).toReal := by
    have hset : ({ω₀} : Set (Fin 17 → Bool)) = Set.univ.pi (fun _ : Fin 17 ↦ {false}) := by
      ext ω; simp [ω₀, funext_iff]
    change (3 / 4 : ℝ) ≤ (Measure.pi cex1Measures {ω₀}).toReal
    rw [hset, Measure.pi_pi]
    simp [cex1Measures, biasedBoolMeasure, ENNReal.toReal_div]; norm_num
  have hball_step : ∀ (t : ℕ) (ω : Fin 17 → Bool),
      ‖adamIterate cex1Cfg x₀ g t ω - x₀‖ ≤ (1000 / 9 : ℝ) * (t : ℝ) := fun t ω ↦ by
    induction t with
    | zero => simp
    | succ k ih =>
      have hs := adamIterate_sub_norm_le cex1Cfg x₀ g k ω (by norm_num [cex1Cfg])
        (by norm_num [cex1Cfg]) (by norm_num [cex1Cfg]) (by norm_num [cex1Cfg])
        (by norm_num [cex1Cfg]) (by norm_num [cex1Cfg])
      rw [cex1RatioBound_eq, Nat.cast_one, Real.sqrt_one, mul_one] at hs
      have hlr : cex1Cfg.lr = 100 := rfl; rw [hlr] at hs
      have hs' : ‖adamIterate cex1Cfg x₀ g (k + 1) ω - adamIterate cex1Cfg x₀ g k ω‖ ≤
          1000 / 9 := by linarith
      calc ‖adamIterate cex1Cfg x₀ g (k + 1) ω - x₀‖
          = ‖(adamIterate cex1Cfg x₀ g (k + 1) ω - adamIterate cex1Cfg x₀ g k ω) +
              (adamIterate cex1Cfg x₀ g k ω - x₀)‖ := by congr 1; abel
        _ ≤ 1000 / 9 + (1000 / 9 : ℝ) * (k : ℝ) := (norm_add_le _ _).trans (add_le_add hs' ih)
        _ = (1000 / 9 : ℝ) * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have hgnorm_bounds : ∀ (t : ℕ) (ω : Fin 17 → Bool), t < 16 →
      1800 - (1000 / 9 : ℝ) * (t : ℝ) ≤ ‖gradient F (adamIterate cex1Cfg x₀ g t ω)‖ ∧
      ‖gradient F (adamIterate cex1Cfg x₀ g t ω)‖ ≤ 1800 + (1000 / 9 : ℝ) * (t : ℝ) := by
    intro t ω _; rw [gradient_half_norm_sq_fin1]
    have hx0_norm : ‖x₀‖ = 1800 := by simp [x₀, norm_nccVec]
    have hb := hball_step t ω
    have htri : ‖x₀‖ - ‖adamIterate cex1Cfg x₀ g t ω‖ ≤ ‖x₀ - adamIterate cex1Cfg x₀ g t ω‖ :=
      norm_sub_norm_le _ _
    rw [hx0_norm, norm_sub_rev] at htri
    have hadd : ‖adamIterate cex1Cfg x₀ g t ω‖ ≤ ‖adamIterate cex1Cfg x₀ g t ω - x₀‖ + ‖x₀‖ := by
      simpa using norm_add_le (adamIterate cex1Cfg x₀ g t ω - x₀) x₀
    exact ⟨by linarith, by linarith⟩
  have hC0_path : HasPathwiseGradNormRatioBound 3 16 F (adamIterate cex1Cfg x₀ g) := by
    refine ⟨by norm_num, fun ω ↦ ?_⟩
    have hS1_lo : (46400 / 3 : ℝ) ≤
        ∑ t ∈ Finset.range 16, ‖gradient F (adamIterate cex1Cfg x₀ g t ω)‖ := by
      have h1 := Finset.sum_le_sum fun t ht ↦ (hgnorm_bounds t ω (Finset.mem_range.mp ht)).1
      have hev : ∑ t ∈ Finset.range 16, (1800 - (1000 / 9 : ℝ) * (t : ℝ)) = 46400 / 3 := by
        norm_num [Finset.sum_range_succ]
      linarith
    have hS2_hi : ∑ t ∈ Finset.range 16, ‖gradient F (adamIterate cex1Cfg x₀ g t ω)‖ ^ 2 ≤
        9327040000 / 81 := by
      have h1 : ∑ t ∈ Finset.range 16, ‖gradient F (adamIterate cex1Cfg x₀ g t ω)‖ ^ 2 ≤
          ∑ t ∈ Finset.range 16, (1800 + (1000 / 9 : ℝ) * (t : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun t ht ↦ by
          have hb := hgnorm_bounds t ω (Finset.mem_range.mp ht)
          have hnn := norm_nonneg (gradient F (adamIterate cex1Cfg x₀ g t ω))
          have ht0 := Nat.cast_nonneg (α := ℝ) t
          exact sq_le_sq' (by linarith) hb.2
      have hev : ∑ t ∈ Finset.range 16, (1800 + (1000 / 9 : ℝ) * (t : ℝ)) ^ 2 =
          9327040000 / 81 := by norm_num [Finset.sum_range_succ]
      exact h1.trans hev.le
    push_cast
    rw [Real.sqrt_le_left (by positivity), div_pow, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith [hS1_lo, hS2_hi]
  have hC0_exp : HasExpectedGradNormRatioBound 3 16 F (adamIterate cex1Cfg x₀ g) := by
    refine ⟨by norm_num, ?_⟩
    have hS1_lo : (46400 / 3 : ℝ) ≤
        ∑ t ∈ Finset.range 16, ∫ ω, ‖gradient F (adamIterate cex1Cfg x₀ g t ω)‖ ∂ℙ := by
      have h1 : ∑ t ∈ Finset.range 16, (1800 - (1000 / 9 : ℝ) * (t : ℝ)) ≤
          ∑ t ∈ Finset.range 16, ∫ ω, ‖gradient F (adamIterate cex1Cfg x₀ g t ω)‖ ∂ℙ :=
        Finset.sum_le_sum fun t ht ↦ by
          calc 1800 - (1000 / 9 : ℝ) * (t : ℝ)
              = ∫ _ : Fin 17 → Bool, (1800 - (1000 / 9 : ℝ) * (t : ℝ))
                  ∂(Measure.pi cex1Measures) := by rw [integral_const, probReal_univ, one_smul]
            _ ≤ _ := integral_mono Integrable.of_finite Integrable.of_finite
                  (fun ω ↦ (hgnorm_bounds t ω (Finset.mem_range.mp ht)).1)
      have hev : ∑ t ∈ Finset.range 16, (1800 - (1000 / 9 : ℝ) * (t : ℝ)) = 46400 / 3 := by
        norm_num [Finset.sum_range_succ]
      exact hev.symm.le.trans h1
    have hS2_hi : ∑ t ∈ Finset.range 16,
        ∫ ω, ‖gradient F (adamIterate cex1Cfg x₀ g t ω)‖ ^ 2 ∂ℙ ≤ 9327040000 / 81 := by
      have h1 : ∑ t ∈ Finset.range 16,
            ∫ ω, ‖gradient F (adamIterate cex1Cfg x₀ g t ω)‖ ^ 2 ∂ℙ ≤
          ∑ t ∈ Finset.range 16, (1800 + (1000 / 9 : ℝ) * (t : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun t ht ↦ by
          calc ∫ ω, ‖gradient F (adamIterate cex1Cfg x₀ g t ω)‖ ^ 2 ∂(Measure.pi cex1Measures)
              ≤ ∫ _ : Fin 17 → Bool, (1800 + (1000 / 9 : ℝ) * (t : ℝ)) ^ 2
                  ∂(Measure.pi cex1Measures) :=
                integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ by
                  have hb := hgnorm_bounds t ω (Finset.mem_range.mp ht)
                  have hnn := norm_nonneg (gradient F (adamIterate cex1Cfg x₀ g t ω))
                  have ht0 := Nat.cast_nonneg (α := ℝ) t
                  exact sq_le_sq' (by linarith) hb.2
            _ = (1800 + (1000 / 9 : ℝ) * (t : ℝ)) ^ 2 := by
                rw [integral_const, probReal_univ, one_smul]
      have hev : ∑ t ∈ Finset.range 16, (1800 + (1000 / 9 : ℝ) * (t : ℝ)) ^ 2 =
          9327040000 / 81 := by norm_num [Finset.sum_range_succ]
      exact h1.trans hev.le
    push_cast
    rw [Real.sqrt_le_left (by positivity), div_pow, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith [hS1_lo, hS2_hi]
  have hC0_lt : (3 : ℝ) < Real.sqrt (16 : ℕ) := by
    rw [show ((16 : ℕ) : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hupper_x : ∀ t : ℕ, (adamIterate cex1Cfg x₀ g t ω₀).ofLp 0 ≤
      1800 + (1000 / 9 : ℝ) * (t : ℝ) := fun t ↦ by
    have hcoord := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
      ((PiLp.norm_apply_le (adamIterate cex1Cfg x₀ g t ω₀ - x₀) 0).trans (hball_step t ω₀)))
    rw [PiLp.sub_apply] at hcoord
    have hx00 : x₀ 0 = 1800 := rfl; rw [hx00] at hcoord; linarith
  have hm_eq_g : ∀ (t : ℕ) (ω : Fin 17 → Bool), adamFirstMoment cex1Cfg x₀ g t ω = g t ω := by
    intro t ω; have hb1 : cex1Cfg.beta1 = 0 := rfl
    cases t <;> simp [adamFirstMoment_zero, adamFirstMoment_succ, hb1]
  have hg_ω₀ : ∀ t : ℕ, t < 16 →
      (g t ω₀).ofLp 0 = (adamIterate cex1Cfg x₀ g t ω₀).ofLp 0 - 40000 := fun t ht ↦ by
    dsimp only [g]; rw [shiftedGrad_eq, PiLp.add_apply]; simp [ω₀, shiftedRaw, ht, cex1StepFn]; ring
  have hu_of_bounds : ∀ t : ℕ, t < 16 →
      1800 ≤ (adamIterate cex1Cfg x₀ g t ω₀).ofLp 0 →
      0 ≤ (adamSecondMoment cex1Cfg x₀ g t ω₀).ofLp 0 →
      (adamSecondMoment cex1Cfg x₀ g t ω₀).ofLp 0 ≤ 40000 ^ 2 →
      9 / 10 ≤ adamIterateRatio cex1Cfg x₀ g t ω₀ 0 ∧
      Real.sign (adamFirstMoment cex1Cfg x₀ g t ω₀ 0) = -1 := by
    intro t ht hx_lo hv_lo hv_hi
    have hx_hi : (adamIterate cex1Cfg x₀ g t ω₀).ofLp 0 ≤ 3500 := by
      have hk := hupper_x t; have : (t : ℝ) ≤ 15 := by exact_mod_cast Nat.le_of_lt_succ ht
      linarith
    have hgt := hg_ω₀ t ht
    have hmt : adamFirstMoment cex1Cfg x₀ g t ω₀ 0 = (g t ω₀).ofLp 0 :=
      congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) (hm_eq_g t ω₀)
    have hsgn : Real.sign (adamFirstMoment cex1Cfg x₀ g t ω₀ 0) = -1 :=
      Real.sign_of_neg (by linarith)
    have habs : 36500 ≤ |adamFirstMoment cex1Cfg x₀ g t ω₀ 0| := by
      rw [abs_of_neg (by linarith)]; linarith
    have hsqrt_le : Real.sqrt ((adamSecondMoment cex1Cfg x₀ g t ω₀).ofLp 0) ≤ 40000 :=
      (Real.sqrt_le_left (by norm_num)).mpr hv_hi
    have hsqrt_nn : 0 ≤ Real.sqrt ((adamSecondMoment cex1Cfg x₀ g t ω₀).ofLp 0) :=
      Real.sqrt_nonneg _
    have heps : cex1Cfg.eps = 100 := rfl
    refine ⟨?_, hsgn⟩
    rw [adamIterateRatio_apply]
    change 9 / 10 ≤ |adamFirstMoment cex1Cfg x₀ g t ω₀ 0| /
      (Real.sqrt ((adamSecondMoment cex1Cfg x₀ g t ω₀).ofLp 0) + cex1Cfg.eps)
    rw [heps, le_div_iff₀ (by linarith)]; linarith
  have htraj : ∀ t : ℕ, t ≤ 16 →
      (1800 : ℝ) + (90 : ℝ) * (t : ℝ) ≤ (adamIterate cex1Cfg x₀ g t ω₀).ofLp 0 ∧
      (∀ _ : t < 16,
        0 ≤ (adamSecondMoment cex1Cfg x₀ g t ω₀).ofLp 0 ∧
        (adamSecondMoment cex1Cfg x₀ g t ω₀).ofLp 0 ≤ 40000 ^ 2) := by
    intro t ht; induction t with
    | zero =>
      refine ⟨by simp [x₀], fun h0 ↦ ?_⟩
      rw [adamSecondMoment_zero_apply]; have hg0 := hg_ω₀ 0 h0; rw [adamIterate_zero] at hg0
      have hx00 : x₀.ofLp 0 = 1800 := rfl; rw [hx00] at hg0
      change 0 ≤ (1 - cex1Cfg.beta2) * ((g 0 ω₀).ofLp 0) ^ 2 ∧
        (1 - cex1Cfg.beta2) * ((g 0 ω₀).ofLp 0) ^ 2 ≤ 40000 ^ 2
      rw [hg0]; constructor <;> norm_num [cex1Cfg]
    | succ k ih =>
      have hk16 : k < 16 := by omega
      obtain ⟨hxk_lo, hvk_fn⟩ := ih (by omega); obtain ⟨hvk_lo, hvk_hi⟩ := hvk_fn hk16
      have hk_1800 : 1800 ≤ (adamIterate cex1Cfg x₀ g k ω₀).ofLp 0 := by
        have := Nat.cast_nonneg (α := ℝ) k; linarith
      obtain ⟨huk_ge, hsgn_k⟩ := hu_of_bounds k hk16 hk_1800 hvk_lo hvk_hi
      have hstep := adamIterate_sub_eq cex1Cfg x₀ g k ω₀ 0; rw [hsgn_k] at hstep
      have hlr : cex1Cfg.lr = 100 := rfl; rw [hlr] at hstep
      have hx_succ_lo : (1800 : ℝ) + (90 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤
          (adamIterate cex1Cfg x₀ g (k + 1) ω₀).ofLp 0 := by
        have hxk_lo' : (1800 : ℝ) + (90 : ℝ) * (k : ℝ) ≤ adamIterate cex1Cfg x₀ g k ω₀ 0 := hxk_lo
        push_cast; linarith
      refine ⟨hx_succ_lo, fun ht' ↦ ?_⟩
      have hx_succ_hi : (adamIterate cex1Cfg x₀ g (k + 1) ω₀).ofLp 0 ≤ 3500 := by
        have hk := hupper_x (k + 1); have : ((k + 1 : ℕ) : ℝ) ≤ 15 := by
          exact_mod_cast Nat.le_of_lt_succ ht'
        linarith
      have hgk1 := hg_ω₀ (k + 1) ht'
      have hgk1_sq : ((g (k + 1) ω₀).ofLp 0) ^ 2 ≤ 40000 ^ 2 := by
        have hcast : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hnn : 0 ≤ (adamIterate cex1Cfg x₀ g (k + 1) ω₀).ofLp 0 := by linarith
        nlinarith
      rw [adamSecondMoment_succ_apply]
      change 0 ≤ cex1Cfg.beta2 * (adamSecondMoment cex1Cfg x₀ g k ω₀).ofLp 0 +
          (1 - cex1Cfg.beta2) * ((g (k + 1) ω₀).ofLp 0) ^ 2 ∧
        cex1Cfg.beta2 * (adamSecondMoment cex1Cfg x₀ g k ω₀).ofLp 0 +
          (1 - cex1Cfg.beta2) * ((g (k + 1) ω₀).ofLp 0) ^ 2 ≤ 40000 ^ 2
      have hb2_val : cex1Cfg.beta2 = 19 / 100 := rfl; rw [hb2_val]
      constructor <;> nlinarith [sq_nonneg ((g (k + 1) ω₀).ofLp 0)]
  have hint_ge_ω₀ : ∀ (f : (Fin 17 → Bool) → ℝ), (∀ ω, 0 ≤ f ω) →
      (3 / 4 : ℝ) * f ω₀ ≤ ∫ ω, f ω ∂ℙ := fun f hf ↦ by
    have hle : ∀ ω, ({ω₀} : Set (Fin 17 → Bool)).indicator (fun _ ↦ f ω₀) ω ≤ f ω := fun ω ↦ by
      by_cases h : ω = ω₀ <;> simp [Set.indicator, h, hf ω]
    have hint_le := integral_mono (μ := Measure.pi cex1Measures) Integrable.of_finite
      Integrable.of_finite hle
    rw [integral_indicator_const (f ω₀) MeasurableSet.of_discrete, Measure.real_def,
      smul_eq_mul] at hint_le
    exact (mul_le_mul_of_nonneg_right hprob_ω₀ (hf ω₀)).trans hint_le
  let S₁ : ℝ := ∑ t ∈ Finset.range 16, ∫ ω, ‖gradient F (adamIterate cex1Cfg x₀ g t ω)‖ ∂ℙ
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hS₁_le : S₁ ≤ 56000 := by
    have hint_le : ∀ t ∈ Finset.range 16,
        ∫ ω, ‖gradient F (adamIterate cex1Cfg x₀ g t ω)‖ ∂(Measure.pi cex1Measures) ≤ 3500 :=
      fun t ht ↦ by
        have ht15 : (t : ℝ) ≤ 15 := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp ht)
        calc _ ≤ ∫ _ : Fin 17 → Bool, (3500 : ℝ) ∂(Measure.pi cex1Measures) :=
              integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ by
                have hb := (hgnorm_bounds t ω (Finset.mem_range.mp ht)).2; linarith
          _ = 3500 := by rw [integral_const, probReal_univ, one_smul]
    calc S₁ ≤ ∑ _ ∈ Finset.range 16, (3500 : ℝ) := Finset.sum_le_sum hint_le
      _ = 56000 := by norm_num
  refine ⟨Fin 17 → Bool, ms, ℱ, cex1Cfg, x₀, g, 1, 1 / 1000000000, 1, 1 / 1000, 64 * 40000,
    0, 3, 0, F, 16,
    inferInstance, by norm_num [cex1Cfg], by norm_num [cex1Cfg], by norm_num [cex1Cfg],
    by norm_num [cex1Cfg], by norm_num [cex1Cfg], by norm_num [cex1Cfg],
    by norm_num, by norm_num, by norm_num, le_rfl,
    by norm_num, by norm_num, le_rfl, by norm_num,
    fun z ↦ by dsimp [F]; positivity, hF_pos, hsg, hpaff_cond, hpaff,
    by norm_num, hC0_lt, hC0_path, hC0_exp, by norm_num, fun hcontra ↦ ?_⟩
  have hterm_ge : ∀ t ∈ Finset.range 16,
      (27 / 40 : ℝ) * (1800 + 90 * (t : ℝ)) ≤
        ∫ ω, (∑ j : Fin 1, adamIterateRatio cex1Cfg x₀ g t ω j *
          |gradient F (adamIterate cex1Cfg x₀ g t ω) j|) ∂ℙ := fun t ht_mem ↦ by
    have ht : t < 16 := Finset.mem_range.mp ht_mem
    obtain ⟨hxt_lo, hvt_fn⟩ := htraj t ht.le; obtain ⟨hvt_lo, hvt_hi⟩ := hvt_fn ht
    have hxt_1800 : 1800 ≤ (adamIterate cex1Cfg x₀ g t ω₀).ofLp 0 := by
      have := Nat.cast_nonneg (α := ℝ) t; linarith
    have hut_ge := (hu_of_bounds t ht hxt_1800 hvt_lo hvt_hi).1
    have hfn_nn : ∀ ω, 0 ≤ ∑ j : Fin 1, adamIterateRatio cex1Cfg x₀ g t ω j *
        |gradient F (adamIterate cex1Cfg x₀ g t ω) j| := fun ω ↦
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (adamIterateRatio_nonneg _ _ _ _ _ _ (by norm_num [cex1Cfg])) (abs_nonneg _)
    have hω₀_val : (9 / 10 : ℝ) * (1800 + 90 * (t : ℝ)) ≤
        ∑ j : Fin 1, adamIterateRatio cex1Cfg x₀ g t ω₀ j *
          |gradient F (adamIterate cex1Cfg x₀ g t ω₀) j| := by
      rw [Fin.sum_univ_one, gradient_half_norm_sq_fin1]
      rw [abs_of_nonneg (by linarith : 0 ≤ (adamIterate cex1Cfg x₀ g t ω₀) 0)]; nlinarith
    linarith [hint_ge_ω₀ _ hfn_nn]
  have hsum_ge : (26730 : ℝ) ≤ ∑ t ∈ Finset.range 16,
      ∫ ω, (∑ j : Fin 1, adamIterateRatio cex1Cfg x₀ g t ω j *
        |gradient F (adamIterate cex1Cfg x₀ g t ω) j|) ∂ℙ := by
    have h1 := Finset.sum_le_sum hterm_ge
    have h2 : ∑ t ∈ Finset.range 16, (27 / 40 : ℝ) * (1800 + 90 * (t : ℝ)) = 26730 := by
      norm_num [Finset.sum_range_succ]
    linarith
  have hFx₀ : F x₀ = 1620000 := by dsimp [F, x₀]; rw [norm_sq_nccVec]; norm_num
  have hgx₀ : ‖gradient F x₀‖ = 1800 := by
    rw [gradient_half_norm_sq_fin1]; dsimp [x₀]; rw [norm_nccVec]; norm_num
  have hpen : paperEffectiveNoise (1 / 1000) 0 = 1001 / 1000 := by
    rw [paperEffectiveNoise_apply]; norm_num
  have hes : effectiveSmoothness 1 (1 / 1000000000) 1 = 1 := by
    rw [effectiveSmoothness_apply]; ring
  have hlr : cex1Cfg.lr = 100 := rfl; have hb1 : cex1Cfg.beta1 = 0 := rfl
  rw [hFx₀, hgx₀, hpen, hes, cex1RatioBound_eq, hlr, hb1] at hcontra
  change _ ≤ _ at hcontra; push_cast at hcontra
  simp only [zero_mul, mul_zero, add_zero, sub_zero, Real.sqrt_zero, Real.sqrt_one] at hcontra
  have hL1_term : (100 * (10 / 9 : ℝ) ^ 2 * 1 * 1 * (1 / 1000000000) / 2 +
      2 * 100 * (10 / 9 : ℝ) ^ 2 * 1 * 1 * (1 / 1000000000) / 1) * S₁ ≤ 1 := by
    have hcoef : 100 * (10 / 9 : ℝ) ^ 2 * 1 * 1 * (1 / 1000000000 : ℝ) / 2 +
        2 * 100 * (10 / 9 : ℝ) ^ 2 * 1 * 1 * (1 / 1000000000 : ℝ) / 1 ≤ 1 / 10 ^ 6 := by norm_num
    nlinarith
  change ((1 : ℝ) / 16) * ((∑ t ∈ Finset.range 16,
      ∫ ω, (∑ j : Fin 1, adamIterateRatio cex1Cfg x₀ g t ω j *
        |gradient F (adamIterate cex1Cfg x₀ g t ω) j|) ∂ℙ) -
      (100 * (10 / 9 : ℝ) ^ 2 * 1 * 1 * (1 / 1000000000 : ℝ) / 2 +
        2 * 100 * (10 / 9 : ℝ) ^ 2 * 1 * 1 * (1 / 1000000000 : ℝ) / 1) * S₁) ≤ _ at hcontra
  linarith
end CexEffectiveNoise

end Papers.arxiv_2507_05966
