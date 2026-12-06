module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Huang, Jinming Xu, Jiming Chen, Karl
   Henrik Johansson, "Beyond Scaffold: A Unified Spatio-Temporal Gradient Tracking Method",
   arXiv:2512.01732 (v1), https://arxiv.org/abs/2512.01732v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01732.StochasticModel

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration

/-!
# `L²` Closure, Conditional Orthogonality, and Stochastic Variance Bounds

Square-integrability (`MemLp 2`) closure of `ST-GT` iterates and residuals, conditional
expectation orthogonality for adapted/independent Kronecker-lifted random vectors, and round-level
stochastic gradient variance bounds for Yan Huang, Jinming Xu, Jiming Chen, and Karl Henrik
Johansson, *Beyond Scaffold: A Unified Spatio-Temporal Gradient Tracking Method*
(`arXiv:2512.01732v1`). All declarations are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix NNReal ENNReal

namespace Papers.arxiv_2512_01732

open Matrix (IsBalancedConsensus agentMean completeConsensus)
open Optimization (consensusVec)

private lemma succ_eq_succ_mul_of_mod_eq_zero {k τ : ℕ} (hτ : 1 ≤ τ) (hmod : (k + 1) % τ = 0) :
    k + 1 = (k / τ + 1) * τ ∧ k = k / τ * τ + (τ - 1) := by
  have hmul : (k + 1) / τ * τ = k + 1 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
  have hk_lt : k < k / τ * τ + τ := by
    have h1 := Nat.div_add_mod k τ; have h2 := Nat.mod_lt k hτ; rw [Nat.mul_comm] at h1; omega
  have hk_ge : k / τ * τ ≤ k := Nat.div_mul_le_self k τ
  have hlt : k / τ < (k + 1) / τ :=
    Nat.lt_of_mul_lt_mul_right (by omega : k / τ * τ < (k + 1) / τ * τ)
  have hle : (k + 1) / τ ≤ k / τ + 1 := Nat.le_of_mul_le_mul_right
    (by rw [Nat.succ_mul]; omega : (k + 1) / τ * τ ≤ (k / τ + 1) * τ) hτ
  have hdiv : (k + 1) / τ = k / τ + 1 := by omega
  have hk1 : k + 1 = (k / τ + 1) * τ := by rw [← hdiv, hmul]
  refine ⟨hk1, ?_⟩
  rw [Nat.succ_mul] at hk1; omega

private lemma mod_succ_lt_of_mod_ne_zero {k τ : ℕ} (hτ : 1 ≤ τ) (hmod : (k + 1) % τ ≠ 0) :
    k % τ + 1 < τ := by
  have hlt : k % τ < τ := Nat.mod_lt k hτ
  have hne : k % τ + 1 ≠ τ := fun h ↦ hmod (by
    rw [← Nat.div_add_mod k τ, add_assoc, h, Nat.mul_add_mod_self_left, Nat.mod_self])
  omega


section L2Closure

private lemma memLp_two_stackedGrad_of_memLp_two {ι E Ω : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L : ℝ} {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) {V : Ω → PiLp 2 fun _ : ι ↦ E}
    (hV_sm : StronglyMeasurable V) (hV_L2 : MemLp V 2 μ) :
    MemLp (fun ω ↦ stackedGrad gradF (V ω)) 2 μ := by
  have hsm := (continuous_stackedGrad hsmooth).comp_stronglyMeasurable hV_sm
  have hbound : MemLp (fun ω ↦ L * ‖V ω‖ + ‖stackedGrad gradF 0‖) 2 μ :=
    (hV_L2.norm.const_mul L).add (memLp_const _)
  refine hbound.mono hsm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have hrhs : 0 ≤ L * ‖V ω‖ + ‖stackedGrad gradF 0‖ :=
    add_nonneg (mul_nonneg (hsmooth (Classical.arbitrary ι)).nonneg (norm_nonneg _)) (norm_nonneg _)
  simpa [Real.norm_of_nonneg hrhs] using norm_stackedGrad_le hsmooth (V ω)

variable {ι E Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {L ρ σ γ : ℝ} {τ : ℕ} (hτ : 1 ≤ τ) {f : ι → E → ℝ} {gradF : ι → E → E}
  (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i))
  {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
  {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
  (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
  (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
  (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω))
include hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt

private lemma memLp_two_X_Y_G_aux :
    ∀ k, MemLp (X k) 2 μ ∧ MemLp (G k) 2 μ ∧ MemLp (Y k) 2 μ := by
  have hX_meas := stronglyMeasurable_X hτ hX₀_meas hmix hgrad hstgt
  have hX_pre := stronglyMeasurable_X_preMix hτ hX₀_meas hmix hgrad hstgt
  have hY_pre := stronglyMeasurable_Y_preMix hτ hX₀_meas hmix hgrad hstgt
  have hW_meas : ∀ r, Measurable[MeasurableSpace.comap (W r) inferInstance] (W r) :=
    fun r ↦ comap_measurable (W r)
  have hG_step : ∀ k, MemLp (X k) 2 μ → MemLp (G k) 2 μ := fun k hXk ↦ by
    have hgrad_X := memLp_two_stackedGrad_of_memLp_two hsmooth ((hX_meas k).mono (ℱ.le k)) hXk
    rw [show G k = (fun ω ↦ G k ω - stackedGrad gradF (X k ω)) +
        fun ω ↦ stackedGrad gradF (X k ω) by ext1 ω; simp]
    exact (hgrad.memLp_noise k).add hgrad_X
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      have hG0 := hG_step 0 hX₀_L2
      exact ⟨hX₀_L2, hG0, (funext fun ω ↦ (hstgt ω).init_eq : Y 0 = G 0) ▸ hG0⟩
    | succ k =>
      have ihk := ih k (Nat.lt_succ_self k)
      by_cases hmod : (k + 1) % τ = 0
      · let r := k / τ
        have ⟨hk1_eq, hk_eq⟩ := succ_eq_succ_mul_of_mod_eq_zero hτ hmod
        have hXrτ_L2 := (ih (r * τ) (Nat.lt_succ_of_le (Nat.div_mul_le_self k τ))).1
        let Z : Ω → PiLp 2 fun _ : ι ↦ E := fun ω ↦
          (γ * (τ : ℝ))⁻¹ • (X (r * τ) ω - X k ω + γ • Y k ω)
        let U : Ω → PiLp 2 fun _ : ι ↦ E := fun ω ↦ X (r * τ) ω - ((τ : ℝ) * γ) • Z ω
        have hZ_L2 := ((hXrτ_L2.sub ihk.1).add (ihk.2.2.const_smul γ)).const_smul (γ * (τ : ℝ))⁻¹
        have hX0_sm : StronglyMeasurable[preMix r] (X (r * τ)) := by
          simpa only [add_zero] using hX_pre r 0 hτ
        have hXk_sm : StronglyMeasurable[preMix r] (X k) := by
          rw [hk_eq]; exact hX_pre r (τ - 1) (by omega)
        have hYk_sm : StronglyMeasurable[preMix r] (Y k) := by
          rw [hk_eq]; exact hY_pre r (τ - 1) (by omega)
        have hZ_sm : StronglyMeasurable[preMix r] Z :=
          ((hX0_sm.sub hXk_sm).add (hYk_sm.const_smul γ)).const_smul (γ * (τ : ℝ))⁻¹
        have hU_sm : StronglyMeasurable[preMix r] U := hX0_sm.sub (hZ_sm.const_smul ((τ : ℝ) * γ))
        have hW_sq := hmix.integrable_spectralNorm_sq r
        have hWU := (integral_norm_kronIdMap_sq_le_of_indep hmix r (hW_meas r) hW_sq
          hU_sm (hXrτ_L2.sub (hZ_L2.const_smul ((τ : ℝ) * γ)))).2.1
        have hWZ :=
          (integral_norm_kronIdMap_sq_le_of_indep hmix r (hW_meas r) hW_sq hZ_sm hZ_L2).2.1
        have hsub : r * τ + τ - 1 = k := by dsimp only [r]; omega
        have hXk1_L2 : MemLp (X (k + 1)) 2 μ := by
          rw [show X (k + 1) = fun ω ↦ Matrix.kronIdMap (W r ω) (U ω) from funext fun ω ↦ by
            have hs := ((hstgt ω).round_step r).1; rw [← hk1_eq, hsub] at hs; exact hs]
          exact hWU
        have hGsum_L2 :
            MemLp (fun ω ↦ (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, G (r * τ + t) ω) 2 μ := by
          rw [show (fun ω ↦ (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, G (r * τ + t) ω) =
            (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, G (r * τ + t) by ext ω; simp]
          refine (memLp_finsetSum' (Finset.range τ) fun t ht ↦ ?_).const_smul _
          exact (ih (r * τ + t) (by have := Finset.mem_range.mp ht; dsimp only [r]; omega)).2.1
        have hYk1_L2 : MemLp (Y (k + 1)) 2 μ := by
          rw [show Y (k + 1) = fun ω ↦ Matrix.kronIdMap (W r ω) (Z ω) + G (k + 1) ω -
              (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, G (r * τ + t) ω from funext fun ω ↦ by
                have hs := ((hstgt ω).round_step r).2; rw [← hk1_eq, hsub] at hs; exact hs]
          exact (hWZ.add (hG_step (k + 1) hXk1_L2)).sub hGsum_L2
        exact ⟨hXk1_L2, hG_step (k + 1) hXk1_L2, hYk1_L2⟩
      · let r := k / τ; let t := k % τ
        have hrem : k = r * τ + t := by dsimp only [r, t]; rw [mul_comm, Nat.div_add_mod k τ]
        have hstep := fun ω ↦ (hstgt ω).local_step (r := r) (t := t)
          (mod_succ_lt_of_mod_ne_zero hτ hmod)
        have hXk1_L2 : MemLp (X (k + 1)) 2 μ := by
          rw [show X (k + 1) = fun ω ↦ X k ω - γ • Y k ω from
            funext fun ω ↦ by simpa [← hrem] using (hstep ω).1]
          exact ihk.1.sub (ihk.2.2.const_smul γ)
        have hGk1_L2 := hG_step (k + 1) hXk1_L2
        have hYk1_L2 : MemLp (Y (k + 1)) 2 μ := by
          rw [show Y (k + 1) = fun ω ↦ Y k ω + G (k + 1) ω - G k ω from
            funext fun ω ↦ by simpa [← hrem] using (hstep ω).2]
          exact (ihk.2.2.add hGk1_L2).sub ihk.2.1
        exact ⟨hXk1_L2, hGk1_L2, hYk1_L2⟩

/-- `MemLp (X k) 2 μ` closure for all iterations `k`. -/
theorem memLp_two_X (k : ℕ) : MemLp (X k) 2 μ :=
  (memLp_two_X_Y_G_aux hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt k).1

/-- `MemLp (G k) 2 μ` closure for all iterations `k`. -/
theorem memLp_two_G (k : ℕ) : MemLp (G k) 2 μ :=
  (memLp_two_X_Y_G_aux hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt k).2.1

/-- `MemLp (Y k) 2 μ` closure for all iterations `k`. -/
theorem memLp_two_Y (k : ℕ) : MemLp (Y k) 2 μ :=
  (memLp_two_X_Y_G_aux hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt k).2.2

/-- `MemLp 2` closure for `agentMean (X k ·)`. -/
theorem memLp_two_agentMean_X (k : ℕ) : MemLp (fun ω ↦ agentMean (X k ω)) 2 μ := by
  convert (agentMeanCLM (ι := ι) (E := E)).comp_memLp'
    (memLp_two_X hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt k) using 1
  ext ω; simp

/-- `MemLp 2` closure for consensus deviation `X k - consensusVec ι (agentMean (X k))`. -/
theorem memLp_two_consensusErr (k : ℕ) :
    MemLp (fun ω ↦ X k ω - consensusVec ι (agentMean (X k ω))) 2 μ := by
  have hconst : MemLp (fun ω ↦ consensusVec ι (agentMean (X k ω))) 2 μ := by
    convert ((consensusVecCLM ι).comp (agentMeanCLM (E := E))).comp_memLp'
      (memLp_two_X hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt k) using 1
    ext ω; simp
  exact (memLp_two_X hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt k).sub hconst

/-- `MemLp 2` closure for `upsilon gradF (X k) (Y k) (G k)`. -/
theorem memLp_two_upsilon (k : ℕ) :
    MemLp (fun ω ↦ upsilon gradF (X k ω) (Y k ω) (G k ω)) 2 μ := by
  have hXk_sm := (stronglyMeasurable_X hτ hX₀_meas hmix hgrad hstgt k).mono (ℱ.le k)
  have hYk_L2 := memLp_two_Y hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt k
  have hGk_L2 := memLp_two_G hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt k
  have hconst_L2 : MemLp (fun ω ↦ consensusVec ι (agentMean (X k ω))) 2 μ := by
    convert ((consensusVecCLM ι).comp (agentMeanCLM (E := E))).comp_memLp'
      (memLp_two_X hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt k) using 1
    ext ω; simp
  have hproj_L2 : MemLp (fun ω ↦ Matrix.kronIdMap (Matrix.consensusProjMatrix ι)
      (stackedGrad gradF (consensusVec ι (agentMean (X k ω))))) 2 μ := by
    convert (Matrix.kronIdCLM (E := E) (Matrix.consensusProjMatrix ι)).comp_memLp'
      (memLp_two_stackedGrad_of_memLp_two hsmooth
        (((continuous_consensusVec ι).comp continuous_agentMean).comp_stronglyMeasurable hXk_sm)
        hconst_L2) using 1
    ext ω; simp [Matrix.kronIdCLM_apply]
  rw [show (fun ω ↦ upsilon gradF (X k ω) (Y k ω) (G k ω)) = fun ω ↦ (Y k ω - G k ω) +
      Matrix.kronIdMap (Matrix.consensusProjMatrix ι)
        (stackedGrad gradF (consensusVec ι (agentMean (X k ω)))) from
      funext fun ω ↦ upsilon_eq_sub_add_kronIdMap gradF _ _ _]
  exact (hYk_L2.sub hGk_L2).add hproj_L2

/-- `MemLp 2` closure for `driftSum gradF X r τ`. -/
theorem memLp_two_driftSum (r : ℕ) :
    MemLp (fun ω ↦ driftSum gradF (fun k ↦ X k ω) r τ) 2 μ := by
  have hX_sm := stronglyMeasurable_X hτ hX₀_meas hmix hgrad hstgt
  have hX_L2 := memLp_two_X hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt
  have hconst_L2 : MemLp (fun ω ↦ consensusVec ι (agentMean (X (r * τ) ω))) 2 μ := by
    convert ((consensusVecCLM ι).comp (agentMeanCLM (E := E))).comp_memLp' (hX_L2 (r * τ)) using 1
    ext ω; simp
  rw [show (fun ω ↦ driftSum gradF (fun k ↦ X k ω) r τ) = ∑ t ∈ Finset.range τ, fun ω ↦
    stackedGrad gradF (X (r * τ + t) ω) -
      stackedGrad gradF (consensusVec ι (agentMean (X (r * τ) ω)))
    by ext1 ω; simp [driftSum_def]]
  refine memLp_finsetSum' (Finset.range τ) fun t _ ↦ ?_
  exact (memLp_two_stackedGrad_of_memLp_two hsmooth
    ((hX_sm _).mono (ℱ.le _)) (hX_L2 _)).sub
    (memLp_two_stackedGrad_of_memLp_two hsmooth
      (((continuous_consensusVec ι).comp continuous_agentMean).comp_stronglyMeasurable
        ((hX_sm _).mono (ℱ.le _)))
      hconst_L2)

/-- `MemLp 2` closure for `globalGrad gradF (agentMean (X k ·))`. -/
theorem memLp_two_globalGrad_agentMean (k : ℕ) :
    MemLp (fun ω ↦ globalGrad gradF (agentMean (X k ω))) 2 μ := by
  have hXk_sm := (stronglyMeasurable_X hτ hX₀_meas hmix hgrad hstgt k).mono (ℱ.le k)
  have hconst : MemLp (fun ω ↦ consensusVec ι (agentMean (X k ω))) 2 μ := by
    convert ((consensusVecCLM ι).comp (agentMeanCLM (E := E))).comp_memLp'
      (memLp_two_X hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt k) using 1
    ext ω; simp
  have hsg := memLp_two_stackedGrad_of_memLp_two hsmooth
    (((continuous_consensusVec ι).comp continuous_agentMean).comp_stronglyMeasurable hXk_sm) hconst
  convert (agentMeanCLM (ι := ι) (E := E)).comp_memLp' hsg using 1
  ext ω; simp

/-- Integrability of `globalObj f (agentMean (X k ω))` at every iteration `k`. -/
theorem integrable_globalObj_agentMean (k : ℕ) :
    Integrable (fun ω ↦ globalObj f (agentMean (X k ω))) μ := by
  have hXk_sm := (stronglyMeasurable_X hτ hX₀_meas hmix hgrad hstgt k).mono (ℱ.le k)
  have hmean_L2 := memLp_two_agentMean_X hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt k
  have hobj_sm := ((continuous_globalObj hsmooth).comp continuous_agentMean).comp_stronglyMeasurable
    hXk_sm
  have h1 : Integrable (fun ω ↦ ‖agentMean (X k ω)‖) μ :=
    (memLp_one_iff_integrable.mp (hmean_L2.mono_exponent one_le_two)).norm
  have h2 : Integrable (fun ω ↦ ‖agentMean (X k ω)‖ ^ 2) μ :=
    hmean_L2.integrable_norm_pow two_ne_zero
  refine (((integrable_const |globalObj f 0|).add (h1.const_mul ‖globalGrad gradF 0‖)).add
    (h2.const_mul (L / 2))).mono' hobj_sm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_globalObj_le hsmooth (agentMean (X k ω))

end L2Closure

section NoiseSumL2

variable {ι E Ω : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- `MemLp 2` closure for `noiseSum gradF X G r τ`. -/
theorem memLp_two_noiseSum {gradF : ι → E → E} {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {τ : ℕ} {σ : ℝ} {X G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E}
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G) (r : ℕ) :
    MemLp (fun ω ↦ noiseSum gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ) 2 μ := by
  rw [show (fun ω ↦ noiseSum gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ) =
    ∑ t ∈ Finset.range τ, fun ω ↦ G (r * τ + t) ω - stackedGrad gradF (X (r * τ + t) ω) by
      ext1 ω; simp [noiseSum_def]]
  exact memLp_finsetSum' (Finset.range τ) fun t _ ↦ hgrad.memLp_noise (r * τ + t)

end NoiseSumL2

/-! ### 3. Conditional Orthogonality and Variance Bounds -/

section CondExpOrthogonality

private lemma integrable_inner_of_memLp_two {Ω H : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {U V : Ω → H}
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) : Integrable (fun ω ↦ ⟪U ω, V ω⟫_ℝ) μ :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hU hV)

/-- Conditional orthogonality: if `U` is `m`-measurable, `U, V ∈ L²`, and `μ[V | m] =ᵐ[μ] 0`,
then `μ[fun ω ↦ ⟪U ω, V ω⟫_ℝ | m] =ᵐ[μ] 0`. -/
theorem condExp_inner_eq_zero_of_condExp_eq_zero {Ω H : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {U V : Ω → H} (hU_meas : StronglyMeasurable[m] U)
    (hU_L2 : MemLp U 2 μ) (hV_L2 : MemLp V 2 μ) (hV0 : μ[V | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ ⟪U ω, V ω⟫_ℝ | m] =ᵐ[μ] 0 := by
  have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hU_meas
    (integrable_inner_of_memLp_two (mΩ := mΩ) hU_L2 hV_L2)
    (memLp_one_iff_integrable.mp (hV_L2.mono_exponent one_le_two))
  filter_upwards [hpull, hV0] with ω hp hz
  change μ[fun ω ↦ ⟪U ω, V ω⟫_ℝ | m] ω = ⟪U ω, μ[V | m] ω⟫_ℝ at hp
  rw [Pi.zero_apply, hp, hz, Pi.zero_apply, inner_zero_right]

/-- Expectation orthogonality from zero conditional expectation. -/
theorem integral_inner_eq_zero_of_condExp_eq_zero {Ω H : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hm : m ≤ mΩ) {U V : Ω → H}
    (hU_meas : StronglyMeasurable[m] U) (hU_L2 : MemLp U 2 μ) (hV_L2 : MemLp V 2 μ)
    (hV0 : μ[V | m] =ᵐ[μ] 0) : ∫ ω, ⟪U ω, V ω⟫_ℝ ∂μ = 0 := by
  rw [← integral_condExp hm, integral_congr_ae
    (condExp_inner_eq_zero_of_condExp_eq_zero (mΩ := mΩ) hU_meas hU_L2 hV_L2 hV0)]
  simp

/-- Pythagorean expectation identity for pairwise `L²`-orthogonal random vectors in a Hilbert
space. -/
theorem integral_norm_finset_sum_sq_eq_of_orthogonal {Ω κ H : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (s : Finset κ)
    {u : κ → Ω → H} (hu_L2 : ∀ t ∈ s, MemLp (u t) 2 μ)
    (horth : ∀ t₁ ∈ s, ∀ t₂ ∈ s, t₁ ≠ t₂ → ∫ ω, ⟪u t₁ ω, u t₂ ω⟫_ℝ ∂μ = 0) :
    ∫ ω, ‖∑ t ∈ s, u t ω‖ ^ 2 ∂μ = ∑ t ∈ s, ∫ ω, ‖u t ω‖ ^ 2 ∂μ := by
  have hint : ∀ t₁ ∈ s, ∀ t₂ ∈ s, Integrable (fun ω ↦ ⟪u t₁ ω, u t₂ ω⟫_ℝ) μ :=
    fun t₁ ht₁ t₂ ht₂ ↦ integrable_inner_of_memLp_two (hu_L2 t₁ ht₁) (hu_L2 t₂ ht₂)
  have hpt : (fun ω ↦ ‖∑ t ∈ s, u t ω‖ ^ 2) =
      fun ω ↦ ∑ t₁ ∈ s, ∑ t₂ ∈ s, ⟪u t₁ ω, u t₂ ω⟫_ℝ := by
    ext ω; rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun t₁ _ ↦ inner_sum _ _ _
  rw [hpt, integral_finsetSum s fun t₁ ht₁ ↦ integrable_finsetSum s fun t₂ ht₂ ↦ hint t₁ ht₁ t₂ ht₂]
  refine Finset.sum_congr rfl fun t₁ ht₁ ↦ ?_
  rw [integral_finsetSum s fun t₂ ht₂ ↦ hint t₁ ht₁ t₂ ht₂, Finset.sum_eq_single t₁]
  · simp
  · intro t₂ ht₂ hne; exact horth t₁ ht₁ t₂ ht₂ hne.symm
  · intro hm; exact (hm ht₁).elim

end CondExpOrthogonality

section NoiseOrthogonalityAndVariance

variable {ι E Ω : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- Conditional expectation of `noiseSum gradF X G r τ` given `ℱ (r * τ)` vanishes almost
everywhere. -/
theorem condExp_noiseSum_eq_zero [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {τ : ℕ} {gradF : ι → E → E} {σ : ℝ}
    {X G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (r : ℕ) :
    μ[fun ω ↦ noiseSum gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ | ℱ (r * τ)] =ᵐ[μ] 0 := by
  have hint : ∀ t ∈ Finset.range τ,
      Integrable (fun ω ↦ G (r * τ + t) ω - stackedGrad gradF (X (r * τ + t) ω)) μ := fun t _ ↦
    memLp_one_iff_integrable.mp ((hgrad.memLp_noise (r * τ + t)).mono_exponent one_le_two)
  rw [show (fun ω ↦ noiseSum gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ) =
    ∑ t ∈ Finset.range τ, fun ω ↦ G (r * τ + t) ω - stackedGrad gradF (X (r * τ + t) ω) by
      ext1 ω; simp [noiseSum_def]]
  refine (condExp_finsetSum hint (ℱ (r * τ))).trans ?_
  have hterm : ∀ t ∈ Finset.range τ,
      μ[fun ω ↦ G (r * τ + t) ω - stackedGrad gradF (X (r * τ + t) ω) | ℱ (r * τ)] =ᵐ[μ] 0 := by
    intro t _
    have htower : μ[μ[fun ω ↦ G (r * τ + t) ω - stackedGrad gradF (X (r * τ + t) ω) |
        ℱ (r * τ + t)] | ℱ (r * τ)] =ᵐ[μ]
        μ[fun ω ↦ G (r * τ + t) ω - stackedGrad gradF (X (r * τ + t) ω) | ℱ (r * τ)] :=
      Filtration.condExp_condExp _ ℱ (Nat.le_add_right (r * τ) t)
    exact htower.symm.trans ((condExp_congr_ae (hgrad.condExp_noise_eq_zero _)).trans
      (by rw [condExp_zero]))
  exact (eventuallyEq_sum hterm).trans (by simp)

/-- Conditional expectation of `agentMean (noiseSum gradF X G r τ)` given `ℱ (r * τ)` vanishes
almost everywhere. -/
theorem condExp_agentMean_noiseSum_eq_zero [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {τ : ℕ} {gradF : ι → E → E} {σ : ℝ}
    {X G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (r : ℕ) :
    μ[fun ω ↦ agentMean (noiseSum gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ) | ℱ (r * τ)] =ᵐ[μ]
      0 := by
  have hint : Integrable (fun ω ↦ noiseSum gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ) μ :=
    memLp_one_iff_integrable.mp ((memLp_two_noiseSum hgrad r).mono_exponent one_le_two)
  have hcomm := (agentMeanCLM (ι := ι) (E := E)).comp_condExp_comm (m := ℱ (r * τ)) hint
  simp only [Function.comp_def, agentMeanCLM_apply] at hcomm
  refine hcomm.symm.trans ?_
  filter_upwards [condExp_noiseSum_eq_zero hgrad r] with ω hω
  change agentMean (μ[fun ω ↦ noiseSum gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ |
    ℱ (r * τ)] ω) = 0
  rw [hω, Pi.zero_apply, agentMean_zero]

/-- Orthogonality of `ℱ (r * τ)`-measurable `u` against `noiseSum gradF X G r τ`. -/
theorem integral_inner_noiseSum_eq_zero [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {τ : ℕ} {gradF : ι → E → E} {σ : ℝ}
    {X G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (r : ℕ) {u : Ω → PiLp 2 fun _ : ι ↦ E} (hu_meas : StronglyMeasurable[ℱ (r * τ)] u)
    (hu_L2 : MemLp u 2 μ) :
    ∫ ω, ⟪u ω, noiseSum gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ⟫_ℝ ∂μ = 0 :=
  integral_inner_eq_zero_of_condExp_eq_zero (ℱ.le (r * τ)) hu_meas hu_L2
    (memLp_two_noiseSum hgrad r) (condExp_noiseSum_eq_zero hgrad r)

/-- Orthogonality of `ℱ (r * τ)`-measurable `u` against `agentMean (noiseSum gradF X G r τ)`. -/
theorem integral_inner_agentMean_noiseSum_eq_zero [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {τ : ℕ} {gradF : ι → E → E} {σ : ℝ}
    {X G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (r : ℕ) {u : Ω → E} (hu_meas : StronglyMeasurable[ℱ (r * τ)] u) (hu_L2 : MemLp u 2 μ) :
    ∫ ω, ⟪u ω, agentMean (noiseSum gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ)⟫_ℝ ∂μ = 0 := by
  have hns_L2 : MemLp (fun ω ↦ agentMean (noiseSum gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ))
      2 μ := by
    convert (agentMeanCLM (ι := ι) (E := E)).comp_memLp' (memLp_two_noiseSum hgrad r) using 1
    ext ω; simp
  exact integral_inner_eq_zero_of_condExp_eq_zero (ℱ.le (r * τ)) hu_meas hu_L2 hns_L2
    (condExp_agentMean_noiseSum_eq_zero hgrad r)

/-- Orthogonality of independent random Kronecker lifts against a `preMix r`-measurable
zero-conditional-expectation vector. -/
theorem integral_inner_kronIdMap_kronIdMap_eq_zero_of_condExp [DecidableEq ι]
    [IsProbabilityMeasure μ] {ρ : ℝ} {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω}
    {τ : ℕ} {W : ℕ → Ω → Matrix ι ι ℝ} (hmix : HasGraphMixing μ ρ ℱ preMix τ W) (r : ℕ)
    {M₁ M₂ : Ω → Matrix ι ι ℝ}
    (hM₁_meas : Measurable[MeasurableSpace.comap (W r) inferInstance] M₁)
    (hM₂_meas : Measurable[MeasurableSpace.comap (W r) inferInstance] M₂)
    (hM₁_int : Integrable (fun ω ↦ Matrix.spectralNorm (M₁ ω) ^ 2) μ)
    (hM₂_int : Integrable (fun ω ↦ Matrix.spectralNorm (M₂ ω) ^ 2) μ)
    {u v : Ω → PiLp 2 fun _ : ι ↦ E}
    (hu_meas : StronglyMeasurable[ℱ (r * τ)] u) (hu_L2 : MemLp u 2 μ)
    (hv_meas : StronglyMeasurable[preMix r] v) (hv_L2 : MemLp v 2 μ)
    (hv0 : μ[v | ℱ (r * τ)] =ᵐ[μ] 0) :
    ∫ ω, ⟪Matrix.kronIdMap (M₁ ω) (u ω), Matrix.kronIdMap (M₂ ω) (v ω)⟫_ℝ ∂μ = 0 := by
  have hm_W : MeasurableSpace.comap (W r) inferInstance ≤ mΩ :=
    (measurable_iff_comap_le.mp (hmix.measurable_W r)).trans (ℱ.le ((r + 1) * τ))
  have hm_pre : preMix r ≤ mΩ := (hmix.filtration_le r).2.trans (ℱ.le ((r + 1) * τ))
  have hu_pre := hu_meas.mono ((ℱ.mono (Nat.le_add_right _ _)).trans (hmix.filtration_le r).1)
  have hpt : (fun ω ↦ ⟪Matrix.kronIdMap (M₁ ω) (u ω), Matrix.kronIdMap (M₂ ω) (v ω)⟫_ℝ) =
      fun ω ↦ ∑ k : ι, ∑ i : ι, ∑ j : ι, (M₁ ω k i * M₂ ω k j) * ⟪u ω i, v ω j⟫_ℝ := by
    ext ω; rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.kronIdMap_apply, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hM_L2 : ∀ {M : Ω → Matrix ι ι ℝ},
      Measurable[MeasurableSpace.comap (W r) inferInstance] M →
      Integrable (fun ω ↦ Matrix.spectralNorm (M ω) ^ 2) μ →
      ∀ a b : ι, MemLp (fun ω ↦ M ω a b) 2 μ :=
    fun {M} hMm hMi a b ↦
      ((memLp_two_iff_integrable_sq_norm
        (measurable_spectralNorm.comp
          (hMm.mono hm_W le_rfl)).stronglyMeasurable.aestronglyMeasurable).mpr
        (by simpa [Real.norm_eq_abs] using hMi)).mono
        ((Matrix.measurable_apply.comp
          hMm).mono hm_W le_rfl).stronglyMeasurable.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          simpa [Real.norm_eq_abs, abs_of_nonneg (Matrix.spectralNorm_nonneg _)] using
            abs_entry_le_spectralNorm (M ω) a b)
  have hterm : ∀ k i j : ι, Integrable (fun ω ↦ (M₁ ω k i * M₂ ω k j) * ⟪u ω i, v ω j⟫_ℝ) μ ∧
      ∫ ω, (M₁ ω k i * M₂ ω k j) * ⟪u ω i, v ω j⟫_ℝ ∂μ = 0 := fun k i j ↦ by
    let f : Ω → ℝ := fun ω ↦ M₁ ω k i * M₂ ω k j
    let g : Ω → ℝ := fun ω ↦ ⟪u ω i, v ω j⟫_ℝ
    have hf_meas : Measurable[MeasurableSpace.comap (W r) inferInstance] f :=
      (Matrix.measurable_apply.comp hM₁_meas).mul (Matrix.measurable_apply.comp hM₂_meas)
    have hf_int : Integrable f μ := memLp_one_iff_integrable.mp
      ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1
        (hM_L2 hM₁_meas hM₁_int k i) (hM_L2 hM₂_meas hM₂_int k j))
    have hg_meas : Measurable[preMix r] g := (continuous_inner.comp_stronglyMeasurable
      (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ E) i).continuous.comp_stronglyMeasurable
        hu_pre).prodMk
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ E) j).continuous.comp_stronglyMeasurable
          hv_meas))).measurable
    have hui_L2 : MemLp (fun ω ↦ u ω i) 2 μ :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ E) i).comp_memLp' hu_L2
    have hvj_L2 : MemLp (fun ω ↦ v ω j) 2 μ :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ E) j).comp_memLp' hv_L2
    have hind : f ⟂ᵢ[μ] g := (IndepFun_iff_Indep f g μ).mpr
      (indep_of_indep_of_le (hmix.indep r) (measurable_iff_comap_le.mp hf_meas)
        (measurable_iff_comap_le.mp hg_meas))
    have hvj0 : μ[fun ω ↦ v ω j | ℱ (r * τ)] =ᵐ[μ] 0 := by
      refine ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ E) j).comp_condExp_comm (m := ℱ (r * τ))
        (memLp_one_iff_integrable.mp (hv_L2.mono_exponent one_le_two))).symm.trans ?_
      filter_upwards [hv0] with ω hω; simp [hω]
    have hg0 : ∫ ω, g ω ∂μ = 0 := integral_inner_eq_zero_of_condExp_eq_zero (ℱ.le (r * τ))
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ E) i).continuous.comp_stronglyMeasurable hu_meas)
      hui_L2 hvj_L2 hvj0
    have hprod := hind.integral_fun_mul_eq_mul_integral
      (hf_meas.mono hm_W le_rfl).stronglyMeasurable.aestronglyMeasurable
      (hg_meas.mono hm_pre le_rfl).stronglyMeasurable.aestronglyMeasurable
    rw [hg0, mul_zero] at hprod
    exact ⟨hind.integrable_mul hf_int (integrable_inner_of_memLp_two hui_L2 hvj_L2), hprod⟩
  rw [hpt, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hterm k i j).1]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hterm k i j).1]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [integral_finsetSum _ fun j _ ↦ (hterm k i j).1]
    exact Finset.sum_eq_zero fun j _ ↦ (hterm k i j).2

/-- Cross-term orthogonality for `M₁ (W r) u` against `M₂ (W r) (noiseSum gradF X G r τ)` when
`u` is `ℱ (r * τ)`-measurable. -/
theorem integral_inner_kronIdMap_kronIdMap_eq_zero_of_indep [DecidableEq ι]
    [IsProbabilityMeasure μ] {L ρ σ γ : ℝ} {τ : ℕ} (hτ : 1 ≤ τ) {f : ι → E → ℝ}
    {gradF : ι → E → E} (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i))
    {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀ : StronglyMeasurable[ℱ 0] (X 0))
    (hmix : HasGraphMixing μ ρ ℱ preMix τ W) (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω))
    (r : ℕ) {M₁ M₂ : Ω → Matrix ι ι ℝ}
    (hM₁_meas : Measurable[MeasurableSpace.comap (W r) inferInstance] M₁)
    (hM₂_meas : Measurable[MeasurableSpace.comap (W r) inferInstance] M₂)
    (hM₁_int : Integrable (fun ω ↦ Matrix.spectralNorm (M₁ ω) ^ 2) μ)
    (hM₂_int : Integrable (fun ω ↦ Matrix.spectralNorm (M₂ ω) ^ 2) μ)
    {u : Ω → PiLp 2 fun _ : ι ↦ E} (hu_meas : StronglyMeasurable[ℱ (r * τ)] u)
    (hu_L2 : MemLp u 2 μ) :
    ∫ ω, ⟪Matrix.kronIdMap (M₁ ω) (u ω),
      Matrix.kronIdMap (M₂ ω) (noiseSum gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ)⟫_ℝ ∂μ = 0 :=
  integral_inner_kronIdMap_kronIdMap_eq_zero_of_condExp hmix r hM₁_meas hM₂_meas hM₁_int hM₂_int
    hu_meas hu_L2 (stronglyMeasurable_noiseSum hτ hsmooth hX₀ hmix hgrad hstgt r)
    (memLp_two_noiseSum hgrad r) (condExp_noiseSum_eq_zero hgrad r)

omit [CompleteSpace E] in
/-- Single-step stacked stochastic gradient noise bound `∫ ‖G_k - ∇F(X_k)‖² ≤ card ι * σ²`. -/
theorem integral_norm_noise_sq_le {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω} {τ : ℕ}
    {gradF : ι → E → E} {σ : ℝ} {X G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E}
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G) (k : ℕ) :
    ∫ ω, ‖G k ω - stackedGrad gradF (X k ω)‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ) * σ ^ 2 := by
  have hint : ∀ i : ι, Integrable (fun ω ↦ ‖G k ω i - gradF i (X k ω i)‖ ^ 2) μ := fun i ↦ by
    have hc : MemLp (fun ω ↦ G k ω i - gradF i (X k ω i)) 2 μ := by
      simpa [Function.comp_def] using
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ E) i).comp_memLp' (hgrad.memLp_noise k)
    exact hc.integrable_norm_pow two_ne_zero
  rw [show (fun ω ↦ ‖G k ω - stackedGrad gradF (X k ω)‖ ^ 2) =
    fun ω ↦ ∑ i : ι, ‖G k ω i - gradF i (X k ω i)‖ ^ 2 by ext ω; simp [PiLp.norm_sq_eq_of_L2],
    integral_finsetSum Finset.univ fun i _ ↦ hint i]
  exact (Finset.sum_le_sum fun i _ ↦ hgrad.integral_noise_sq_le k i).trans_eq
    (by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])

omit [CompleteSpace E] in
/-- Single-step averaged noise bound `∫ ‖agentMean (G_k - ∇F(X_k))‖² ≤ σ² / card ι`. -/
theorem integral_norm_agentMean_noise_sq_le [Nonempty ι] {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {τ : ℕ} {gradF : ι → E → E} {σ : ℝ}
    {X G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (k : ℕ) :
    ∫ ω, ‖agentMean (G k ω - stackedGrad gradF (X k ω))‖ ^ 2 ∂μ ≤
      σ ^ 2 / (Fintype.card ι : ℝ) := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpt : (fun ω ↦ ‖agentMean (G k ω - stackedGrad gradF (X k ω))‖ ^ 2) =
      fun ω ↦ (Fintype.card ι : ℝ)⁻¹ ^ 2 * ‖∑ i : ι, (G k ω i - gradF i (X k ω i))‖ ^ 2 := by
    ext ω
    simp [Matrix.agentMean_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), mul_pow]
  rw [hpt, integral_const_mul, integral_norm_finset_sum_sq_eq_of_orthogonal Finset.univ
    (u := fun i ω ↦ G k ω i - gradF i (X k ω i))
    (fun i _ ↦ by
      simpa [Function.comp_def] using
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ E) i).comp_memLp' (hgrad.memLp_noise k))
    (fun i _ j _ hij ↦ hgrad.integral_inner_noise_eq_zero k hij)]
  have hsum : ∑ i : ι, ∫ ω, ‖G k ω i - gradF i (X k ω i)‖ ^ 2 ∂μ ≤
      (Fintype.card ι : ℝ) * σ ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hgrad.integral_noise_sq_le k i).trans_eq
      (by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  calc (Fintype.card ι : ℝ)⁻¹ ^ 2 * ∑ i : ι, ∫ ω, ‖G k ω i - gradF i (X k ω i)‖ ^ 2 ∂μ
      ≤ (Fintype.card ι : ℝ)⁻¹ ^ 2 * ((Fintype.card ι : ℝ) * σ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = σ ^ 2 / (Fintype.card ι : ℝ) := by field_simp [hne]

section NoiseSumBounds

variable [DecidableEq ι] [IsProbabilityMeasure μ] {L ρ σ γ : ℝ} {τ : ℕ} (hτ : 1 ≤ τ)
  {f : ι → E → ℝ} {gradF : ι → E → E}
  (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i))
  {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
  {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀ : StronglyMeasurable[ℱ 0] (X 0))
  (hmix : HasGraphMixing μ ρ ℱ preMix τ W) (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
  (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω))
include hτ hsmooth hX₀ hmix hgrad hstgt

private lemma noise_orthogonal_steps {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) :
    ∫ ω, ⟪G k₁ ω - stackedGrad gradF (X k₁ ω),
      G k₂ ω - stackedGrad gradF (X k₂ ω)⟫_ℝ ∂μ = 0 := by
  have hX_meas := stronglyMeasurable_X hτ hX₀ hmix hgrad hstgt
  have h_lt : ∀ a b, a < b → ∫ ω, ⟪G a ω - stackedGrad gradF (X a ω),
      G b ω - stackedGrad gradF (X b ω)⟫_ℝ ∂μ = 0 := fun a b hab ↦
    integral_inner_eq_zero_of_condExp_eq_zero (ℱ.le b)
      (((hgrad.stronglyMeasurable_G a).mono (ℱ.mono (Nat.succ_le_of_lt hab))).sub
        ((continuous_stackedGrad hsmooth).comp_stronglyMeasurable
          ((hX_meas a).mono (ℱ.mono hab.le))))
      (hgrad.memLp_noise a) (hgrad.memLp_noise b) (hgrad.condExp_noise_eq_zero b)
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · exact h_lt k₁ k₂ hlt
  · have h := h_lt k₂ k₁ hgt; simpa only [real_inner_comm] using h

private lemma agentMean_noise_orthogonal_steps (r : ℕ) {t₁ t₂ : ℕ} (ht : t₁ ≠ t₂) :
    ∫ ω, ⟪agentMean (G (r * τ + t₁) ω - stackedGrad gradF (X (r * τ + t₁) ω)),
      agentMean (G (r * τ + t₂) ω - stackedGrad gradF (X (r * τ + t₂) ω))⟫_ℝ ∂μ = 0 := by
  have hX_meas := stronglyMeasurable_X hτ hX₀ hmix hgrad hstgt
  have h_L2 : ∀ t, MemLp (fun ω ↦
      agentMean (G (r * τ + t) ω - stackedGrad gradF (X (r * τ + t) ω))) 2 μ := fun t ↦ by
    convert (agentMeanCLM (ι := ι) (E := E)).comp_memLp' (hgrad.memLp_noise (r * τ + t)) using 1
    ext ω; simp
  have h_lt : ∀ a b, a < b → ∫ ω,
      ⟪agentMean (G (r * τ + a) ω - stackedGrad gradF (X (r * τ + a) ω)),
        agentMean (G (r * τ + b) ω - stackedGrad gradF (X (r * τ + b) ω))⟫_ℝ ∂μ = 0 := by
    intro a b hab
    have h1 : r * τ + a + 1 ≤ r * τ + b := by omega
    have h2 : r * τ + a ≤ r * τ + b := by omega
    have hsm_a : StronglyMeasurable[ℱ (r * τ + b)]
        (fun ω ↦ agentMean (G (r * τ + a) ω - stackedGrad gradF (X (r * τ + a) ω))) :=
      continuous_agentMean.comp_stronglyMeasurable
        (((hgrad.stronglyMeasurable_G (r * τ + a)).mono (ℱ.mono h1)).sub
        ((continuous_stackedGrad hsmooth).comp_stronglyMeasurable
          ((hX_meas (r * τ + a)).mono (ℱ.mono h2))))
    have hb0 : μ[fun ω ↦ agentMean (G (r * τ + b) ω - stackedGrad gradF (X (r * τ + b) ω)) |
        ℱ (r * τ + b)] =ᵐ[μ] 0 := by
      have hint : Integrable (fun ω ↦ G (r * τ + b) ω - stackedGrad gradF (X (r * τ + b) ω)) μ :=
        memLp_one_iff_integrable.mp ((hgrad.memLp_noise (r * τ + b)).mono_exponent one_le_two)
      have hcomm := (agentMeanCLM (ι := ι) (E := E)).comp_condExp_comm (m := ℱ (r * τ + b)) hint
      simp only [Function.comp_def, agentMeanCLM_apply] at hcomm
      refine hcomm.symm.trans ?_
      filter_upwards [hgrad.condExp_noise_eq_zero (r * τ + b)] with ω hω
      change agentMean (μ[fun ω ↦ G (r * τ + b) ω -
        stackedGrad gradF (X (r * τ + b) ω) | ℱ (r * τ + b)] ω) = 0
      rw [hω, Pi.zero_apply, agentMean_zero]
    exact integral_inner_eq_zero_of_condExp_eq_zero (ℱ.le (r * τ + b)) hsm_a
      (h_L2 a) (h_L2 b) hb0
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · exact h_lt t₁ t₂ hlt
  · have h := h_lt t₂ t₁ hgt; simpa only [real_inner_comm] using h

/-- Round noise-sum variance bound: `∫ ‖noiseSum gradF X G r τ‖² ≤ card ι * τ * σ²`. -/
theorem integral_norm_noiseSum_sq_le (r : ℕ) :
    ∫ ω, ‖noiseSum gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ‖ ^ 2 ∂μ ≤
      (Fintype.card ι : ℝ) * (τ : ℝ) * σ ^ 2 := by
  let d : ℕ → Ω → PiLp 2 fun _ : ι ↦ E := fun t ω ↦
    G (r * τ + t) ω - stackedGrad gradF (X (r * τ + t) ω)
  have hsum_eq : (fun ω ↦ ‖noiseSum gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ‖ ^ 2) =
      fun ω ↦ ‖∑ t ∈ Finset.range τ, d t ω‖ ^ 2 := rfl
  rw [hsum_eq, integral_norm_finset_sum_sq_eq_of_orthogonal (Finset.range τ)
      (fun t _ ↦ hgrad.memLp_noise (r * τ + t))
      (fun t₁ _ t₂ _ ht ↦ noise_orthogonal_steps hτ hsmooth hX₀ hmix hgrad hstgt (by omega))]
  calc ∑ t ∈ Finset.range τ, ∫ ω, ‖d t ω‖ ^ 2 ∂μ
      ≤ ∑ _t ∈ Finset.range τ, (Fintype.card ι : ℝ) * σ ^ 2 :=
        Finset.sum_le_sum fun t _ ↦ integral_norm_noise_sq_le hgrad (r * τ + t)
    _ = (Fintype.card ι : ℝ) * (τ : ℝ) * σ ^ 2 := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Round averaged noise-sum variance bound:
`∫ ‖agentMean (noiseSum gradF X G r τ)‖² ≤ τ * σ² / card ι`. -/
theorem integral_norm_agentMean_noiseSum_sq_le [Nonempty ι] (r : ℕ) :
    ∫ ω, ‖agentMean (noiseSum gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ)‖ ^ 2 ∂μ ≤
      (τ : ℝ) * σ ^ 2 / (Fintype.card ι : ℝ) := by
  let d : ℕ → Ω → E := fun t ω ↦
    agentMean (G (r * τ + t) ω - stackedGrad gradF (X (r * τ + t) ω))
  have hd_L2 : ∀ t, MemLp (d t) 2 μ := fun t ↦ by
    convert (agentMeanCLM (ι := ι) (E := E)).comp_memLp' (hgrad.memLp_noise (r * τ + t)) using 1
    ext ω; simp [d]
  have hsum_eq : (fun ω ↦ ‖agentMean (noiseSum gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ)‖ ^ 2) =
      fun ω ↦ ‖∑ t ∈ Finset.range τ, d t ω‖ ^ 2 := by
    ext ω; simp only [d, ← agentMean_sum, noiseSum_def]
  rw [hsum_eq, integral_norm_finset_sum_sq_eq_of_orthogonal (Finset.range τ)
      (fun t _ ↦ hd_L2 t)
      (fun t₁ _ t₂ _ ht ↦ agentMean_noise_orthogonal_steps hτ hsmooth hX₀ hmix hgrad hstgt r ht)]
  calc ∑ t ∈ Finset.range τ, ∫ ω, ‖d t ω‖ ^ 2 ∂μ
      ≤ ∑ _t ∈ Finset.range τ, σ ^ 2 / (Fintype.card ι : ℝ) :=
        Finset.sum_le_sum fun t _ ↦ integral_norm_agentMean_noise_sq_le hgrad (r * τ + t)
    _ = (τ : ℝ) * σ ^ 2 / (Fintype.card ι : ℝ) := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end NoiseSumBounds

end NoiseOrthogonalityAndVariance

end Papers.arxiv_2512_01732
