module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zichong Ou, Dandan Wang, Zixuan Liu, and
Jie Lu, "Distributed Nonconvex Optimization with Double Privacy Protection and Exact
Convergence", arXiv:2511.02283 (v1), https://arxiv.org/abs/2511.02283. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_02283.PrivacyTheorem

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Probability.Distributions.Laplace.Basic

/-!
# Differential Privacy Discrepancy Counterexamples, Repaired Corollary 1, and Feasibility

Formalizes three concrete genuine-carrier counterexamples witnessing discrepancies in the
differential privacy results of Zichong Ou, Dandan Wang, Zixuan Liu, and Jie Lu, *Distributed
Nonconvex Optimization with Double Privacy Protection and Exact Convergence* (`arXiv:2511.02283v1`),
together with the repaired Corollary 1 and joint feasibility
of differentially private parameters, all under standard Lean axioms.

## Main declarations

- **Differential privacy discrepancy counterexamples**:
  `theorem_dp_unguarded_alpha_counterexample`,
  `corollary_dp_swapped_delta_counterexample`,
  `corollary_dp_unamended_interval_counterexample`.
- **Repaired Corollary 1 and geometric decay characterization**:
  `corollary_dp_param_bound`, `sum_inv_pow_le_of_geom_decay`,
  `corollary_dp_iff_geom_decay`,
  `dpp2GenTranscript_isApproxIndistinguishable_of_param_interval`,
  `dpp2Transcript_isApproxIndistinguishable_of_param_interval`.
- **Joint parameter feasibility**: `exists_dpp2_dp_params_lt`.

## Source correspondence

From `single-column_SupplementaryMaterial.tex`
(`arXiv:2511.02283v1`), proved under standard Lean axioms:
- Section V, Theorem 3 unguarded $\alpha \bar{M} < 1$ discrepancy
  (`single-column_SupplementaryMaterial.tex:544-548`): `theorem_dp_unguarded_alpha_counterexample`.
- Section V, Corollary 1 (`single-column_SupplementaryMaterial.tex:559-561`) and Appendix Proof of
  Corollary 1 (`single-column_SupplementaryMaterial.tex:955-972`):
  `corollary_dp_swapped_delta_counterexample`, `corollary_dp_unamended_interval_counterexample`,
  `corollary_dp_param_bound`, `sum_inv_pow_le_of_geom_decay`, `corollary_dp_iff_geom_decay`,
  `dpp2GenTranscript_isApproxIndistinguishable_of_param_interval`,
  `dpp2Transcript_isApproxIndistinguishable_of_param_interval`, `exists_dpp2_dp_params_lt`.

## Formalization Notes

- **Omission of $\alpha \bar{M} < 1$ in Theorem 3**: without
  $\alpha \bar{M} < 1$, choosing $\alpha > 1 / \bar{M}$ reverses the sign of $1 - \alpha \bar{M}$
  so the displayed sum bound becomes negative and holds trivially while $\mathrm{DPP}^2$ fails
  pure $\varepsilon$-indistinguishability (`theorem_dp_unguarded_alpha_counterexample`).
- **Swapped $\bar{M}, \delta$ and missing horizon factor $K$ in Corollary 1**: the unamended
  conditions $u_{e,i_0} > \sqrt{d}\bar{M} /
  \varepsilon_{i_0}$ and $\alpha < (\varepsilon_{i_0} - \sqrt{d}\bar{M}/u_{e,i_0}) /
  [\delta(\sqrt{d}/u_{w,i_0} + \varepsilon_{i_0})]$ swap $\bar{M}$ with $\delta$ and omit $K$,
  allowing empty decay intervals and DP failure for every $r \in (0, 1)^N$
  (`corollary_dp_swapped_delta_counterexample`).
- **Exponent $K - 1$ instead of $K$ and missing factor $K$ on $\tilde{c}$ in Corollary 1**:
  the proof drops $+1$ from $p_{i_0}^{K+1}$ when clearing $(p_{i_0} - 1)$ and assumes only
  $\tilde{c} < \varepsilon_{i_0}$, leaving $r_{i_0} \in ((\tilde{c}/\varepsilon_{i_0})^{1/(K-1)},
  1)$ insufficient for Theorem 3's sum bound and insufficient for $\varepsilon_{i_0}$-DP
  (`corollary_dp_unamended_interval_counterexample`). The repaired bounds
  $u_{e,i_0} > K\sqrt{d}\delta / \varepsilon_{i_0}$,
  $\alpha < (\varepsilon_{i_0} - K\sqrt{d}\delta/u_{e,i_0}) /
  (K\sqrt{d}\delta/u_{w,i_0} + \varepsilon_{i_0}\bar{M})$, and
  $r_{i_0} \in [(K\tilde{c}/\varepsilon_{i_0})^{1/K}, 1)$ restore Theorem 3's privacy guarantee
  (`dpp2GenTranscript_isApproxIndistinguishable_of_param_interval`,
  `dpp2Transcript_isApproxIndistinguishable_of_param_interval`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_02283

open InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

/-! ### 1. Differential Privacy Discrepancy Counterexamples on the 3-Node Path Graph -/

section DPDiscrepancyCounterexamples

private def dpExE0 : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (1 : ℝ)

private lemma norm_dpExE0 : ‖dpExE0‖ = 1 := by
  simp [dpExE0]

private lemma dpExE0_zero : dpExE0 0 = 1 := by
  simp [dpExE0, EuclideanSpace.single]

private lemma dpExF1_grad_zero :
    gradient (stackedObjective (shiftedQuadObjectives (0 : EuclideanSpace ℝ (Fin 1))))
        (0 : EuclideanSpace ℝ (Fin 3 × Fin 1)) (0, 0) = 0 := by
  rw [gradient_stackedObjective_shiftedQuadObjectives_zero, antisymMode3_zero, neg_zero]
  rfl

private def quadShift0 (δ : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun i x ↦ if i = 0 then (1 / 2 : ℝ) * ‖x + δ • dpExE0‖ ^ 2
    else shiftedQuadObjectives (0 : EuclideanSpace ℝ (Fin 1)) i x

private lemma quadShift0_zero_eq (δ : ℝ) :
    quadShift0 δ 0 = shiftedQuadObjectives (-(δ • dpExE0)) 0 := by
  ext x
  simp [quadShift0, shiftedQuadObjectives_zero_apply, sub_neg_eq_add]

private lemma quadShift0_ne_eq (δ : ℝ) {i : Fin 3} (hi : i ≠ 0) :
    quadShift0 δ i = shiftedQuadObjectives (0 : EuclideanSpace ℝ (Fin 1)) i := by
  ext x
  simp [quadShift0, hi]

private lemma isSmoothLocalObjectives_quadShift0 (δ : ℝ) :
    IsSmoothLocalObjectives (fun _ : Fin 3 ↦ (1 : ℝ)) (quadShift0 δ) := by
  have h0 := isSmoothLocalObjectives_shiftedQuadObjectives (-(δ • dpExE0))
  have h1 := isSmoothLocalObjectives_shiftedQuadObjectives (0 : EuclideanSpace ℝ (Fin 1))
  rw [isSmoothLocalObjectives_def]
  intro i
  by_cases hi : i = 0
  · subst hi
    rw [quadShift0_zero_eq δ]
    exact h0 0
  · rw [quadShift0_ne_eq δ hi]
    exact h1 i

private lemma isLowerBoundedGlobal_quadShift0 (δ : ℝ) :
    IsLowerBoundedGlobal (quadShift0 δ) := by
  rw [isLowerBoundedGlobal_iff]
  refine ⟨0, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [globalObjective_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases hi : i = 0
  · subst hi
    rw [quadShift0_zero_eq δ, shiftedQuadObjectives_zero_apply]
    positivity
  · rw [quadShift0_ne_eq δ hi]
    fin_cases i <;> dsimp
    · exact absurd rfl hi
    · rw [shiftedQuadObjectives_one_apply]; positivity
    · rw [shiftedQuadObjectives_two_apply]; positivity

private lemma isNodeDeltaAdjacent_quadShift0 {δ : ℝ} (hδ : 0 < δ) :
    IsNodeDeltaAdjacent δ 0 (shiftedQuadObjectives (0 : EuclideanSpace ℝ (Fin 1)))
      (quadShift0 δ) := by
  rw [isNodeDeltaAdjacent_def]
  refine ⟨hδ, fun i hi ↦ (quadShift0_ne_eq δ hi).symm,
    fun i ↦ ⟨differentiable_shiftedQuadObjectives 0 i,
      (isSmoothLocalObjectives_quadShift0 δ).differentiable i⟩, fun x ↦ ?_⟩
  rw [quadShift0_zero_eq δ, gradient_shiftedQuadObjectives_zero,
    gradient_shiftedQuadObjectives_zero, sub_zero, sub_neg_eq_add, sub_add_cancel_left, norm_neg,
    norm_smul, Real.norm_of_nonneg hδ.le, norm_dpExE0, mul_one]

private lemma gradient_quadShift0_apply00 (δ : ℝ) (x : EuclideanSpace ℝ (Fin 3 × Fin 1)) :
    gradient (stackedObjective (quadShift0 δ)) x (0, 0) = x (0, 0) + δ := by
  have hdiff : ∀ j : Fin 3, DifferentiableAt ℝ (quadShift0 δ j) (nodeSlice x j) :=
    fun j ↦ (isSmoothLocalObjectives_quadShift0 δ).differentiable j _
  have hnode := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0)
    (nodeSlice_gradient_stackedObjective hdiff 0)
  rw [nodeSlice_apply] at hnode
  rw [hnode, quadShift0_zero_eq δ, gradient_shiftedQuadObjectives_zero, sub_neg_eq_add]
  simp [nodeSlice_apply, dpExE0_zero]

private lemma gradient_F1_apply00 (x : EuclideanSpace ℝ (Fin 3 × Fin 1)) :
    gradient (stackedObjective (shiftedQuadObjectives (0 : EuclideanSpace ℝ (Fin 1)))) x (0, 0) =
      x (0, 0) := by
  have hdiff : ∀ j : Fin 3,
      DifferentiableAt ℝ (shiftedQuadObjectives (0 : EuclideanSpace ℝ (Fin 1)) j)
        (nodeSlice x j) :=
    fun j ↦ differentiable_shiftedQuadObjectives 0 j _
  have hnode := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0)
    (nodeSlice_gradient_stackedObjective hdiff 0)
  rw [nodeSlice_apply] at hnode
  rw [hnode, gradient_shiftedQuadObjectives_zero, sub_zero]
  rfl

private def round0Node0Residual {K : ℕ} (hK : 0 < K)
    (L : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ) (ρ : ℝ)
    (tr : Fin K → EuclideanSpace ℝ (Fin 3 × Fin 1) × EuclideanSpace ℝ (Fin 3 × Fin 1)) : ℝ :=
  (tr ⟨0, hK⟩).2 (0, 0) - ρ * (L.toEuclideanLin (tr ⟨0, hK⟩).1) (0, 0)

private lemma measurable_round0Node0Residual {K : ℕ} (hK : 0 < K)
    (L : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ) (ρ : ℝ) :
    Measurable (round0Node0Residual hK L ρ) := by
  have hL : Continuous L.toEuclideanLin := L.toEuclideanLin.continuous_of_finiteDimensional
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 3 × Fin 1) ↦ x (0, 0)) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 × Fin 1 ↦ ℝ) (0, 0)
  have hev : Continuous (fun tr : Fin K → EuclideanSpace ℝ (Fin 3 × Fin 1) ×
      EuclideanSpace ℝ (Fin 3 × Fin 1) ↦ tr ⟨0, hK⟩) := continuous_apply (⟨0, hK⟩ : Fin K)
  have hcont : Continuous (round0Node0Residual hK L ρ) :=
    (hc0.comp (continuous_snd.comp hev)).sub
      (continuous_const.mul (hc0.comp (hL.comp (continuous_fst.comp hev))))
  exact hcont.measurable

private lemma round0Node0Residual_dpp2Transcript
    (f : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ)
    (L : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    {K : ℕ} (hK : 0 < K)
    (ω : Fin K → EuclideanSpace ℝ (Fin 3 × Fin 1) × EuclideanSpace ℝ (Fin 3 × Fin 1)) :
    round0Node0Residual hK L ρ (dpp2Transcript f L ρ α β η 0 K ω) =
      gradient (stackedObjective f) (0 : EuclideanSpace ℝ (Fin 3 × Fin 1)) (0, 0) +
        (ω ⟨0, hK⟩).2 (0, 0) := by
  simp only [round0Node0Residual, dpp2Transcript_apply, dpp2State_zero,
    dpp2MsgZ_apply, PiLp.zero_apply, mul_zero, add_zero]
  ring

private def stackBlocks31CLM :
    (Fin 3 → EuclideanSpace ℝ (Fin 1)) →L[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 1 ↦ v p.1 p.2)
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl }

private lemma measurable_stackBlocks31 :
    Measurable (fun v : Fin 3 → EuclideanSpace ℝ (Fin 1) ↦
      WithLp.toLp 2 (fun p : Fin 3 × Fin 1 ↦ v p.1 p.2)) :=
  stackBlocks31CLM.continuous.measurable

private lemma laplaceEuclideanMeasure_zero_map_eval0 (b : ℝ) (hb : 0 < b) :
    (InformationTheory.laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin 1)) b).map
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) =
      TauCeti.Probability.laplaceMeasure 0 b := by
  have hm_ofLp : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ)) :=
    WithLp.measurable_ofLp 2 (Fin 1 → ℝ)
  have hcomp : (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) =
      Function.eval (0 : Fin 1) ∘ WithLp.ofLp := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply 0) hm_ofLp,
    InformationTheory.laplaceEuclideanMeasure_map_ofLp]
  have h0 : WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 1)) = 0 := rfl
  rw [h0, InformationTheory.laplacePiMeasure_map_eval hb]
  rfl

private lemma stackedLaplaceMeasure_zero_map_coord00 {b : Fin 3 → ℝ} (hb : ∀ i, 0 < b i) :
    (stackedLaplaceMeasure (N := 3) (d := 1) 0 b).map
        (fun x : EuclideanSpace ℝ (Fin 3 × Fin 1) ↦ x (0, 0)) =
      TauCeti.Probability.laplaceMeasure 0 (b 0) := by
  let ν : Fin 3 → Measure (EuclideanSpace ℝ (Fin 1)) := fun i ↦
    InformationTheory.laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin 1)) (b i)
  have _ : ∀ i, IsProbabilityMeasure (ν i) :=
    fun i ↦ InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hb i) 0
  have hm0 : Measurable (fun x : EuclideanSpace ℝ (Fin 3 × Fin 1) ↦ x (0, 0)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 × Fin 1 ↦ ℝ) (0, 0)).measurable
  have hm1 : Measurable (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have h0 : ∀ i : Fin 3, WithLp.toLp 2 (fun t : Fin 1 ↦
      (0 : EuclideanSpace ℝ (Fin 3 × Fin 1)) (i, t)) = (0 : EuclideanSpace ℝ (Fin 1)) :=
    fun _ ↦ by ext _; rfl
  rw [stackedLaplaceMeasure_def]
  simp_rw [h0]
  change ((Measure.pi ν).map
      (fun v : Fin 3 → EuclideanSpace ℝ (Fin 1) ↦
        WithLp.toLp 2 (fun p : Fin 3 × Fin 1 ↦ v p.1 p.2))).map
      (fun x : EuclideanSpace ℝ (Fin 3 × Fin 1) ↦ x (0, 0)) = _
  rw [Measure.map_map hm0 measurable_stackBlocks31]
  have hcomp : ((fun x : EuclideanSpace ℝ (Fin 3 × Fin 1) ↦ x (0, 0)) ∘
      (fun v : Fin 3 → EuclideanSpace ℝ (Fin 1) ↦
        WithLp.toLp 2 (fun p : Fin 3 × Fin 1 ↦ v p.1 p.2))) =
      ((fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) ∘ Function.eval 0) := rfl
  rw [hcomp, ← Measure.map_map hm1 (measurable_pi_apply 0),
    (measurePreserving_eval ν 0).map_eq]
  exact laplaceEuclideanMeasure_zero_map_eval0 (b 0) (hb 0)

private lemma horizonNoiseMeasure_map_e00 {K : ℕ} (hK : 0 < K) {r u_w u_e : Fin 3 → ℝ}
    (hu_w : ∀ i, 0 < u_w i) (hu_e : ∀ i, 0 < u_e i) (hr : ∀ i, 0 < r i) :
    (horizonNoiseMeasure (N := 3) (d := 1) r u_w u_e K).map
        (fun ω ↦ (ω ⟨0, hK⟩).2 (0, 0)) =
      TauCeti.Probability.laplaceMeasure 0 (u_e 0) := by
  let k0 : Fin K := ⟨0, hK⟩
  let μstep : Fin K → Measure (EuclideanSpace ℝ (Fin 3 × Fin 1) ×
      EuclideanSpace ℝ (Fin 3 × Fin 1)) :=
    fun k ↦ stepNoiseMeasure r u_w u_e k.1
  have _ : ∀ k : Fin K, IsProbabilityMeasure (μstep k) :=
    fun k ↦ isProbabilityMeasure_stepNoiseMeasure hu_w hu_e hr k.1
  let μw0 := stackedLaplaceMeasure (N := 3) (d := 1) 0 (noiseScale r u_w 0)
  let μe0 := stackedLaplaceMeasure (N := 3) (d := 1) 0 (noiseScale r u_e 0)
  have _ : IsProbabilityMeasure μw0 :=
    isProbabilityMeasure_stackedLaplaceMeasure 0 (noiseScale_pos hr hu_w 0)
  have _ : IsProbabilityMeasure μe0 :=
    isProbabilityMeasure_stackedLaplaceMeasure 0 (noiseScale_pos hr hu_e 0)
  have hm0 : Measurable (fun x : EuclideanSpace ℝ (Fin 3 × Fin 1) ↦ x (0, 0)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 × Fin 1 ↦ ℝ) (0, 0)).measurable
  have hcomp : (fun ω : Fin K → EuclideanSpace ℝ (Fin 3 × Fin 1) ×
      EuclideanSpace ℝ (Fin 3 × Fin 1) ↦ (ω k0).2 (0, 0)) =
      ((fun x : EuclideanSpace ℝ (Fin 3 × Fin 1) ↦ x (0, 0)) ∘ Prod.snd) ∘
        Function.eval k0 := rfl
  rw [horizonNoiseMeasure_def, hcomp]
  change (Measure.pi μstep).map
      (((fun x : EuclideanSpace ℝ (Fin 3 × Fin 1) ↦ x (0, 0)) ∘ Prod.snd) ∘
        Function.eval k0) = _
  rw [← Measure.map_map (hm0.comp measurable_snd) (measurable_pi_apply k0),
    (measurePreserving_eval μstep k0).map_eq]
  dsimp only [μstep]
  rw [stepNoiseMeasure_def, ← Measure.map_map hm0 measurable_snd]
  change ((μw0.prod μe0).map Prod.snd).map _ = _
  rw [(measurePreserving_snd (μ := μw0) (ν := μe0)).map_eq]
  have hres := stackedLaplaceMeasure_zero_map_coord00 (noiseScale_pos hr hu_e 0)
  simpa [μe0, noiseScale_apply] using hres

private lemma dpp2TranscriptMeasure_F1_map_round0Node0Residual
    (L : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    {K : ℕ} (hK : 0 < K) {r u_w u_e : Fin 3 → ℝ}
    (hu_w : ∀ i, 0 < u_w i) (hu_e : ∀ i, 0 < u_e i) (hr : ∀ i, 0 < r i) :
    (dpp2TranscriptMeasure (shiftedQuadObjectives (0 : EuclideanSpace ℝ (Fin 1)))
        L ρ α β η r u_w u_e 0 K).map (round0Node0Residual hK L ρ) =
      TauCeti.Probability.laplaceMeasure 0 (u_e 0) := by
  have hm_tr := measurable_dpp2Transcript (isSmoothLocalObjectives_shiftedQuadObjectives 0)
    L ρ α β η 0 K
  rw [dpp2TranscriptMeasure_def,
    Measure.map_map (measurable_round0Node0Residual hK L ρ) hm_tr]
  have hcomp : round0Node0Residual hK L ρ ∘
      dpp2Transcript (shiftedQuadObjectives 0) L ρ α β η 0 K =
      fun ω ↦ (ω ⟨0, hK⟩).2 (0, 0) := by
    funext ω
    simp [round0Node0Residual_dpp2Transcript]
  rw [hcomp, horizonNoiseMeasure_map_e00 hK hu_w hu_e hr]

private lemma dpp2TranscriptMeasure_quadShift0_map_round0Node0Residual (δ : ℝ)
    (L : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    {K : ℕ} (hK : 0 < K) {r u_w u_e : Fin 3 → ℝ}
    (hu_w : ∀ i, 0 < u_w i) (hu_e : ∀ i, 0 < u_e i) (hr : ∀ i, 0 < r i) :
    (dpp2TranscriptMeasure (quadShift0 δ) L ρ α β η r u_w u_e 0 K).map
        (round0Node0Residual hK L ρ) =
      TauCeti.Probability.laplaceMeasure δ (u_e 0) := by
  have hsm := isSmoothLocalObjectives_quadShift0 δ
  have hm_tr := measurable_dpp2Transcript hsm L ρ α β η 0 K
  have hm_e00 : Measurable (fun ω : Fin K → EuclideanSpace ℝ (Fin 3 × Fin 1) ×
      EuclideanSpace ℝ (Fin 3 × Fin 1) ↦ (ω ⟨0, hK⟩).2 (0, 0)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 × Fin 1 ↦ ℝ) (0, 0)).measurable).comp
      (measurable_snd.comp (measurable_pi_apply (⟨0, hK⟩ : Fin K)))
  rw [dpp2TranscriptMeasure_def,
    Measure.map_map (measurable_round0Node0Residual hK L ρ) hm_tr]
  have hcomp : round0Node0Residual hK L ρ ∘
      dpp2Transcript (quadShift0 δ) L ρ α β η 0 K =
      (fun y : ℝ ↦ y + δ) ∘ fun ω ↦ (ω ⟨0, hK⟩).2 (0, 0) := by
    funext ω
    simp [round0Node0Residual_dpp2Transcript, gradient_quadShift0_apply00, add_comm]
  rw [hcomp, ← Measure.map_map
      (show Measurable (fun y : ℝ ↦ y + δ) from measurable_id.add_const δ) hm_e00,
    horizonNoiseMeasure_map_e00 hK hu_w hu_e hr,
    TauCeti.Probability.laplaceMeasure_map_add_const, zero_add]

private lemma not_isApproxIndistinguishable_of_round0_ratio
    (L : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    {K : ℕ} (hK : 0 < K) {δ ε : ℝ} (hδ : 0 ≤ δ) {r u_w u_e : Fin 3 → ℝ}
    (hu_w : ∀ i, 0 < u_w i) (hu_e : ∀ i, 0 < u_e i) (hr : ∀ i, 0 < r i)
    (hviol : ε * u_e 0 < δ) :
    ¬ InformationTheory.IsApproxIndistinguishable ε 0
        (dpp2TranscriptMeasure (shiftedQuadObjectives (0 : EuclideanSpace ℝ (Fin 1)))
          L ρ α β η r u_w u_e 0 K)
        (dpp2TranscriptMeasure (quadShift0 δ) L ρ α β η r u_w u_e 0 K) := by
  intro hInd
  have hmap := hInd.map (measurable_round0Node0Residual hK L ρ)
  rw [dpp2TranscriptMeasure_F1_map_round0Node0Residual L ρ α β η hK hu_w hu_e hr,
    dpp2TranscriptMeasure_quadShift0_map_round0Node0Residual δ L ρ α β η hK hu_w hu_e hr] at hmap
  have hE := (hmap.approxIndistinguishableReal (measurableSet_Ioi (a := δ))).2
  rw [TauCeti.Probability.measureReal_Ioi_laplaceMeasure (hu_e 0) le_rfl,
    TauCeti.Probability.measureReal_Ioi_laplaceMeasure (hu_e 0) hδ] at hE
  simp only [add_zero, sub_self, sub_zero, neg_zero, zero_div, Real.exp_zero, neg_div] at hE
  have hexp : 1 ≤ Real.exp (ε - δ / u_e 0) := by
    have hmul : Real.exp ε * (Real.exp (-(δ / u_e 0)) / 2) =
        Real.exp (ε - δ / u_e 0) / 2 := by
      rw [sub_eq_add_neg, Real.exp_add]; ring
    linarith
  have hlog : 0 ≤ ε - δ / u_e 0 := by
    simpa using Real.log_nonneg hexp
  have hlt : ε < δ / u_e 0 := (lt_div_iff₀ (hu_e 0)).mpr hviol
  linarith

/-- **Theorem 3 discrepancy counterexample (omission of $\alpha \bar{M} < 1$)**: on the
$3$-node path graph ($d = 1$) with common $1$-smooth, lower-bounded, $1$-adjacent quadratic
objectives `F₁`, `F₂`, standing parameters $\rho = 1, \alpha = 2, \beta = 1/2$
($0 < \beta < \alpha / \bar{\lambda}_{\mathbf{L}}$), $\eta^k = 1/2 \in (0, 1)$, $K = 1$,
$\varepsilon = 1/10$, $u_w = u_e = 1$, $r = 1/2$ satisfy every stated assumption and Theorem 3's
unguarded sum condition (with value $-6 \le 1/10$), yet $\mathrm{DPP}^2$ fails pure
$(1/10, 0)$-DP. -/
theorem theorem_dp_unguarded_alpha_counterexample :
    let L := pathMatrixL3 1
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let F₁ := shiftedQuadObjectives (0 : EuclideanSpace ℝ (Fin 1))
    let F₂ : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun i x ↦ if i = 0 then (1 / 2 : ℝ) * ‖x + (1 : ℝ) • e₀‖ ^ 2 else F₁ i x
    let M : Fin 3 → ℝ := fun _ ↦ 1
    let u_w : Fin 3 → ℝ := fun _ ↦ 1
    let u_e : Fin 3 → ℝ := fun _ ↦ 1
    let r : Fin 3 → ℝ := fun _ ↦ 1 / 2
    let ρ : ℝ := 1
    let α : ℝ := 2
    let β : ℝ := 1 / 2
    let η : ℕ → ℝ := fun _ ↦ 1 / 2
    IsConsensusLaplacian L ∧
      IsSmoothLocalObjectives M F₁ ∧ IsSmoothLocalObjectives M F₂ ∧
      IsLowerBoundedGlobal F₁ ∧ IsLowerBoundedGlobal F₂ ∧
      IsNodeDeltaAdjacent 1 0 F₁ F₂ ∧
      0 < ρ ∧ 0 < α ∧ 0 < β ∧ β * lambdaMaxL L < α ∧ (weightMatrixG L α β).PosDef ∧
      (∀ k : ℕ, η k ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ i : Fin 3, 0 < u_w i) ∧
      (∀ i : Fin 3, 0 < u_e i) ∧
      (∀ i : Fin 3, r i ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∑ k ∈ Finset.Icc 1 1,
        Real.sqrt (1 : ℝ) * (1 / (α * u_e 0) + 1 / u_w 0) * (α * 1) /
          ((r 0) ^ k * (1 - α * maxSmoothness M)) ≤ (1 / 10 : ℝ) ∧
      ¬ InformationTheory.IsApproxIndistinguishable (1 / 10 : ℝ) 0
          (dpp2TranscriptMeasure F₁ L ρ α β η r u_w u_e 0 1)
          (dpp2TranscriptMeasure F₂ L ρ α β η r u_w u_e 0 1) := by
  have hL := isConsensusLaplacian_pathMatrixL3 1
  have hlMax : lambdaMaxL (pathMatrixL3 1) = 3 := lambdaMaxL_pathMatrixL3 Nat.one_pos
  have hG : (weightMatrixG (pathMatrixL3 1) 2 (1 / 2)).PosDef :=
    posDef_weightMatrixG (by omega : 2 ≤ 3) Nat.one_pos hL (by norm_num)
      (by rw [hlMax]; norm_num)
  refine ⟨hL, isSmoothLocalObjectives_shiftedQuadObjectives 0,
    isSmoothLocalObjectives_quadShift0 1,
    isLowerBoundedGlobal_shiftedQuadObjectives 0,
    isLowerBoundedGlobal_quadShift0 1,
    isNodeDeltaAdjacent_quadShift0 one_pos,
    one_pos, by norm_num, by norm_num, by rw [hlMax]; norm_num, hG,
    fun _ ↦ ⟨by norm_num, by norm_num⟩,
    fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, Real.sqrt_one,
      maxSmoothness_shiftedQuadObjectives]
    norm_num
  · exact not_isApproxIndistinguishable_of_round0_ratio (pathMatrixL3 1) 1 2 (1 / 2)
      (fun _ ↦ 1 / 2) one_pos zero_le_one (fun _ ↦ one_pos) (fun _ ↦ one_pos)
      (fun _ ↦ by norm_num) (by norm_num)

/-- **Corollary 1 discrepancy counterexample (swapped $\bar{M}, \delta$ and missing $K$)**: on the
$3$-node path graph ($d = 1$) with common $1$-smooth, lower-bounded, $4$-adjacent quadratic
objectives `F₁`, `F₂`, standing parameters $\rho = 1, \alpha = 1/10, \beta = 1/60$
($0 < \beta < \alpha / \bar{\lambda}_{\mathbf{L}}$), $\eta^k = 1/2 \in (0, 1)$, $K = 2$,
$\varepsilon = 1$, $u_w = 100$, $u_e = 2$, all unamended Corollary 1 inequalities hold at common
$\bar{M} = 1$, yet $(\tilde{c}/\varepsilon)^{1/(K-1)} > 1$ (empty decay interval) and for every
$r \in (0, 1)^3$, $\mathrm{DPP}^2$ fails pure $(1, 0)$-DP. -/
theorem corollary_dp_swapped_delta_counterexample :
    let L := pathMatrixL3 1
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let F₁ := shiftedQuadObjectives (0 : EuclideanSpace ℝ (Fin 1))
    let F₂ : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun i x ↦ if i = 0 then (1 / 2 : ℝ) * ‖x + (4 : ℝ) • e₀‖ ^ 2 else F₁ i x
    let M : Fin 3 → ℝ := fun _ ↦ 1
    let u_w : Fin 3 → ℝ := fun _ ↦ 100
    let u_e : Fin 3 → ℝ := fun _ ↦ 2
    let ρ : ℝ := 1
    let α : ℝ := 1 / 10
    let β : ℝ := 1 / 60
    let η : ℕ → ℝ := fun _ ↦ 1 / 2
    let cTilde := Real.sqrt (1 : ℝ) * (1 / (α * u_e 0) + 1 / u_w 0) *
      (α * 4) / (1 - α * maxSmoothness M)
    IsConsensusLaplacian L ∧
      IsSmoothLocalObjectives M F₁ ∧ IsSmoothLocalObjectives M F₂ ∧
      IsLowerBoundedGlobal F₁ ∧ IsLowerBoundedGlobal F₂ ∧
      IsNodeDeltaAdjacent 4 0 F₁ F₂ ∧
      0 < ρ ∧ 0 < α ∧ 0 < β ∧ β * lambdaMaxL L < α ∧ (weightMatrixG L α β).PosDef ∧
      (∀ k : ℕ, η k ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ i : Fin 3, 0 < u_w i) ∧
      (∀ i : Fin 3, 0 < u_e i) ∧
      Real.sqrt (1 : ℝ) * maxSmoothness M / 1 < u_e 0 ∧
      α < min (1 / maxSmoothness M)
        ((1 - Real.sqrt (1 : ℝ) * maxSmoothness M / u_e 0) /
          (4 * (Real.sqrt (1 : ℝ) / u_w 0 + 1))) ∧
      0 < cTilde ∧ 1 < (cTilde / 1) ^ (((2 : ℕ) - 1 : ℝ)⁻¹) ∧
      ∀ r : Fin 3 → ℝ, (∀ i : Fin 3, r i ∈ Set.Ioo (0 : ℝ) 1) →
        ¬ InformationTheory.IsApproxIndistinguishable 1 0
            (dpp2TranscriptMeasure F₁ L ρ α β η r u_w u_e 0 2)
            (dpp2TranscriptMeasure F₂ L ρ α β η r u_w u_e 0 2) := by
  have hL := isConsensusLaplacian_pathMatrixL3 1
  have hlMax : lambdaMaxL (pathMatrixL3 1) = 3 := lambdaMaxL_pathMatrixL3 Nat.one_pos
  have hG : (weightMatrixG (pathMatrixL3 1) (1 / 10) (1 / 60)).PosDef :=
    posDef_weightMatrixG (by omega : 2 ≤ 3) Nat.one_pos hL (by norm_num)
      (by rw [hlMax]; norm_num)
  refine ⟨hL, isSmoothLocalObjectives_shiftedQuadObjectives 0,
    isSmoothLocalObjectives_quadShift0 4,
    isLowerBoundedGlobal_shiftedQuadObjectives 0,
    isLowerBoundedGlobal_quadShift0 4,
    isNodeDeltaAdjacent_quadShift0 (by norm_num),
    one_pos, by norm_num, by norm_num, by rw [hlMax]; norm_num, hG,
    fun _ ↦ ⟨by norm_num, by norm_num⟩,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_, ?_, ?_, ?_, fun r hr ↦ ?_⟩
  · rw [maxSmoothness_shiftedQuadObjectives, Real.sqrt_one]; norm_num
  · rw [maxSmoothness_shiftedQuadObjectives, Real.sqrt_one]
    exact lt_min (by norm_num) (by norm_num)
  · rw [maxSmoothness_shiftedQuadObjectives, Real.sqrt_one]; norm_num
  · simp only [maxSmoothness_shiftedQuadObjectives, Real.sqrt_one, Nat.cast_ofNat,
      show (2 : ℝ) - 1 = 1 by norm_num, inv_one, Real.rpow_one]
    norm_num
  · exact not_isApproxIndistinguishable_of_round0_ratio (pathMatrixL3 1) 1 (1 / 10) (1 / 60)
      (fun _ ↦ 1 / 2) (by norm_num) (by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun i ↦ (hr i).1) (by norm_num)

private lemma stackedLaplaceMeasure_zero_three_coord0 {b : Fin 3 → ℝ} (hb : ∀ i, 0 < b i)
    {S₀ : Set ℝ} (hS₀ : MeasurableSet S₀) :
    stackedLaplaceMeasure (N := 3) (d := 1) 0 b
        {v : EuclideanSpace ℝ (Fin 3 × Fin 1) | v (0, 0) ∈ S₀} =
      TauCeti.Probability.laplaceMeasure 0 (b 0) S₀ := by
  let ν : Fin 3 → Measure (EuclideanSpace ℝ (Fin 1)) := fun i ↦
    InformationTheory.laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin 1)) (b i)
  have _ : ∀ i, IsProbabilityMeasure (ν i) :=
    fun i ↦ InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure (hb i) 0
  let S : Set (EuclideanSpace ℝ (Fin 3 × Fin 1)) :=
    {v : EuclideanSpace ℝ (Fin 3 × Fin 1) | v (0, 0) ∈ S₀}
  have hS_eq : S = (fun v : EuclideanSpace ℝ (Fin 3 × Fin 1) ↦ v (0, 0)) ⁻¹' S₀ := rfl
  have hS_meas : MeasurableSet S :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 × Fin 1 ↦ ℝ) (0, 0)).measurable hS₀
  have h0 : ∀ i : Fin 3, WithLp.toLp 2 (fun t : Fin 1 ↦
      (0 : EuclideanSpace ℝ (Fin 3 × Fin 1)) (i, t)) = (0 : EuclideanSpace ℝ (Fin 1)) :=
    fun _ ↦ by ext _; rfl
  rw [stackedLaplaceMeasure_def]
  simp_rw [h0]
  change (Measure.pi ν).map
      (fun v : Fin 3 → EuclideanSpace ℝ (Fin 1) ↦
        WithLp.toLp 2 (fun p : Fin 3 × Fin 1 ↦ v p.1 p.2)) S = _
  rw [Measure.map_apply measurable_stackBlocks31 hS_meas]
  let T : Fin 3 → Set (EuclideanSpace ℝ (Fin 1)) :=
    ![{z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ S₀}, Set.univ, Set.univ]
  have hpre : (fun v : Fin 3 → EuclideanSpace ℝ (Fin 1) ↦
        WithLp.toLp 2 (fun p : Fin 3 × Fin 1 ↦ v p.1 p.2)) ⁻¹' S = Set.univ.pi T := by
    ext v
    simp only [mem_preimage, S, mem_ofPred_eq, mem_univ_pi]
    constructor
    · intro hv i
      fin_cases i <;> simp [T, hv]
    · intro hv
      simpa [T] using hv 0
  have hT0 : T 0 = {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ S₀} := rfl
  have hT1 : T 1 = Set.univ := rfl
  have hT2 : T 2 = Set.univ := rfl
  rw [hpre, Measure.pi_pi, Fin.prod_univ_three, hT0, hT1, hT2, measure_univ, measure_univ,
    mul_one, mul_one]
  have hev : Measurable (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hset : {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ S₀} =
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) ⁻¹' S₀ := rfl
  dsimp only [ν]
  rw [hset, ← Measure.map_apply hev hS₀, laplaceEuclideanMeasure_zero_map_eval0 (b 0) (hb 0)]

private lemma horizonNoiseMeasure_two_box_real {r u_w u_e : Fin 3 → ℝ}
    (hu_w : ∀ i, 0 < u_w i) (hu_e : ∀ i, 0 < u_e i) (hr : ∀ i, 0 < r i)
    {E₀ S₁ E₁ : Set ℝ} (hE₀ : MeasurableSet E₀) (hS₁ : MeasurableSet S₁)
    (hE₁ : MeasurableSet E₁) :
    (horizonNoiseMeasure (N := 3) (d := 1) r u_w u_e 2).real
        {ω | (ω 0).2 (0, 0) ∈ E₀ ∧ (ω 1).1 (0, 0) ∈ S₁ ∧ (ω 1).2 (0, 0) ∈ E₁} =
      (TauCeti.Probability.laplaceMeasure 0 (u_e 0)).real E₀ *
        (TauCeti.Probability.laplaceMeasure 0 (r 0 * u_w 0)).real S₁ *
        (TauCeti.Probability.laplaceMeasure 0 (r 0 * u_e 0)).real E₁ := by
  let V := EuclideanSpace ℝ (Fin 3 × Fin 1)
  let Eset₀ : Set V := {e | e (0, 0) ∈ E₀}
  let Wset₁ : Set V := {w | w (0, 0) ∈ S₁}
  let Eset₁ : Set V := {e | e (0, 0) ∈ E₁}
  let A : Fin 2 → Set (V × V) := ![Set.univ ×ˢ Eset₀, Wset₁ ×ˢ Eset₁]
  have hset : {ω : Fin 2 → V × V | (ω 0).2 (0, 0) ∈ E₀ ∧ (ω 1).1 (0, 0) ∈ S₁ ∧
        (ω 1).2 (0, 0) ∈ E₁} = Set.univ.pi A := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ_pi, Fin.forall_fin_two, A, mem_prod, Eset₀, Wset₁, Eset₁,
      mem_univ, true_and, Matrix.cons_val_zero, Matrix.cons_val_one]
  let μstep : Fin 2 → Measure (V × V) := fun k ↦ stepNoiseMeasure r u_w u_e k.1
  have _ : ∀ k : Fin 2, IsProbabilityMeasure (μstep k) :=
    fun k ↦ isProbabilityMeasure_stepNoiseMeasure hu_w hu_e hr k.1
  have _ : IsProbabilityMeasure
      (stackedLaplaceMeasure (N := 3) (d := 1) 0 (noiseScale r u_w 0)) :=
    isProbabilityMeasure_stackedLaplaceMeasure 0 (noiseScale_pos hr hu_w 0)
  have _ : IsProbabilityMeasure
      (stackedLaplaceMeasure (N := 3) (d := 1) 0 (noiseScale r u_e 0)) :=
    isProbabilityMeasure_stackedLaplaceMeasure 0 (noiseScale_pos hr hu_e 0)
  have _ : IsProbabilityMeasure
      (stackedLaplaceMeasure (N := 3) (d := 1) 0 (noiseScale r u_w 1)) :=
    isProbabilityMeasure_stackedLaplaceMeasure 0 (noiseScale_pos hr hu_w 1)
  have _ : IsProbabilityMeasure
      (stackedLaplaceMeasure (N := 3) (d := 1) 0 (noiseScale r u_e 1)) :=
    isProbabilityMeasure_stackedLaplaceMeasure 0 (noiseScale_pos hr hu_e 1)
  rw [measureReal_def, hset, horizonNoiseMeasure_def]
  change (Measure.pi μstep (Set.univ.pi A)).toReal = _
  rw [Measure.pi_pi, Fin.prod_univ_two]
  dsimp only [μstep, A]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    stepNoiseMeasure_def, Measure.prod_prod, measure_univ, one_mul]
  rw [stackedLaplaceMeasure_zero_three_coord0 (noiseScale_pos hr hu_e 0) hE₀,
    stackedLaplaceMeasure_zero_three_coord0 (noiseScale_pos hr hu_w 1) hS₁,
    stackedLaplaceMeasure_zero_three_coord0 (noiseScale_pos hr hu_e 1) hE₁]
  simp only [noiseScale_apply, pow_zero, one_mul, pow_one, ENNReal.toReal_mul, ← measureReal_def]
  ring

private def c3Phi0
    (tr : Fin 2 → EuclideanSpace ℝ (Fin 3 × Fin 1) × EuclideanSpace ℝ (Fin 3 × Fin 1)) : ℝ :=
  (tr 0).2 (0, 0) - ((pathMatrixL3 1).toEuclideanLin (tr 0).1) (0, 0)

private def c3Phi1
    (tr : Fin 2 → EuclideanSpace ℝ (Fin 3 × Fin 1) × EuclideanSpace ℝ (Fin 3 × Fin 1)) : ℝ :=
  (tr 1).1 (0, 0) - ((3 / 2 : ℝ) * (tr 0).1 (0, 0) -
    (1 / 4 : ℝ) * ((pathMatrixL3 1).toEuclideanLin (tr 0).1) (0, 0) +
    (1 / 20 : ℝ) * ((pathMatrixL3 1).toEuclideanLin (tr 0).2) (0, 0))

private def c3Phi2
    (tr : Fin 2 → EuclideanSpace ℝ (Fin 3 × Fin 1) × EuclideanSpace ℝ (Fin 3 × Fin 1)) : ℝ :=
  (tr 1).2 (0, 0) - (((pathMatrixL3 1).toEuclideanLin (tr 1).1) (0, 0) +
    (1 / 2 : ℝ) * ((pathMatrixL3 1).toEuclideanLin (tr 0).1) (0, 0) +
    (tr 0).1 (0, 0) - (1 / 4 : ℝ) * ((pathMatrixL3 1).toEuclideanLin (tr 0).1) (0, 0) +
    (1 / 20 : ℝ) * ((pathMatrixL3 1).toEuclideanLin (tr 0).2) (0, 0))

private lemma measurable_c3Phi0 : Measurable c3Phi0 := by
  have hL : Continuous (pathMatrixL3 1).toEuclideanLin :=
    (pathMatrixL3 1).toEuclideanLin.continuous_of_finiteDimensional
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 3 × Fin 1) ↦ x (0, 0)) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 × Fin 1 ↦ ℝ) (0, 0)
  have hev : Continuous (fun tr : Fin 2 → EuclideanSpace ℝ (Fin 3 × Fin 1) ×
      EuclideanSpace ℝ (Fin 3 × Fin 1) ↦ tr 0) := continuous_apply 0
  exact ((hc0.comp (continuous_snd.comp hev)).sub
    (hc0.comp (hL.comp (continuous_fst.comp hev)))).measurable

private lemma measurable_c3Phi1 : Measurable c3Phi1 := by
  have hL : Continuous (pathMatrixL3 1).toEuclideanLin :=
    (pathMatrixL3 1).toEuclideanLin.continuous_of_finiteDimensional
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 3 × Fin 1) ↦ x (0, 0)) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 × Fin 1 ↦ ℝ) (0, 0)
  have hev0 : Continuous (fun tr : Fin 2 → EuclideanSpace ℝ (Fin 3 × Fin 1) ×
      EuclideanSpace ℝ (Fin 3 × Fin 1) ↦ tr 0) := continuous_apply 0
  have hev1 : Continuous (fun tr : Fin 2 → EuclideanSpace ℝ (Fin 3 × Fin 1) ×
      EuclideanSpace ℝ (Fin 3 × Fin 1) ↦ tr 1) := continuous_apply 1
  have hcont : Continuous c3Phi1 :=
    (hc0.comp (continuous_fst.comp hev1)).sub
      (((continuous_const.mul (hc0.comp (continuous_fst.comp hev0))).sub
        (continuous_const.mul (hc0.comp (hL.comp (continuous_fst.comp hev0))))).add
        (continuous_const.mul (hc0.comp (hL.comp (continuous_snd.comp hev0)))))
  exact hcont.measurable

private lemma measurable_c3Phi2 : Measurable c3Phi2 := by
  have hL : Continuous (pathMatrixL3 1).toEuclideanLin :=
    (pathMatrixL3 1).toEuclideanLin.continuous_of_finiteDimensional
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 3 × Fin 1) ↦ x (0, 0)) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 × Fin 1 ↦ ℝ) (0, 0)
  have hev0 : Continuous (fun tr : Fin 2 → EuclideanSpace ℝ (Fin 3 × Fin 1) ×
      EuclideanSpace ℝ (Fin 3 × Fin 1) ↦ tr 0) := continuous_apply 0
  have hev1 : Continuous (fun tr : Fin 2 → EuclideanSpace ℝ (Fin 3 × Fin 1) ×
      EuclideanSpace ℝ (Fin 3 × Fin 1) ↦ tr 1) := continuous_apply 1
  have hcont : Continuous c3Phi2 :=
    (hc0.comp (continuous_snd.comp hev1)).sub
      (((((hc0.comp (hL.comp (continuous_fst.comp hev1))).add
        (continuous_const.mul (hc0.comp (hL.comp (continuous_fst.comp hev0))))).add
        (hc0.comp (continuous_fst.comp hev0))).sub
        (continuous_const.mul (hc0.comp (hL.comp (continuous_fst.comp hev0))))).add
        (continuous_const.mul (hc0.comp (hL.comp (continuous_snd.comp hev0)))))
  exact hcont.measurable

private lemma c3_F1_tr_eval
    (ω : Fin 2 → EuclideanSpace ℝ (Fin 3 × Fin 1) × EuclideanSpace ℝ (Fin 3 × Fin 1)) :
    let F₁ := shiftedQuadObjectives (0 : EuclideanSpace ℝ (Fin 1))
    let tr := dpp2Transcript F₁ (pathMatrixL3 1) 1 (1 / 4) (1 / 20) (fun _ ↦ 1 / 2) 0 2 ω
    c3Phi0 tr = (ω 0).2 (0, 0) ∧
      c3Phi1 tr = (ω 1).1 (0, 0) ∧
      c3Phi2 tr = (ω 1).2 (0, 0) := by
  let F₁ := shiftedQuadObjectives (0 : EuclideanSpace ℝ (Fin 1))
  let L := pathMatrixL3 1
  let η : ℕ → ℝ := fun _ ↦ 1 / 2
  let w := horizonNoiseW ω
  let e := horizonNoiseE ω
  let st := dpp2State F₁ L 1 (1 / 4) (1 / 20) η w e 0
  let tr := dpp2Transcript F₁ L 1 (1 / 4) (1 / 20) η 0 2 ω
  have hgrad0 : gradient (stackedObjective F₁) (0 : EuclideanSpace ℝ (Fin 3 × Fin 1)) = 0 := by
    rw [gradient_stackedObjective_shiftedQuadObjectives_zero, antisymMode3_zero, neg_zero]
  have hy0 : (tr 0).1 = (ω 0).1 := by
    simp [tr, dpp2Transcript_apply, dpp2MsgY_def]
  have hz0 : (tr 0).2 = L.toEuclideanLin (ω 0).1 + (ω 0).2 := by
    simp only [tr, dpp2Transcript_apply, Fin.val_zero, dpp2State_zero, dpp2MsgY_def, dpp2MsgZ_def,
      hgrad0, smul_zero, zero_add, add_zero, one_smul]
  have hw0 : w 0 = (ω 0).1 := horizonNoiseW_coe ω (0 : Fin 2)
  have he0 : e 0 = (ω 0).2 := horizonNoiseE_coe ω (0 : Fin 2)
  have hy_raw : dpp2MsgY (η 0) (st 0).1 (st 0).2.1 (w 0) = (tr 0).1 := by
    rw [hw0]; simp only [tr, dpp2Transcript_apply, Fin.val_zero, st, w, e]
  have hz_raw : dpp2MsgZ F₁ L 1 (η 0) (st 0).1 (st 0).2.2
      (dpp2MsgY (η 0) (st 0).1 (st 0).2.1 (w 0)) (e 0) = (tr 0).2 := by
    rw [hw0, he0]; simp only [tr, dpp2Transcript_apply, Fin.val_zero, st, w, e]
  have hx1 : (st 1).1 = (ω 0).1 - (1 / 4 : ℝ) • L.toEuclideanLin (ω 0).1 +
      (1 / 20 : ℝ) • L.toEuclideanLin (tr 0).2 := by
    dsimp only [st]; rw [dpp2State_succ]; dsimp only
    rw [hz_raw, dpp2NextX_def, dpp2State_zero, zero_add, hw0, he0, hz0, add_sub_cancel_right]
  have hd1 : (st 1).2.1 = (ω 0).1 := by
    dsimp only [st]; rw [dpp2State_succ]; dsimp only
    rw [hy_raw, dpp2NextD_def, dpp2State_zero, smul_zero, zero_add, hy0]
  have hq1 : (st 1).2.2 = L.toEuclideanLin (ω 0).1 := by
    dsimp only [st]; rw [dpp2State_succ]; dsimp only
    rw [hy_raw, dpp2NextQ_def, dpp2State_zero, smul_zero, zero_add, one_smul, hy0]
  have hy1 : (tr 1).1 = (3 / 2 : ℝ) • (ω 0).1 - (1 / 4 : ℝ) • L.toEuclideanLin (ω 0).1 +
      (1 / 20 : ℝ) • L.toEuclideanLin (tr 0).2 + (ω 1).1 := by
    have h1 : (tr 1).1 = dpp2MsgY (η 1) (st 1).1 (st 1).2.1 (ω 1).1 := by
      simp only [tr, dpp2Transcript_apply, Fin.val_one, st, w, e]
    rw [h1, dpp2MsgY_def, hx1, hd1]
    simp only [η, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    module
  have hphi0 : c3Phi0 tr = (ω 0).2 (0, 0) := by
    rw [c3Phi0, hy0, hz0, PiLp.add_apply]; ring
  have hphi1 : c3Phi1 tr = (ω 1).1 (0, 0) := by
    rw [c3Phi1, hy0, hy1]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hz1 : (tr 1).2 (0, 0) = (L.toEuclideanLin (tr 1).1) (0, 0) +
      (1 / 2 : ℝ) * (L.toEuclideanLin (tr 0).1) (0, 0) + (tr 0).1 (0, 0) -
      (1 / 4 : ℝ) * (L.toEuclideanLin (tr 0).1) (0, 0) +
      (1 / 20 : ℝ) * (L.toEuclideanLin (tr 0).2) (0, 0) + (ω 1).2 (0, 0) := by
    have h2 : (tr 1).2 = dpp2MsgZ F₁ L 1 (η 1) (st 1).1 (st 1).2.2 (tr 1).1 (ω 1).2 := by
      simp only [tr, dpp2Transcript_apply, Fin.val_one, st, w, e]
    rw [h2, dpp2MsgZ_def, PiLp.add_apply, PiLp.add_apply, PiLp.add_apply,
      gradient_F1_apply00, hx1, hq1, hy0]
    simp only [η, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, one_mul]
    ring
  have hphi2 : c3Phi2 tr = (ω 1).2 (0, 0) := by
    rw [c3Phi2, hz1]; ring
  exact ⟨hphi0, hphi1, hphi2⟩

private lemma c3_F2_tr_eval
    (ω : Fin 2 → EuclideanSpace ℝ (Fin 3 × Fin 1) × EuclideanSpace ℝ (Fin 3 × Fin 1)) :
    let F₂ := quadShift0 1
    let tr := dpp2Transcript F₂ (pathMatrixL3 1) 1 (1 / 4) (1 / 20) (fun _ ↦ 1 / 2) 0 2 ω
    c3Phi0 tr = 1 + (ω 0).2 (0, 0) ∧
      c3Phi1 tr = -(1 / 4 : ℝ) + (ω 1).1 (0, 0) ∧
      c3Phi2 tr = (3 / 4 : ℝ) + (ω 1).2 (0, 0) := by
  let F₂ := quadShift0 1
  let L := pathMatrixL3 1
  let η : ℕ → ℝ := fun _ ↦ 1 / 2
  let w := horizonNoiseW ω
  let e := horizonNoiseE ω
  let st := dpp2State F₂ L 1 (1 / 4) (1 / 20) η w e 0
  let tr := dpp2Transcript F₂ L 1 (1 / 4) (1 / 20) η 0 2 ω
  have hy0 : (tr 0).1 = (ω 0).1 := by
    simp [tr, dpp2Transcript_apply, dpp2MsgY_def]
  have hz0 : (tr 0).2 =
      gradient (stackedObjective F₂) 0 + L.toEuclideanLin (ω 0).1 + (ω 0).2 := by
    simp only [tr, dpp2Transcript_apply, Fin.val_zero, dpp2State_zero, dpp2MsgY_def, dpp2MsgZ_def,
      smul_zero, add_zero, zero_add, one_smul]
  have hw0 : w 0 = (ω 0).1 := horizonNoiseW_coe ω (0 : Fin 2)
  have he0 : e 0 = (ω 0).2 := horizonNoiseE_coe ω (0 : Fin 2)
  have hy_raw : dpp2MsgY (η 0) (st 0).1 (st 0).2.1 (w 0) = (tr 0).1 := by
    rw [hw0]; simp only [tr, dpp2Transcript_apply, Fin.val_zero, st, w, e]
  have hz_raw : dpp2MsgZ F₂ L 1 (η 0) (st 0).1 (st 0).2.2
      (dpp2MsgY (η 0) (st 0).1 (st 0).2.1 (w 0)) (e 0) = (tr 0).2 := by
    rw [hw0, he0]; simp only [tr, dpp2Transcript_apply, Fin.val_zero, st, w, e]
  have hx1 : (st 1).1 = (ω 0).1 - (1 / 4 : ℝ) • gradient (stackedObjective F₂) 0 -
      (1 / 4 : ℝ) • L.toEuclideanLin (ω 0).1 + (1 / 20 : ℝ) • L.toEuclideanLin (tr 0).2 := by
    dsimp only [st]; rw [dpp2State_succ]; dsimp only
    rw [hz_raw, dpp2NextX_def, dpp2State_zero, zero_add, hw0, he0]
    have hze : (tr 0).2 - (ω 0).2 =
        gradient (stackedObjective F₂) 0 + L.toEuclideanLin (ω 0).1 := by
      rw [hz0, add_sub_cancel_right]
    rw [hze]; module
  have hd1 : (st 1).2.1 = (ω 0).1 := by
    dsimp only [st]; rw [dpp2State_succ]; dsimp only
    rw [hy_raw, dpp2NextD_def, dpp2State_zero, smul_zero, zero_add, hy0]
  have hq1 : (st 1).2.2 = L.toEuclideanLin (ω 0).1 := by
    dsimp only [st]; rw [dpp2State_succ]; dsimp only
    rw [hy_raw, dpp2NextQ_def, dpp2State_zero, smul_zero, zero_add, one_smul, hy0]
  have hy1 : (tr 1).1 = (3 / 2 : ℝ) • (ω 0).1 -
      (1 / 4 : ℝ) • gradient (stackedObjective F₂) 0 - (1 / 4 : ℝ) • L.toEuclideanLin (ω 0).1 +
      (1 / 20 : ℝ) • L.toEuclideanLin (tr 0).2 + (ω 1).1 := by
    have h1 : (tr 1).1 = dpp2MsgY (η 1) (st 1).1 (st 1).2.1 (ω 1).1 := by
      simp only [tr, dpp2Transcript_apply, Fin.val_one, st, w, e]
    rw [h1, dpp2MsgY_def, hx1, hd1]
    simp only [η, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    module
  have hg0 : gradient (stackedObjective F₂) (0 : EuclideanSpace ℝ (Fin 3 × Fin 1)) (0, 0) = 1 := by
    simpa using gradient_quadShift0_apply00 1 0
  have hphi0 : c3Phi0 tr = 1 + (ω 0).2 (0, 0) := by
    rw [c3Phi0, hy0, hz0, PiLp.add_apply, PiLp.add_apply, hg0]; ring
  have hphi1 : c3Phi1 tr = -(1 / 4 : ℝ) + (ω 1).1 (0, 0) := by
    rw [c3Phi1, hy0, hy1]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hg0]
    ring
  have hz1 : (tr 1).2 (0, 0) = (L.toEuclideanLin (tr 1).1) (0, 0) +
      (1 / 2 : ℝ) * (L.toEuclideanLin (tr 0).1) (0, 0) + (tr 0).1 (0, 0) -
      (1 / 4 : ℝ) * (L.toEuclideanLin (tr 0).1) (0, 0) +
      (1 / 20 : ℝ) * (L.toEuclideanLin (tr 0).2) (0, 0) + (3 / 4 : ℝ) + (ω 1).2 (0, 0) := by
    have h2 : (tr 1).2 = dpp2MsgZ F₂ L 1 (η 1) (st 1).1 (st 1).2.2 (tr 1).1 (ω 1).2 := by
      simp only [tr, dpp2Transcript_apply, Fin.val_one, st, w, e]
    rw [h2, dpp2MsgZ_def, PiLp.add_apply, PiLp.add_apply, PiLp.add_apply,
      gradient_quadShift0_apply00, hx1, hq1, hy0]
    simp only [η, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, one_mul, hg0]
    ring
  have hphi2 : c3Phi2 tr = (3 / 4 : ℝ) + (ω 1).2 (0, 0) := by
    rw [c3Phi2, hz1]; ring
  exact ⟨hphi0, hphi1, hphi2⟩

/-- **Corollary 1 discrepancy counterexample (exponent $K - 1$ instead of $K$ and omitted $K$)**:
on the $3$-node path graph ($d = 1$) with common $1$-smooth, lower-bounded, $1$-adjacent quadratic
objectives `F₁`, `F₂`, standing parameters $\rho = 1, \alpha = 1/4, \beta = 1/20$
($0 < \beta < \alpha / \bar{\lambda}_{\mathbf{L}}$), $\eta^k = 1/2 \in (0, 1)$, $\delta = 1$,
$K = 2$, $\varepsilon = 1$, $u_w = 100$, $u_e = 3/2$, and $r = 9/10$, every unamended Corollary 1
condition holds (with $r_0 = 9/10 \in (803/900, 1) = ((\tilde{c}/\varepsilon)^{1/(K-1)}, 1)$),
yet Theorem 3's sum budget fails and $\mathrm{DPP}^2$ fails pure $(1, 0)$-DP. -/
theorem corollary_dp_unamended_interval_counterexample :
    let L := pathMatrixL3 1
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let F₁ := shiftedQuadObjectives (0 : EuclideanSpace ℝ (Fin 1))
    let F₂ : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun i x ↦ if i = 0 then (1 / 2 : ℝ) * ‖x + (1 : ℝ) • e₀‖ ^ 2 else F₁ i x
    let M : Fin 3 → ℝ := fun _ ↦ 1
    let u_w : Fin 3 → ℝ := fun _ ↦ 100
    let u_e : Fin 3 → ℝ := fun _ ↦ 3 / 2
    let r : Fin 3 → ℝ := fun _ ↦ 9 / 10
    let ρ : ℝ := 1
    let α : ℝ := 1 / 4
    let β : ℝ := 1 / 20
    let η : ℕ → ℝ := fun _ ↦ 1 / 2
    let cTilde := Real.sqrt (1 : ℝ) * (1 / (α * u_e 0) + 1 / u_w 0) *
      (α * 1) / (1 - α * maxSmoothness M)
    IsConsensusLaplacian L ∧
      IsSmoothLocalObjectives M F₁ ∧ IsSmoothLocalObjectives M F₂ ∧
      IsLowerBoundedGlobal F₁ ∧ IsLowerBoundedGlobal F₂ ∧
      IsNodeDeltaAdjacent 1 0 F₁ F₂ ∧
      0 < ρ ∧ 0 < α ∧ 0 < β ∧ β * lambdaMaxL L < α ∧ (weightMatrixG L α β).PosDef ∧
      (∀ k : ℕ, η k ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ i : Fin 3, 0 < u_w i) ∧
      (∀ i : Fin 3, 0 < u_e i) ∧
      (∀ i : Fin 3, r i ∈ Set.Ioo (0 : ℝ) 1) ∧
      Real.sqrt (1 : ℝ) * maxSmoothness M / 1 < u_e 0 ∧
      α < min (1 / maxSmoothness M)
        ((1 - Real.sqrt (1 : ℝ) * maxSmoothness M / u_e 0) /
          (1 * (Real.sqrt (1 : ℝ) / u_w 0 + 1))) ∧
      0 < cTilde ∧ r 0 ∈ Set.Ioo ((cTilde / 1) ^ (((2 : ℕ) - 1 : ℝ)⁻¹)) 1 ∧
      (1 : ℝ) < ∑ k ∈ Finset.Icc 1 2,
        Real.sqrt (1 : ℝ) * (1 / (α * u_e 0) + 1 / u_w 0) * (α * 1) /
          ((r 0) ^ k * (1 - α * maxSmoothness M)) ∧
      ¬ InformationTheory.IsApproxIndistinguishable 1 0
          (dpp2TranscriptMeasure F₁ L ρ α β η r u_w u_e 0 2)
          (dpp2TranscriptMeasure F₂ L ρ α β η r u_w u_e 0 2) := by
  let L := pathMatrixL3 1
  let F₁ := shiftedQuadObjectives (0 : EuclideanSpace ℝ (Fin 1))
  let F₂ : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ := quadShift0 1
  let M : Fin 3 → ℝ := fun _ ↦ 1
  let u_w : Fin 3 → ℝ := fun _ ↦ 100
  let u_e : Fin 3 → ℝ := fun _ ↦ 3 / 2
  let r : Fin 3 → ℝ := fun _ ↦ 9 / 10
  let ρ : ℝ := 1
  let α : ℝ := 1 / 4
  let β : ℝ := 1 / 20
  let η : ℕ → ℝ := fun _ ↦ 1 / 2
  have hL := isConsensusLaplacian_pathMatrixL3 1
  have hlMax : lambdaMaxL L = 3 := lambdaMaxL_pathMatrixL3 Nat.one_pos
  have hG : (weightMatrixG L α β).PosDef :=
    posDef_weightMatrixG (by omega : 2 ≤ 3) Nat.one_pos hL (by norm_num)
      (by rw [hlMax]; norm_num [α, β])
  have hu_w : ∀ i : Fin 3, 0 < u_w i := fun _ ↦ by norm_num
  have hu_e : ∀ i : Fin 3, 0 < u_e i := fun _ ↦ by norm_num
  have hr : ∀ i : Fin 3, r i ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hr_pos : ∀ i : Fin 3, 0 < r i := fun i ↦ (hr i).1
  refine ⟨hL, isSmoothLocalObjectives_shiftedQuadObjectives 0,
    isSmoothLocalObjectives_quadShift0 1,
    isLowerBoundedGlobal_shiftedQuadObjectives 0,
    isLowerBoundedGlobal_quadShift0 1,
    isNodeDeltaAdjacent_quadShift0 one_pos,
    one_pos, by norm_num, by norm_num, by rw [hlMax]; norm_num [α, β], hG,
    fun _ ↦ ⟨by norm_num, by norm_num⟩,
    hu_w, hu_e, hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [maxSmoothness_shiftedQuadObjectives, Real.sqrt_one]; norm_num
  · rw [maxSmoothness_shiftedQuadObjectives, Real.sqrt_one]
    exact lt_min (by norm_num) (by norm_num)
  · rw [maxSmoothness_shiftedQuadObjectives, Real.sqrt_one]; norm_num
  · simp only [maxSmoothness_shiftedQuadObjectives, Real.sqrt_one, Nat.cast_ofNat,
      show (2 : ℝ) - 1 = 1 by norm_num, inv_one, Real.rpow_one, Set.mem_Ioo]
    norm_num [α, u_w, u_e, r]
  · have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by norm_num), maxSmoothness_shiftedQuadObjectives, Real.sqrt_one]
    norm_num [α, u_w, u_e, r]
  · intro hInd
    let V := EuclideanSpace ℝ (Fin 3 × Fin 1)
    let E_trans : Set (Fin 2 → V × V) :=
      (c3Phi0 ⁻¹' Set.Ioi (1 : ℝ)) ∩ (c3Phi1 ⁻¹' Set.Iic (-(1 / 4 : ℝ))) ∩
        (c3Phi2 ⁻¹' Set.Ioi (3 / 4 : ℝ))
    have hE_meas : MeasurableSet E_trans :=
      ((measurable_c3Phi0 measurableSet_Ioi).inter
        (measurable_c3Phi1 measurableSet_Iic)).inter (measurable_c3Phi2 measurableSet_Ioi)
    have hF1_sm := isSmoothLocalObjectives_shiftedQuadObjectives (0 : EuclideanSpace ℝ (Fin 1))
    have hF2_sm := isSmoothLocalObjectives_quadShift0 1
    have hm1 := measurable_dpp2Transcript hF1_sm L ρ α β η 0 2
    have hm2 := measurable_dpp2Transcript hF2_sm L ρ α β η 0 2
    let Box1 : Set (Fin 2 → V × V) := {ω | (ω 0).2 (0, 0) ∈ Set.Ioi (1 : ℝ) ∧
      (ω 1).1 (0, 0) ∈ Set.Iic (-(1 / 4 : ℝ)) ∧ (ω 1).2 (0, 0) ∈ Set.Ioi (3 / 4 : ℝ)}
    let Box2 : Set (Fin 2 → V × V) := {ω | (ω 0).2 (0, 0) ∈ Set.Ioi (0 : ℝ) ∧
      (ω 1).1 (0, 0) ∈ Set.Iic (0 : ℝ) ∧ (ω 1).2 (0, 0) ∈ Set.Ioi (0 : ℝ)}
    have hpre1 : dpp2Transcript F₁ L ρ α β η 0 2 ⁻¹' E_trans = Box1 := by
      ext ω
      obtain ⟨h0, h1, h2⟩ := c3_F1_tr_eval ω
      simp only [mem_preimage, E_trans, Box1, mem_inter_iff, mem_Ioi, mem_Iic]
      rw [show dpp2Transcript F₁ L ρ α β η 0 2 ω = dpp2Transcript (shiftedQuadObjectives 0)
        (pathMatrixL3 1) 1 (1 / 4) (1 / 20) (fun _ ↦ 1 / 2) 0 2 ω from rfl, h0, h1, h2, and_assoc]
      rfl
    have hpre2 : dpp2Transcript F₂ L ρ α β η 0 2 ⁻¹' E_trans = Box2 := by
      ext ω
      obtain ⟨h0, h1, h2⟩ := c3_F2_tr_eval ω
      simp only [mem_preimage, E_trans, Box2, mem_inter_iff, mem_Ioi, mem_Iic]
      rw [show dpp2Transcript F₂ L ρ α β η 0 2 ω = dpp2Transcript (quadShift0 1)
        (pathMatrixL3 1) 1 (1 / 4) (1 / 20) (fun _ ↦ 1 / 2) 0 2 ω from rfl, h0, h1, h2, and_assoc]
      exact ⟨fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
        fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
    have _ : IsFiniteMeasure (horizonNoiseMeasure (N := 3) (d := 1) r u_w u_e 2) :=
      inferInstance
    have hμ1_eq : (dpp2TranscriptMeasure F₁ L ρ α β η r u_w u_e 0 2).real E_trans =
        (horizonNoiseMeasure (N := 3) (d := 1) r u_w u_e 2).real Box1 := by
      rw [dpp2TranscriptMeasure_def, map_measureReal_apply hm1 hE_meas, hpre1]
    have hμ2_eq : (dpp2TranscriptMeasure F₂ L ρ α β η r u_w u_e 0 2).real E_trans =
        (horizonNoiseMeasure (N := 3) (d := 1) r u_w u_e 2).real Box2 := by
      rw [dpp2TranscriptMeasure_def, map_measureReal_apply hm2 hE_meas, hpre2]
    have hBox1_eq : (horizonNoiseMeasure (N := 3) (d := 1) r u_w u_e 2).real Box1 =
        (Real.exp (-(2 / 3 : ℝ)) / 2) * (Real.exp (-(1 / 360 : ℝ)) / 2) *
          (Real.exp (-(5 / 9 : ℝ)) / 2) := by
      rw [horizonNoiseMeasure_two_box_real hu_w hu_e hr_pos measurableSet_Ioi
        measurableSet_Iic measurableSet_Ioi]
      have hb_e0 : (0 : ℝ) < u_e 0 := hu_e 0
      have hb_w1 : (0 : ℝ) < r 0 * u_w 0 := mul_pos (hr_pos 0) (hu_w 0)
      have hb_e1 : (0 : ℝ) < r 0 * u_e 0 := mul_pos (hr_pos 0) (hu_e 0)
      have ht0 : (TauCeti.Probability.laplaceMeasure 0 (u_e 0)).real (Set.Ioi 1) =
          Real.exp (-(2 / 3 : ℝ)) / 2 := by
        rw [TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb_e0 (by norm_num)]
        simp [u_e]; norm_num
      have ht1 : (TauCeti.Probability.laplaceMeasure 0 (r 0 * u_w 0)).real
            (Set.Iic (-(1 / 4 : ℝ))) = Real.exp (-(1 / 360 : ℝ)) / 2 := by
        rw [TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hb_w1 (by norm_num)]
        simp [r, u_w]; ring_nf
      have ht2 : (TauCeti.Probability.laplaceMeasure 0 (r 0 * u_e 0)).real
            (Set.Ioi (3 / 4 : ℝ)) = Real.exp (-(5 / 9 : ℝ)) / 2 := by
        rw [TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb_e1 (by norm_num)]
        simp [r, u_e]; ring_nf
      rw [ht0, ht1, ht2]
    have hBox2_eq : (horizonNoiseMeasure (N := 3) (d := 1) r u_w u_e 2).real Box2 = 1 / 8 := by
      rw [horizonNoiseMeasure_two_box_real hu_w hu_e hr_pos measurableSet_Ioi
        measurableSet_Iic measurableSet_Ioi]
      have hb_e0 : (0 : ℝ) < u_e 0 := hu_e 0
      have hb_w1 : (0 : ℝ) < r 0 * u_w 0 := mul_pos (hr_pos 0) (hu_w 0)
      have hb_e1 : (0 : ℝ) < r 0 * u_e 0 := mul_pos (hr_pos 0) (hu_e 0)
      rw [TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb_e0 le_rfl,
        TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hb_w1 le_rfl,
        TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb_e1 le_rfl]
      norm_num
    have hInd_E := (hInd.approxIndistinguishableReal hE_meas).2
    rw [add_zero] at hInd_E
    change (dpp2TranscriptMeasure F₂ L ρ α β η r u_w u_e 0 2).real E_trans ≤
      Real.exp 1 * (dpp2TranscriptMeasure F₁ L ρ α β η r u_w u_e 0 2).real E_trans at hInd_E
    rw [hμ1_eq.trans hBox1_eq, hμ2_eq.trans hBox2_eq] at hInd_E
    have hmul_exp : Real.exp (1 : ℝ) * ((Real.exp (-(2 / 3 : ℝ)) / 2) *
        (Real.exp (-(1 / 360 : ℝ)) / 2) * (Real.exp (-(5 / 9 : ℝ)) / 2)) =
        Real.exp (-(81 / 360 : ℝ)) / 8 := by
      have hexp : Real.exp (1 : ℝ) * Real.exp (-(2 / 3 : ℝ)) * Real.exp (-(1 / 360 : ℝ)) *
          Real.exp (-(5 / 9 : ℝ)) = Real.exp (-(81 / 360 : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; norm_num
      linarith
    have hstrict : Real.exp (-(81 / 360 : ℝ)) / 8 < 1 / 8 := by
      have : Real.exp (-(81 / 360 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    linarith

end DPDiscrepancyCounterexamples

/-! ### 2. Repaired Corollary 1 and Joint Feasibility -/

section RepairedCorollary1

private lemma alpha_mul_lt_one_of_dp_param_lt {d K : ℕ} (hK : 1 ≤ K)
    {δ ε MBar u_w u_e α : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hM : 0 ≤ MBar) (hu_w : 0 < u_w)
    (hu_e : (K : ℝ) * Real.sqrt (d : ℝ) * δ / ε < u_e)
    (hα_lt : α < (ε - (K : ℝ) * Real.sqrt (d : ℝ) * δ / u_e) /
      ((K : ℝ) * Real.sqrt (d : ℝ) * δ / u_w + ε * MBar)) :
    α * MBar < 1 := by
  rcases hM.eq_or_lt with rfl | hMpos
  · simp
  · have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hu_e_pos : 0 < u_e :=
      lt_of_le_of_lt (div_nonneg (mul_nonneg (mul_nonneg hKpos.le (Real.sqrt_nonneg _)) hδ.le)
        hε.le) hu_e
    have hnum_le : ε - (K : ℝ) * Real.sqrt (d : ℝ) * δ / u_e ≤ ε := by
      have : 0 ≤ (K : ℝ) * Real.sqrt (d : ℝ) * δ / u_e := by positivity
      linarith
    have hden_ge : ε * MBar ≤ (K : ℝ) * Real.sqrt (d : ℝ) * δ / u_w + ε * MBar := by
      have : 0 ≤ (K : ℝ) * Real.sqrt (d : ℝ) * δ / u_w := by positivity
      linarith
    have hden_pos : 0 < ε * MBar := mul_pos hε hMpos
    have hfrac : (ε - (K : ℝ) * Real.sqrt (d : ℝ) * δ / u_e) /
        ((K : ℝ) * Real.sqrt (d : ℝ) * δ / u_w + ε * MBar) ≤ 1 / MBar := by
      calc (ε - (K : ℝ) * Real.sqrt (d : ℝ) * δ / u_e) /
            ((K : ℝ) * Real.sqrt (d : ℝ) * δ / u_w + ε * MBar)
          ≤ ε / (ε * MBar) := div_le_div₀ hε.le hnum_le hden_pos hden_ge
        _ = 1 / MBar := by field_simp [hε.ne', hMpos.ne']
    exact (lt_div_iff₀ hMpos).mp (lt_of_lt_of_le hα_lt hfrac)

/-- **Repaired Corollary 1 step-1 bound**: under the corrected noise-scale lower bound
$u_{e} > K \sqrt{d} \delta / \varepsilon$ and stepsize upper bound
$\alpha < (\varepsilon - K \sqrt{d} \delta / u_e) /
(K \sqrt{d} \delta / u_w + \varepsilon \bar{M})$,
the per-round sensitivity constant $\tilde{c} = \sqrt{d} (\frac{1}{\alpha u_e} + \frac{1}{u_w})
\frac{\alpha \delta}{1 - \alpha \bar{M}}$ satisfies $0 \le \tilde{c}$ and $K \tilde{c} <
\varepsilon$. -/
theorem corollary_dp_param_bound {d K : ℕ} (hK : 1 ≤ K) {δ ε MBar u_w u_e α : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hM : 0 ≤ MBar) (hu_w : 0 < u_w)
    (hu_e : (K : ℝ) * Real.sqrt (d : ℝ) * δ / ε < u_e) (hα : 0 < α)
    (hαM : α * MBar < 1)
    (hα_lt : α < (ε - (K : ℝ) * Real.sqrt (d : ℝ) * δ / u_e) /
      ((K : ℝ) * Real.sqrt (d : ℝ) * δ / u_w + ε * MBar)) :
    let cTilde := Real.sqrt (d : ℝ) * (1 / (α * u_e) + 1 / u_w) * (α * δ) / (1 - α * MBar)
    0 ≤ cTilde ∧ (K : ℝ) * cTilde < ε := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hu_e_pos : 0 < u_e :=
    lt_of_le_of_lt (div_nonneg (mul_nonneg (mul_nonneg hKpos.le (Real.sqrt_nonneg _)) hδ.le)
      hε.le) hu_e
  have hden : 0 < 1 - α * MBar := sub_pos.mpr hαM
  have hcTilde_nn : 0 ≤ Real.sqrt (d : ℝ) * (1 / (α * u_e) + 1 / u_w) * (α * δ) /
      (1 - α * MBar) := by positivity
  refine ⟨hcTilde_nn, ?_⟩
  have heps_num : 0 < ε - (K : ℝ) * Real.sqrt (d : ℝ) * δ / u_e := by
    have : (K : ℝ) * Real.sqrt (d : ℝ) * δ / u_e < ε := (div_lt_iff₀ hu_e_pos).mpr
      ((div_lt_iff₀ hε).mp hu_e |> fun h ↦ by linarith)
    linarith
  have hA_nn : 0 ≤ (K : ℝ) * Real.sqrt (d : ℝ) * δ / u_w + ε * MBar := by positivity
  have hA_pos : 0 < (K : ℝ) * Real.sqrt (d : ℝ) * δ / u_w + ε * MBar := by
    rcases hA_nn.eq_or_lt with h0 | hpos
    · rw [← h0, div_zero] at hα_lt; linarith
    · exact hpos
  have hmul : α * ((K : ℝ) * Real.sqrt (d : ℝ) * δ / u_w + ε * MBar) <
      ε - (K : ℝ) * Real.sqrt (d : ℝ) * δ / u_e :=
    (lt_div_iff₀ hA_pos).mp hα_lt
  have hKc : (K : ℝ) * (Real.sqrt (d : ℝ) * (1 / (α * u_e) + 1 / u_w) * (α * δ)) =
      α * ((K : ℝ) * Real.sqrt (d : ℝ) * δ / u_w) +
        (K : ℝ) * Real.sqrt (d : ℝ) * δ / u_e := by
    field_simp [hα.ne', hu_e_pos.ne', hu_w.ne']
    ring
  rw [mul_div_assoc', div_lt_iff₀ hden, hKc]
  linarith

/-- **Repaired Corollary 1 decay-rate threshold**: for $K \ge 1$, $\tilde{c} \ge 0$,
$\varepsilon > 0$, and $r_0 \in (0, 1)$ satisfying $(K \tilde{c} / \varepsilon)^{1/K} \le r_0$,
we have $\sum_{k=1}^K \tilde{c} / r_0^k \le \varepsilon$. -/
theorem sum_inv_pow_le_of_geom_decay {K : ℕ} (hK : 1 ≤ K) {cTilde ε r₀ : ℝ}
    (hc : 0 ≤ cTilde) (hε : 0 < ε) (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1)
    (hpow : ((K : ℝ) * cTilde / ε) ^ ((K : ℝ)⁻¹) ≤ r₀) :
    ∑ k ∈ Finset.Icc 1 K, cTilde / r₀ ^ k ≤ ε := by
  have hK_ne : K ≠ 0 := Nat.pos_iff_ne_zero.mp hK
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKc_nn : 0 ≤ (K : ℝ) * cTilde / ε := by positivity
  have hpowK : (K : ℝ) * cTilde / ε ≤ r₀ ^ K := by
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hKc_nn _) hpow K
    rwa [Real.rpow_inv_natCast_pow hKc_nn hK_ne] at h1
  have hrK_pos : 0 < r₀ ^ K := pow_pos hr₀_pos K
  have hterm_le : (K : ℝ) * (cTilde / r₀ ^ K) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hrK_pos]
    calc (K : ℝ) * cTilde = ((K : ℝ) * cTilde / ε) * ε := by field_simp [hε.ne']
      _ ≤ r₀ ^ K * ε := mul_le_mul_of_nonneg_right hpowK hε.le
      _ = ε * r₀ ^ K := mul_comm _ _
  calc ∑ k ∈ Finset.Icc 1 K, cTilde / r₀ ^ k
      ≤ ∑ _k ∈ Finset.Icc 1 K, cTilde / r₀ ^ K := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_le : k ≤ K := (Finset.mem_Icc.mp hk).2
        exact div_le_div_of_nonneg_left hc hrK_pos
          (pow_le_pow_of_le_one hr₀_pos.le hr₀_lt.le hk_le)
    _ = (K : ℝ) * (cTilde / r₀ ^ K) := by
        simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
    _ ≤ ε := hterm_le

/-- **Sharp geometric-decay characterization**: for $K \ge 1$ and $\varepsilon > 0$,
(i) for $\tilde{c} \ge 0$, there exists $r_0 \in (0, 1)$ with $K \tilde{c} / r_0^K < \varepsilon$
if and only if $K \tilde{c} < \varepsilon$, and
(ii) for $\tilde{c} > 0$, there exists $r_0 \in (0, 1)$ satisfying Theorem 3's sum budget
$\sum_{k=1}^K \tilde{c} / r_0^k \le \varepsilon$ if and only if $K \tilde{c} < \varepsilon$. -/
theorem corollary_dp_iff_geom_decay {K : ℕ} (hK : 1 ≤ K) {cTilde ε : ℝ}
    (hc : 0 ≤ cTilde) (hε : 0 < ε) :
    ((∃ r₀ ∈ Set.Ioo (0 : ℝ) 1, (K : ℝ) * cTilde / r₀ ^ K < ε) ↔ (K : ℝ) * cTilde < ε) ∧
      (0 < cTilde →
        ((∃ r₀ ∈ Set.Ioo (0 : ℝ) 1, ∑ k ∈ Finset.Icc 1 K, cTilde / r₀ ^ k ≤ ε) ↔
          (K : ℝ) * cTilde < ε)) := by
  have hK_ne : K ≠ 0 := Nat.pos_iff_ne_zero.mp hK
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  constructor
  · constructor
    · rintro ⟨r₀, ⟨hr0, hr1⟩, hlt⟩
      have hrK_pos : 0 < r₀ ^ K := pow_pos hr0 K
      have hrK_le : r₀ ^ K ≤ 1 := pow_le_one₀ hr0.le hr1.le
      calc (K : ℝ) * cTilde = ((K : ℝ) * cTilde / r₀ ^ K) * r₀ ^ K := by
            field_simp [hrK_pos.ne']
        _ ≤ ((K : ℝ) * cTilde / r₀ ^ K) * 1 := by
            exact mul_le_mul_of_nonneg_left hrK_le (by positivity)
        _ < ε := by simpa using hlt
    · intro hKc
      let a := ((K : ℝ) * cTilde / ε) ^ ((K : ℝ)⁻¹)
      have ha_nn : 0 ≤ a := Real.rpow_nonneg (by positivity) _
      have ha_lt1 : a < 1 := by
        have hlt1 : (K : ℝ) * cTilde / ε < 1 := (div_lt_one hε).mpr hKc
        calc a < (1 : ℝ) ^ ((K : ℝ)⁻¹) :=
              Real.rpow_lt_rpow (by positivity) hlt1 (inv_pos.mpr hKpos)
          _ = 1 := Real.one_rpow _
      refine ⟨(a + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have har : a < (a + 1) / 2 := by linarith
      have hrK_pos : 0 < ((a + 1) / 2) ^ K := pow_pos (by linarith) K
      have hpow_lt : (K : ℝ) * cTilde / ε < ((a + 1) / 2) ^ K := by
        have hp := pow_lt_pow_left₀ har ha_nn hK_ne
        rwa [Real.rpow_inv_natCast_pow (by positivity) hK_ne] at hp
      rw [div_lt_iff₀ hrK_pos]
      calc (K : ℝ) * cTilde = ((K : ℝ) * cTilde / ε) * ε := by field_simp [hε.ne']
        _ < ((a + 1) / 2) ^ K * ε := mul_lt_mul_of_pos_right hpow_lt hε
        _ = ε * ((a + 1) / 2) ^ K := mul_comm _ _
  · intro hc_pos
    constructor
    · rintro ⟨r₀, ⟨hr0, hr1⟩, hsum⟩
      have hterm_lt : ∀ k ∈ Finset.Icc 1 K, cTilde < cTilde / r₀ ^ k := by
        intro k hk
        have hk_pos : 0 < (k : ℕ) := (Finset.mem_Icc.mp hk).1
        have hrk_pos : 0 < r₀ ^ k := pow_pos hr0 k
        have hrk_lt : r₀ ^ k < 1 := pow_lt_one₀ hr0.le hr1 hk_pos.ne'
        exact (lt_div_iff₀ hrk_pos).mpr (mul_lt_of_lt_one_right hc_pos hrk_lt)
      have hIcc_ne : (Finset.Icc 1 K).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩
      have hlt_sum := Finset.sum_lt_sum_of_nonempty hIcc_ne hterm_lt
      have hconst : ∑ _k ∈ Finset.Icc 1 K, cTilde = (K : ℝ) * cTilde := by
        simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
      linarith
    · intro hKc
      let a := ((K : ℝ) * cTilde / ε) ^ ((K : ℝ)⁻¹)
      have ha_nn : 0 ≤ a := Real.rpow_nonneg (by positivity) _
      have ha_lt1 : a < 1 := by
        have hlt1 : (K : ℝ) * cTilde / ε < 1 := (div_lt_one hε).mpr hKc
        calc a < (1 : ℝ) ^ ((K : ℝ)⁻¹) :=
              Real.rpow_lt_rpow (by positivity) hlt1 (inv_pos.mpr hKpos)
          _ = 1 := Real.one_rpow _
      refine ⟨(a + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      exact sum_inv_pow_le_of_geom_decay hK hc hε (by linarith) (by linarith) (by linarith)

/-- **Repaired Corollary 1 (generalized $\mathrm{DPP}^2$)**: under local $M$-smoothness of $F_1$,
node-$i_0$ $\delta$-adjacency, repaired lower bound $u_{e,i_0} > K\sqrt{d}\delta / \varepsilon$,
stepsize bound $\alpha < (\varepsilon - K\sqrt{d}\delta/u_{e,i_0}) /
(K\sqrt{d}\delta/u_{w,i_0} + \varepsilon \bar{M})$, and decay rate
$r_{i_0} \in [(K \tilde{c} / \varepsilon)^{1/K}, 1)$, the $K$-round transcript laws of
`dpp2GenState` are pure $(\varepsilon, 0)$-indistinguishable. -/
theorem dpp2GenTranscript_isApproxIndistinguishable_of_param_interval
    {N d : ℕ} [NeZero N] {M : Fin N → ℝ} {F₁ F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF₁ : IsSmoothLocalObjectives M F₁) {δ : ℝ} {i₀ : Fin N}
    (hadj : IsNodeDeltaAdjacent δ i₀ F₁ F₂)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ τ α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) {u_w u_e r : Fin N → ℝ}
    (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, r i ∈ Set.Ioo (0 : ℝ) 1) {K : ℕ} (hK : 1 ≤ K)
    {ε : ℝ} (hε : 0 < ε)
    (hu_e_lb : (K : ℝ) * Real.sqrt (d : ℝ) * δ / ε < u_e i₀)
    (hα_pos : 0 < α)
    (hα_ub : α < (ε - (K : ℝ) * Real.sqrt (d : ℝ) * δ / u_e i₀) /
      ((K : ℝ) * Real.sqrt (d : ℝ) * δ / u_w i₀ + ε * maxSmoothness M))
    (hr_i₀ : ((K : ℝ) * (Real.sqrt (d : ℝ) * (1 / (α * u_e i₀) + 1 / u_w i₀) * (α * δ) /
      (1 - α * maxSmoothness M)) / ε) ^ ((K : ℝ)⁻¹) ≤ r i₀) :
    InformationTheory.IsApproxIndistinguishable ε 0
      (dpp2GenTranscriptMeasure F₁ L ρ τ α β η r u_w u_e x₀ K)
      (dpp2GenTranscriptMeasure F₂ L ρ τ α β η r u_w u_e x₀ K) := by
  have hMbar : 0 ≤ maxSmoothness M := maxSmoothness_nonneg hF₁
  have hδ : 0 < δ := hadj.1
  have hαM : α * maxSmoothness M < 1 :=
    alpha_mul_lt_one_of_dp_param_lt hK hδ hε hMbar (hu_w i₀) hu_e_lb hα_ub
  obtain ⟨hc_nn, _⟩ := corollary_dp_param_bound hK hδ hε hMbar (hu_w i₀) hu_e_lb hα_pos hαM
    hα_ub
  have hsum := sum_inv_pow_le_of_geom_decay hK hc_nn hε (hr i₀).1 (hr i₀).2 hr_i₀
  have hbud : ∑ k ∈ Finset.Icc 1 K,
      Real.sqrt (d : ℝ) * (1 / (α * u_e i₀) + 1 / u_w i₀) * (α * δ) /
        ((r i₀) ^ k * (1 - α * maxSmoothness M)) ≤ ε := by
    refine le_trans (le_of_eq ?_) hsum
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm ((r i₀) ^ k) (1 - α * maxSmoothness M), ← div_div]
  exact dpp2GenTranscript_isApproxIndistinguishable hF₁ hadj L ρ τ α β η x₀ hu_w hu_e hr hα_pos
    hαM hbud

/-- **Repaired Corollary 1 (standard $\mathrm{DPP}^2$)**: under the same hypotheses as
`dpp2GenTranscript_isApproxIndistinguishable_of_param_interval`, the $K$-round transcript laws
of `dpp2State` are pure $(\varepsilon, 0)$-indistinguishable. -/
theorem dpp2Transcript_isApproxIndistinguishable_of_param_interval
    {N d : ℕ} [NeZero N] {M : Fin N → ℝ} {F₁ F₂ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF₁ : IsSmoothLocalObjectives M F₁) {δ : ℝ} {i₀ : Fin N}
    (hadj : IsNodeDeltaAdjacent δ i₀ F₁ F₂)
    (L : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ) (ρ α β : ℝ) (η : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N × Fin d)) {u_w u_e r : Fin N → ℝ}
    (hu_w : ∀ i : Fin N, 0 < u_w i) (hu_e : ∀ i : Fin N, 0 < u_e i)
    (hr : ∀ i : Fin N, r i ∈ Set.Ioo (0 : ℝ) 1) {K : ℕ} (hK : 1 ≤ K)
    {ε : ℝ} (hε : 0 < ε)
    (hu_e_lb : (K : ℝ) * Real.sqrt (d : ℝ) * δ / ε < u_e i₀)
    (hα_pos : 0 < α)
    (hα_ub : α < (ε - (K : ℝ) * Real.sqrt (d : ℝ) * δ / u_e i₀) /
      ((K : ℝ) * Real.sqrt (d : ℝ) * δ / u_w i₀ + ε * maxSmoothness M))
    (hr_i₀ : ((K : ℝ) * (Real.sqrt (d : ℝ) * (1 / (α * u_e i₀) + 1 / u_w i₀) * (α * δ) /
      (1 - α * maxSmoothness M)) / ε) ^ ((K : ℝ)⁻¹) ≤ r i₀) :
    InformationTheory.IsApproxIndistinguishable ε 0
      (dpp2TranscriptMeasure F₁ L ρ α β η r u_w u_e x₀ K)
      (dpp2TranscriptMeasure F₂ L ρ α β η r u_w u_e x₀ K) := by
  have hMbar : 0 ≤ maxSmoothness M := maxSmoothness_nonneg hF₁
  have hδ : 0 < δ := hadj.1
  have hαM : α * maxSmoothness M < 1 :=
    alpha_mul_lt_one_of_dp_param_lt hK hδ hε hMbar (hu_w i₀) hu_e_lb hα_ub
  obtain ⟨hc_nn, _⟩ := corollary_dp_param_bound hK hδ hε hMbar (hu_w i₀) hu_e_lb hα_pos hαM
    hα_ub
  have hsum := sum_inv_pow_le_of_geom_decay hK hc_nn hε (hr i₀).1 (hr i₀).2 hr_i₀
  have hbud : ∑ k ∈ Finset.Icc 1 K,
      Real.sqrt (d : ℝ) * (1 / (α * u_e i₀) + 1 / u_w i₀) * (α * δ) /
        ((r i₀) ^ k * (1 - α * maxSmoothness M)) ≤ ε := by
    refine le_trans (le_of_eq ?_) hsum
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm ((r i₀) ^ k) (1 - α * maxSmoothness M), ← div_div]
  exact dpp2Transcript_isApproxIndistinguishable hF₁ hadj L ρ α β η x₀ hu_w hu_e hr hα_pos
    hαM hbud

/-- **Joint DP parameter feasibility**: for any $N \in \mathbb{N}$, $d \ge 1$, horizon $K \ge 1$,
sensitivity $\delta > 0$, privacy level $\varepsilon > 0$, smoothness bound $\bar{M} \ge 0$, and
stepsize cap $\alpha_{\max} > 0$, there exist positive noise initial scales $u_w, u_e$, decay
rates $r \in (0, 1)^N$, and stepsize $0 < \alpha < \alpha_{\max}$ with $\alpha \bar{M} < 1$
satisfying Theorem 3's finite-horizon privacy budget at every node $i_0$. -/
theorem exists_dpp2_dp_params_lt {N d K : ℕ} (hd : 0 < d) (hK : 1 ≤ K)
    {δ ε MBar α_max : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hM : 0 ≤ MBar) (hα_max : 0 < α_max) :
    ∃ (u_w u_e r : Fin N → ℝ) (α : ℝ),
      0 < α ∧ α < α_max ∧ α * MBar < 1 ∧
      (∀ i : Fin N, 0 < u_w i ∧ 0 < u_e i ∧ r i ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ i₀ : Fin N,
        ∑ k ∈ Finset.Icc 1 K,
          Real.sqrt (d : ℝ) * (1 / (α * u_e i₀) + 1 / u_w i₀) * (α * δ) /
            ((r i₀) ^ k * (1 - α * MBar)) ≤ ε := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  let u_w0 : ℝ := 1
  let u_e0 : ℝ := 2 * ((K : ℝ) * Real.sqrt (d : ℝ) * δ / ε)
  have hu_e0_pos : 0 < u_e0 := by positivity
  have hu_e0_lb : (K : ℝ) * Real.sqrt (d : ℝ) * δ / ε < u_e0 := by
    have hpos : 0 < (K : ℝ) * Real.sqrt (d : ℝ) * δ / ε := by positivity
    linarith [show u_e0 = 2 * ((K : ℝ) * Real.sqrt (d : ℝ) * δ / ε) from rfl]
  have hnum_pos : 0 < ε - (K : ℝ) * Real.sqrt (d : ℝ) * δ / u_e0 := by
    have heq : (K : ℝ) * Real.sqrt (d : ℝ) * δ / u_e0 = ε / 2 := by
      dsimp only [u_e0]
      field_simp [hKpos.ne', hsqrt_pos.ne', hδ.ne', hε.ne']
    linarith
  have hden_pos : 0 < (K : ℝ) * Real.sqrt (d : ℝ) * δ / u_w0 + ε * MBar := by positivity
  let α_ub : ℝ := (ε - (K : ℝ) * Real.sqrt (d : ℝ) * δ / u_e0) /
    ((K : ℝ) * Real.sqrt (d : ℝ) * δ / u_w0 + ε * MBar)
  have hα_ub_pos : 0 < α_ub := div_pos hnum_pos hden_pos
  let α : ℝ := min α_max α_ub / 2
  have hα_pos : 0 < α := half_pos (lt_min hα_max hα_ub_pos)
  have hα_lt_max : α < α_max := by dsimp only [α]; linarith [min_le_left α_max α_ub]
  have hα_lt_ub : α < α_ub := by dsimp only [α]; linarith [min_le_right α_max α_ub]
  have hαM : α * MBar < 1 :=
    alpha_mul_lt_one_of_dp_param_lt hK hδ hε hM one_pos hu_e0_lb hα_lt_ub
  obtain ⟨hc_nn, hKc_lt⟩ := corollary_dp_param_bound hK hδ hε hM one_pos hu_e0_lb hα_pos hαM
    hα_lt_ub
  let cTilde : ℝ := Real.sqrt (d : ℝ) * (1 / (α * u_e0) + 1 / u_w0) * (α * δ) /
    (1 - α * MBar)
  let a : ℝ := ((K : ℝ) * cTilde / ε) ^ ((K : ℝ)⁻¹)
  have ha_nn : 0 ≤ a := Real.rpow_nonneg (div_nonneg (mul_nonneg hKpos.le hc_nn) hε.le) _
  have ha_lt1 : a < 1 := by
    have hlt1 : (K : ℝ) * cTilde / ε < 1 := (div_lt_one hε).mpr hKc_lt
    calc a < (1 : ℝ) ^ ((K : ℝ)⁻¹) :=
          Real.rpow_lt_rpow (div_nonneg (mul_nonneg hKpos.le hc_nn) hε.le) hlt1
            (inv_pos.mpr hKpos)
      _ = 1 := Real.one_rpow _
  let r0 : ℝ := (a + 1) / 2
  have hr0_pos : 0 < r0 := by dsimp only [r0]; linarith
  have hr0_lt : r0 < 1 := by dsimp only [r0]; linarith
  have har0 : a ≤ r0 := by dsimp only [r0]; linarith
  refine ⟨fun _ ↦ u_w0, fun _ ↦ u_e0, fun _ ↦ r0, α, hα_pos, hα_lt_max, hαM,
    fun _ ↦ ⟨one_pos, hu_e0_pos, hr0_pos, hr0_lt⟩, fun i₀ ↦ ?_⟩
  have hsum := sum_inv_pow_le_of_geom_decay hK hc_nn hε hr0_pos hr0_lt har0
  refine le_trans (le_of_eq ?_) hsum
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [u_w0]
  rw [mul_comm (r0 ^ k) (1 - α * MBar), ← div_div]

end RepairedCorollary1

end Papers.arxiv_2511_02283

end
