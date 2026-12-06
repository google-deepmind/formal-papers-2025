module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry
   of Decompression Schedules", arXiv:2510.17551, https://arxiv.org/abs/2510.17551. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2510_17551.DwellClarke
public import Papers.arxiv_2510_17551.DwellSchedules
public import Papers.arxiv_2510_17551.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dwell Equalization, Exact Dwell Switching Identity, Adjoints, and Stop Screening

Sections 4.5 (`rem:kkt`) and 4.6 (`thm:dwell-switching`, `cor:stop-screening`) of Benjamin Marsh,
*The Algorithmic Geometry of Decompression Schedules* (`arXiv:2510.17551`), under standard Lean
axioms.

## Main declarations

* `clarke_equalization_of_isLocalMinOn`: Clarke generalized gradient equalization `-ξ_j = 1 / λ`
  across active stops at any local minimizer (`rem:kkt`).
* `hasDerivAt_holdFlow_time`, `hasDerivAt_dwellRisk_updateDwell`,
  `hasDerivAt_dwellScalarCost_updateDwell`, `dwell_benefit_balance_of_isLocalMinOn`,
  `postHoldSuffix_grad_nonneg`: exact dwell switching derivative (`eq:exact-dwell-derivative`),
  active-stop marginal benefit balance (`eq:dwell-benefit-balance`), and suffix gradient
  nonnegativity (`thm:dwell-switching`).
* `expDiagMul`, `hasGradientAt_holdEntrySuffixRisk_adjoint`, `hasGradientAt_transitStage_adjoint`,
  `hasGradientAt_transitSuffixRisk_step`, `terminal_adjoint_base`: forward state and backward
  adjoint gradient recursion (`thm:dwell-switching`).
* `stop_screening_improving`, `stop_screening_necessary`,
  `purely_ongassing_hold_strictly_dominated`, `no_ongassing_hold_of_isLocalMinOn`: first-order
  inactive-stop screening and strict dominance of zero dwell over purely on-gassing holds
  (`cor:stop-screening`).

## Source correspondence

* `main.tex`: Sections 4.5–4.6 (`rem:kkt`, `thm:dwell-switching`,
  `cor:stop-screening`).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology RealInnerProductSpace InnerProductSpace NNReal Interval

namespace Papers.arxiv_2510_17551

private lemma tissueCoord_eq (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    tissueCoord k p0 q t =
      Real.exp (-k * t) * p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q s := rfl

/-! ## Remark `rem:kkt`: Clarke Equalization Across Active Stops -/

section DwellMarginals

variable {G : Type*} {m : DecompressionModel G} {kStops : ℕ}

/-- Clarke generalized-gradient equalization across active stops at any local minimizer of
`dwellScalarCost seq lam` over `ODE.nonnegOrthant (Fin kStops)` when `0 < lam` (`rem:kkt`). -/
theorem clarke_equalization_of_isLocalMinOn [MeasurableSpace G] [Finite G]
    [MeasurableSingletonClass G] (seq : FixedStopSequence m kStops) {lam : ℝ} (hlam : 0 < lam)
    {τStar : EuclideanSpace ℝ (Fin kStops)} (hτ : τStar ∈ ODE.nonnegOrthant (Fin kStops))
    (hmin : IsLocalMinOn (dwellScalarCost seq lam) (ODE.nonnegOrthant (Fin kStops)) τStar) :
    ∃ xi ∈ VariationalAnalysis.clarkeGradSubdiff (dwellRisk seq) τStar,
      (∀ j : Fin kStops, 0 < τStar j → -xi j = 1 / lam) ∧
      (∀ j₁ j₂ : Fin kStops, 0 < τStar j₁ → 0 < τStar j₂ → -xi j₁ = -xi j₂) ∧
      (∀ j : Fin kStops, τStar j = 0 → 0 ≤ 1 + lam * xi j) := by
  obtain ⟨xi, hxi, _, hact, hinact⟩ := clarkeKKT_of_isLocalMinOn_dwellScalarCost seq lam hτ hmin
  have heq : ∀ j : Fin kStops, 0 < τStar j → -xi j = 1 / lam := fun j hj => by
    have h0 := hact j hj
    have hne : lam ≠ 0 := hlam.ne'
    field_simp
    linarith
  refine ⟨xi, hxi, heq, fun j₁ j₂ h₁ h₂ => ?_, hinact⟩
  rw [heq j₁ h₁, heq j₂ h₂]

/-! ## Theorem `thm:dwell-switching`: Exact Dwell Derivative & Adjoint Recursion -/

/-- Exact time derivative `∂_t Φ_j^t(P) = f_j(Φ_j^t(P))` of the hold tissue flow. -/
theorem hasDerivAt_holdFlow_time [MeasurableSpace G] (seq : FixedStopSequence m kStops)
    (j : Fin kStops) (P : EuclideanSpace ℝ (Fin m.n)) (t : ℝ) :
    HasDerivAt (fun s => seq.holdFlow j s P) (seq.holdField j (seq.holdFlow j t P)) t := by
  have hpi : HasDerivAt (fun s i => seq.holdFlow j s P i)
      (fun i => seq.holdField j (seq.holdFlow j t P) i) t := hasDerivAt_pi.mpr fun i => by
    simp only [FixedStopSequence.holdFlow_apply, FixedStopSequence.holdField_apply]
    convert ((((hasDerivAt_id' t).const_mul (-m.rateConst i)).exp).const_mul
      (P i - seq.holdInspired j)).const_add (seq.holdInspired j) using 1
    ring
  have hcomp := (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin m.n => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hpi
  convert hcomp using 1
  · ext s i; rfl
  · ext i; rfl

/-- Exact dwell derivative identity `eq:exact-dwell-derivative` (`thm:dwell-switching`):
`∂R / ∂τ_j = r_j(Y_j) + ⟪∇W_{j+1}(Y_j), f_j(Y_j)⟫` wherever `W_{j+1} = postHoldSuffix seq τ j`
admits a gradient at `Y_j = holdExit seq τ j`. -/
theorem hasDerivAt_dwellRisk_updateDwell [MeasurableSpace G] (seq : FixedStopSequence m kStops)
    (τ : EuclideanSpace ℝ (Fin kStops)) (j : Fin kStops) {gradW : EuclideanSpace ℝ (Fin m.n)}
    (hgradW : HasGradientAt (postHoldSuffix seq τ j) gradW (holdExit seq τ j)) :
    HasDerivAt (fun t => dwellRisk seq (updateDwell τ j t))
      (m.runningPenalty (seq.zStop j) (holdExit seq τ j) +
        ⟪gradW, seq.holdField j (holdExit seq τ j)⟫_ℝ) (τ j) := by
  have hfn : (fun t => dwellRisk seq (updateDwell τ j t)) = fun t =>
      prefixRisk seq τ j + seq.holdRisk j t (holdEntry seq τ j) +
        postHoldSuffix seq τ j (seq.holdFlow j t (holdEntry seq τ j)) :=
    funext fun t => dwellRisk_eq_prefix_add_hold_add_postHold seq τ j t
  rw [hfn]
  have hhold : HasDerivAt (fun t => seq.holdRisk j t (holdEntry seq τ j))
      (m.runningPenalty (seq.zStop j) (holdExit seq τ j)) (τ j) := by
    simpa only [← FixedStopSequence.holdRisk_def, ← holdExit_def] using
      intervalIntegral.integral_hasDerivAt_right
        ((seq.continuous_holdIntegrand j (holdEntry seq τ j)).intervalIntegrable 0 (τ j))
        ((seq.continuous_holdIntegrand j (holdEntry seq τ j)).stronglyMeasurableAtFilter
          volume (𝓝 (τ j)))
        (seq.continuous_holdIntegrand j (holdEntry seq τ j)).continuousAt
  have hflow : HasDerivAt (fun t => seq.holdFlow j t (holdEntry seq τ j))
      (seq.holdField j (holdExit seq τ j)) (τ j) := by
    simpa only [← holdExit_def] using hasDerivAt_holdFlow_time seq j (holdEntry seq τ j) (τ j)
  have hpost : HasDerivAt (fun t => postHoldSuffix seq τ j (seq.holdFlow j t (holdEntry seq τ j)))
      ⟪gradW, seq.holdField j (holdExit seq τ j)⟫_ℝ (τ j) := by
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hgradW.hasFDerivAt.comp_hasDerivAt (τ j) hflow
  simpa only [zero_add] using ((hasDerivAt_const (τ j) (prefixRisk seq τ j)).fun_add hhold).fun_add
    hpost

/-- Exact coordinate derivative of the scalarized objective `dwellScalarCost seq lam` along
dwell coordinate `j`. -/
theorem hasDerivAt_dwellScalarCost_updateDwell [MeasurableSpace G]
    (seq : FixedStopSequence m kStops) (lam : ℝ) (τ : EuclideanSpace ℝ (Fin kStops))
    (j : Fin kStops) {gradW : EuclideanSpace ℝ (Fin m.n)}
    (hgradW : HasGradientAt (postHoldSuffix seq τ j) gradW (holdExit seq τ j)) :
    HasDerivAt (fun t => dwellScalarCost seq lam (updateDwell τ j t))
      (1 + lam * (m.runningPenalty (seq.zStop j) (holdExit seq τ j) +
        ⟪gradW, seq.holdField j (holdExit seq τ j)⟫_ℝ)) (τ j) := by
  have hfn : (fun t => dwellScalarCost seq lam (updateDwell τ j t)) = fun t =>
      (((∑ i : Fin kStops, τ i) - τ j) + t + seq.fixedTransitTime) +
        lam * dwellRisk seq (updateDwell τ j t) := by
    ext t
    rw [dwellScalarCost_def]
    have hsum : ∑ i : Fin kStops, updateDwell τ j t i = ((∑ i : Fin kStops, τ i) - τ j) + t := by
      rw [updateDwell_eq_add]
      simp [PiLp.add_apply, Finset.sum_add_distrib]
      ring
    rw [hsum]
  rw [hfn]
  have hlin : HasDerivAt (fun t => ((∑ i : Fin kStops, τ i) - τ j) + t + seq.fixedTransitTime)
      1 (τ j) :=
    ((hasDerivAt_id' (τ j)).const_add _).add_const _
  exact hlin.fun_add ((hasDerivAt_dwellRisk_updateDwell seq τ j hgradW).const_mul lam)

/-- Active-stop marginal benefit balance `eq:dwell-benefit-balance` (`thm:dwell-switching`): at an
active local minimizer (`0 < τStar j`) of `dwellScalarCost seq lam` (`0 < lam`),
`⟪∇W_{j+1}(Y_j), K(Y_j - q_j 1)⟫ = r_j(Y_j) + 1 / λ`. -/
theorem dwell_benefit_balance_of_isLocalMinOn [MeasurableSpace G]
    (seq : FixedStopSequence m kStops) {lam : ℝ} (hlam : 0 < lam)
    {τStar : EuclideanSpace ℝ (Fin kStops)} (hτ : τStar ∈ ODE.nonnegOrthant (Fin kStops))
    (hmin : IsLocalMinOn (dwellScalarCost seq lam) (ODE.nonnegOrthant (Fin kStops)) τStar)
    (j : Fin kStops) (hpos : 0 < τStar j) {gradW : EuclideanSpace ℝ (Fin m.n)}
    (hgradW : HasGradientAt (postHoldSuffix seq τStar j) gradW (holdExit seq τStar j)) :
    ⟪gradW, WithLp.toLp 2 fun i =>
        m.rateConst i * (holdExit seq τStar j i - seq.holdInspired j)⟫_ℝ =
      m.runningPenalty (seq.zStop j) (holdExit seq τStar j) + 1 / lam := by
  have hloc : IsLocalMin (fun t => dwellScalarCost seq lam (updateDwell τStar j t)) (τStar j) := by
    have htend : Filter.Tendsto (fun t => updateDwell τStar j t) (𝓝 (τStar j))
        (𝓝[ODE.nonnegOrthant (Fin kStops)] τStar) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa only [updateDwell_self] using
          (hasDerivAt_updateDwell τStar j (τStar j)).continuousAt.tendsto
      · filter_upwards [Ioi_mem_nhds hpos] with t (ht : 0 < t) i
        by_cases hij : i = j
        · subst hij; simp [ht.le]
        · simp [hij, hτ i]
    rw [IsLocalMin, IsMinFilter, updateDwell_self]
    exact htend.eventually hmin
  have hderiv0 := hloc.hasDerivAt_eq_zero
    (hasDerivAt_dwellScalarCost_updateDwell seq lam τStar j hgradW)
  have hvec : (WithLp.toLp 2 fun i =>
      m.rateConst i * (holdExit seq τStar j i - seq.holdInspired j)) =
      -seq.holdField j (holdExit seq τStar j) := by
    ext i
    simp only [PiLp.neg_apply, FixedStopSequence.holdField_apply]
    ring
  rw [hvec, inner_neg_right]
  have hne : lam ≠ 0 := hlam.ne'
  field_simp
  linarith

/-- Componentwise nonnegativity `0 ≤ ∇W_{j+1}(y)` (`thm:dwell-switching`) at every differentiability
point `y`, derived from componentwise suffix monotonicity `postHoldSuffix_mono`. -/
theorem postHoldSuffix_grad_nonneg [MeasurableSpace G] [Finite G]
    [MeasurableSingletonClass G] (seq : FixedStopSequence m kStops)
    {τ : EuclideanSpace ℝ (Fin kStops)} (hτ : τ ∈ ODE.nonnegOrthant (Fin kStops))
    (j : Fin kStops) {y gradW : EuclideanSpace ℝ (Fin m.n)}
    (hgrad : HasGradientAt (postHoldSuffix seq τ j) gradW y) (i : Fin m.n) :
    0 ≤ gradW i := by
  classical
  have hray : HasDerivAt (fun t : ℝ => y + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa only [zero_add, one_smul] using (hasDerivAt_const (0 : ℝ) y).fun_add
      ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ)))
  have hf : HasFDerivAt (postHoldSuffix seq τ j)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m.n)) gradW)
      (y + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    simpa only [zero_smul, add_zero] using hgrad.hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ => postHoldSuffix seq τ j
      (y + t • EuclideanSpace.single i (1 : ℝ))) (gradW i) (0 : ℝ) := by
    convert hf.comp_hasDerivAt (0 : ℝ) hray using 1
    · rfl
    · rw [InnerProductSpace.toDual_apply_apply]
      simp [PiLp.inner_apply, EuclideanSpace.single]
  refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div]
  refine div_nonneg (sub_nonneg.mpr (postHoldSuffix_mono seq hτ j fun k => ?_)) ht.le
  by_cases hki : k = i
  · subst hki; simp [ht.le]
  · simp [hki]

/-- Diagonal exponential pullback `v ↦ diag(exp(-k_i * s)) v` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def expDiagMul {n : ℕ} (k : Fin n → ℝ) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => Real.exp (-k i * s) * v i

theorem expDiagMul_def {n : ℕ} (k : Fin n → ℝ) (s : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    expDiagMul k s v = WithLp.toLp 2 fun i => Real.exp (-k i * s) * v i := rfl

@[simp, grind =] theorem expDiagMul_apply {n : ℕ} (k : Fin n → ℝ) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    expDiagMul k s v i = Real.exp (-k i * s) * v i := rfl

private noncomputable def expDiagCLM {n : ℕ} (k : Fin n → ℝ) (s : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin n, Real.exp (-k i * s) •
    ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.single i (1 : ℝ)))

private lemma expDiagCLM_apply {n : ℕ} (k : Fin n → ℝ) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : expDiagCLM k s v = expDiagMul k s v := by
  classical
  ext l
  simp [expDiagCLM, expDiagMul_apply, EuclideanSpace.single, Pi.single_apply]

private lemma inner_expDiagMul {n : ℕ} (k : Fin n → ℝ) (s : ℝ)
    (g v : EuclideanSpace ℝ (Fin n)) : ⟪g, expDiagMul k s v⟫_ℝ = ⟪expDiagMul k s g, v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, expDiagMul_apply]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma hasGradientAt_integral_runningPenalty_affine
    (m : DecompressionModel G) {T : ℝ} (hT : 0 ≤ T) {z : ℝ → ℝ}
    (hz_cont : ContinuousOn z (Set.Icc 0 T)) (hz : ∀ s ∈ Set.Icc 0 T, z s ∈ Set.Icc 0 m.zMax)
    (flow : ℝ → EuclideanSpace ℝ (Fin m.n) → EuclideanSpace ℝ (Fin m.n))
    {x₀ : EuclideanSpace ℝ (Fin m.n)}
    (hflow_diff : ∀ s x, HasFDerivAt (fun P => flow s P) (expDiagCLM m.rateConst s) x)
    (hflow_lip : ∀ s ∈ Set.Icc 0 T, LipschitzWith 1 (flow s))
    (hflow_cont : ContinuousOn (fun s => flow s x₀) (Set.Icc 0 T))
    (hflow_int : ∀ x, IntervalIntegrable (fun s => m.runningPenalty (z s) (flow s x)) volume 0 T)
    {gradR : ℝ → EuclideanSpace ℝ (Fin m.n)}
    (hgradR : ∀ s ∈ Set.Icc 0 T,
      HasGradientAt (fun P => m.runningPenalty (z s) P) (gradR s) (flow s x₀)) :
    HasGradientAt (fun x => ∫ s in (0 : ℝ)..T, m.runningPenalty (z s) (flow s x))
      (∫ s in (0 : ℝ)..T, expDiagMul m.rateConst s (gradR s)) x₀ := by
  let r_ext : ℝ → EuclideanSpace ℝ (Fin m.n) → ℝ := fun z P => m.runningPenalty (max 0 z) P
  have hr_cont : Continuous r_ext.uncurry := m.runningPenalty_continuousOn.comp_continuous
    ((continuous_const.max continuous_fst).prodMk continuous_snd) fun p =>
    ⟨le_max_left 0 p.1, trivial⟩
  obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, hT⟩⟩
    (continuous_norm.comp_continuousOn hflow_cont)
  obtain ⟨K_pen, hK_pen⟩ := lipschitzOnWith_runningPenalty_ball (m := m)
    (0 : EuclideanSpace ℝ (Fin m.n)) (by positivity : 0 ≤ ‖flow s_max x₀‖ + 1)
  let F : EuclideanSpace ℝ (Fin m.n) → ℝ → ℝ := fun x s => m.runningPenalty (z s) (flow s x)
  let F' : ℝ → EuclideanSpace ℝ (Fin m.n) →L[ℝ] ℝ := fun s =>
    (fderiv ℝ (fun P => m.runningPenalty (max 0 (z s)) P) (flow s x₀)).comp
      (expDiagCLM m.rateConst s)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict (Ι 0 T)) :=
    Eventually.of_forall fun x =>
      (intervalIntegrable_iff.mp (hflow_int x)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable F' (volume.restrict (Ι 0 T)) := by
    classical
    have heq : F' = fun s => ∑ i : Fin m.n,
        (Real.exp (-m.rateConst i * s) * fderiv ℝ (r_ext (z s)) (flow s x₀)
          (EuclideanSpace.single i (1 : ℝ))) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m.n))
            (EuclideanSpace.single i (1 : ℝ)) := by
      ext s v
      have hv : expDiagMul m.rateConst s v =
          ∑ i : Fin m.n, (Real.exp (-m.rateConst i * s) * v i) •
            EuclideanSpace.single i (1 : ℝ) := by
        ext l
        simp [expDiagMul_apply, Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
      simp only [F', r_ext, ContinuousLinearMap.comp_apply, expDiagCLM_apply, hv, map_sum,
        map_smul, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, InnerProductSpace.toDual_apply_apply,
        EuclideanSpace.inner_single_left, conj_trivial, one_mul, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    have hsum_meas : AEStronglyMeasurable
        (∑ i : Fin m.n, fun s => (Real.exp (-m.rateConst i * s) * fderiv ℝ (r_ext (z s))
          (flow s x₀) (EuclideanSpace.single i (1 : ℝ))) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m.n))
            (EuclideanSpace.single i (1 : ℝ)))
        (volume.restrict (Ι 0 T)) := by
      refine Finset.aestronglyMeasurable_sum Finset.univ fun i _ => ?_
      have h1 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin m.n) =>
          fderiv ℝ (r_ext p.1) p.2 (EuclideanSpace.single i (1 : ℝ))) :=
        measurable_fderiv_apply_const_with_param ℝ hr_cont (EuclideanSpace.single i (1 : ℝ))
      have h2 : AEMeasurable (fun s => (z s, flow s x₀)) (volume.restrict (Set.Icc 0 T)) :=
        (hz_cont.prodMk hflow_cont).aemeasurable measurableSet_Icc
      have hsub : Ι 0 T ⊆ Set.Icc 0 T := by
        rw [Set.uIoc_of_le hT]; exact Set.Ioc_subset_Icc_self
      have h3 : AEStronglyMeasurable (fun s => Real.exp (-m.rateConst i * s) *
          fderiv ℝ (r_ext (z s)) (flow s x₀) (EuclideanSpace.single i (1 : ℝ)))
          (volume.restrict (Ι 0 T)) :=
        (((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).measurable.aemeasurable).mul
          ((h1.comp_aemeasurable h2).mono_measure
            (Measure.restrict_mono hsub le_rfl))).aestronglyMeasurable
      exact h3.smul_const _
    convert hsum_meas using 1
    ext s v
    simp only [Finset.sum_apply, FunLike.coe_sum]
  have h_lip : ∀ᵐ s ∂volume, s ∈ Ι 0 T →
      LipschitzOnWith (Real.nnabs (K_pen : ℝ)) (fun x => F x s) (Metric.closedBall x₀ 1) := by
    have hnn : Real.nnabs (K_pen : ℝ) = K_pen :=
      (Real.nnabs_of_nonneg K_pen.2).trans Real.toNNReal_coe
    rw [hnn]
    refine Eventually.of_forall fun s hs => ?_
    rw [Set.uIoc_of_le hT] at hs
    have hsm : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2⟩
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hmem : ∀ R ∈ Metric.closedBall x₀ 1,
        flow s R ∈ Metric.closedBall 0 (‖flow s_max x₀‖ + 1) := fun R hR => by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hfl := (hflow_lip s hsm).dist_le_mul R x₀
      simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hfl
      have hR' : ‖R - x₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hR
      have htri := norm_add_le (flow s R - flow s x₀) (flow s x₀)
      rw [sub_add_cancel] at htri
      have hmax : ‖flow s x₀‖ ≤ ‖flow s_max x₀‖ := hs_max hsm
      linarith [htri, hmax]
    have hpen := (hK_pen (z s) (hz s hsm)).dist_le_mul _ (hmem x hx) _ (hmem y hy)
    have hfl := (hflow_lip s hsm).dist_le_mul x y
    simp only [NNReal.coe_one, one_mul] at hfl
    exact hpen.trans (mul_le_mul_of_nonneg_left hfl K_pen.2)
  have h_diff : ∀ᵐ s ∂volume, s ∈ Ι 0 T → HasFDerivAt (fun x => F x s) (F' s) x₀ :=
    Eventually.of_forall fun s hs => by
      rw [Set.uIoc_of_le hT] at hs
      have hsm : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2⟩
      have hmax : max 0 (z s) = z s := max_eq_right (hz s hsm).1
      have hrf : HasFDerivAt (fun P => m.runningPenalty (max 0 (z s)) P)
          (fderiv ℝ (fun P => m.runningPenalty (max 0 (z s)) P) (flow s x₀)) (flow s x₀) := by
        rw [hmax]
        exact (hgradR s hsm).hasFDerivAt.differentiableAt.hasFDerivAt
      have hcomp : HasFDerivAt (fun x => m.runningPenalty (max 0 (z s)) (flow s x))
          (F' s) x₀ := hrf.comp x₀ (hflow_diff s x₀)
      simpa only [F, hmax] using hcomp
  obtain ⟨hF'_int, hF_fderiv⟩ := intervalIntegral.hasFDerivAt_integral_of_dominated_loc_of_lip
    (Metric.closedBall_mem_nhds x₀ zero_lt_one) hF_meas (hflow_int x₀) hF'_meas h_lip
    intervalIntegrable_const h_diff
  have hF'_eq : ∀ s ∈ Ι 0 T,
      F' s = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m.n))
        (expDiagMul m.rateConst s (gradR s)) := fun s hs => by
    rw [Set.uIoc_of_le hT] at hs
    have hsm : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2⟩
    have hmax : max 0 (z s) = z s := max_eq_right (hz s hsm).1
    ext v
    have hfderiv : fderiv ℝ (fun P => m.runningPenalty (z s) P) (flow s x₀) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m.n)) (gradR s) :=
      (hgradR s hsm).hasFDerivAt.fderiv
    simp only [F', ContinuousLinearMap.comp_apply, hmax, hfderiv,
      InnerProductSpace.toDual_apply_apply, expDiagCLM_apply]
    exact inner_expDiagMul m.rateConst s (gradR s) v
  have hvec_int : IntervalIntegrable (fun s => expDiagMul m.rateConst s (gradR s))
      volume 0 T := by
    let sym := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m.n))).symm.toContinuousLinearMap
    have hsym_int : IntervalIntegrable (fun s => sym (F' s)) volume 0 T :=
      intervalIntegrable_iff.mpr (sym.integrable_comp hF'_int.def')
    refine hsym_int.congr fun s hs => ?_
    rw [hF'_eq s hs]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m.n))).symm_apply_apply _
  have hint_eq : (∫ s in (0 : ℝ)..T, F' s) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m.n))
        (∫ s in (0 : ℝ)..T, expDiagMul m.rateConst s (gradR s)) := by
    have h1 : (∫ s in (0 : ℝ)..T, F' s) = ∫ s in (0 : ℝ)..T,
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m.n))
          (expDiagMul m.rateConst s (gradR s)) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall hF'_eq)
    rw [h1]
    exact (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin m.n))).toContinuousLinearMap.intervalIntegral_comp_comm
      hvec_int
  rw [hasGradientAt_iff_hasFDerivAt]
  simpa only [hint_eq] using hF_fderiv

/-- Gradient of `seq.holdRisk j (τ j)` via the exponential adjoint pullback. -/
theorem hasGradientAt_holdRisk_adjoint [MeasurableSpace G] (seq : FixedStopSequence m kStops)
    (j : Fin kStops) {tHold : ℝ} (ht : 0 ≤ tHold) {x : EuclideanSpace ℝ (Fin m.n)}
    {gradR : ℝ → EuclideanSpace ℝ (Fin m.n)}
    (hgradR : ∀ s ∈ Set.Icc 0 tHold,
      HasGradientAt (fun P => m.runningPenalty (seq.zStop j) P) (gradR s) (seq.holdFlow j s x)) :
    HasGradientAt (fun P => seq.holdRisk j tHold P)
      (∫ s in (0 : ℝ)..tHold, expDiagMul m.rateConst s (gradR s)) x := by
  have hfn : (fun P => seq.holdRisk j tHold P) = fun P =>
      ∫ s in (0 : ℝ)..tHold, m.runningPenalty (seq.zStop j) (seq.holdFlow j s P) :=
    funext fun P => seq.holdRisk_def j tHold P
  rw [hfn]
  refine hasGradientAt_integral_runningPenalty_affine m ht continuousOn_const
    (fun _ _ => ⟨seq.hzStop_nonneg j, (seq.hzStop_le_start j).trans m.hzStart.2⟩)
    (seq.holdFlow j) (fun s P => ?_) (fun s hs => ?_) (seq.continuous_holdFlow j x).continuousOn
    (fun P => (seq.continuous_holdIntegrand j P).intervalIntegrable 0 tHold) hgradR
  · have heq : (fun Q => seq.holdFlow j s Q) = fun Q =>
        expDiagCLM m.rateConst s Q +
          WithLp.toLp 2 fun i => seq.holdInspired j * (1 - Real.exp (-m.rateConst i * s)) := by
      ext Q i; simp only [FixedStopSequence.holdFlow_apply, PiLp.add_apply, expDiagCLM_apply,
        expDiagMul_apply]; ring
    rw [heq]
    exact (expDiagCLM m.rateConst s).hasFDerivAt.add_const _
  · refine LipschitzWith.of_dist_le_mul fun P Q => ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [PiLp.sub_apply, FixedStopSequence.holdFlow_apply, add_sub_add_left_eq_sub,
      sub_sub_sub_cancel_right, ← sub_mul, mul_pow]
    refine mul_le_of_le_one_right (sq_nonneg _) ?_
    rw [sq_le_one_iff_abs_le_one, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [m.rateConst_pos i, hs.1]

/-- Backward hold adjoint recursion (`main.tex:939–945`, `thm:dwell-switching`):
`∇W_j(x) = ∫_0^{τ_j} e^{-Ks} ∇r_j(Φ_j^s(x)) ds + e^{-K τ_j} ∇W_{j+1}(Φ_j^{τ_j}(x))`. -/
theorem hasGradientAt_holdEntrySuffixRisk_adjoint [MeasurableSpace G]
    (seq : FixedStopSequence m kStops) {τ : EuclideanSpace ℝ (Fin kStops)}
    (hτ : τ ∈ ODE.nonnegOrthant (Fin kStops)) (j : Fin kStops)
    {x : EuclideanSpace ℝ (Fin m.n)} {gradR : ℝ → EuclideanSpace ℝ (Fin m.n)}
    {gradW : EuclideanSpace ℝ (Fin m.n)}
    (hgradR : ∀ s ∈ Set.Icc 0 (τ j),
      HasGradientAt (fun P => m.runningPenalty (seq.zStop j) P) (gradR s) (seq.holdFlow j s x))
    (hgradW : HasGradientAt (postHoldSuffix seq τ j) gradW (seq.holdFlow j (τ j) x)) :
    HasGradientAt (holdEntrySuffixRisk seq τ j)
      ((∫ s in (0 : ℝ)..τ j, expDiagMul m.rateConst s (gradR s)) +
        expDiagMul m.rateConst (τ j) gradW) x := by
  have hfn : holdEntrySuffixRisk seq τ j = fun P =>
      seq.holdRisk j (τ j) P + postHoldSuffix seq τ j (seq.holdFlow j (τ j) P) :=
    funext fun P => by rw [holdEntrySuffixRisk_def, postHoldSuffix_def]
  rw [hfn]
  have h1 := hasGradientAt_holdRisk_adjoint seq j (hτ j) hgradR
  have hflow : HasFDerivAt (fun P => seq.holdFlow j (τ j) P)
      (expDiagCLM m.rateConst (τ j)) x := by
    have heq : (fun Q => seq.holdFlow j (τ j) Q) = fun Q =>
        expDiagCLM m.rateConst (τ j) Q +
          WithLp.toLp 2 fun i => seq.holdInspired j * (1 - Real.exp (-m.rateConst i * τ j)) := by
      ext Q i; simp only [FixedStopSequence.holdFlow_apply, PiLp.add_apply, expDiagCLM_apply,
        expDiagMul_apply]; ring
    rw [heq]
    exact (expDiagCLM m.rateConst (τ j)).hasFDerivAt.add_const _
  have h2 : HasGradientAt (fun P => postHoldSuffix seq τ j (seq.holdFlow j (τ j) P))
      (expDiagMul m.rateConst (τ j) gradW) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hclm : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m.n))
          (expDiagMul m.rateConst (τ j) gradW) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m.n)) gradW).comp
          (expDiagCLM m.rateConst (τ j)) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
        expDiagCLM_apply]
      exact (inner_expDiagMul m.rateConst (τ j) gradW v).symm
    rw [hclm]
    exact hgradW.hasFDerivAt.comp x hflow
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact h1.hasFDerivAt.add h2.hasFDerivAt

/-- Gradient of `seq.transitRisk r` via the exponential adjoint pullback along transit arc `r`. -/
theorem hasGradientAt_transitRisk_adjoint [MeasurableSpace G] [Finite G]
    [MeasurableSingletonClass G] (seq : FixedStopSequence m kStops) (r : Fin (kStops + 1))
    {x : EuclideanSpace ℝ (Fin m.n)} {gradR : ℝ → EuclideanSpace ℝ (Fin m.n)}
    (hgradR : ∀ s ∈ Set.Icc 0 (seq.transitDur r),
      HasGradientAt (fun P => m.runningPenalty (seq.transitDepth r s) P) (gradR s)
        (seq.transitFlow r s x)) :
    HasGradientAt (seq.transitRisk r)
      (∫ s in (0 : ℝ)..seq.transitDur r, expDiagMul m.rateConst s (gradR s)) x := by
  have hfn : seq.transitRisk r = fun P =>
      ∫ s in (0 : ℝ)..seq.transitDur r, m.runningPenalty (seq.transitDepth r s)
        (seq.transitFlow r s P) :=
    funext fun P => seq.transitRisk_def r P
  rw [hfn]
  have hz_cont : ContinuousOn (seq.transitDepth r) (Set.Icc 0 (seq.transitDur r)) := by
    rw [show seq.transitDepth r = fun s => seq.arcTop r - m.zDotMax * s from
      funext (seq.transitDepth_def r)]
    exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  refine hasGradientAt_integral_runningPenalty_affine m (seq.transitDur_nonneg r) hz_cont
    (fun _ hs => seq.transitDepth_mem_zMax hs) (seq.transitFlow r) (fun s P => ?_)
    (fun _ hs => lipschitzWith_one_transitFlow seq r hs.1) (seq.continuousOn_transitFlow r x)
    (fun P => seq.transitIntegrand_intervalIntegrable r P) hgradR
  have heq : (fun Q => seq.transitFlow r s Q) = fun Q =>
      expDiagCLM m.rateConst s Q + WithLp.toLp 2 fun i =>
        m.rateConst i * ∫ u in (0 : ℝ)..s, Real.exp (-m.rateConst i * (s - u)) *
          seq.transitInput r u := by
    ext Q i
    simp only [FixedStopSequence.transitFlow_apply, tissueCoord_eq, PiLp.add_apply,
      expDiagCLM_apply, expDiagMul_apply]
  rw [heq]
  exact (expDiagCLM m.rateConst s).hasFDerivAt.add_const _

/-- Linear adjoint pullback across fixed ascent arc `r` for `P ↦ seq.transitRisk r P +
Wnext (seq.transitExit r P)` (`thm:dwell-switching`). -/
theorem hasGradientAt_transitStage_adjoint [MeasurableSpace G] [Finite G]
    [MeasurableSingletonClass G] (seq : FixedStopSequence m kStops) (r : Fin (kStops + 1))
    {Wnext : EuclideanSpace ℝ (Fin m.n) → ℝ} {x : EuclideanSpace ℝ (Fin m.n)}
    {gradR : ℝ → EuclideanSpace ℝ (Fin m.n)} {gradNext : EuclideanSpace ℝ (Fin m.n)}
    (hgradR : ∀ s ∈ Set.Icc 0 (seq.transitDur r),
      HasGradientAt (fun P => m.runningPenalty (seq.transitDepth r s) P) (gradR s)
        (seq.transitFlow r s x))
    (hgradNext : HasGradientAt Wnext gradNext (seq.transitExit r x)) :
    HasGradientAt (fun P => seq.transitRisk r P + Wnext (seq.transitExit r P))
      ((∫ s in (0 : ℝ)..seq.transitDur r, expDiagMul m.rateConst s (gradR s)) +
        expDiagMul m.rateConst (seq.transitDur r) gradNext) x := by
  have h1 := hasGradientAt_transitRisk_adjoint seq r hgradR
  have hflow : HasFDerivAt (fun P => seq.transitExit r P)
      (expDiagCLM m.rateConst (seq.transitDur r)) x := by
    have heq : (fun Q => seq.transitExit r Q) = fun Q =>
        expDiagCLM m.rateConst (seq.transitDur r) Q + WithLp.toLp 2 fun i =>
          m.rateConst i * ∫ u in (0 : ℝ)..seq.transitDur r,
            Real.exp (-m.rateConst i * (seq.transitDur r - u)) * seq.transitInput r u := by
      ext Q i
      simp only [FixedStopSequence.transitExit_def, FixedStopSequence.transitFlow_apply,
        tissueCoord_eq, PiLp.add_apply, expDiagCLM_apply, expDiagMul_apply]
    rw [heq]
    exact (expDiagCLM m.rateConst (seq.transitDur r)).hasFDerivAt.add_const _
  have h2 : HasGradientAt (fun P => Wnext (seq.transitExit r P))
      (expDiagMul m.rateConst (seq.transitDur r) gradNext) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hclm : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m.n))
          (expDiagMul m.rateConst (seq.transitDur r) gradNext) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m.n)) gradNext).comp
          (expDiagCLM m.rateConst (seq.transitDur r)) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
        expDiagCLM_apply]
      exact (inner_expDiagMul m.rateConst (seq.transitDur r) gradNext v).symm
    rw [hclm]
    exact hgradNext.hasFDerivAt.comp x hflow
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact h1.hasFDerivAt.add h2.hasFDerivAt

/-- Transit-arc backward adjoint step for `transitSuffixRisk seq τ r` when `r < kStops`. -/
theorem hasGradientAt_transitSuffixRisk_step [MeasurableSpace G] [Finite G]
    [MeasurableSingletonClass G] (seq : FixedStopSequence m kStops)
    (τ : EuclideanSpace ℝ (Fin kStops)) {r : ℕ} (hr : r < kStops)
    {x : EuclideanSpace ℝ (Fin m.n)} {gradR : ℝ → EuclideanSpace ℝ (Fin m.n)}
    {gradHold : EuclideanSpace ℝ (Fin m.n)}
    (hgradR : ∀ s ∈ Set.Icc 0 (seq.transitDur (⟨r, hr⟩ : Fin kStops).castSucc),
      HasGradientAt (fun P => m.runningPenalty (seq.transitDepth (⟨r, hr⟩ : Fin kStops).castSucc s)
        P) (gradR s) (seq.transitFlow (⟨r, hr⟩ : Fin kStops).castSucc s x))
    (hgradHold : HasGradientAt (holdEntrySuffixRisk seq τ ⟨r, hr⟩) gradHold
      (seq.transitExit (⟨r, hr⟩ : Fin kStops).castSucc x)) :
    HasGradientAt (transitSuffixRisk seq τ r)
      ((∫ s in (0 : ℝ)..seq.transitDur (⟨r, hr⟩ : Fin kStops).castSucc,
          expDiagMul m.rateConst s (gradR s)) +
        expDiagMul m.rateConst (seq.transitDur (⟨r, hr⟩ : Fin kStops).castSucc) gradHold) x := by
  have hfn : transitSuffixRisk seq τ r = fun P =>
      seq.transitRisk (⟨r, hr⟩ : Fin kStops).castSucc P +
        holdEntrySuffixRisk seq τ ⟨r, hr⟩ (seq.transitExit (⟨r, hr⟩ : Fin kStops).castSucc P) := by
    ext P
    rw [transitSuffixRisk_lt seq τ hr P, holdEntrySuffixRisk_def]
    dsimp only
    ring
  rw [hfn]
  exact hasGradientAt_transitStage_adjoint seq (⟨r, hr⟩ : Fin kStops).castSucc hgradR hgradHold

/-- Terminal backward-adjoint base case at `r = kStops` (`main.tex:946`, `∇W_{m+1} = ∇Ψ`) under
strict positivity of the terminal tissue tensions so `clampNonneg = id` near the exit state. -/
theorem terminal_adjoint_base [MeasurableSpace G] [Finite G] [MeasurableSingletonClass G]
    (seq : FixedStopSequence m kStops) (τ : EuclideanSpace ℝ (Fin kStops))
    {x : EuclideanSpace ℝ (Fin m.n)} {gradR : ℝ → EuclideanSpace ℝ (Fin m.n)}
    {gradPsi : EuclideanSpace ℝ (Fin m.n)}
    (hgradR : ∀ s ∈ Set.Icc 0 (seq.transitDur ⟨kStops, Nat.lt_succ_self kStops⟩),
      HasGradientAt (fun P => m.runningPenalty
        (seq.transitDepth ⟨kStops, Nat.lt_succ_self kStops⟩ s) P) (gradR s)
        (seq.transitFlow ⟨kStops, Nat.lt_succ_self kStops⟩ s x))
    (hpos : ∀ i, 0 < seq.transitExit ⟨kStops, Nat.lt_succ_self kStops⟩ x i)
    (hgradPsi : HasGradientAt m.psi gradPsi
      (seq.transitExit ⟨kStops, Nat.lt_succ_self kStops⟩ x)) :
    HasGradientAt (transitSuffixRisk seq τ kStops)
      ((∫ s in (0 : ℝ)..seq.transitDur ⟨kStops, Nat.lt_succ_self kStops⟩,
          expDiagMul m.rateConst s (gradR s)) +
        expDiagMul m.rateConst (seq.transitDur ⟨kStops, Nat.lt_succ_self kStops⟩) gradPsi) x := by
  let rFin : Fin (kStops + 1) := ⟨kStops, Nat.lt_succ_self kStops⟩
  have hfn : transitSuffixRisk seq τ kStops = fun P =>
      seq.transitRisk rFin P + m.psi (clampNonneg (seq.transitExit rFin P)) :=
    funext fun P => transitSuffixRisk_eq seq τ P
  have hev : (fun P => m.psi (clampNonneg P)) =ᶠ[𝓝 (seq.transitExit rFin x)] m.psi := by
    have hset : {P : EuclideanSpace ℝ (Fin m.n) | ∀ i, 0 < P i} =
        ⋂ i : Fin m.n, {P : EuclideanSpace ℝ (Fin m.n) | 0 < P i} := by
      ext P; simp
    have hopen : IsOpen {P : EuclideanSpace ℝ (Fin m.n) | ∀ i, 0 < P i} := by
      rw [hset]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    filter_upwards [hopen.mem_nhds hpos] with P hP
    rw [clampNonneg_eq_self fun i => (hP i).le]
  have hpsi_clamp : HasGradientAt (fun P => m.psi (clampNonneg P)) gradPsi
      (seq.transitExit rFin x) := by
    rw [hasGradientAt_iff_hasFDerivAt] at hgradPsi ⊢
    exact hgradPsi.congr_of_eventuallyEq hev
  rw [hfn]
  exact hasGradientAt_transitStage_adjoint seq rFin hgradR hpsi_clamp

/-! ## Corollary `cor:stop-screening`: Inactive Screening & On-Gassing Dominance -/

/-- Positive first-order screening at an inactive candidate stop (`τ j = 0`, `cor:stop-screening`):
a strictly negative coordinate derivative `1 + λ (r_j(X_j) + ⟪∇W_{j+1}(X_j), f_j(X_j)⟫) < 0`
certifies an improving positive dwell `t > 0` inside `ODE.nonnegOrthant`. -/
theorem stop_screening_improving [MeasurableSpace G] (seq : FixedStopSequence m kStops) (lam : ℝ)
    {τ : EuclideanSpace ℝ (Fin kStops)} (hτ : τ ∈ ODE.nonnegOrthant (Fin kStops))
    (j : Fin kStops) (hzero : τ j = 0) {gradW : EuclideanSpace ℝ (Fin m.n)}
    (hgradW : HasGradientAt (postHoldSuffix seq τ j) gradW (holdEntry seq τ j))
    (hneg : 1 + lam * (m.runningPenalty (seq.zStop j) (holdEntry seq τ j) +
      ⟪gradW, seq.holdField j (holdEntry seq τ j)⟫_ℝ) < 0) :
    ∃ t > 0, updateDwell τ j t ∈ ODE.nonnegOrthant (Fin kStops) ∧
      dwellScalarCost seq lam (updateDwell τ j t) < dwellScalarCost seq lam τ := by
  have hexit : holdExit seq τ j = holdEntry seq τ j := by
    rw [holdExit_def, hzero, seq.holdFlow_zero]
  have hderiv := hasDerivAt_dwellScalarCost_updateDwell seq lam τ j (hexit ▸ hgradW)
  rw [hzero, hexit] at hderiv
  have h0_eq : updateDwell τ j 0 = τ := by rw [← hzero, updateDwell_self]
  have htend : Filter.Tendsto
      (fun t => (dwellScalarCost seq lam (updateDwell τ j t) - dwellScalarCost seq lam τ) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 + lam * (m.runningPenalty (seq.zStop j) (holdEntry seq τ j) +
        ⟪gradW, seq.holdField j (holdEntry seq τ j)⟫_ℝ))) := by
    simpa only [h0_eq, zero_add, smul_eq_mul, inv_mul_eq_div] using
      hderiv.tendsto_slope_zero_right
  have hev := htend.eventually (gt_mem_nhds hneg)
  obtain ⟨t, ht_neg, ht_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hlt : dwellScalarCost seq lam (updateDwell τ j t) < dwellScalarCost seq lam τ := by
    rw [div_lt_iff₀ ht_pos, zero_mul, sub_lt_zero] at ht_neg
    exact ht_neg
  refine ⟨t, ht_pos, fun i => ?_, hlt⟩
  by_cases hij : i = j
  · subst hij; simp [ht_pos.le]
  · simp [hij, hτ i]

/-- Necessary inactive-stop screening inequality (`cor:stop-screening`): at any local minimizer
`τStar` of `dwellScalarCost seq lam` over `ODE.nonnegOrthant (Fin kStops)` with `τStar j = 0` where
`postHoldSuffix seq τStar j` admits a gradient at `holdEntry seq τStar j`,
`0 ≤ 1 + λ (r_j(X_j) + ⟪∇W_{j+1}(X_j), f_j(X_j)⟫)`. -/
theorem stop_screening_necessary [MeasurableSpace G] (seq : FixedStopSequence m kStops) (lam : ℝ)
    {τStar : EuclideanSpace ℝ (Fin kStops)} (hτ : τStar ∈ ODE.nonnegOrthant (Fin kStops))
    (hmin : IsLocalMinOn (dwellScalarCost seq lam) (ODE.nonnegOrthant (Fin kStops)) τStar)
    (j : Fin kStops) (hzero : τStar j = 0) {gradW : EuclideanSpace ℝ (Fin m.n)}
    (hgradW : HasGradientAt (postHoldSuffix seq τStar j) gradW (holdEntry seq τStar j)) :
    0 ≤ 1 + lam * (m.runningPenalty (seq.zStop j) (holdEntry seq τStar j) +
      ⟪gradW, seq.holdField j (holdEntry seq τStar j)⟫_ℝ) := by
  have hexit : holdExit seq τStar j = holdEntry seq τStar j := by
    rw [holdExit_def, hzero, seq.holdFlow_zero]
  have hderiv := hasDerivAt_dwellScalarCost_updateDwell seq lam τStar j (hexit ▸ hgradW)
  rw [hzero, hexit] at hderiv
  have hpath : Filter.Tendsto (fun t : ℝ => updateDwell τStar j t) (𝓝[>] 0)
      (𝓝[ODE.nonnegOrthant (Fin kStops)] τStar) := by
    have h1 := tendsto_add_single_nhdsWithin τStar hτ j
    refine h1.congr' (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [updateDwell_eq_add, hzero, sub_zero]
  have h0_eq : updateDwell τStar j 0 = τStar := by rw [← hzero, updateDwell_self]
  have htend : Filter.Tendsto
      (fun t => (dwellScalarCost seq lam (updateDwell τStar j t) -
        dwellScalarCost seq lam τStar) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 + lam * (m.runningPenalty (seq.zStop j) (holdEntry seq τStar j) +
        ⟪gradW, seq.holdField j (holdEntry seq τStar j)⟫_ℝ))) := by
    simpa only [h0_eq, zero_add, smul_eq_mul, inv_mul_eq_div] using
      hderiv.tendsto_slope_zero_right
  refine ge_of_tendsto htend ?_
  · filter_upwards [hpath.eventually hmin, self_mem_nhdsWithin] with t hm (ht : 0 < t)
    exact div_nonneg (sub_nonneg.mpr hm) ht.le

/-- Strict dominance over purely on-gassing holds (`cor:stop-screening`): if `τ ∈ nonnegOrthant`
has `0 < τ j` and `holdEntry seq τ j i ≤ seq.holdInspired j` for every compartment `i`, then
reducing dwell `j` to any `t ∈ [0, τ j)` (in particular `t = 0`) weakly decreases `dwellRisk` and
strictly decreases `dwellScalarCost seq lam` whenever `0 < lam`. -/
theorem purely_ongassing_hold_strictly_dominated [MeasurableSpace G] [Finite G]
    [MeasurableSingletonClass G] (seq : FixedStopSequence m kStops) {lam : ℝ} (hlam : 0 < lam)
    {τ : EuclideanSpace ℝ (Fin kStops)} (hτ : τ ∈ ODE.nonnegOrthant (Fin kStops))
    (j : Fin kStops) (hongas : ∀ i, holdEntry seq τ j i ≤ seq.holdInspired j) {t : ℝ}
    (ht0 : 0 ≤ t) (htlt : t < τ j) :
    updateDwell τ j t ∈ ODE.nonnegOrthant (Fin kStops) ∧
      dwellRisk seq (updateDwell τ j t) ≤ dwellRisk seq τ ∧
      dwellScalarCost seq lam (updateDwell τ j t) < dwellScalarCost seq lam τ := by
  have hflow_le : ∀ i, seq.holdFlow j t (holdEntry seq τ j) i ≤
      seq.holdFlow j (τ j) (holdEntry seq τ j) i := fun i => by
    simp only [FixedStopSequence.holdFlow_apply]
    have hnonpos : holdEntry seq τ j i - seq.holdInspired j ≤ 0 := sub_nonpos.mpr (hongas i)
    have hexp : Real.exp (-m.rateConst i * τ j) ≤ Real.exp (-m.rateConst i * t) :=
      Real.exp_le_exp.mpr (by nlinarith [m.rateConst_pos i])
    nlinarith
  have hhold_le : seq.holdRisk j t (holdEntry seq τ j) ≤
      seq.holdRisk j (τ j) (holdEntry seq τ j) := by
    rw [FixedStopSequence.holdRisk_def, FixedStopSequence.holdRisk_def]
    exact intervalIntegral.integral_mono_interval le_rfl ht0 htlt.le
      (Eventually.of_forall fun _ => m.runningPenalty_nonneg _ _)
      ((seq.continuous_holdIntegrand j (holdEntry seq τ j)).intervalIntegrable 0 (τ j))
  have hrisk : dwellRisk seq (updateDwell τ j t) ≤ dwellRisk seq τ := by
    rw [dwellRisk_eq_prefix_add_hold_add_postHold, ← updateDwell_self τ j,
      dwellRisk_eq_prefix_add_hold_add_postHold, updateDwell_self]
    exact add_le_add (add_le_add le_rfl hhold_le) (postHoldSuffix_mono seq hτ j hflow_le)
  have hcost : dwellScalarCost seq lam (updateDwell τ j t) < dwellScalarCost seq lam τ := by
    rw [dwellScalarCost_def, dwellScalarCost_def]
    have hsum : ∑ i : Fin kStops, updateDwell τ j t i < ∑ i : Fin kStops, τ i := by
      rw [updateDwell_eq_add]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
      have hs : ∑ i : Fin kStops, (t - τ j) * EuclideanSpace.single j (1 : ℝ) i = t - τ j := by
        classical
        simp [EuclideanSpace.single, PiLp.single_apply]
      rw [hs]
      linarith
    nlinarith
  refine ⟨fun i => ?_, hrisk, hcost⟩
  by_cases hij : i = j
  · subst hij; simp [ht0]
  · simp [hij, hτ i]

/-- No local minimizer (hence no global minimizer) of `dwellScalarCost seq lam` (`0 < lam`) over
`ODE.nonnegOrthant (Fin kStops)` has a strictly positive purely on-gassing hold
(`cor:stop-screening`). -/
theorem no_ongassing_hold_of_isLocalMinOn [MeasurableSpace G] [Finite G]
    [MeasurableSingletonClass G] (seq : FixedStopSequence m kStops) {lam : ℝ} (hlam : 0 < lam)
    {τStar : EuclideanSpace ℝ (Fin kStops)} (hτ : τStar ∈ ODE.nonnegOrthant (Fin kStops))
    (hmin : IsLocalMinOn (dwellScalarCost seq lam) (ODE.nonnegOrthant (Fin kStops)) τStar)
    (j : Fin kStops) (hongas : ∀ i, holdEntry seq τStar j i ≤ seq.holdInspired j) :
    τStar j = 0 := by
  by_contra hne
  have hpos : 0 < τStar j := lt_of_le_of_ne (hτ j) (Ne.symm hne)
  have htend : Filter.Tendsto (fun t : ℝ => updateDwell τStar j t) (𝓝[<] (τStar j))
      (𝓝[ODE.nonnegOrthant (Fin kStops)] τStar) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [updateDwell_self] using
        (hasDerivAt_updateDwell τStar j (τStar j)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hpos] with t ht i
      by_cases hij : i = j
      · subst hij; simp [ht.1.le]
      · simp [hij, hτ i]
  have hev := (htend.eventually hmin).and (Ioo_mem_nhdsLT hpos)
  obtain ⟨t, hm, ht0, htlt⟩ := hev.exists
  have hlt := (purely_ongassing_hold_strictly_dominated seq hlam hτ j hongas ht0.le htlt).2.2
  exact not_lt_of_ge hm hlt

end DwellMarginals

end Papers.arxiv_2510_17551
