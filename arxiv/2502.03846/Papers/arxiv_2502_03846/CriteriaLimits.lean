module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hien Duy Nguyen, Mayetri Gupta, Jacob
   Westerhout, TrungTin Nguyen, "On the large-sample limits of some Bayesian model evaluation
   statistics", arXiv:2502.03846, https://arxiv.org/abs/2502.03846. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Papers.arxiv_2502_03846.PosteriorConsistency
public import Papers.arxiv_2502_03846.WeakConvergence

/-!
# Large-Sample Limits of BPIC, WBIC, Posterior Means, and DIC (`arXiv:2502.03846`)

Formalizes Sections 2.3–2.4 and Appendices A.3–A.4 of `arXiv:2502.03846` under standard Lean
axioms:
- Continuous convergence of empirical average log-likelihoods under `AssumesA1` and `AssumesA2`,
  and the Dirac weak-convergence form (`AssumesA6`) of power-posterior consistency.
- Almost-sure convergence of `bpicStat` and `wbicStat` (`prop2_bpic_convergence`,
  `prop2_wbic_convergence`) and their consistent Dirac-limit specializations
  (`cor1_bpic_delta_convergence`, `cor1_wbic_delta_convergence`).
- Unconditional finite-dimensional norm equivalence on `EuclideanSpace ℝ (Fin pDim)`
  (`exists_norm_equiv_of_seminorm`, `asAUI_norm_iff_of_seminorm`,
  `asAUI_norm_iff_of_linearEquiv`) and almost-sure convergence of posterior means
  (`prop5_mean_convergence_of_seminorm`, `prop5_mean_convergence_of_linearEquiv`,
  `prop5_mean_convergence`) under asymptotic uniform integrability of any norm on `ℝ^p`.
- Almost-sure convergence of `dicStat` (`prop3_dic_convergence_general`,
  `prop3_dic_convergence_consistent`) under `Convex ℝ T ∨ posteriorMean π₀' ∈ interior T` (and
  `Convex ℝ T ∨ θ₀ ∈ interior T` in the consistent regime; see
  `Papers/arxiv_2502_03846/NonconvexErrata.lean` for counterexamples when neither geometric
  hypothesis holds).

## Main declarations

- `Papers.arxiv_2502_03846.asContinuousConverges_avgLogLik`: `AssumesA1` and `AssumesA2` imply
  continuity of `popLogLik` on `T` and almost-sure continuous convergence of `avgLogLik` on `↥T`.
- `Papers.arxiv_2502_03846.prop1_assumesA6_dirac`: `AssumesA1`–`AssumesA4` and `n * β n → ∞`
  yield `AssumesA6` with limit `Measure.dirac ⟨θ₀, hθ₀⟩`.
- `Papers.arxiv_2502_03846.tendsto_integral_avgLogLik_powerPosterior`: almost-sure convergence
  of posterior-integrated empirical average log-likelihoods.
- `Papers.arxiv_2502_03846.prop2_bpic_convergence`,
  `Papers.arxiv_2502_03846.prop2_wbic_convergence`.
- `Papers.arxiv_2502_03846.cor1_bpic_delta_convergence`,
  `Papers.arxiv_2502_03846.cor1_wbic_delta_convergence`.
- `Papers.arxiv_2502_03846.exists_norm_equiv_of_seminorm`,
  `Papers.arxiv_2502_03846.asAUI_norm_iff_of_seminorm`,
  `Papers.arxiv_2502_03846.asAUI_norm_iff_of_linearEquiv`,
  `Papers.arxiv_2502_03846.prop5_mean_convergence_of_seminorm`,
  `Papers.arxiv_2502_03846.prop5_mean_convergence_of_linearEquiv`,
  `Papers.arxiv_2502_03846.prop5_mean_convergence`,
  `Papers.arxiv_2502_03846.tendsto_posteriorMean_of_assumesA6_assumesA7`,
  `Papers.arxiv_2502_03846.tendsto_avgLogLik_posteriorMean`.
- `Papers.arxiv_2502_03846.prop3_dic_convergence_general`,
  `Papers.arxiv_2502_03846.prop3_dic_convergence_consistent`.

## Source correspondence

- `main.tex` (`arXiv:2502.03846`):
  - Section 2.1 (Proposition 1, lines 390–416):
    `prop1_assumesA6_dirac`.
  - Section 2.3 & Appendix A.3:
    `tendsto_integral_avgLogLik_powerPosterior`, `prop2_bpic_convergence`,
    `prop2_wbic_convergence`, `cor1_bpic_delta_convergence`, `cor1_wbic_delta_convergence`.
  - Section 2.4 & Appendix A.4:
    `exists_norm_equiv_of_seminorm`, `asAUI_norm_iff_of_seminorm`,
    `prop5_mean_convergence_of_seminorm`, `prop5_mean_convergence_of_linearEquiv`,
    `prop5_mean_convergence`, `tendsto_posteriorMean_of_assumesA6_assumesA7`,
    `tendsto_avgLogLik_posteriorMean`, `prop3_dic_convergence_general`,
    `prop3_dic_convergence_consistent`.

## Formalization Notes

- In `prop3_dic_convergence_general` (Section 2.4, lines 591–597) and
  `prop3_dic_convergence_consistent` (lines 598–602), evaluating `avgLogLik` and `popLogLik` at the
  posterior means `θ̄_n` and `θ̄_0` requires `θ̄_n ∈ T` (eventually) and `θ̄_0 ∈ T`. We assume
  `Convex ℝ T ∨ posteriorMean π₀' ∈ interior T` in Part 1 and `Convex ℝ T ∨ θ₀ ∈ interior T` in
  Part 2; non-convex counterexamples satisfying all stated assumptions `A1`–`A7` are proved in
  `Papers/arxiv_2502_03846/NonconvexErrata.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped Topology ENNReal NNReal BigOperators

namespace Papers.arxiv_2502_03846

/-! ### 1. Continuous convergence of average log-likelihoods and Dirac consistency bridge -/

section DeterministicLogLik

variable {Ω E : Type*} [MeasurableSpace E] {pDim : ℕ} {T : Set (EuclideanSpace ℝ (Fin pDim))}
  {p : E → EuclideanSpace ℝ (Fin pDim) → ℝ}

/-- Under `AssumesA1 T p`, `θ ↦ avgLogLik p X n ω θ` is continuous on `T` for every `n` and `ω`. -/
theorem continuousOn_avgLogLik_of_assumesA1 (hA1 : AssumesA1 T p) (X : ℕ → Ω → E)
    (n : ℕ) (ω : Ω) :
    ContinuousOn (avgLogLik p X n ω) T := by
  obtain ⟨hcar, hpos⟩ := (assumesA1_iff T p).mp hA1
  have hlog := hcar.log hpos
  rw [show avgLogLik p X n ω =
      fun θ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.log (p (X i ω) θ) from
    funext fun θ ↦ avgLogLik_apply p X n ω θ]
  exact continuousOn_const.mul
    (continuousOn_finsetSum _ fun i _ ↦ hlog.continuousOn_snd (X i ω))

/-- Under `AssumesA1 T p`, the restricted empirical average log-likelihood on `↥T` is continuous
for every `n` and `ω`. -/
theorem continuous_avgLogLik_subtype_of_assumesA1 (hA1 : AssumesA1 T p) (X : ℕ → Ω → E)
    (n : ℕ) (ω : Ω) :
    Continuous (fun θ : ↥T ↦ avgLogLik p X n ω θ) :=
  continuousOn_iff_continuous_domRestrict.mp (continuousOn_avgLogLik_of_assumesA1 hA1 X n ω)

end DeterministicLogLik

section LogLikBridges

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace E]
  {pDim : ℕ} {T : Set (EuclideanSpace ℝ (Fin pDim))}
  {p : E → EuclideanSpace ℝ (Fin pDim) → ℝ} {X : ℕ → Ω → E}

/-- Under `[NeZero P]`, `AssumesA1 T p`, and `AssumesA2 P T p X`, `popLogLik P p (X 0)` is
continuous on `T` and `avgLogLik` continuously converges to `popLogLik` on `↥T` `P`-almost
surely. -/
theorem asContinuousConverges_avgLogLik [NeZero P] (hA1 : AssumesA1 T p)
    (hA2 : AssumesA2 P T p X) :
    ContinuousOn (popLogLik P p (X 0)) T ∧
      AsContinuousConverges P (fun n ω (θ : ↥T) ↦ avgLogLik p X n ω θ)
        (fun θ : ↥T ↦ popLogLik P p (X 0) θ) := by
  have hA2_sub : ∀ᵐ ω ∂P, ∀ K : Set ↥T, IsCompact K →
      TendstoUniformlyOn (fun n (θ : ↥T) ↦ avgLogLik p X n ω θ)
        (fun θ : ↥T ↦ popLogLik P p (X 0) θ) atTop K := by
    filter_upwards [(assumesA2_iff P T p X).mp hA2] with ω hω K hK
    have himg := hω (((↑) : ↥T → EuclideanSpace ℝ (Fin pDim)) '' K)
      (hK.image continuous_subtype_val) (Subtype.coe_image_subset T K)
    rw [Metric.tendstoUniformlyOn_iff] at himg ⊢
    intro ε hε
    filter_upwards [himg ε hε] with n hn θ hθK
    exact hn (θ : EuclideanSpace ℝ (Fin pDim)) ⟨θ, hθK, rfl⟩
  obtain ⟨ω₀, hω₀⟩ := hA2_sub.exists
  have hcont_sub : Continuous (fun θ : ↥T ↦ popLogLik P p (X 0) θ) := by
    rw [continuous_iff_seqContinuous]
    intro θs θ hθs
    have hK : IsCompact (insert θ (range θs)) := hθs.isCompact_insert_range
    have hunif := hω₀ (insert θ (range θs)) hK
    have hcont_on : ContinuousOn (fun τ : ↥T ↦ popLogLik P p (X 0) τ) (insert θ (range θs)) :=
      hunif.continuousOn ((Eventually.of_forall fun n ↦
        (continuous_avgLogLik_subtype_of_assumesA1 hA1 X n ω₀).continuousOn).frequently)
    exact (hcont_on θ (mem_insert θ _)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθs
        (Eventually.of_forall fun k ↦ mem_insert_of_mem _ ⟨k, rfl⟩))
  exact ⟨continuousOn_iff_continuous_domRestrict.mpr hcont_sub,
    asContinuousConverges_of_continuous_of_tendstoUniformlyOn hcont_sub hA2_sub⟩

/-- Power-posterior consistency (`AssumesA1`–`AssumesA4` and `(n : ℝ) * β n → ∞`) implies
almost-sure weak convergence `AssumesA6` to the Dirac measure `Measure.dirac ⟨θ₀, hθ₀⟩`. -/
theorem prop1_assumesA6_dirac [IsProbabilityMeasure P] (hT : IsLocallyClosed T)
    {π₀ : Measure ↥T} [IsFiniteMeasure π₀] {θ₀ : EuclideanSpace ℝ (Fin pDim)} (hθ₀ : θ₀ ∈ T)
    (hπ₀ : ∀ ρ > 0, π₀ (ball ⟨θ₀, hθ₀⟩ ρ) ≠ 0) (hA1 : AssumesA1 T p) (hA2 : AssumesA2 P T p X)
    (hA3 : AssumesA3 P T p (X 0) θ₀) (hA4 : AssumesA4 P T p X θ₀) {β : ℕ → ℝ}
    (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop atTop) :
    AssumesA6 P T π₀ p X β (Measure.dirac ⟨θ₀, hθ₀⟩) := by
  rw [assumesA6_iff]
  exact (asWeaklyConvergent_dirac_iff_tendsto_closedBall
    (isProbabilityMeasure_powerPosterior_ae hθ₀ hπ₀ hA1 hA2 hA3 hA4 hβ)).mpr
    fun ε hε ↦ prop1_consistency_of_power_posterior hT hθ₀ hπ₀ hA1 hA2 hA3 hA4 hβ hε

end LogLikBridges

/-! ### 2. Convergence of BPIC and WBIC (Proposition 2 & Corollary 1) -/

section BPICAndWBIC

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace E] {pDim : ℕ} {T : Set (EuclideanSpace ℝ (Fin pDim))}
  {p : E → EuclideanSpace ℝ (Fin pDim) → ℝ} {X : ℕ → Ω → E}

/-- Almost-sure convergence of posterior-integrated empirical average log-likelihoods under
`AssumesA1`, `AssumesA2`, `AssumesA5`, and `AssumesA6`. -/
theorem tendsto_integral_avgLogLik_powerPosterior (hT : IsLocallyClosed T)
    {π₀ π₀' : Measure ↥T} [IsProbabilityMeasure π₀'] {β : ℕ → ℝ}
    (hA1 : AssumesA1 T p) (hA2 : AssumesA2 P T p X)
    (hA5 : AssumesA5 P T π₀ p X β) (hA6 : AssumesA6 P T π₀ p X β π₀') :
    Integrable (fun θ : ↥T ↦ popLogLik P p (X 0) θ) π₀' ∧
      ∀ᵐ ω ∂P, Tendsto
        (fun n ↦ ∫ θ : ↥T, avgLogLik p X n ω θ
          ∂(powerPosterior π₀ (fun x (θ : ↥T) ↦ p x θ) X β n ω))
        atTop (𝓝 (∫ θ : ↥T, popLogLik P p (X 0) θ ∂π₀')) := by
  have _ : LocallyCompactSpace ↥T := hT.locallyCompactSpace
  have hf_meas : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, AEStronglyMeasurable
      (fun θ : ↥T ↦ avgLogLik p X n ω θ)
      (powerPosterior π₀ (fun x (θ : ↥T) ↦ p x θ) X β n ω) :=
    Eventually.of_forall fun ω ↦ Eventually.of_forall fun n ↦
      (continuous_avgLogLik_subtype_of_assumesA1 hA1 X n ω).measurable.aestronglyMeasurable
  exact thm1_feinberg_powerPosterior hf_meas
    ((assumesA6_iff P T π₀ p X β π₀').mp hA6)
    (asContinuousConverges_avgLogLik hA1 hA2).2
    ((assumesA5_iff P T π₀ p X β).mp hA5)

/-- Almost-sure convergence of `bpicStat` under `AssumesA1`, `AssumesA2`, `AssumesA5`, and
`AssumesA6` at `β = 1`. -/
theorem prop2_bpic_convergence (hT : IsLocallyClosed T)
    {π₀ π₀' : Measure ↥T} [IsProbabilityMeasure π₀']
    (hA1 : AssumesA1 T p) (hA2 : AssumesA2 P T p X)
    (hA5 : AssumesA5 P T π₀ p X (fun _ ↦ 1))
    (hA6 : AssumesA6 P T π₀ p X (fun _ ↦ 1) π₀') :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ bpicStat π₀ p X n ω) atTop
      (𝓝 (-(2 : ℝ) * ∫ θ : ↥T, popLogLik P p (X 0) θ ∂π₀')) := by
  have hpen : Tendsto (fun n : ℕ ↦ 2 * ((pDim : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_const_nhds (x := (pDim : ℝ)).div_atTop tendsto_natCast_atTop_atTop).const_mul 2
  filter_upwards [(tendsto_integral_avgLogLik_powerPosterior hT hA1 hA2 hA5 hA6).2] with ω hω
  simpa [bpicStat_def, add_zero] using (hω.const_mul (-(2 : ℝ))).add hpen

/-- Almost-sure convergence of `wbicStat` under `AssumesA1`, `AssumesA2`, `AssumesA5`, and
`AssumesA6`. -/
theorem prop2_wbic_convergence (hT : IsLocallyClosed T)
    {π₀ π₀' : Measure ↥T} [IsProbabilityMeasure π₀'] {β : ℕ → ℝ}
    (hA1 : AssumesA1 T p) (hA2 : AssumesA2 P T p X)
    (hA5 : AssumesA5 P T π₀ p X β) (hA6 : AssumesA6 P T π₀ p X β π₀') :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ wbicStat π₀ p X β n ω) atTop
      (𝓝 (-(2 : ℝ) * ∫ θ : ↥T, popLogLik P p (X 0) θ ∂π₀')) := by
  filter_upwards [(tendsto_integral_avgLogLik_powerPosterior hT hA1 hA2 hA5 hA6).2] with ω hω
  simpa [wbicStat_def] using hω.const_mul (-(2 : ℝ))

/-- Consistent Dirac-limit specialization for `bpicStat` under `AssumesA1`–`AssumesA5` at `β = 1`.
-/
theorem cor1_bpic_delta_convergence (hT : IsLocallyClosed T)
    {π₀ : Measure ↥T} [IsFiniteMeasure π₀] {θ₀ : EuclideanSpace ℝ (Fin pDim)} (hθ₀ : θ₀ ∈ T)
    (hπ₀ : ∀ ρ > 0, π₀ (ball ⟨θ₀, hθ₀⟩ ρ) ≠ 0)
    (hA1 : AssumesA1 T p) (hA2 : AssumesA2 P T p X)
    (hA3 : AssumesA3 P T p (X 0) θ₀) (hA4 : AssumesA4 P T p X θ₀)
    (hA5 : AssumesA5 P T π₀ p X (fun _ ↦ 1)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ bpicStat π₀ p X n ω) atTop
      (𝓝 (-(2 : ℝ) * popLogLik P p (X 0) θ₀)) := by
  have hβ1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 : ℝ)) atTop atTop := by
    simpa using tendsto_natCast_atTop_atTop
  have hA6 := prop1_assumesA6_dirac hT hθ₀ hπ₀ hA1 hA2 hA3 hA4 hβ1
  simpa [integral_dirac] using prop2_bpic_convergence hT hA1 hA2 hA5 hA6

/-- Consistent Dirac-limit specialization for `wbicStat` under `AssumesA1`–`AssumesA5` and
`(n : ℝ) * β n → ∞`. -/
theorem cor1_wbic_delta_convergence (hT : IsLocallyClosed T)
    {π₀ : Measure ↥T} [IsFiniteMeasure π₀] {θ₀ : EuclideanSpace ℝ (Fin pDim)} (hθ₀ : θ₀ ∈ T)
    (hπ₀ : ∀ ρ > 0, π₀ (ball ⟨θ₀, hθ₀⟩ ρ) ≠ 0)
    (hA1 : AssumesA1 T p) (hA2 : AssumesA2 P T p X)
    (hA3 : AssumesA3 P T p (X 0) θ₀) (hA4 : AssumesA4 P T p X θ₀)
    {β : ℕ → ℝ} (hA5 : AssumesA5 P T π₀ p X β)
    (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ wbicStat π₀ p X β n ω) atTop
      (𝓝 (-(2 : ℝ) * popLogLik P p (X 0) θ₀)) := by
  have hA6 := prop1_assumesA6_dirac hT hθ₀ hπ₀ hA1 hA2 hA3 hA4 hβ
  simpa [integral_dirac] using prop2_wbic_convergence hT hA1 hA2 hA5 hA6

end BPICAndWBIC

/-! ### 3. Convergence of posterior means and DIC (Propositions 5 & 3) -/

section NormInvariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {pDim : ℕ} {T : Set (EuclideanSpace ℝ (Fin pDim))}

private lemma seminorm_finset_sum_le {ι : Type*}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin pDim))) (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin pDim)) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add N (f a) (∑ i ∈ s, f i)).trans (by linarith)

private lemma seminorm_le_sum_basis_mul_norm
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin pDim))) (x : EuclideanSpace ℝ (Fin pDim)) :
    N x ≤ (1 + ∑ i : Fin pDim, N (EuclideanSpace.basisFun (Fin pDim) ℝ i)) * ‖x‖ := by
  let b := EuclideanSpace.basisFun (Fin pDim) ℝ
  have hx : ∑ i : Fin pDim, x i • b i = x := by
    have h := b.sum_repr x
    have hcongr : (∑ i : Fin pDim, b.repr x i • b i) = ∑ i : Fin pDim, x i • b i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [EuclideanSpace.basisFun_repr]
    exact hcongr ▸ h
  calc
    N x = N (∑ i : Fin pDim, x i • b i) := by rw [hx]
    _ ≤ ∑ i : Fin pDim, N (x i • b i) := seminorm_finset_sum_le N Finset.univ fun i ↦ x i • b i
    _ = ∑ i : Fin pDim, |x i| * N (b i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simpa [Real.norm_eq_abs] using map_smul_eq_mul N (x i) (b i)
    _ ≤ ∑ i : Fin pDim, ‖x‖ * N (b i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i) (apply_nonneg N (b i))
    _ = (∑ i : Fin pDim, N (b i)) * ‖x‖ := by
      rw [← Finset.mul_sum, mul_comm]
    _ ≤ (1 + ∑ i : Fin pDim, N (b i)) * ‖x‖ := by
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)

private lemma continuous_seminorm_euclideanSpace
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin pDim))) : Continuous N := by
  let C : ℝ := 1 + ∑ i : Fin pDim, N (EuclideanSpace.basisFun (Fin pDim) ℝ i)
  have hC_pos : 0 < C := by
    have hsum : 0 ≤ ∑ i : Fin pDim, N (EuclideanSpace.basisFun (Fin pDim) ℝ i) :=
      Finset.sum_nonneg fun i _ ↦ apply_nonneg N _
    linarith
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / C, div_pos hε hC_pos, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  calc
    |N y - N x| = ‖N y - N x‖ := (Real.norm_eq_abs _).symm
    _ ≤ N (y - x) := N.norm_sub_map_le_sub y x
    _ ≤ C * ‖y - x‖ := seminorm_le_sum_basis_mul_norm N (y - x)
    _ = C * dist y x := by rw [dist_eq_norm]
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hy hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Finite-dimensional norm equivalence on `EuclideanSpace ℝ (Fin pDim)`: every point-separating
seminorm `N` (i.e., any norm on `ℝ^p`) is bounded both below and above by positive multiples of the
Euclidean `L^2` norm `‖·‖`. -/
theorem exists_norm_equiv_of_seminorm
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin pDim)))
    (hN₀ : ∀ x : EuclideanSpace ℝ (Fin pDim), N x = 0 → x = 0) :
    ∃ c > 0, ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin pDim), c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖ := by
  let C : ℝ := 1 + ∑ i : Fin pDim, N (EuclideanSpace.basisFun (Fin pDim) ℝ i)
  have hC_pos : 0 < C := by
    have hsum : 0 ≤ ∑ i : Fin pDim, N (EuclideanSpace.basisFun (Fin pDim) ℝ i) :=
      Finset.sum_nonneg fun i _ ↦ apply_nonneg N _
    linarith
  rcases Nat.eq_zero_or_pos pDim with rfl | hp
  · refine ⟨1, zero_lt_one, C, hC_pos, fun x ↦ ⟨?_, seminorm_le_sum_basis_mul_norm N x⟩⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0, norm_zero, mul_zero]
    exact apply_nonneg N 0
  · let b := EuclideanSpace.basisFun (Fin pDim) ℝ
    let u₀ : EuclideanSpace ℝ (Fin pDim) := b ⟨0, hp⟩
    have hu₀ : u₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin pDim)) 1 := by
      simp [u₀, b.norm_eq_one]
    obtain ⟨v, hv_mem, hv_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin pDim)) 1).exists_isMinOn ⟨u₀, hu₀⟩
        (continuous_seminorm_euclideanSpace N).continuousOn
    have hv_norm : ‖v‖ = 1 := by simpa using hv_mem
    have hv_ne : v ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hv_norm
      norm_num at hv_norm
    have hc_pos : 0 < N v := lt_of_le_of_ne (apply_nonneg N v)
      (Ne.symm fun h0 ↦ hv_ne (hN₀ v h0))
    refine ⟨N v, hc_pos, C, hC_pos, fun x ↦ ⟨?_, seminorm_le_sum_basis_mul_norm N x⟩⟩
    by_cases hx : x = 0
    · rw [hx, norm_zero, mul_zero]
      exact apply_nonneg N 0
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hunit : ‖x‖⁻¹ • x ∈ sphere (0 : EuclideanSpace ℝ (Fin pDim)) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hnx.ne']
      have hle : N v ≤ N (‖x‖⁻¹ • x) := isMinOn_iff.mp hv_min _ hunit
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx)] at hle
      linarith [(le_inv_mul_iff₀ hnx).mp hle]

private lemma asAUI_norm_of_antilipschitz {Q : ℕ → Ω → Measure ↥T}
    {N : EuclideanSpace ℝ (Fin pDim) → ℝ} {c : ℝ} (hc : 0 < c)
    (hN : ∀ x : EuclideanSpace ℝ (Fin pDim), c * ‖x‖ ≤ |N x|)
    (haui : AsAUI P (fun _ _ (θ : ↥T) ↦ N θ) Q) :
    AsAUI P (fun _ _ (θ : ↥T) ↦ ‖(θ : EuclideanSpace ℝ (Fin pDim))‖) Q := by
  refine asAUI_of_ae_abs_le (haui.const_mul c⁻¹) (Eventually.of_forall fun _ ↦
    Eventually.of_forall fun _ θ ↦ ?_)
  rw [abs_of_nonneg (norm_nonneg _), abs_mul, abs_of_pos (inv_pos.mpr hc)]
  exact (le_inv_mul_iff₀ hc).mpr (hN θ)

/-- Norm-equivalence invariance of `AsAUI` on `EuclideanSpace ℝ (Fin pDim)`: for any norm on `ℝ^p`
(represented as a point-separating `Seminorm ℝ (EuclideanSpace ℝ (Fin pDim))`), `AsAUI` of `N` on
`↥T` is equivalent to `AsAUI` of the Euclidean `L^2` norm `‖·‖`. -/
theorem asAUI_norm_iff_of_seminorm {Q : ℕ → Ω → Measure ↥T}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin pDim)))
    (hN₀ : ∀ x : EuclideanSpace ℝ (Fin pDim), N x = 0 → x = 0) :
    AsAUI P (fun _ _ (θ : ↥T) ↦ N θ) Q ↔
      AsAUI P (fun _ _ (θ : ↥T) ↦ ‖(θ : EuclideanSpace ℝ (Fin pDim))‖) Q := by
  obtain ⟨c, hc, C, hC, hbd⟩ := exists_norm_equiv_of_seminorm N hN₀
  refine ⟨fun h ↦ asAUI_norm_of_antilipschitz hc (fun x ↦ ?_) h, fun h ↦ ?_⟩
  · rw [abs_of_nonneg (apply_nonneg N x)]
    exact (hbd x).1
  · refine asAUI_of_ae_abs_le (h.const_mul C) (Eventually.of_forall fun _ ↦
      Eventually.of_forall fun _ θ ↦ ?_)
    rw [abs_of_nonneg (apply_nonneg N (θ : EuclideanSpace ℝ (Fin pDim))), abs_mul,
      abs_of_pos hC, abs_of_nonneg (norm_nonneg _)]
    exact (hbd θ).2

/-- Norm-equivalence invariance of `AsAUI` across any `ℝ`-linear isomorphism with an arbitrary
normed space `E`. -/
theorem asAUI_norm_iff_of_linearEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : ℕ → Ω → Measure ↥T} (e : EuclideanSpace ℝ (Fin pDim) ≃ₗ[ℝ] E) :
    AsAUI P (fun _ _ (θ : ↥T) ↦ ‖e θ‖) Q ↔
      AsAUI P (fun _ _ (θ : ↥T) ↦ ‖(θ : EuclideanSpace ℝ (Fin pDim))‖) Q := by
  simpa [Seminorm.comp_apply] using
    asAUI_norm_iff_of_seminorm (P := P) (Q := Q) ((normSeminorm ℝ E).comp e.toLinearMap)
      (fun x hx ↦ e.injective <| by
        rw [map_zero]
        exact norm_eq_zero.mp (by simpa [Seminorm.comp_apply] using hx))

end NormInvariance

section PosteriorMeanAndDIC

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {pDim : ℕ} {T : Set (EuclideanSpace ℝ (Fin pDim))}

private lemma continuous_coord_subtype (j : Fin pDim) :
    Continuous (fun θ : ↥T ↦ (θ : EuclideanSpace ℝ (Fin pDim)) j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val

/-- Almost-sure convergence of posterior means on `↥T` under `AsWeaklyConvergent` and `AsAUI` of
the Euclidean `L^2` norm. -/
theorem prop5_mean_convergence (hT : IsLocallyClosed T)
    {Q : ℕ → Ω → Measure ↥T} {Q₀ : Measure ↥T} [IsProbabilityMeasure Q₀]
    (hQ : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, IsProbabilityMeasure (Q n ω))
    (hw : AsWeaklyConvergent P Q Q₀)
    (haui : AsAUI P (fun _ _ (θ : ↥T) ↦ ‖(θ : EuclideanSpace ℝ (Fin pDim))‖) Q) :
    Integrable ((↑) : ↥T → EuclideanSpace ℝ (Fin pDim)) Q₀ ∧
      (∀ᵐ ω ∂P, ∀ᶠ n in atTop, Integrable ((↑) : ↥T → EuclideanSpace ℝ (Fin pDim)) (Q n ω)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ posteriorMean (Q n ω)) atTop (𝓝 (posteriorMean Q₀)) := by
  have _ : LocallyCompactSpace ↥T := hT.locallyCompactSpace
  have hnorm_cont : Continuous (fun θ : ↥T ↦ ‖(θ : EuclideanSpace ℝ (Fin pDim))‖) :=
    continuous_norm.comp continuous_subtype_val
  have hnorm_cc : AsContinuousConverges P
      (fun _ _ (θ : ↥T) ↦ ‖(θ : EuclideanSpace ℝ (Fin pDim))‖)
      (fun θ : ↥T ↦ ‖(θ : EuclideanSpace ℝ (Fin pDim))‖) :=
    (asContinuousConverges_iff _ _ _).mpr <| Eventually.of_forall fun _ ↦
      (continuousConverges_iff _ _).mpr fun θ _ hθs ↦ hnorm_cont.continuousAt.tendsto.comp hθs
  have hnorm_meas : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      AEStronglyMeasurable (fun θ : ↥T ↦ ‖(θ : EuclideanSpace ℝ (Fin pDim))‖) (Q n ω) :=
    Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦
      hnorm_cont.measurable.aestronglyMeasurable
  have hInt₀ : Integrable ((↑) : ↥T → EuclideanSpace ℝ (Fin pDim)) Q₀ :=
    (integrable_norm_iff continuous_subtype_val.measurable.aestronglyMeasurable).mp
      (thm1_feinberg hQ hnorm_meas hw hnorm_cc haui).1
  have hInt_n : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      Integrable ((↑) : ↥T → EuclideanSpace ℝ (Fin pDim)) (Q n ω) := by
    filter_upwards [hQ, (asAUI_iff _ _ _).mp haui] with ω hωQ hωaui
    filter_upwards [eventually_integrable_of_isAUI hωQ
      (Eventually.of_forall fun _ ↦ hnorm_cont.measurable.aestronglyMeasurable) hωaui]
      with n hn
    exact (integrable_norm_iff continuous_subtype_val.measurable.aestronglyMeasurable).mp hn
  have hcoord : ∀ j : Fin pDim, ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ ∫ θ : ↥T, (θ : EuclideanSpace ℝ (Fin pDim)) j ∂(Q n ω)) atTop
        (𝓝 (∫ θ : ↥T, (θ : EuclideanSpace ℝ (Fin pDim)) j ∂Q₀)) := by
    intro j
    have hj_cont : Continuous (fun θ : ↥T ↦ (θ : EuclideanSpace ℝ (Fin pDim)) j) :=
      continuous_coord_subtype j
    have hj_cc : AsContinuousConverges P
        (fun _ _ (θ : ↥T) ↦ (θ : EuclideanSpace ℝ (Fin pDim)) j)
        (fun θ : ↥T ↦ (θ : EuclideanSpace ℝ (Fin pDim)) j) :=
      (asContinuousConverges_iff _ _ _).mpr <| Eventually.of_forall fun _ ↦
        (continuousConverges_iff _ _).mpr fun θ _ hθs ↦ hj_cont.continuousAt.tendsto.comp hθs
    have hj_aui : AsAUI P (fun _ _ (θ : ↥T) ↦ (θ : EuclideanSpace ℝ (Fin pDim)) j) Q :=
      asAUI_of_ae_abs_le haui (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ θ ↦ by
        rw [abs_of_nonneg (norm_nonneg _)]
        exact PiLp.norm_apply_le (θ : EuclideanSpace ℝ (Fin pDim)) j)
    exact (thm1_feinberg hQ (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦
      hj_cont.measurable.aestronglyMeasurable) hw hj_cc hj_aui).2
  refine ⟨hInt₀, hInt_n, ?_⟩
  filter_upwards [hInt_n, ae_all_iff.mpr hcoord] with ω hω_int hω_coord
  let e := EuclideanSpace.equiv (Fin pDim) ℝ
  have hpi : Tendsto (fun n ↦ e (posteriorMean (Q n ω))) atTop (𝓝 (e (posteriorMean Q₀))) := by
    rw [tendsto_pi_nhds]
    intro j
    change Tendsto (fun n ↦ (posteriorMean (Q n ω)) j) atTop (𝓝 ((posteriorMean Q₀) j))
    rw [posteriorMean_apply hInt₀ j]
    exact (hω_coord j).congr' (hω_int.mono fun n hn ↦ (posteriorMean_apply hn j).symm)
  have hback := e.symm.continuous.continuousAt.tendsto.comp hpi
  rw [e.symm_apply_apply] at hback
  exact hback.congr fun _ ↦ e.symm_apply_apply _

/-- Proposition 5 for an arbitrary norm on `ℝ^p`: almost-sure convergence of posterior means on
`↥T` under `AsWeaklyConvergent` and `AsAUI` of any point-separating `Seminorm ℝ` on
`EuclideanSpace ℝ (Fin pDim)` (via unconditional finite-dimensional norm equivalence). -/
theorem prop5_mean_convergence_of_seminorm (hT : IsLocallyClosed T)
    {Q : ℕ → Ω → Measure ↥T} {Q₀ : Measure ↥T} [IsProbabilityMeasure Q₀]
    (hQ : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, IsProbabilityMeasure (Q n ω))
    (hw : AsWeaklyConvergent P Q Q₀)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin pDim)))
    (hN₀ : ∀ x : EuclideanSpace ℝ (Fin pDim), N x = 0 → x = 0)
    (haui : AsAUI P (fun _ _ (θ : ↥T) ↦ N θ) Q) :
    Integrable ((↑) : ↥T → EuclideanSpace ℝ (Fin pDim)) Q₀ ∧
      (∀ᵐ ω ∂P, ∀ᶠ n in atTop, Integrable ((↑) : ↥T → EuclideanSpace ℝ (Fin pDim)) (Q n ω)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ posteriorMean (Q n ω)) atTop (𝓝 (posteriorMean Q₀)) :=
  prop5_mean_convergence hT hQ hw ((asAUI_norm_iff_of_seminorm N hN₀).mp haui)

/-- Proposition 5 for any norm transported to `EuclideanSpace ℝ (Fin pDim)` along an `ℝ`-linear
equivalence `e : EuclideanSpace ℝ (Fin pDim) ≃ₗ[ℝ] E` with an arbitrary normed space `E`. -/
theorem prop5_mean_convergence_of_linearEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hT : IsLocallyClosed T)
    {Q : ℕ → Ω → Measure ↥T} {Q₀ : Measure ↥T} [IsProbabilityMeasure Q₀]
    (hQ : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, IsProbabilityMeasure (Q n ω))
    (hw : AsWeaklyConvergent P Q Q₀)
    (e : EuclideanSpace ℝ (Fin pDim) ≃ₗ[ℝ] E)
    (haui : AsAUI P (fun _ _ (θ : ↥T) ↦ ‖e θ‖) Q) :
    Integrable ((↑) : ↥T → EuclideanSpace ℝ (Fin pDim)) Q₀ ∧
      (∀ᵐ ω ∂P, ∀ᶠ n in atTop, Integrable ((↑) : ↥T → EuclideanSpace ℝ (Fin pDim)) (Q n ω)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ posteriorMean (Q n ω)) atTop (𝓝 (posteriorMean Q₀)) :=
  prop5_mean_convergence hT hQ hw ((asAUI_norm_iff_of_linearEquiv e).mp haui)

/-- Specialization of `prop5_mean_convergence` to the standard posterior (`β = 1`) under
`AssumesA6` and `AssumesA7`. -/
theorem tendsto_posteriorMean_of_assumesA6_assumesA7 {E : Type*} (hT : IsLocallyClosed T)
    {π₀ π₀' : Measure ↥T} [IsProbabilityMeasure π₀']
    {p : E → EuclideanSpace ℝ (Fin pDim) → ℝ} {X : ℕ → Ω → E}
    (hA6 : AssumesA6 P T π₀ p X (fun _ ↦ 1) π₀')
    (hA7 : AssumesA7 P T π₀ p X) :
    Integrable ((↑) : ↥T → EuclideanSpace ℝ (Fin pDim)) π₀' ∧
      (∀ᵐ ω ∂P, ∀ᶠ n in atTop, Integrable ((↑) : ↥T → EuclideanSpace ℝ (Fin pDim))
        (powerPosterior π₀ (fun x (θ : ↥T) ↦ p x θ) X (fun _ ↦ 1) n ω)) ∧
      ∀ᵐ ω ∂P, Tendsto
        (fun n ↦ posteriorMean (powerPosterior π₀ (fun x (θ : ↥T) ↦ p x θ) X (fun _ ↦ 1) n ω))
        atTop (𝓝 (posteriorMean π₀')) :=
  prop5_mean_convergence hT
    (eventually_isProbabilityMeasure_powerPosterior_of_asWeaklyConvergent
      ((assumesA6_iff P T π₀ p X (fun _ ↦ 1) π₀').mp hA6))
    ((assumesA6_iff P T π₀ p X (fun _ ↦ 1) π₀').mp hA6)
    ((assumesA7_iff P T π₀ p X).mp hA7)

/-- Plug-in log-likelihood convergence `2 * avgLogLik p X n ω θ̄_n → 2 * popLogLik P p (X 0) θ̄_0`
whenever `θ̄_n → θ̄_0 ∈ T` and `θ̄_n ∈ T` eventually almost surely. -/
theorem tendsto_avgLogLik_posteriorMean {E : Type*} [MeasurableSpace E]
    {p : E → EuclideanSpace ℝ (Fin pDim) → ℝ} {X : ℕ → Ω → E}
    {θs : ℕ → Ω → EuclideanSpace ℝ (Fin pDim)} {θ_lim : EuclideanSpace ℝ (Fin pDim)}
    (hθ_lim : θ_lim ∈ T)
    (hmem : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, θs n ω ∈ T)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ θs n ω) atTop (𝓝 θ_lim))
    (hA1 : AssumesA1 T p) (hA2 : AssumesA2 P T p X) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ 2 * avgLogLik p X n ω (θs n ω)) atTop
      (𝓝 (2 * popLogLik P p (X 0) θ_lim)) := by
  classical
  let θs_sub : ℕ → Ω → ↥T := fun n ω ↦
    if h : θs n ω ∈ T then ⟨θs n ω, h⟩ else ⟨θ_lim, hθ_lim⟩
  have hθs_sub_tend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ θs_sub n ω) atTop (𝓝 ⟨θ_lim, hθ_lim⟩) := by
    filter_upwards [hmem, htend] with ω hω_mem hω_tend
    rw [Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff]
    refine hω_tend.congr' (hω_mem.mono fun n hn ↦ ?_)
    simp [θs_sub, hn]
  have heval := tendsto_eval_of_asContinuousConverges hθs_sub_tend
    (asContinuousConverges_avgLogLik hA1 hA2).2
  filter_upwards [hmem, heval] with ω hω_mem hω_eval
  refine (hω_eval.const_mul 2).congr' (hω_mem.mono fun n hn ↦ ?_)
  simp [θs_sub, hn]

/-- Almost-sure convergence of `dicStat` to
`-4 ∫_T popLogLik dπ₀' + 2 popLogLik(posteriorMean π₀')` on any locally closed parameter domain
`T ⊆ EuclideanSpace ℝ (Fin pDim)` under `AssumesA1`, `AssumesA2`, and `AssumesA5`–`AssumesA7` at
`β = 1`, provided `Convex ℝ T ∨ posteriorMean π₀' ∈ interior T`. -/
theorem prop3_dic_convergence_general {E : Type*} [MeasurableSpace E]
    (hT : IsLocallyClosed T)
    {π₀ π₀' : Measure ↥T} [IsProbabilityMeasure π₀']
    (hT_geom : Convex ℝ T ∨ posteriorMean π₀' ∈ interior T)
    {p : E → EuclideanSpace ℝ (Fin pDim) → ℝ} {X : ℕ → Ω → E}
    (hA1 : AssumesA1 T p) (hA2 : AssumesA2 P T p X)
    (hA5 : AssumesA5 P T π₀ p X (fun _ ↦ 1))
    (hA6 : AssumesA6 P T π₀ p X (fun _ ↦ 1) π₀')
    (hA7 : AssumesA7 P T π₀ p X) :
    posteriorMean π₀' ∈ T ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ dicStat π₀ p X n ω) atTop
        (𝓝 (-(4 : ℝ) * (∫ θ : ↥T, popLogLik P p (X 0) θ ∂π₀') +
          2 * popLogLik P p (X 0) (posteriorMean π₀'))) := by
  have hprob_n := eventually_isProbabilityMeasure_powerPosterior_of_asWeaklyConvergent
    ((assumesA6_iff P T π₀ p X (fun _ ↦ 1) π₀').mp hA6)
  obtain ⟨hInt₀, hInt_n, hmean_tend⟩ := tendsto_posteriorMean_of_assumesA6_assumesA7 hT hA6 hA7
  have hmem₀ : posteriorMean π₀' ∈ T := by
    rcases hT_geom with hT_conv | hmean_int
    · rw [posteriorMean_def]
      exact integral_subtype_mem hT_conv hInt₀
    · exact interior_subset hmean_int
  have hmem_n : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      posteriorMean (powerPosterior π₀ (fun x (θ : ↥T) ↦ p x θ) X (fun _ ↦ 1) n ω) ∈ T := by
    rcases hT_geom with hT_conv | hmean_int
    · filter_upwards [hprob_n, hInt_n] with ω hω_prob hω_int
      filter_upwards [hω_prob, hω_int] with n hn_prob hn_int
      rw [posteriorMean_def]
      exact integral_subtype_mem hT_conv hn_int
    · filter_upwards [hmean_tend] with ω hω_tend
      exact hω_tend.eventually (mem_interior_iff_mem_nhds.mp hmean_int)
  have hplug := tendsto_avgLogLik_posteriorMean hmem₀ hmem_n hmean_tend hA1 hA2
  have hint_tend := (tendsto_integral_avgLogLik_powerPosterior hT hA1 hA2 hA5 hA6).2
  refine ⟨hmem₀, ?_⟩
  filter_upwards [hint_tend, hplug] with ω h1 h2
  exact ((h1.const_mul (-(4 : ℝ))).add h2).congr fun n ↦ (dicStat_def π₀ p X n ω).symm

/-- Consistent Dirac-limit specialization for `dicStat` under `AssumesA1`–`AssumesA5` and
`AssumesA7` when either `Convex ℝ T` or `θ₀ ∈ interior T`. -/
theorem prop3_dic_convergence_consistent {E : Type*} [MeasurableSpace E]
    (hT : IsLocallyClosed T)
    {θ₀ : EuclideanSpace ℝ (Fin pDim)} (hθ₀ : θ₀ ∈ T)
    (hT_geom : Convex ℝ T ∨ θ₀ ∈ interior T)
    {π₀ : Measure ↥T} [IsFiniteMeasure π₀]
    (hπ₀ : ∀ ρ > 0, π₀ (ball ⟨θ₀, hθ₀⟩ ρ) ≠ 0)
    {p : E → EuclideanSpace ℝ (Fin pDim) → ℝ} {X : ℕ → Ω → E}
    (hA1 : AssumesA1 T p) (hA2 : AssumesA2 P T p X)
    (hA3 : AssumesA3 P T p (X 0) θ₀) (hA4 : AssumesA4 P T p X θ₀)
    (hA5 : AssumesA5 P T π₀ p X (fun _ ↦ 1))
    (hA7 : AssumesA7 P T π₀ p X) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ dicStat π₀ p X n ω) atTop
      (𝓝 (-(2 : ℝ) * popLogLik P p (X 0) θ₀)) := by
  have hβ1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 : ℝ)) atTop atTop := by
    simpa using tendsto_natCast_atTop_atTop
  have hA6 := prop1_assumesA6_dirac hT hθ₀ hπ₀ hA1 hA2 hA3 hA4 hβ1
  have hprob_n := eventually_isProbabilityMeasure_powerPosterior_of_asWeaklyConvergent
    ((assumesA6_iff P T π₀ p X (fun _ ↦ 1) (Measure.dirac ⟨θ₀, hθ₀⟩)).mp hA6)
  obtain ⟨_, hInt_n, hmean_tend⟩ := tendsto_posteriorMean_of_assumesA6_assumesA7 hT hA6 hA7
  have hmean_dirac : posteriorMean (Measure.dirac (⟨θ₀, hθ₀⟩ : ↥T)) = θ₀ := by
    rw [posteriorMean_def, integral_dirac]
  rw [hmean_dirac] at hmean_tend
  have hmem_n : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      posteriorMean (powerPosterior π₀ (fun x (θ : ↥T) ↦ p x θ) X (fun _ ↦ 1) n ω) ∈ T := by
    rcases hT_geom with hT_conv | hθ₀_int
    · filter_upwards [hprob_n, hInt_n] with ω hω_prob hω_int
      filter_upwards [hω_prob, hω_int] with n hn_prob hn_int
      rw [posteriorMean_def]
      exact integral_subtype_mem hT_conv hn_int
    · filter_upwards [hmean_tend] with ω hω_tend
      exact hω_tend.eventually (mem_interior_iff_mem_nhds.mp hθ₀_int)
  have hplug := tendsto_avgLogLik_posteriorMean hθ₀ hmem_n hmean_tend hA1 hA2
  have hint_tend := (tendsto_integral_avgLogLik_powerPosterior hT hA1 hA2 hA5 hA6).2
  filter_upwards [hint_tend, hplug] with ω h1 h2
  have hsum := (h1.const_mul (-(4 : ℝ))).add h2
  rw [integral_dirac] at hsum
  have hlim_eq : -(4 : ℝ) * popLogLik P p (X 0) θ₀ + 2 * popLogLik P p (X 0) θ₀ =
      -(2 : ℝ) * popLogLik P p (X 0) θ₀ := by ring
  rw [hlim_eq] at hsum
  exact hsum.congr fun n ↦ (dicStat_def π₀ p X n ω).symm

end PosteriorMeanAndDIC

end Papers.arxiv_2502_03846
