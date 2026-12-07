module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William De Deyn, Michael Herty, Giovanni
   Samaey, "Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based
   Optimization", arXiv:2511.21466 (v3), https://arxiv.org/abs/2511.21466. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_21466.MeanFieldMap

/-!
# Iterated Mean-Field OT-CBO Variance Decay and Non-Vacuity Witness

This module completes the formalization of Section 5.2 (*The infinite particle model
($N \to \infty$)*) of De Deyn, Herty, and Samaey (`arXiv:2511.21466v3`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Iterated mean-field trajectory `otMeanFieldTrajectory` and Proposition 3
   (`\label{prop:consensus}`)**: propagation of Assumption 2 (a.e. absolute continuity,
   `ae_absolutelyContinuous_otMeanFieldTrajectory`), iterated one-step inequality
   `otMeanFieldMinVariance_trajectory_succ_le`, geometric rate
   `otMeanFieldMinVariance_trajectory_le` ($\mathcal{V}(\rho^k) \le (1 - \Delta t)^{2k}
   \mathcal{V}(\rho^0)$), and consensus convergence `tendsto_otMeanFieldMinVariance_trajectory`.
2. **Intended-domain non-vacuity witness**: an explicit two-component mixture of uniform laws on
   disjoint translated unit cubes in `EuclideanSpace ℝ (Fin (d + 2))` satisfying Assumption 2 with
   strictly positive initial variance and strict one-step variance contraction
   (`nonvacuous_otMeanFieldTrajectory_witness`).

## Main declarations

* `otMeanFieldStep`, `otMeanFieldMinVariance_step_le`, `otMeanFieldTrajectory`,
  `otMeanFieldTrajectory_zero`, `ae_absolutelyContinuous_otMeanFieldTrajectory`,
  `otMeanFieldMinVariance_trajectory_succ_le`, `otMeanFieldMinVariance_trajectory_le`,
  `tendsto_otMeanFieldMinVariance_trajectory`.
* `nonvacuous_otMeanFieldTrajectory_witness`.

## Source correspondence

* `main.tex` (Section 5.2, `\label{limit_N}`, lines 520–601):
  * Iterated pushforward $\rho^{k+1} = (\Psi_{\Delta t})_\# \rho^k$ (line 520):
    `otMeanFieldStep`, `otMeanFieldTrajectory`.
  * Proposition 3 (`\label{prop:consensus}`, lines 553–601):
    `otMeanFieldMinVariance_trajectory_succ_le`, `otMeanFieldMinVariance_trajectory_le`,
    `tendsto_otMeanFieldMinVariance_trajectory`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Papers.arxiv_2511_21466

namespace Papers.arxiv_2511_21466

/-! ### 1. Iterated mean-field trajectory and geometric variance decay (Proposition 3) -/

section TrajectoryAndDecay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- One-step mean-field state transition for `Δt ∈ [0, 1)` preserving a.e. absolute continuity. -/
def otMeanFieldStep (Δt : ℝ) (hΔt : Δt ∈ Set.Ico (0 : ℝ) 1)
    (state : {ρ : WassersteinOverWasserstein E //
      ∀ᵐ (μ : TauCeti.WassersteinSpace 2 E) ∂((ρ : ProbabilityMeasure
        (TauCeti.WassersteinSpace 2 E)) : Measure (TauCeti.WassersteinSpace 2 E)),
        ((μ : ProbabilityMeasure E) : Measure E) ≪ volume}) :
    {ρ : WassersteinOverWasserstein E //
      ∀ᵐ (μ : TauCeti.WassersteinSpace 2 E) ∂((ρ : ProbabilityMeasure
        (TauCeti.WassersteinSpace 2 E)) : Measure (TauCeti.WassersteinSpace 2 E)),
        ((μ : ProbabilityMeasure E) : Measure E) ≪ volume} :=
  let ρ := state.1
  let hρ := state.2
  let μBar := Classical.choose (exists_isMinOn_populationFrechetEnergy ρ)
  let hIcc : Δt ∈ Set.Icc (0 : ℝ) 1 := ⟨hΔt.1, hΔt.2.le⟩
  let Ψ := canonicalOtMeanFieldMap Δt μBar
  let hΨ_meas := aemeasurable_canonicalOtMeanFieldMap_of_ae_ac Δt hIcc μBar ρ hρ
  let hΨ_dist : ∀ᵐ (μ : TauCeti.WassersteinSpace 2 E) ∂((ρ : ProbabilityMeasure
      (TauCeti.WassersteinSpace 2 E)) : Measure (TauCeti.WassersteinSpace 2 E)),
      dist (Ψ μ) μBar = (1 - Δt) * dist μ μBar :=
    Eventually.of_forall fun μ ↦ dist_canonicalOtMeanFieldMap_target Δt hIcc μBar μ
  let hmom := hasFiniteMoment_map_of_ae_dist_eq ρ μBar hIcc hΨ_meas hΨ_dist
  ⟨wowMapOfFiniteMoment ρ Ψ hΨ_meas hmom, by
    rw [wowMapOfFiniteMoment_toMeasure,
      ae_map_iff hΨ_meas (measurableSet_absolutelyContinuous (E := E))]
    exact hρ.mono fun μ hμ ↦ absolutelyContinuous_canonicalOtMeanFieldMap Δt hΔt μBar μ hμ⟩

/-- One-step minimal variance decay along `otMeanFieldStep`. -/
theorem otMeanFieldMinVariance_step_le (Δt : ℝ) (hΔt : Δt ∈ Set.Ioo (0 : ℝ) 1)
    (state : {ρ : WassersteinOverWasserstein E //
      ∀ᵐ (μ : TauCeti.WassersteinSpace 2 E) ∂((ρ : ProbabilityMeasure
        (TauCeti.WassersteinSpace 2 E)) : Measure (TauCeti.WassersteinSpace 2 E)),
        ((μ : ProbabilityMeasure E) : Measure E) ≪ volume}) :
    otMeanFieldMinVariance (otMeanFieldStep Δt ⟨hΔt.1.le, hΔt.2⟩ state).1 ≤
      (1 - Δt) ^ 2 * otMeanFieldMinVariance state.1 := by
  let μBar := Classical.choose (exists_isMinOn_populationFrechetEnergy state.1)
  have hμBar : IsMinOn (populationFrechetEnergy state.1) Set.univ μBar :=
    Classical.choose_spec (exists_isMinOn_populationFrechetEnergy state.1)
  let hIcc : Δt ∈ Set.Icc (0 : ℝ) 1 := ⟨hΔt.1.le, hΔt.2.le⟩
  have hΨ_meas := aemeasurable_canonicalOtMeanFieldMap_of_ae_ac Δt hIcc μBar state.1 state.2
  have hΨ_dist : ∀ᵐ (μ : TauCeti.WassersteinSpace 2 E) ∂((state.1 : ProbabilityMeasure
      (TauCeti.WassersteinSpace 2 E)) : Measure (TauCeti.WassersteinSpace 2 E)),
      dist (canonicalOtMeanFieldMap Δt μBar μ) μBar = (1 - Δt) * dist μ μBar :=
    Eventually.of_forall fun μ ↦ dist_canonicalOtMeanFieldMap_target Δt hIcc μBar μ
  dsimp only [otMeanFieldStep]
  exact otMeanFieldMinVariance_map_le state.1 _ μBar hμBar hΨ_meas
    (wowMapOfFiniteMoment_toMeasure _ _ _ _) hΨ_dist

/-- Full iterated mean-field OT-CBO trajectory `k ↦ ρ^k` in $\mathcal{P}_2(\mathcal{P}_2(E))$
for step size $\Delta t \in (0, 1]$ and initial law $\rho^0$ satisfying Assumption 2. For
$\Delta t < 1$, each step pushes forward by `canonicalOtMeanFieldMap` (preserving Assumption 2 and
barycenter uniqueness); for $\Delta t = 1$, every step $k \ge 1$ collapses to
$\delta_{\bar{\mu}^0}$. -/
def otMeanFieldTrajectory (Δt : ℝ) (hΔt : Δt ∈ Set.Ioc (0 : ℝ) 1)
    (ρ₀ : WassersteinOverWasserstein E)
    (hρ₀ : ∀ᵐ (μ : TauCeti.WassersteinSpace 2 E) ∂((ρ₀ : ProbabilityMeasure
      (TauCeti.WassersteinSpace 2 E)) : Measure (TauCeti.WassersteinSpace 2 E)),
      ((μ : ProbabilityMeasure E) : Measure E) ≪ volume) :
    ℕ → WassersteinOverWasserstein E :=
  if hlt : Δt < 1 then
    fun k ↦ ((otMeanFieldStep Δt ⟨hΔt.1.le, hlt⟩)^[k] ⟨ρ₀, hρ₀⟩).1
  else
    fun k ↦ match k with
      | 0 => ρ₀
      | _ + 1 =>
        MeasureTheory.diracWassersteinLaw 2
          (Classical.choose (exists_isMinOn_populationFrechetEnergy ρ₀))

/-- At `k = 0`, `otMeanFieldTrajectory` equals the initial law `ρ₀`. -/
@[simp]
theorem otMeanFieldTrajectory_zero (Δt : ℝ) (hΔt : Δt ∈ Set.Ioc (0 : ℝ) 1)
    (ρ₀ : WassersteinOverWasserstein E)
    (hρ₀ : ∀ᵐ (μ : TauCeti.WassersteinSpace 2 E) ∂((ρ₀ : ProbabilityMeasure
      (TauCeti.WassersteinSpace 2 E)) : Measure (TauCeti.WassersteinSpace 2 E)),
      ((μ : ProbabilityMeasure E) : Measure E) ≪ volume) :
    otMeanFieldTrajectory Δt hΔt ρ₀ hρ₀ 0 = ρ₀ := by
  unfold otMeanFieldTrajectory
  split_ifs <;> rfl

/-- For `Δt ∈ (0, 1)`, `otMeanFieldTrajectory` preserves a.e. absolute continuity (Assumption 2)
at every iteration `k : ℕ`. -/
theorem ae_absolutelyContinuous_otMeanFieldTrajectory (Δt : ℝ) (hΔt : Δt ∈ Set.Ioc (0 : ℝ) 1)
    (hlt : Δt < 1) (ρ₀ : WassersteinOverWasserstein E)
    (hρ₀ : ∀ᵐ (μ : TauCeti.WassersteinSpace 2 E) ∂((ρ₀ : ProbabilityMeasure
      (TauCeti.WassersteinSpace 2 E)) : Measure (TauCeti.WassersteinSpace 2 E)),
      ((μ : ProbabilityMeasure E) : Measure E) ≪ volume) (k : ℕ) :
    ∀ᵐ (μ : TauCeti.WassersteinSpace 2 E) ∂((otMeanFieldTrajectory Δt hΔt ρ₀ hρ₀ k :
      ProbabilityMeasure (TauCeti.WassersteinSpace 2 E)) :
        Measure (TauCeti.WassersteinSpace 2 E)),
      ((μ : ProbabilityMeasure E) : Measure E) ≪ volume := by
  rw [otMeanFieldTrajectory, dite_eq_left hlt]
  exact ((otMeanFieldStep Δt ⟨hΔt.1.le, hlt⟩)^[k] ⟨ρ₀, hρ₀⟩).2

/-- **Proposition 3 (iterated one-step variance contraction)**: along `otMeanFieldTrajectory`,
$\mathcal{V}(\rho^{k+1}) \le (1 - \Delta t)^2 \mathcal{V}(\rho^k)$ for every `k : ℕ`. -/
theorem otMeanFieldMinVariance_trajectory_succ_le (Δt : ℝ) (hΔt : Δt ∈ Set.Ioc (0 : ℝ) 1)
    (ρ₀ : WassersteinOverWasserstein E)
    (hρ₀ : ∀ᵐ (μ : TauCeti.WassersteinSpace 2 E) ∂((ρ₀ : ProbabilityMeasure
      (TauCeti.WassersteinSpace 2 E)) : Measure (TauCeti.WassersteinSpace 2 E)),
      ((μ : ProbabilityMeasure E) : Measure E) ≪ volume) (k : ℕ) :
    otMeanFieldMinVariance (otMeanFieldTrajectory Δt hΔt ρ₀ hρ₀ (k + 1)) ≤
      (1 - Δt) ^ 2 * otMeanFieldMinVariance (otMeanFieldTrajectory Δt hΔt ρ₀ hρ₀ k) := by
  by_cases hlt : Δt < 1
  · rw [otMeanFieldTrajectory, dite_eq_left hlt]
    change otMeanFieldMinVariance
        (((otMeanFieldStep Δt ⟨hΔt.1.le, hlt⟩)^[k + 1] ⟨ρ₀, hρ₀⟩).1) ≤
      (1 - Δt) ^ 2 *
        otMeanFieldMinVariance (((otMeanFieldStep Δt ⟨hΔt.1.le, hlt⟩)^[k] ⟨ρ₀, hρ₀⟩).1)
    rw [Function.iterate_succ_apply']
    exact otMeanFieldMinVariance_step_le Δt ⟨hΔt.1, hlt⟩
      ((otMeanFieldStep Δt ⟨hΔt.1.le, hlt⟩)^[k] ⟨ρ₀, hρ₀⟩)
  · have h1 : Δt = 1 := le_antisymm hΔt.2 (not_lt.1 hlt)
    rw [otMeanFieldTrajectory, dite_eq_right hlt]
    change otMeanFieldMinVariance
        (MeasureTheory.diracWassersteinLaw 2
          (Classical.choose (exists_isMinOn_populationFrechetEnergy ρ₀))) ≤
      (1 - Δt) ^ 2 * otMeanFieldMinVariance _
    rw [otMeanFieldMinVariance_diracWassersteinLaw, h1]
    norm_num

/-- **Geometric variance decay (`main.tex` line 600)**: for every `k : ℕ`,
$\mathcal{V}(\rho^k) \le (1 - \Delta t)^{2k} \mathcal{V}(\rho^0)$. -/
theorem otMeanFieldMinVariance_trajectory_le (Δt : ℝ) (hΔt : Δt ∈ Set.Ioc (0 : ℝ) 1)
    (ρ₀ : WassersteinOverWasserstein E)
    (hρ₀ : ∀ᵐ (μ : TauCeti.WassersteinSpace 2 E) ∂((ρ₀ : ProbabilityMeasure
      (TauCeti.WassersteinSpace 2 E)) : Measure (TauCeti.WassersteinSpace 2 E)),
      ((μ : ProbabilityMeasure E) : Measure E) ≪ volume) (k : ℕ) :
    otMeanFieldMinVariance (otMeanFieldTrajectory Δt hΔt ρ₀ hρ₀ k) ≤
      (1 - Δt) ^ (2 * k) * otMeanFieldMinVariance ρ₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc otMeanFieldMinVariance (otMeanFieldTrajectory Δt hΔt ρ₀ hρ₀ (k + 1))
        ≤ (1 - Δt) ^ 2 * otMeanFieldMinVariance (otMeanFieldTrajectory Δt hΔt ρ₀ hρ₀ k) :=
          otMeanFieldMinVariance_trajectory_succ_le Δt hΔt ρ₀ hρ₀ k
      _ ≤ (1 - Δt) ^ 2 * ((1 - Δt) ^ (2 * k) * otMeanFieldMinVariance ρ₀) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = (1 - Δt) ^ (2 * (k + 1)) * otMeanFieldMinVariance ρ₀ := by
          rw [← mul_assoc, ← pow_add]
          ring_nf

/-- **Consensus convergence (`main.tex` line 600)**: for every $\Delta t \in (0, 1]$ and initial
law $\rho^0$ satisfying Assumption 2, the mean-field variance converges geometrically to `0`. -/
theorem tendsto_otMeanFieldMinVariance_trajectory (Δt : ℝ) (hΔt : Δt ∈ Set.Ioc (0 : ℝ) 1)
    (ρ₀ : WassersteinOverWasserstein E)
    (hρ₀ : ∀ᵐ (μ : TauCeti.WassersteinSpace 2 E) ∂((ρ₀ : ProbabilityMeasure
      (TauCeti.WassersteinSpace 2 E)) : Measure (TauCeti.WassersteinSpace 2 E)),
      ((μ : ProbabilityMeasure E) : Measure E) ≪ volume) :
    Tendsto (fun k ↦ otMeanFieldMinVariance (otMeanFieldTrajectory Δt hΔt ρ₀ hρ₀ k))
      atTop (𝓝 0) := by
  refine squeeze_zero
    (fun k ↦ otMeanFieldMinVariance_nonneg _)
    (fun k ↦ otMeanFieldMinVariance_trajectory_le Δt hΔt ρ₀ hρ₀ k) ?_
  have hbase_nonneg : 0 ≤ (1 - Δt) ^ 2 := sq_nonneg _
  have hbase_lt : (1 - Δt) ^ 2 < 1 := by nlinarith [hΔt.1, hΔt.2]
  have hpow : Tendsto (fun k : ℕ ↦ ((1 - Δt) ^ 2) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nonneg hbase_lt
  simpa only [pow_mul, zero_mul] using hpow.mul_const (otMeanFieldMinVariance ρ₀)

end TrajectoryAndDecay

/-! ### 2. Intended-domain non-vacuity witness on $\mathbb{R}^{d+2}$ -/

section NonVacuityWitness

/-- **Intended-domain non-vacuity witness**: on `EuclideanSpace ℝ (Fin (d + 2))` for any `d : ℕ`,
there exists a two-component mixture $\rho_0 = \frac{1}{2}\delta_{\mu_0} + \frac{1}{2}\delta_{\mu_1}
\in \mathcal{P}_2(\mathcal{P}_2(\mathbb{R}^{d+2}))$ of uniform laws on the disjoint unit cubes
$[0, 1]^{d+2}$ and $v + [0, 1]^{d+2}$ ($v = 2 e_0$) such that $\rho_0$ satisfies Assumption 2,
has strictly positive minimal variance $0 < \mathcal{V}(\rho_0)$, and for every
$\Delta t \in (0, 1]$ undergoes strict one-step variance contraction along
`otMeanFieldTrajectory`. -/
theorem nonvacuous_otMeanFieldTrajectory_witness (d : ℕ) :
    ∃ (ρ₀ : WassersteinOverWasserstein (EuclideanSpace ℝ (Fin (d + 2))))
      (hρ₀ : ∀ᵐ (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin (d + 2))))
        ∂((ρ₀ : ProbabilityMeasure
          (TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin (d + 2))))) :
            Measure (TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin (d + 2))))),
        ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin (d + 2)))) :
          Measure (EuclideanSpace ℝ (Fin (d + 2)))) ≪ volume),
      0 < otMeanFieldMinVariance ρ₀ ∧
      ∀ {Δt : ℝ} (hΔt : Δt ∈ Set.Ioc (0 : ℝ) 1),
        otMeanFieldMinVariance (otMeanFieldTrajectory Δt hΔt ρ₀ hρ₀ 1) ≤
          (1 - Δt) ^ 2 * otMeanFieldMinVariance ρ₀ ∧
        otMeanFieldMinVariance (otMeanFieldTrajectory Δt hΔt ρ₀ hρ₀ 1) <
          otMeanFieldMinVariance ρ₀ := by
  let E := EuclideanSpace ℝ (Fin (d + 2))
  let v : E := WithLp.toLp 2 (fun i : Fin (d + 2) ↦ if i = 0 then (2 : ℝ) else 0)
  let Q₀ : Set E := {x : E | ∀ i : Fin (d + 2), x i ∈ Set.Icc (0 : ℝ) 1}
  let Q₁ : Set E := (v + ·) '' Q₀
  have hQ₀_eq : Q₀ = (PiLp.homeomorph 2 (fun _ : Fin (d + 2) ↦ ℝ)) ⁻¹'
      Set.univ.pi (fun _ : Fin (d + 2) ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp [Q₀, PiLp.homeomorph, Pi.le_def, forall_and]
  have hQ₀_compact : IsCompact Q₀ := by
    rw [hQ₀_eq]
    exact (PiLp.homeomorph 2 (fun _ : Fin (d + 2) ↦ ℝ)).isCompact_preimage.2
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hQ₀_pos : volume Q₀ ≠ 0 := by
    let c : E := WithLp.toLp 2 (fun _ : Fin (d + 2) ↦ (1 / 2 : ℝ))
    have hball_sub : Metric.ball c (1 / 4 : ℝ) ⊆ Q₀ := fun x hx i ↦ by
      have hi : |x i - c i| ≤ dist x c := by
        simpa only [Real.dist_eq] using PiLp.dist_apply_le x c i
      have hlt : dist x c < 1 / 4 := Metric.mem_ball.1 hx
      have hci : c i = 1 / 2 := rfl
      rw [hci, abs_le] at hi
      exact ⟨by linarith, by linarith⟩
    exact ne_of_gt <|
      (Metric.isOpen_ball.measure_pos volume ⟨c, Metric.mem_ball_self (by norm_num)⟩).trans_le
        (measure_mono hball_sub)
  have hQ₁_compact : IsCompact Q₁ := hQ₀_compact.image (continuous_const.add continuous_id)
  have hQ₁_eq : Q₁ = (fun x : E ↦ (-v) + x) ⁻¹' Q₀ := by
    ext x
    simp only [Q₁, mem_image, mem_preimage]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy,
      fun hx ↦ ⟨(-v) + x, hx, by simp⟩⟩
  have hQ₁_pos : volume Q₁ ≠ 0 := by
    rw [hQ₁_eq, measure_preimage_add]
    exact hQ₀_pos
  have hdisj : Disjoint Q₀ Q₁ := by
    rw [Set.disjoint_left]
    rintro x hx₀ ⟨y, hy₀, rfl⟩
    have hx_le : (v + y) 0 ≤ 1 := (hx₀ 0).2
    have hy_ge : 0 ≤ y 0 := (hy₀ 0).1
    have hv0 : v 0 = 2 := by simp [v]
    have hadd : (v + y) 0 = v 0 + y 0 := rfl
    linarith
  obtain ⟨μ₀, hμ₀_eq, -, hμ₀_ac⟩ := TauCeti.WassersteinSpace.exists_coe_eq_cond (p := 2)
    hQ₀_compact.measurableSet hQ₀_compact.isBounded hQ₀_pos hQ₀_compact.measure_lt_top.ne
  obtain ⟨μ₁, hμ₁_eq, -, hμ₁_ac⟩ := TauCeti.WassersteinSpace.exists_coe_eq_cond (p := 2)
    hQ₁_compact.measurableSet hQ₁_compact.isBounded hQ₁_pos hQ₁_compact.measure_lt_top.ne
  have hμ_ne : μ₀ ≠ μ₁ := by
    intro heq
    have hmeas : ((μ₀ : ProbabilityMeasure E) : Measure E) Q₀ =
        ((μ₁ : ProbabilityMeasure E) : Measure E) Q₀ := by rw [heq]
    rw [hμ₀_eq, hμ₁_eq, cond_apply hQ₀_compact.measurableSet,
      cond_apply hQ₁_compact.measurableSet, inter_self,
      ENNReal.inv_mul_cancel hQ₀_pos hQ₀_compact.measure_lt_top.ne,
      hdisj.symm.inter_eq, measure_empty, mul_zero] at hmeas
    exact one_ne_zero hmeas
  obtain ⟨ρ₀, hρ₀_eq⟩ := TauCeti.WassersteinSpace.exists_coe_eq_smul_add_smul (p := 2)
    ENNReal.inv_two_add_inv_two
    (MeasureTheory.diracWassersteinLaw 2 μ₀) (MeasureTheory.diracWassersteinLaw 2 μ₁)
  rw [MeasureTheory.diracWassersteinLaw_toMeasure,
    MeasureTheory.diracWassersteinLaw_toMeasure] at hρ₀_eq
  have hρ₀_ac : ∀ᵐ (μ : TauCeti.WassersteinSpace 2 E) ∂((ρ₀ : ProbabilityMeasure
      (TauCeti.WassersteinSpace 2 E)) : Measure (TauCeti.WassersteinSpace 2 E)),
      ((μ : ProbabilityMeasure E) : Measure E) ≪ volume := by
    have h0 : ∀ᵐ (μ : TauCeti.WassersteinSpace 2 E) ∂Measure.dirac μ₀,
        ((μ : ProbabilityMeasure E) : Measure E) ≪ volume :=
      (ae_dirac_iff (measurableSet_absolutelyContinuous (E := E))).2 hμ₀_ac
    have h1 : ∀ᵐ (μ : TauCeti.WassersteinSpace 2 E) ∂Measure.dirac μ₁,
        ((μ : ProbabilityMeasure E) : Measure E) ≪ volume :=
      (ae_dirac_iff (measurableSet_absolutelyContinuous (E := E))).2 hμ₁_ac
    rw [hρ₀_eq, ae_add_measure_iff]
    exact ⟨by rw [ae_iff, smul_apply, smul_eq_mul, ae_iff.1 h0, mul_zero],
      by rw [ae_iff, smul_apply, smul_eq_mul, ae_iff.1 h1, mul_zero]⟩
  have hV_pos : 0 < otMeanFieldMinVariance ρ₀ := by
    obtain ⟨μBar, hμBar⟩ := exists_isMinOn_populationFrechetEnergy ρ₀
    rw [otMeanFieldMinVariance_eq_of_isMinOn hμBar, otMeanFieldVariance_def, hρ₀_eq]
    have hcont : Continuous fun μ : TauCeti.WassersteinSpace 2 E ↦ dist μ μBar ^ 2 := by fun_prop
    have hi₀ : Integrable (fun μ : TauCeti.WassersteinSpace 2 E ↦ dist μ μBar ^ 2)
        ((2 : ℝ≥0∞)⁻¹ • Measure.dirac μ₀) :=
      (integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.2 two_ne_zero)
    have hi₁ : Integrable (fun μ : TauCeti.WassersteinSpace 2 E ↦ dist μ μBar ^ 2)
        ((2 : ℝ≥0∞)⁻¹ • Measure.dirac μ₁) :=
      (integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.2 two_ne_zero)
    rw [integral_add_measure hi₀ hi₁, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    have hd : 0 < dist μ₀ μ₁ := dist_pos.2 hμ_ne
    have htri : dist μ₀ μ₁ ≤ dist μ₀ μBar + dist μ₁ μBar := by
      simpa only [dist_comm μ₁ μBar] using dist_triangle μ₀ μBar μ₁
    have hsq : 0 < dist μ₀ μBar ^ 2 + dist μ₁ μBar ^ 2 := by
      nlinarith [sq_nonneg (dist μ₀ μBar - dist μ₁ μBar),
        dist_nonneg (x := μ₀) (y := μBar), dist_nonneg (x := μ₁) (y := μBar)]
    nlinarith
  refine ⟨ρ₀, hρ₀_ac, hV_pos, fun {Δt} hΔt ↦ ?_⟩
  have hle : otMeanFieldMinVariance (otMeanFieldTrajectory Δt hΔt ρ₀ hρ₀_ac 1) ≤
      (1 - Δt) ^ 2 * otMeanFieldMinVariance ρ₀ := by
    simpa only [otMeanFieldTrajectory_zero] using
      otMeanFieldMinVariance_trajectory_succ_le Δt hΔt ρ₀ hρ₀_ac 0
  refine ⟨hle, hle.trans_lt ?_⟩
  have hfac : (1 - Δt) ^ 2 < 1 := by nlinarith [hΔt.1, hΔt.2]
  nlinarith

end NonVacuityWitness

end Papers.arxiv_2511_21466
