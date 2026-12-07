module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Piu, Giuseppe Visconti, Gabriella
   Puppo, "Second-order multilane traffic flow models: from the microscopic to the macroscopic
   scale", arXiv:2509.06083 (v2), https://arxiv.org/abs/2509.06083, DOI:
   https://doi.org/10.1051/m2an/2026055. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.TrafficNetwork.ConcaveFlux
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2509_06083.LaneChanging
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Relaxation Limit, Global Equilibria, IMEX-Roe Scheme, and Fundamental Diagrams

Formal singular relaxation limit ($\alpha \to +\infty$), global steady-state equilibria, Roe
upwind fluctuation splitting and semi-implicit IMEX velocity updates, and Greenshields and
three-parameter strictly concave fundamental diagrams from Sections 3.4 and 4 of Matteo Piu,
Giuseppe Visconti, and Gabriella Puppo, *Second-order multilane traffic flow models: from the
microscopic to the macroscopic scale* (`arXiv:2509.06083v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_06083.model2_relaxation_velocity_and_flux_tendsto`,
  `Papers.arxiv_2509_06083.model2_relaxation_limit_pde`,
  `Papers.arxiv_2509_06083.model2_relaxation_limit_pde_witness`,
  `Papers.arxiv_2509_06083.model1_relaxation_velocity_and_flux_tendsto`,
  `Papers.arxiv_2509_06083.model1_relaxation_limit_pde`,
  `Papers.arxiv_2509_06083.model1_relaxation_limit_pde_witness`: singular relaxation limits
  ($\alpha \to +\infty$) for Model 2 and Model 1 with non-degenerate witnesses.
* `Papers.arxiv_2509_06083.greenshieldsVelocity`, `Papers.arxiv_2509_06083.greenshieldsFlux`,
  `Papers.arxiv_2509_06083.isConcaveTrafficFlux_greenshieldsFlux`,
  `Papers.arxiv_2509_06083.threeParamFlux`, `Papers.arxiv_2509_06083.threeParamFluxDeriv`,
  `Papers.arxiv_2509_06083.isConcaveTrafficFlux_threeParamFlux`,
  `Papers.arxiv_2509_06083.existsUnique_criticalDensity_threeParamFlux`,
  `Papers.arxiv_2509_06083.threeParamVelocity`,
  `Papers.arxiv_2509_06083.strictAntiOn_threeParamVelocity`: Greenshields and three-parameter
  fundamental diagrams, `TrafficNetwork.IsConcaveTrafficFlux` instances, unique critical density,
  and strict velocity monotonicity.
* `Papers.arxiv_2509_06083.IsModel1GlobalEquilibrium`,
  `Papers.arxiv_2509_06083.IsModel2GlobalEquilibrium`,
  `Papers.arxiv_2509_06083.stationary_equilibrium_of_conditions_C1_C3`: global equilibria,
  sufficient conditions (C1)-(C3), two-lane witness, and $\alpha = 0$ remark.
* `Papers.arxiv_2509_06083.roeWaveStrengths`, `Papers.arxiv_2509_06083.roePlusFluctuation`,
  `Papers.arxiv_2509_06083.roeMinusFluctuation`, `Papers.arxiv_2509_06083.roeHomogeneousStep`,
  `Papers.arxiv_2509_06083.model1IMEXVelocityUpdate`,
  `Papers.arxiv_2509_06083.model1IMEXStateUpdate`,
  `Papers.arxiv_2509_06083.model2IMEXVelocityUpdate`,
  `Papers.arxiv_2509_06083.model2IMEXStateUpdate`: unique Roe wave-strength projection,
  $A^+ + A^- = A \Delta U$, well-balanced homogeneous step, and IMEX state updates.

## Source correspondence

* Relaxation limit (`arxiv.tex:763-775`); global equilibria (`arxiv.tex:777-818`);
  Greenshields diagram (`arxiv.tex:825-831`); IMEX-Roe scheme
  (`arxiv.tex:837-898`); three-parameter diagram
  (`arxiv.tex:1107-1133`, `arxiv.tex:1253-1261`).
-/

public section

namespace Papers.arxiv_2509_06083

open Filter Matrix Set

/-! ### Quasi-linear PDE residuals and formal relaxation limit ($\alpha \to +\infty$) -/

/-- Quasi-linear continuity residual
$\partial_t \rho_j + v_j \partial_x \rho_j + \rho_j \partial_x v_j - \nu S_j$. -/
noncomputable def quasilinearMassResidual {J : ℕ}
    (prob : (Fin J → ℝ) → (Fin J → ℝ) → Fin J → Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ) (ν : ℝ)
    (ρ v : Fin J → ℝ → ℝ → ℝ) (j : Fin J) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ ρ j s x) t + v j t x * deriv (ρ j t) x + ρ j t x * deriv (v j t) x -
    ν * massSource (prob (fun k ↦ ρ k t x) (fun k ↦ v k t x) j) A (fun k ↦ ρ k t x) j
@[simp, grind =] theorem quasilinearMassResidual_apply {J : ℕ}
    (prob : (Fin J → ℝ) → (Fin J → ℝ) → Fin J → Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ) (ν : ℝ)
    (ρ v : Fin J → ℝ → ℝ → ℝ) (j : Fin J) (t x : ℝ) :
    quasilinearMassResidual prob A ν ρ v j t x =
      deriv (fun s ↦ ρ j s x) t + v j t x * deriv (ρ j t) x + ρ j t x * deriv (v j t) x -
        ν * massSource (prob (fun k ↦ ρ k t x) (fun k ↦ v k t x) j) A
          (fun k ↦ ρ k t x) j := by
  rfl

/-- Quasi-linear velocity balance residual of Model 1. -/
noncomputable def model1QuasilinearVelResidual {J : ℕ}
    (prob : (Fin J → ℝ) → (Fin J → ℝ) → Fin J → Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ) (P' : ℝ → ℝ)
    (V : Fin J → ℝ → ℝ) (α : ℝ) (ρ v : Fin J → ℝ → ℝ → ℝ) (j : Fin J) (t x : ℝ) : ℝ :=
  let pj := prob (fun k ↦ ρ k t x) (fun k ↦ v k t x) j
  deriv (fun s ↦ v j s x) t +
    (v j t x - ρ j t x * P' (ρ j t x) * (1 - convectiveCoupling pj j)) * deriv (v j t) x -
    α * (V j (ρ j t x) - v j t x + relaxationShift pj A V (fun k ↦ ρ k t x) j)
@[simp, grind =] theorem model1QuasilinearVelResidual_apply {J : ℕ}
    (prob : (Fin J → ℝ) → (Fin J → ℝ) → Fin J → Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ) (P' : ℝ → ℝ)
    (V : Fin J → ℝ → ℝ) (α : ℝ) (ρ v : Fin J → ℝ → ℝ → ℝ) (j : Fin J) (t x : ℝ) :
    model1QuasilinearVelResidual prob A P' V α ρ v j t x =
      deriv (fun s ↦ v j s x) t + (v j t x - ρ j t x * P' (ρ j t x) *
        (1 - convectiveCoupling (prob (fun k ↦ ρ k t x) (fun k ↦ v k t x) j) j)) *
        deriv (v j t) x - α * (V j (ρ j t x) - v j t x +
          relaxationShift (prob (fun k ↦ ρ k t x) (fun k ↦ v k t x) j) A V
            (fun k ↦ ρ k t x) j) := by
  rfl

/-- Non-relaxation velocity source
$Q_j / \rho_j - \nu S_j (P'(\rho_j) + (v_j + P(\rho_j)) / \rho_j)$ in Model 2. -/
noncomputable def model2NonRelaxVelSource {J : ℕ}
    (prob : (Fin J → ℝ) → (Fin J → ℝ) → Fin J → Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ)
    (P P' : ℝ → ℝ) (ν : ℝ) (ρ v : Fin J → ℝ) (j : Fin J) : ℝ :=
  momentumSource (prob ρ v j) A P ρ v j / ρ j -
    ν * massSource (prob ρ v j) A ρ j * (P' (ρ j) + (v j + P (ρ j)) / ρ j)
@[simp, grind =] theorem model2NonRelaxVelSource_apply {J : ℕ}
    (prob : (Fin J → ℝ) → (Fin J → ℝ) → Fin J → Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ)
    (P P' : ℝ → ℝ) (ν : ℝ) (ρ v : Fin J → ℝ) (j : Fin J) :
    model2NonRelaxVelSource prob A P P' ν ρ v j =
      momentumSource (prob ρ v j) A P ρ v j / ρ j -
        ν * massSource (prob ρ v j) A ρ j * (P' (ρ j) + (v j + P (ρ j)) / ρ j) := by
  rfl

/-- Quasi-linear velocity balance residual of Model 2. -/
noncomputable def model2QuasilinearVelResidual {J : ℕ}
    (prob : (Fin J → ℝ) → (Fin J → ℝ) → Fin J → Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ)
    (P P' : ℝ → ℝ) (V : Fin J → ℝ → ℝ) (α ν : ℝ)
    (ρ v : Fin J → ℝ → ℝ → ℝ) (j : Fin J) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ v j s x) t + (v j t x - ρ j t x * P' (ρ j t x)) * deriv (v j t) x -
    (α * (V j (ρ j t x) - v j t x) +
      model2NonRelaxVelSource prob A P P' ν (fun k ↦ ρ k t x) (fun k ↦ v k t x) j)
@[simp, grind =] theorem model2QuasilinearVelResidual_apply {J : ℕ}
    (prob : (Fin J → ℝ) → (Fin J → ℝ) → Fin J → Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ)
    (P P' : ℝ → ℝ) (V : Fin J → ℝ → ℝ) (α ν : ℝ)
    (ρ v : Fin J → ℝ → ℝ → ℝ) (j : Fin J) (t x : ℝ) :
    model2QuasilinearVelResidual prob A P P' V α ν ρ v j t x =
      deriv (fun s ↦ v j s x) t + (v j t x - ρ j t x * P' (ρ j t x)) * deriv (v j t) x -
        (α * (V j (ρ j t x) - v j t x) +
          model2NonRelaxVelSource prob A P P' ν (fun k ↦ ρ k t x) (fun k ↦ v k t x) j) := by
  rfl

private theorem tendsto_zero_of_isBoundedUnder_div_atTop {f : ℝ → ℝ}
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun α ↦ |f α|)) :
    Tendsto (fun α ↦ f α / α) atTop (nhds 0) := by
  rcases hbdd with ⟨M, hM⟩; rw [eventually_map] at hM
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (g := fun α : ℝ ↦ max M 0 * α⁻¹)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
  · filter_upwards [hM, eventually_gt_atTop (0 : ℝ)] with α hαM hα0
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hα0, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (le_trans hαM (le_max_left M 0)) (inv_nonneg.mpr hα0.le)
  · simpa using (tendsto_const_nhds (x := max M 0)).mul tendsto_inv_atTop_zero

private theorem tendsto_deriv_mul_of_tendstoUniformlyOn {x δ : ℝ} (hδ : 0 < δ)
    {ρ v : ℝ → ℝ → ℝ} {ρLim vLim : ℝ → ℝ}
    (hρ_x : Tendsto (fun α ↦ ρ α x) atTop (nhds (ρLim x)))
    (hρ_diff : ∀ α > 0, DifferentiableAt ℝ (ρ α) x)
    (hρLim_diff : DifferentiableAt ℝ ρLim x)
    (hρ_dx : Tendsto (fun α ↦ deriv (ρ α) x) atTop (nhds (deriv ρLim x)))
    (hv_lim : ∀ y ∈ Metric.ball x δ, Tendsto (fun α ↦ v α y) atTop (nhds (vLim y)))
    (hv_diff : ∀ α > 0, ∀ y ∈ Metric.ball x δ, DifferentiableAt ℝ (v α) y)
    (hv_dx_unif : ∃ w : ℝ → ℝ, TendstoUniformlyOn (fun α y ↦ deriv (v α) y) w atTop
      (Metric.ball x δ)) :
    Tendsto (fun α ↦ deriv (fun y ↦ ρ α y * v α y) x) atTop
      (nhds (deriv (fun y ↦ ρLim y * vLim y) x)) := by
  rcases hv_dx_unif with ⟨w, hw⟩; have hx_ball : x ∈ Metric.ball x δ := Metric.mem_ball_self hδ
  have hw_deriv : HasDerivAt vLim (w x) x := hasDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hw
    ((eventually_gt_atTop (0 : ℝ)).mono fun α hα y hy ↦ (hv_diff α hα y hy).hasDerivAt)
    hv_lim hx_ball
  have hv_dx : Tendsto (fun α ↦ deriv (v α) x) atTop (nhds (w x)) := hw.tendsto_at hx_ball
  have hlim_deriv : deriv (fun y ↦ ρLim y * vLim y) x =
      deriv ρLim x * vLim x + ρLim x * w x := (hρLim_diff.hasDerivAt.mul hw_deriv).deriv
  rw [hlim_deriv]
  refine ((hρ_dx.mul (hv_lim x hx_ball)).add (hρ_x.mul hv_dx)).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun α hα ↦ ?_)
  exact ((hρ_diff α hα).hasDerivAt.mul (hv_diff α hα x hx_ball).hasDerivAt).deriv.symm

/-- Singular relaxation limit ($\alpha \to +\infty$) for Model 2: when material acceleration minus
non-relaxation terms remains bounded and $\rho(\alpha) \to \rho_0$, $V(\alpha) \to V_0$, we have
$v(\alpha) \to V_0$ and $\rho(\alpha) \, v(\alpha) \to \rho_0 \, V_0$. -/
theorem model2_relaxation_velocity_and_flux_tendsto {ρ0 V0 : ℝ}
    {ρ P'ρ Vρ v dtv dxv sourceNoAlpha : ℝ → ℝ}
    (hvel : ∀ α : ℝ, 0 < α →
      dtv α + (v α - ρ α * P'ρ α) * dxv α = α * (Vρ α - v α) + sourceNoAlpha α)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun α ↦ |dtv α + (v α - ρ α * P'ρ α) * dxv α - sourceNoAlpha α|))
    (hρ : Tendsto ρ atTop (nhds ρ0)) (hV : Tendsto Vρ atTop (nhds V0)) :
    Tendsto v atTop (nhds V0) ∧ Tendsto (fun α ↦ ρ α * v α) atTop (nhds (ρ0 * V0)) := by
  have hdiff_zero : Tendsto (fun α ↦ Vρ α - v α) atTop (nhds 0) :=
    (tendsto_zero_of_isBoundedUnder_div_atTop hbdd).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun α hα ↦ by
        rw [show dtv α + (v α - ρ α * P'ρ α) * dxv α - sourceNoAlpha α = α * (Vρ α - v α) from
          by linarith [hvel α hα], mul_div_cancel_left₀ _ hα.ne'])
  have hv : Tendsto v atTop (nhds V0) := by simpa using hV.sub hdiff_zero
  exact ⟨hv, hρ.mul hv⟩

/-- Formal PDE relaxation limit of Model 2 as $\alpha \to +\infty$, deriving convergence of the
spatial flux derivative via uniform spatial derivative convergence on `Metric.ball x δ` and
reducing the continuity equation to
$\partial_t \rho_j + \partial_x (\rho_j V_j(\rho_j)) = \nu S_j$. -/
theorem model2_relaxation_limit_pde {J : ℕ}
    {prob : (Fin J → ℝ) → (Fin J → ℝ) → Fin J → Fin J → Fin J → ℝ}
    {A : ℝ → ℝ → ℝ} {P P' : ℝ → ℝ} {V : Fin J → ℝ → ℝ} {ν : ℝ}
    {ρ v : ℝ → Fin J → ℝ → ℝ → ℝ} {ρLim : Fin J → ℝ → ℝ → ℝ}
    {j : Fin J} {t x δ SLim : ℝ} (hδ : 0 < δ)
    (hvel : ∀ α : ℝ, 0 < α → ∀ y ∈ Metric.ball x δ,
      model2QuasilinearVelResidual prob A P P' V α ν (ρ α) (v α) j t y = 0)
    (hbdd : ∀ y ∈ Metric.ball x δ, IsBoundedUnder (· ≤ ·) atTop (fun α ↦
      |deriv (fun s ↦ v α j s y) t +
        (v α j t y - ρ α j t y * P' (ρ α j t y)) * deriv (v α j t) y -
        model2NonRelaxVelSource prob A P P' ν (fun k ↦ ρ α k t y) (fun k ↦ v α k t y) j|))
    (hρ : ∀ y ∈ Metric.ball x δ, Tendsto (fun α ↦ ρ α j t y) atTop (nhds (ρLim j t y)))
    (hVcont : ∀ y ∈ Metric.ball x δ, ContinuousAt (V j) (ρLim j t y))
    (hρ_diff : ∀ α > 0, DifferentiableAt ℝ (ρ α j t) x)
    (hρLim_diff : DifferentiableAt ℝ (ρLim j t) x)
    (hρ_dt : Tendsto (fun α ↦ deriv (fun s ↦ ρ α j s x) t) atTop
      (nhds (deriv (fun s ↦ ρLim j s x) t)))
    (hρ_dx : Tendsto (fun α ↦ deriv (ρ α j t) x) atTop (nhds (deriv (ρLim j t) x)))
    (hv_diff : ∀ α > 0, ∀ y ∈ Metric.ball x δ, DifferentiableAt ℝ (v α j t) y)
    (hv_dx_unif : ∃ w : ℝ → ℝ,
      TendstoUniformlyOn (fun α y ↦ deriv (v α j t) y) w atTop (Metric.ball x δ))
    (hmass : ∀ α : ℝ, 0 < α →
      deriv (fun s ↦ ρ α j s x) t + deriv (fun y ↦ ρ α j t y * v α j t y) x =
        ν * massSource (prob (fun k ↦ ρ α k t x) (fun k ↦ v α k t x) j) A
          (fun k ↦ ρ α k t x) j)
    (hS : Tendsto (fun α ↦ massSource (prob (fun k ↦ ρ α k t x) (fun k ↦ v α k t x) j) A
      (fun k ↦ ρ α k t x) j) atTop (nhds SLim)) :
    Tendsto (fun α ↦ v α j t x) atTop (nhds (V j (ρLim j t x))) ∧
      Tendsto (fun α ↦ ρ α j t x * v α j t x) atTop (nhds (ρLim j t x * V j (ρLim j t x))) ∧
      deriv (fun s ↦ ρLim j s x) t + deriv (fun y ↦ ρLim j t y * V j (ρLim j t y)) x =
        ν * SLim := by
  have hx_ball : x ∈ Metric.ball x δ := Metric.mem_ball_self hδ
  have hlim : ∀ y ∈ Metric.ball x δ, Tendsto (fun α ↦ v α j t y) atTop (nhds (V j (ρLim j t y))) ∧
      Tendsto (fun α ↦ ρ α j t y * v α j t y) atTop (nhds (ρLim j t y * V j (ρLim j t y))) :=
    fun y hy ↦ model2_relaxation_velocity_and_flux_tendsto (fun α hα ↦ sub_eq_zero.mp
      (by simpa [model2QuasilinearVelResidual_apply] using hvel α hα y hy)) (hbdd y hy) (hρ y hy)
      ((hVcont y hy).tendsto.comp (hρ y hy))
  have hfluxDx := tendsto_deriv_mul_of_tendstoUniformlyOn hδ (hρ x hx_ball) hρ_diff hρLim_diff
    hρ_dx (fun y hy ↦ (hlim y hy).1) hv_diff hv_dx_unif
  have hrhs := (tendsto_const_nhds.mul hS).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun α hα ↦ (hmass α hα).symm)
  exact ⟨(hlim x hx_ball).1, (hlim x hx_ball).2, tendsto_nhds_unique (hρ_dt.add hfluxDx) hrhs⟩

private theorem hasDerivAt_affine_line (a b x : ℝ) : HasDerivAt (fun y : ℝ ↦ a + b * y) b x :=
  (((hasDerivAt_id x).const_mul b).const_add a).congr_deriv (by ring)

private theorem hasDerivAt_eq_affine {f : ℝ → ℝ} (a b x : ℝ) (h : ∀ z, f z = a + b * z) :
    HasDerivAt f b x :=
  (hasDerivAt_affine_line a b x).congr_of_eventuallyEq (Eventually.of_forall h)

/-- Vanishing of `laneEventProb` when no adjacent pair satisfies both incentive and safety. -/
theorem laneEventProb_eq_zero_of_inactive {J : ℕ} (g : ℝ → ℝ) (η μ : ℝ) {ρ v : Fin J → ℝ}
    (hNoLC : ∀ h : Fin J, ∀ k ∈ interactingLanes h, ¬ ((1 + η) * v h < v k ∧ ρ k < μ))
    (j h k : Fin J) : laneEventProb g η μ ρ v j h k = 0 := by
  have hraw (a b : Fin J) : rawLaneChangeProb g η μ ρ v a b = 0 := by
    rw [rawLaneChangeProb_apply]; split_ifs with hab
    · rw [laneChangeIndicator_eq_ite]; simp [hNoLC a b hab]
    · rfl
  have hOL : rawOutLeft g η μ ρ v j = 0 := by
    rw [rawOutLeft_apply]; split_ifs <;> [exact hraw _ _; rfl]
  have hOR : rawOutRight g η μ ρ v j = 0 := by
    rw [rawOutRight_apply]; split_ifs <;> [exact hraw _ _; rfl]
  have hIR : rawInRight g η μ ρ v j = 0 := by
    rw [rawInRight_apply]; split_ifs <;> [exact hraw _ _; rfl]
  have hIL : rawInLeft g η μ ρ v j = 0 := by
    rw [rawInLeft_apply]; split_ifs <;> [exact hraw _ _; rfl]
  rw [laneEventProb_apply]; dsimp only; rw [maxLaneEventProb_apply, hOL, hOR, hIR, hIL]; simp

/-- Non-degenerate spatial-ball witness for `model2_relaxation_limit_pde` with genuinely
$\alpha$-dependent velocity and density profiles and spatially non-constant limit density
$\rho_{\lim}(j, t, y) = \frac{1}{2} + \frac{y}{4}$ on $B(0, 1)$. -/
theorem model2_relaxation_limit_pde_witness :
    let prob := laneEventProb (linearTransferFraction 1) (1 / 10) (1 / 5)
    let A := densityAmplification (insertionWeight 1)
    let P : ℝ → ℝ := fun r ↦ r
    let P' : ℝ → ℝ := fun _ ↦ 1
    let V : Fin 2 → ℝ → ℝ := fun _ r ↦ 1 - r
    let ν : ℝ := 1
    let m : ℝ → ℝ := fun α ↦ 1 / (2 * (1 + α ^ 2)) - 1 / (4 * (1 + α))
    let ρLim : Fin 2 → ℝ → ℝ → ℝ := fun _ _ y ↦ 1 / 2 + y / 4
    let ρ : ℝ → Fin 2 → ℝ → ℝ → ℝ :=
      fun α _ s y ↦ 1 / 2 + y / 4 + 1 / (1 + α ^ 2) + s * m α
    let v₀ : ℝ → ℝ → ℝ :=
      fun α y ↦ 1 - (1 / 2 + y / 4 + 1 / (1 + α ^ 2)) + 1 / (1 + α)
    let h : ℝ → ℝ → ℝ :=
      fun α y ↦ -(α / (1 + α)) - (v₀ α y - (1 / 2 + y / 4 + 1 / (1 + α ^ 2)) * 1) * (-1 / 4)
    let v : ℝ → Fin 2 → ℝ → ℝ → ℝ := fun α _ s y ↦ v₀ α y + s * h α y
    (v 1 0 0 0 ≠ v 2 0 0 0 ∧ ρ 1 0 0 0 ≠ ρ 1 0 0 (1 / 2) ∧
      ρLim 0 0 0 ≠ ρLim 0 0 (1 / 2)) ∧
    (0 < (1 : ℝ)) ∧
    (∀ α : ℝ, 0 < α → ∀ y ∈ Metric.ball (0 : ℝ) 1,
      model2QuasilinearVelResidual prob A P P' V α ν (ρ α) (v α) 0 0 y = 0) ∧
    (∀ y ∈ Metric.ball (0 : ℝ) 1, IsBoundedUnder (· ≤ ·) atTop (fun α ↦
      |deriv (fun s ↦ v α 0 s y) 0 +
        (v α 0 0 y - ρ α 0 0 y * P' (ρ α 0 0 y)) * deriv (v α 0 0) y -
        model2NonRelaxVelSource prob A P P' ν (fun k ↦ ρ α k 0 y) (fun k ↦ v α k 0 y) 0|)) ∧
    (∀ y ∈ Metric.ball (0 : ℝ) 1,
      Tendsto (fun α ↦ ρ α 0 0 y) atTop (nhds (ρLim 0 0 y))) ∧
    (∀ y ∈ Metric.ball (0 : ℝ) 1, ContinuousAt (V 0) (ρLim 0 0 y)) ∧
    (∀ α > 0, DifferentiableAt ℝ (ρ α 0 0) 0) ∧
    DifferentiableAt ℝ (ρLim 0 0) 0 ∧
    Tendsto (fun α ↦ deriv (fun s ↦ ρ α 0 s 0) 0) atTop
      (nhds (deriv (fun s ↦ ρLim 0 s 0) 0)) ∧
    Tendsto (fun α ↦ deriv (ρ α 0 0) 0) atTop (nhds (deriv (ρLim 0 0) 0)) ∧
    (∀ α > 0, ∀ y ∈ Metric.ball (0 : ℝ) 1, DifferentiableAt ℝ (v α 0 0) y) ∧
    (∃ w : ℝ → ℝ,
      TendstoUniformlyOn (fun α y ↦ deriv (v α 0 0) y) w atTop (Metric.ball (0 : ℝ) 1)) ∧
    (∀ α : ℝ, 0 < α →
      deriv (fun s ↦ ρ α 0 s 0) 0 + deriv (fun y ↦ ρ α 0 0 y * v α 0 0 y) 0 =
        ν * massSource (prob (fun k ↦ ρ α k 0 0) (fun k ↦ v α k 0 0) 0) A
          (fun k ↦ ρ α k 0 0) 0) ∧
    Tendsto (fun α ↦ massSource (prob (fun k ↦ ρ α k 0 0) (fun k ↦ v α k 0 0) 0) A
      (fun k ↦ ρ α k 0 0) 0) atTop (nhds 0) ∧
    (Tendsto (fun α ↦ v α 0 0 0) atTop (nhds (V 0 (ρLim 0 0 0))) ∧
      Tendsto (fun α ↦ ρ α 0 0 0 * v α 0 0 0) atTop
        (nhds (ρLim 0 0 0 * V 0 (ρLim 0 0 0))) ∧
      deriv (fun s ↦ ρLim 0 s 0) 0 +
        deriv (fun y ↦ ρLim 0 0 y * V 0 (ρLim 0 0 y)) 0 = ν * 0) := by
  intro prob A P P' V ν m ρLim ρ v₀ h v
  have hnondeg : v 1 0 0 0 ≠ v 2 0 0 0 ∧ ρ 1 0 0 0 ≠ ρ 1 0 0 (1 / 2) ∧
      ρLim 0 0 0 ≠ ρLim 0 0 (1 / 2) := by refine ⟨?_, ?_, ?_⟩ <;> norm_num [v, v₀, ρ, ρLim]
  have hprob_zero (α y : ℝ) (hy : y ∈ Metric.ball (0 : ℝ) 1) (j₁ h₁ k₁ : Fin 2) :
      prob (fun k ↦ ρ α k 0 y) (fun k ↦ v α k 0 y) j₁ h₁ k₁ = 0 := by
    have hy1 : -1 < y := (abs_lt.mp (mem_ball_zero_iff.mp hy)).1
    have hpos : 0 < 1 / (1 + α ^ 2) := by positivity
    refine laneEventProb_eq_zero_of_inactive (linearTransferFraction 1) (1 / 10) (1 / 5)
      (fun h₁ k₁ _ ⟨_, hk⟩ ↦ ?_) j₁ h₁ k₁
    dsimp only [ρ] at hk; linarith
  have hsrc_zero (α y : ℝ) (hy : y ∈ Metric.ball (0 : ℝ) 1) :
      massSource (prob (fun k ↦ ρ α k 0 y) (fun k ↦ v α k 0 y) 0) A
        (fun k ↦ ρ α k 0 y) 0 = 0 ∧
      model2NonRelaxVelSource prob A P P' ν (fun k ↦ ρ α k 0 y) (fun k ↦ v α k 0 y) 0 = 0 := by
    obtain ⟨hS, _, _, hQ⟩ := coupling_terms_eq_zero_of_prob_zero A P V
      (fun k ↦ ρ α k 0 y) (fun k ↦ v α k 0 y)
      (prob := prob (fun k ↦ ρ α k 0 y) (fun k ↦ v α k 0 y) 0)
      (fun j' _ ↦ ⟨hprob_zero α y hy 0 j' 0, hprob_zero α y hy 0 0 j'⟩)
    exact ⟨hS, by rw [model2NonRelaxVelSource_apply, hQ, hS]; ring⟩
  have hhas_ρ (α y : ℝ) : HasDerivAt (ρ α 0 0) (1 / 4) y :=
    hasDerivAt_eq_affine (1 / 2 + 1 / (1 + α ^ 2)) (1 / 4) y fun z ↦ by dsimp only [ρ]; ring
  have hhas_ρLim (y : ℝ) : HasDerivAt (ρLim 0 0) (1 / 4) y :=
    hasDerivAt_eq_affine (1 / 2) (1 / 4) y fun z ↦ by dsimp only [ρLim]; ring
  have hhas_ρt (α : ℝ) : HasDerivAt (fun s ↦ ρ α 0 s 0) (m α) 0 :=
    hasDerivAt_eq_affine (1 / 2 + 1 / (1 + α ^ 2)) (m α) 0 fun s ↦ by dsimp only [ρ]; ring
  have hhas_v (α y : ℝ) : HasDerivAt (v α 0 0) (-1 / 4) y := hasDerivAt_eq_affine
    (1 - (1 / 2 + 1 / (1 + α ^ 2)) + 1 / (1 + α)) (-1 / 4) y fun z ↦ by dsimp only [v, v₀]; ring
  have hhas_vt (α y : ℝ) : HasDerivAt (fun s ↦ v α 0 s y) (h α y) 0 :=
    hasDerivAt_eq_affine (v₀ α y) (h α y) 0 fun s ↦ by dsimp only [v]; ring
  have hvel (α : ℝ) (hα : 0 < α) (y : ℝ) (hy : y ∈ Metric.ball (0 : ℝ) 1) :
      model2QuasilinearVelResidual prob A P P' V α ν (ρ α) (v α) 0 0 y = 0 := by
    rw [model2QuasilinearVelResidual_apply, (hhas_vt α y).deriv, (hhas_v α y).deriv,
      (hsrc_zero α y hy).2]
    have h1α : (1 + α : ℝ) ≠ 0 := by linarith
    dsimp only [v, ρ, V, P', v₀, h]; field_simp [h1α]; ring
  have hbdd (y : ℝ) (hy : y ∈ Metric.ball (0 : ℝ) 1) : IsBoundedUnder (· ≤ ·) atTop (fun α ↦
      |deriv (fun s ↦ v α 0 s y) 0 +
        (v α 0 0 y - ρ α 0 0 y * P' (ρ α 0 0 y)) * deriv (v α 0 0) y -
        model2NonRelaxVelSource prob A P P' ν (fun k ↦ ρ α k 0 y) (fun k ↦ v α k 0 y) 0|) := by
    refine ⟨1, eventually_map.mpr ((eventually_ge_atTop (0 : ℝ)).mono fun α hα ↦ ?_)⟩
    rw [(hhas_vt α y).deriv, (hhas_v α y).deriv, (hsrc_zero α y hy).2]
    have h1α : 0 < 1 + α := by linarith
    have heq : h α y + (v α 0 0 y - ρ α 0 0 y * P' (ρ α 0 0 y)) * (-1 / 4) - 0 =
        -(α / (1 + α)) := by dsimp only [v, ρ, P', v₀, h]; ring
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg hα h1α.le)]
    exact (div_le_one h1α).mpr (by linarith)
  have hinv1 : Tendsto (fun α : ℝ ↦ (1 + α)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_id)
  have hinv2 : Tendsto (fun α : ℝ ↦ (1 + α ^ 2)⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero.comp
    ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop (tendsto_pow_atTop (by norm_num)))
  have hρ : ∀ y ∈ Metric.ball (0 : ℝ) 1, Tendsto (fun α ↦ ρ α 0 0 y) atTop (nhds (ρLim 0 0 y)) :=
    fun y _ ↦ by simpa [ρ, ρLim, one_div] using (tendsto_const_nhds (x := 1 / 2 + y / 4)).add hinv2
  have hVcont : ∀ y ∈ Metric.ball (0 : ℝ) 1, ContinuousAt (V 0) (ρLim 0 0 y) :=
    fun _ _ ↦ (continuous_const.sub continuous_id).continuousAt
  have hρ_diff : ∀ α > 0, DifferentiableAt ℝ (ρ α 0 0) 0 := fun α _ ↦ (hhas_ρ α 0).differentiableAt
  have hρLim_diff : DifferentiableAt ℝ (ρLim 0 0) 0 := (hhas_ρLim 0).differentiableAt
  have hρ_dt : Tendsto (fun α ↦ deriv (fun s ↦ ρ α 0 s 0) 0) atTop
      (nhds (deriv (fun s ↦ ρLim 0 s 0) 0)) := by
    rw [deriv_const 0 (1 / 2 + (0 : ℝ) / 4)]
    simpa [fun α ↦ (hhas_ρt α).deriv, m, div_eq_mul_inv, mul_comm] using
      (hinv2.mul (tendsto_const_nhds (x := (2 : ℝ)⁻¹))).sub
        (hinv1.mul (tendsto_const_nhds (x := (4 : ℝ)⁻¹)))
  have hρ_dx : Tendsto (fun α ↦ deriv (ρ α 0 0) 0) atTop (nhds (deriv (ρLim 0 0) 0)) := by
    rw [(hhas_ρLim 0).deriv]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun α ↦ (hhas_ρ α 0).deriv.symm)
  have hv_diff : ∀ α > 0, ∀ y ∈ Metric.ball (0 : ℝ) 1, DifferentiableAt ℝ (v α 0 0) y :=
    fun α _ y _ ↦ (hhas_v α y).differentiableAt
  have hv_dx_unif : ∃ w : ℝ → ℝ,
      TendstoUniformlyOn (fun α y ↦ deriv (v α 0 0) y) w atTop (Metric.ball (0 : ℝ) 1) :=
    ⟨fun _ ↦ -1 / 4, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      Eventually.of_forall fun α y _ ↦ by rw [(hhas_v α y).deriv, dist_self]; exact hε⟩
  have hmass (α : ℝ) (hα : 0 < α) :
      deriv (fun s ↦ ρ α 0 s 0) 0 + deriv (fun y ↦ ρ α 0 0 y * v α 0 0 y) 0 =
        ν * massSource (prob (fun k ↦ ρ α k 0 0) (fun k ↦ v α k 0 0) 0) A
          (fun k ↦ ρ α k 0 0) 0 := by
    change deriv (fun s ↦ ρ α 0 s 0) 0 + deriv (ρ α 0 0 * v α 0 0) 0 = _
    rw [(hhas_ρt α).deriv, ((hhas_ρ α 0).mul (hhas_v α 0)).deriv,
      (hsrc_zero α 0 (Metric.mem_ball_self one_pos)).1]
    have h1α : (1 + α : ℝ) ≠ 0 := by linarith
    dsimp only [ρ, v, v₀, m, ν]; field_simp [h1α]; ring
  have hS : Tendsto (fun α ↦ massSource (prob (fun k ↦ ρ α k 0 0) (fun k ↦ v α k 0 0) 0) A
      (fun k ↦ ρ α k 0 0) 0) atTop (nhds 0) := tendsto_const_nhds.congr'
    (Eventually.of_forall fun α ↦ (hsrc_zero α 0 (Metric.mem_ball_self one_pos)).1.symm)
  exact ⟨hnondeg, one_pos, hvel, hbdd, hρ, hVcont, hρ_diff, hρLim_diff, hρ_dt, hρ_dx, hv_diff,
    hv_dx_unif, hmass, hS, model2_relaxation_limit_pde one_pos hvel hbdd hρ hVcont hρ_diff
      hρLim_diff hρ_dt hρ_dx hv_diff hv_dx_unif hmass hS⟩

/-- Singular relaxation limit ($\alpha \to +\infty$) for Model 1: when convective acceleration is
bounded and $\rho(\alpha) \to \rho_0$, $V(\alpha) \to V_0$, $R(\alpha) \to R_{\lim}$, we have
$v(\alpha) \to V_0 + R_{\lim}$ and $\rho(\alpha) \, v(\alpha) \to \rho_0 (V_0 + R_{\lim})$. -/
theorem model1_relaxation_velocity_and_flux_tendsto {ρ0 V0 RLim : ℝ}
    {ρ P'ρ Vρ v dtv dxv C R : ℝ → ℝ}
    (hvel : ∀ α : ℝ, 0 < α →
      dtv α + (v α - ρ α * P'ρ α * (1 - C α)) * dxv α = α * (Vρ α - v α + R α))
    (hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun α ↦ |dtv α + (v α - ρ α * P'ρ α * (1 - C α)) * dxv α|))
    (hρ : Tendsto ρ atTop (nhds ρ0)) (hV : Tendsto Vρ atTop (nhds V0))
    (hR : Tendsto R atTop (nhds RLim)) :
    Tendsto v atTop (nhds (V0 + RLim)) ∧
      Tendsto (fun α ↦ ρ α * v α) atTop (nhds (ρ0 * (V0 + RLim))) := by
  have hres : Tendsto (fun α ↦ Vρ α - v α + R α) atTop (nhds 0) :=
    (tendsto_zero_of_isBoundedUnder_div_atTop hbdd).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun α hα ↦ by rw [hvel α hα,
        mul_div_cancel_left₀ _ hα.ne'])
  have hv : Tendsto v atTop (nhds (V0 + RLim)) := by simpa [sub_zero] using (hV.add hR).sub hres
  exact ⟨hv, hρ.mul hv⟩

/-- Formal PDE relaxation limit of Model 1 as $\alpha \to +\infty$, deriving convergence of the
spatial flux derivative via uniform spatial derivative convergence on `Metric.ball x δ` and
reducing the continuity equation to
$\partial_t \rho_j + \partial_x (\rho_j (V_j(\rho_j) + R_j)) = \nu S_j$. -/
theorem model1_relaxation_limit_pde {J : ℕ}
    {prob : (Fin J → ℝ) → (Fin J → ℝ) → Fin J → Fin J → Fin J → ℝ} {A : ℝ → ℝ → ℝ}
    {P' : ℝ → ℝ} {V : Fin J → ℝ → ℝ} {ν : ℝ} {ρ v : ℝ → Fin J → ℝ → ℝ → ℝ}
    {ρLim : Fin J → ℝ → ℝ → ℝ} {RLim : ℝ → ℝ} {j : Fin J} {t x δ SLim : ℝ} (hδ : 0 < δ)
    (hvel : ∀ α : ℝ, 0 < α → ∀ y ∈ Metric.ball x δ,
      model1QuasilinearVelResidual prob A P' V α (ρ α) (v α) j t y = 0)
    (hbdd : ∀ y ∈ Metric.ball x δ, IsBoundedUnder (· ≤ ·) atTop (fun α ↦
      |deriv (fun s ↦ v α j s y) t + (v α j t y - ρ α j t y * P' (ρ α j t y) *
        (1 - convectiveCoupling (prob (fun k ↦ ρ α k t y) (fun k ↦ v α k t y) j) j)) *
        deriv (v α j t) y|))
    (hρ : ∀ y ∈ Metric.ball x δ, Tendsto (fun α ↦ ρ α j t y) atTop (nhds (ρLim j t y)))
    (hVcont : ∀ y ∈ Metric.ball x δ, ContinuousAt (V j) (ρLim j t y))
    (hR : ∀ y ∈ Metric.ball x δ, Tendsto (fun α ↦
      relaxationShift (prob (fun k ↦ ρ α k t y) (fun k ↦ v α k t y) j) A V
        (fun k ↦ ρ α k t y) j) atTop (nhds (RLim y)))
    (hρ_diff : ∀ α > 0, DifferentiableAt ℝ (ρ α j t) x)
    (hρLim_diff : DifferentiableAt ℝ (ρLim j t) x)
    (hρ_dt : Tendsto (fun α ↦ deriv (fun s ↦ ρ α j s x) t) atTop
      (nhds (deriv (fun s ↦ ρLim j s x) t)))
    (hρ_dx : Tendsto (fun α ↦ deriv (ρ α j t) x) atTop (nhds (deriv (ρLim j t) x)))
    (hv_diff : ∀ α > 0, ∀ y ∈ Metric.ball x δ, DifferentiableAt ℝ (v α j t) y)
    (hv_dx_unif : ∃ w : ℝ → ℝ,
      TendstoUniformlyOn (fun α y ↦ deriv (v α j t) y) w atTop (Metric.ball x δ))
    (hmass : ∀ α : ℝ, 0 < α →
      deriv (fun s ↦ ρ α j s x) t + deriv (fun y ↦ ρ α j t y * v α j t y) x =
        ν * massSource (prob (fun k ↦ ρ α k t x) (fun k ↦ v α k t x) j) A
          (fun k ↦ ρ α k t x) j)
    (hS : Tendsto (fun α ↦ massSource (prob (fun k ↦ ρ α k t x) (fun k ↦ v α k t x) j) A
      (fun k ↦ ρ α k t x) j) atTop (nhds SLim)) :
    Tendsto (fun α ↦ v α j t x) atTop (nhds (V j (ρLim j t x) + RLim x)) ∧
      Tendsto (fun α ↦ ρ α j t x * v α j t x) atTop
        (nhds (ρLim j t x * (V j (ρLim j t x) + RLim x))) ∧
      deriv (fun s ↦ ρLim j s x) t +
        deriv (fun y ↦ ρLim j t y * (V j (ρLim j t y) + RLim y)) x = ν * SLim := by
  have hx_ball : x ∈ Metric.ball x δ := Metric.mem_ball_self hδ
  have hlim : ∀ y ∈ Metric.ball x δ,
      Tendsto (fun α ↦ v α j t y) atTop (nhds (V j (ρLim j t y) + RLim y)) ∧
      Tendsto (fun α ↦ ρ α j t y * v α j t y) atTop
        (nhds (ρLim j t y * (V j (ρLim j t y) + RLim y))) :=
    fun y hy ↦ model1_relaxation_velocity_and_flux_tendsto (fun α hα ↦ sub_eq_zero.mp
      (by simpa [model1QuasilinearVelResidual_apply] using hvel α hα y hy)) (hbdd y hy) (hρ y hy)
      ((hVcont y hy).tendsto.comp (hρ y hy)) (hR y hy)
  have hfluxDx := tendsto_deriv_mul_of_tendstoUniformlyOn hδ (hρ x hx_ball) hρ_diff hρLim_diff
    hρ_dx (fun y hy ↦ (hlim y hy).1) hv_diff hv_dx_unif
  have hrhs := (tendsto_const_nhds.mul hS).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun α hα ↦ (hmass α hα).symm)
  exact ⟨(hlim x hx_ball).1, (hlim x hx_ball).2, tendsto_nhds_unique (hρ_dt.add hfluxDx) hrhs⟩

/-- Non-degenerate spatial-ball witness for `model1_relaxation_limit_pde` with active lane-changing
relaxation shift $R_{\lim}(0) = \frac{3}{40} \ne 0$, nonzero mass source $S_{\lim} = -\frac{3}{40}$,
and genuinely $\alpha$-dependent velocity and density profiles on $B(0, 1)$. -/
theorem model1_relaxation_limit_pde_witness :
    let prob := laneEventProb (linearTransferFraction 1) (1 / 30) (1 / 2)
    let A := densityAmplification (insertionWeight 1)
    let P' : ℝ → ℝ := fun _ ↦ 1
    let V : Fin 2 → ℝ → ℝ := fun k r ↦ if k = 0 then 1 - r else 2 - r
    let ν : ℝ := 1
    let RLim : ℝ → ℝ := fun y ↦ ((5 / 8 - y / 16)⁻¹ - 1) / 8
    let RLim' : ℝ → ℝ := fun y ↦ (((5 / 8 - y / 16) ^ 2)⁻¹ * (1 / 16)) / 8
    let SLim : ℝ := -3 / 40; let ρ₀ : ℝ → ℝ := fun y ↦ 1 / 4 + y / 8
    let v₀ : ℝ → ℝ → ℝ := fun α y ↦ (3 / 4 - y / 8) + RLim y + 1 / (100 + α)
    let m : ℝ → ℝ := fun α ↦ -243 / 1600 - 1 / (8 * (100 + α))
    let ρ : ℝ → Fin 2 → ℝ → ℝ → ℝ :=
      fun α k s y ↦ if k = 0 then ρ₀ y + s * m α else 1 / 4
    let ρLim : Fin 2 → ℝ → ℝ → ℝ :=
      fun k s y ↦ if k = 0 then ρ₀ y + s * (-243 / 1600) else 1 / 4
    let h : ℝ → ℝ → ℝ := fun α y ↦
      -(α / (100 + α)) - (v₀ α y - ρ₀ y * 1 * (1 - 1 / 2)) * (-1 / 8 + RLim' y)
    let v : ℝ → Fin 2 → ℝ → ℝ → ℝ :=
      fun α k s y ↦ if k = 0 then v₀ α y + s * h α y else 7 / 4
    (v 1 0 0 0 ≠ v 2 0 0 0 ∧ ρ 1 0 0 0 ≠ ρ 1 0 0 (1 / 2) ∧
      ρLim 0 0 0 ≠ ρLim 0 0 (1 / 2) ∧ RLim 0 ≠ 0) ∧
    (0 < (1 : ℝ)) ∧
    (∀ α : ℝ, 0 < α → ∀ y ∈ Metric.ball (0 : ℝ) 1,
      model1QuasilinearVelResidual prob A P' V α (ρ α) (v α) 0 0 y = 0) ∧
    (∀ y ∈ Metric.ball (0 : ℝ) 1, IsBoundedUnder (· ≤ ·) atTop (fun α ↦
      |deriv (fun s ↦ v α 0 s y) 0 + (v α 0 0 y - ρ α 0 0 y * P' (ρ α 0 0 y) *
        (1 - convectiveCoupling (prob (fun k ↦ ρ α k 0 y) (fun k ↦ v α k 0 y) 0) 0)) *
        deriv (v α 0 0) y|)) ∧
    (∀ y ∈ Metric.ball (0 : ℝ) 1,
      Tendsto (fun α ↦ ρ α 0 0 y) atTop (nhds (ρLim 0 0 y))) ∧
    (∀ y ∈ Metric.ball (0 : ℝ) 1, ContinuousAt (V 0) (ρLim 0 0 y)) ∧
    (∀ y ∈ Metric.ball (0 : ℝ) 1, Tendsto (fun α ↦
      relaxationShift (prob (fun k ↦ ρ α k 0 y) (fun k ↦ v α k 0 y) 0) A V
        (fun k ↦ ρ α k 0 y) 0) atTop (nhds (RLim y))) ∧
    (∀ α > 0, DifferentiableAt ℝ (ρ α 0 0) 0) ∧ DifferentiableAt ℝ (ρLim 0 0) 0 ∧
    Tendsto (fun α ↦ deriv (fun s ↦ ρ α 0 s 0) 0) atTop
      (nhds (deriv (fun s ↦ ρLim 0 s 0) 0)) ∧
    Tendsto (fun α ↦ deriv (ρ α 0 0) 0) atTop (nhds (deriv (ρLim 0 0) 0)) ∧
    (∀ α > 0, ∀ y ∈ Metric.ball (0 : ℝ) 1, DifferentiableAt ℝ (v α 0 0) y) ∧
    (∃ w : ℝ → ℝ,
      TendstoUniformlyOn (fun α y ↦ deriv (v α 0 0) y) w atTop (Metric.ball (0 : ℝ) 1)) ∧
    (∀ α : ℝ, 0 < α →
      deriv (fun s ↦ ρ α 0 s 0) 0 + deriv (fun y ↦ ρ α 0 0 y * v α 0 0 y) 0 =
        ν * massSource (prob (fun k ↦ ρ α k 0 0) (fun k ↦ v α k 0 0) 0) A
          (fun k ↦ ρ α k 0 0) 0) ∧
    Tendsto (fun α ↦ massSource (prob (fun k ↦ ρ α k 0 0) (fun k ↦ v α k 0 0) 0) A
      (fun k ↦ ρ α k 0 0) 0) atTop (nhds SLim) ∧
    (Tendsto (fun α ↦ v α 0 0 0) atTop (nhds (V 0 (ρLim 0 0 0) + RLim 0)) ∧
      Tendsto (fun α ↦ ρ α 0 0 0 * v α 0 0 0) atTop
        (nhds (ρLim 0 0 0 * (V 0 (ρLim 0 0 0) + RLim 0))) ∧
      deriv (fun s ↦ ρLim 0 s 0) 0 +
        deriv (fun y ↦ ρLim 0 0 y * (V 0 (ρLim 0 0 y) + RLim y)) 0 = ν * SLim) := by
  intro prob A P' V ν RLim RLim' SLim ρ₀ v₀ m ρ ρLim h v
  have hnondeg : v 1 0 0 0 ≠ v 2 0 0 0 ∧ ρ 1 0 0 0 ≠ ρ 1 0 0 (1 / 2) ∧
      ρLim 0 0 0 ≠ ρLim 0 0 (1 / 2) ∧ RLim 0 ≠ 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [v, v₀, RLim, ρ, ρ₀, ρLim]
  have hT0 : interactingLanes (0 : Fin 2) = {1} := by ext k; fin_cases k <;> simp
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have hprob_vals : ∀ {α : ℝ}, 0 ≤ α → ∀ {y : ℝ}, y ∈ Metric.ball (0 : ℝ) 1 →
      prob (fun k ↦ ρ α k 0 y) (fun k ↦ v α k 0 y) 0 0 1 = 1 / 2 ∧
      prob (fun k ↦ ρ α k 0 y) (fun k ↦ v α k 0 y) 0 1 0 = 0 := by
    intro α hα y hy
    rcases abs_lt.mp (mem_ball_zero_iff.mp hy) with ⟨hy1, hy2⟩
    let ρy : Fin 2 → ℝ := fun k ↦ ρ α k 0 y; let vy : Fin 2 → ℝ := fun k ↦ v α k 0 y
    have h100 : 1 / (100 + α) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h100_pos : 0 < 1 / (100 + α) := by positivity
    have hinv0 : 0 < (5 / 8 - y / 16)⁻¹ := inv_pos.mpr (by linarith)
    have hinv2 : (5 / 8 - y / 16)⁻¹ < 2 :=
      (inv_lt_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
    have hRLim_ub : RLim y < 1 / 8 := by dsimp only [RLim]; linarith
    have hRLim_lb : -1 / 8 < RLim y := by dsimp only [RLim]; linarith
    have hlt01 : (1 + 1 / 30) * vy 0 < vy 1 ∧ ρy 1 < 1 / 2 := by
      dsimp only [vy, ρy, v, ρ, v₀, ρ₀]; simp only [↓reduceIte, h10]; constructor <;> linarith
    have hnot10 : ¬ ((1 + 1 / 30) * vy 1 < vy 0 ∧ ρy 0 < 1 / 2) := by
      rintro ⟨hv10, _⟩
      dsimp only [vy, v, v₀] at hv10; simp only [↓reduceIte, h10] at hv10; linarith
    have hr01 : rawLaneChangeProb (linearTransferFraction 1) (1 / 30) (1 / 2) ρy vy 0 1 =
        1 / 2 := by
      rw [rawLaneChangeProb_apply]; split_ifs with hm
      · rw [laneChangeIndicator_eq_ite, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hlt01)),
          mul_one, linearTransferFraction_apply]
        dsimp only [ρy, ρ, ρ₀]; simp only [h10, ↓reduceIte]; ring
      · exact False.elim (hm (by simp [mem_interactingLanes_iff]))
    have hr10 : rawLaneChangeProb (linearTransferFraction 1) (1 / 30) (1 / 2) ρy vy 1 0 = 0 := by
      rw [rawLaneChangeProb_apply]; split_ifs
      · rw [laneChangeIndicator_eq_ite, ite_eq_right_iff.mpr (fun hc ↦ False.elim (hnot10 hc)),
          mul_zero]
      · rfl
    have hOL : rawOutLeft (linearTransferFraction 1) (1 / 30) (1 / 2) ρy vy 0 = 1 / 2 := by
      rw [rawOutLeft_apply]; split_ifs <;> [exact hr01; contradiction]
    have hOR : rawOutRight (linearTransferFraction 1) (1 / 30) (1 / 2) ρy vy 0 = 0 := by
      rw [rawOutRight_apply]; split_ifs <;> [contradiction; rfl]
    have hIR : rawInRight (linearTransferFraction 1) (1 / 30) (1 / 2) ρy vy 0 = 0 := by
      rw [rawInRight_apply]; split_ifs <;> [contradiction; rfl]
    have hIL : rawInLeft (linearTransferFraction 1) (1 / 30) (1 / 2) ρy vy 0 = 0 := by
      rw [rawInLeft_apply]; split_ifs <;> [exact hr10; contradiction]
    constructor <;>
      · dsimp only [prob]; rw [laneEventProb_apply]; dsimp only
        rw [maxLaneEventProb_apply, hOL, hOR, hIR, hIL]; norm_num
  have hcoup : ∀ {α : ℝ}, 0 ≤ α → ∀ {y : ℝ}, y ∈ Metric.ball (0 : ℝ) 1 →
      convectiveCoupling (prob (fun k ↦ ρ α k 0 y) (fun k ↦ v α k 0 y) 0) 0 = 1 / 2 ∧
      relaxationShift (prob (fun k ↦ ρ α k 0 y) (fun k ↦ v α k 0 y) 0) A V
        (fun k ↦ ρ α k 0 y) 0 = RLim y ∧
      massSource (prob (fun k ↦ ρ α k 0 y) (fun k ↦ v α k 0 y) 0) A
        (fun k ↦ ρ α k 0 y) 0 = -RLim y := by
    intro α hα y hy
    obtain ⟨hp01, hp10⟩ := hprob_vals hα hy
    have hA : A (1 / 4 + y / 8) (1 / 4) = (5 / 8 - y / 16)⁻¹ - 1 := by
      dsimp only [A]; simp only [densityAmplification_apply, insertionWeight_apply]; ring_nf
    refine ⟨?_, ?_, ?_⟩
    · rw [convectiveCoupling_apply, hT0, Finset.sum_singleton, hp10, hp01, zero_add]
    · rw [relaxationShift_apply, hT0, Finset.sum_singleton, hp01, hp10]
      dsimp only [V, ρ, ρ₀, RLim]
      simp only [↓reduceIte, h10, zero_mul, add_zero, gainDensity_apply, lossDensity_apply,
        hA]; ring
    · rw [massSource_apply, hT0, Finset.sum_singleton, hp10, hp01]
      dsimp only [ρ, ρ₀, RLim]; simp only [↓reduceIte, h10, zero_mul, add_zero, hA]; ring
  have hhas_ρ (α y : ℝ) : HasDerivAt (ρ α 0 0) (1 / 8) y := hasDerivAt_eq_affine (1 / 4) (1 / 8) y
    fun z ↦ by dsimp only [ρ, ρ₀]; simp only [↓reduceIte]; ring
  have hhas_ρLim (y : ℝ) : HasDerivAt (ρLim 0 0) (1 / 8) y := hasDerivAt_eq_affine (1 / 4) (1 / 8) y
    fun z ↦ by dsimp only [ρLim, ρ₀]; simp only [↓reduceIte]; ring
  have hhas_ρt (α : ℝ) : HasDerivAt (fun s ↦ ρ α 0 s 0) (m α) 0 :=
    hasDerivAt_eq_affine (ρ₀ 0) (m α) 0 fun s ↦ by dsimp only [ρ]; simp only [↓reduceIte]; ring
  have hhas_ρLimt : HasDerivAt (fun s ↦ ρLim 0 s 0) (-243 / 1600) 0 := hasDerivAt_eq_affine
    (ρ₀ 0) (-243 / 1600) 0 fun s ↦ by dsimp only [ρLim]; simp only [↓reduceIte]; ring
  have hhas_RLim (y : ℝ) (hy : y ∈ Metric.ball (0 : ℝ) 1) : HasDerivAt RLim (RLim' y) y := by
    have hy2 : y < 1 := (abs_lt.mp (mem_ball_zero_iff.mp hy)).2
    have hd := ((hasDerivAt_affine_line (5 / 8) (-1 / 16) y).inv (by linarith)).sub_const 1
    exact ((hd.div_const 8).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      dsimp only [RLim]; simp only [Pi.inv_apply]; ring)).congr_deriv
      (by dsimp only [RLim']; ring)
  have hhas_v (α y : ℝ) (hy : y ∈ Metric.ball (0 : ℝ) 1) :
      HasDerivAt (v α 0 0) (-1 / 8 + RLim' y) y :=
    (((hasDerivAt_affine_line (3 / 4) (-1 / 8) y).add (hhas_RLim y hy)).add_const
      (1 / (100 + α))).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
        dsimp only [v, v₀]; simp only [↓reduceIte, Pi.add_apply]; ring)
  have hhas_vt (α y : ℝ) : HasDerivAt (fun s ↦ v α 0 s y) (h α y) 0 :=
    hasDerivAt_eq_affine (v₀ α y) (h α y) 0 fun s ↦ by dsimp only [v]; simp only [↓reduceIte]; ring
  have hvel (α : ℝ) (hα : 0 < α) (y : ℝ) (hy : y ∈ Metric.ball (0 : ℝ) 1) :
      model1QuasilinearVelResidual prob A P' V α (ρ α) (v α) 0 0 y = 0 := by
    obtain ⟨hC, hRel, _⟩ := hcoup hα.le hy
    rw [model1QuasilinearVelResidual_apply, (hhas_vt α y).deriv, (hhas_v α y hy).deriv, hC, hRel]
    have h100 : (100 + α : ℝ) ≠ 0 := by linarith
    dsimp only [v, ρ, V, P', v₀, ρ₀, h]; simp only [↓reduceIte]; field_simp [h100]; ring
  have hbdd (y : ℝ) (hy : y ∈ Metric.ball (0 : ℝ) 1) : IsBoundedUnder (· ≤ ·) atTop (fun α ↦
      |deriv (fun s ↦ v α 0 s y) 0 + (v α 0 0 y - ρ α 0 0 y * P' (ρ α 0 0 y) *
        (1 - convectiveCoupling (prob (fun k ↦ ρ α k 0 y) (fun k ↦ v α k 0 y) 0) 0)) *
        deriv (v α 0 0) y|) := by
    refine ⟨1, eventually_map.mpr ((eventually_ge_atTop (0 : ℝ)).mono fun α hα ↦ ?_)⟩
    obtain ⟨hC, _, _⟩ := hcoup hα hy
    rw [(hhas_vt α y).deriv, (hhas_v α y hy).deriv, hC]
    have h100 : 0 < 100 + α := by linarith
    have heq : h α y + (v α 0 0 y - ρ α 0 0 y * P' (ρ α 0 0 y) * (1 - 1 / 2)) *
        (-1 / 8 + RLim' y) = -(α / (100 + α)) := by
      dsimp only [v, ρ, P', v₀, ρ₀, h]; simp only [↓reduceIte]; ring
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg hα h100.le)]
    exact (div_le_one h100).mpr (by linarith)
  have hinv100 : Tendsto (fun α : ℝ ↦ (100 + α)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_const_nhds (x := (100 : ℝ))).add_atTop tendsto_id)
  have hρ : ∀ y ∈ Metric.ball (0 : ℝ) 1, Tendsto (fun α ↦ ρ α 0 0 y) atTop (nhds (ρLim 0 0 y)) :=
    fun y _ ↦ tendsto_const_nhds.congr' (Eventually.of_forall fun α ↦ by
      dsimp only [ρ, ρLim]; simp only [↓reduceIte, zero_mul, add_zero])
  have hVcont : ∀ y ∈ Metric.ball (0 : ℝ) 1, ContinuousAt (V 0) (ρLim 0 0 y) := fun _ _ ↦ by
    rw [show V 0 = fun r ↦ 1 - r from funext fun r ↦ by simp [V]]
    exact (continuous_const.sub continuous_id).continuousAt
  have hR : ∀ y ∈ Metric.ball (0 : ℝ) 1, Tendsto (fun α ↦ relaxationShift
      (prob (fun k ↦ ρ α k 0 y) (fun k ↦ v α k 0 y) 0) A V (fun k ↦ ρ α k 0 y) 0)
      atTop (nhds (RLim y)) := fun y hy ↦ tendsto_const_nhds.congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun α hα ↦ (hcoup hα hy).2.1.symm)
  have hρ_diff : ∀ α > 0, DifferentiableAt ℝ (ρ α 0 0) 0 := fun α _ ↦ (hhas_ρ α 0).differentiableAt
  have hρLim_diff : DifferentiableAt ℝ (ρLim 0 0) 0 := (hhas_ρLim 0).differentiableAt
  have hρ_dt : Tendsto (fun α ↦ deriv (fun s ↦ ρ α 0 s 0) 0) atTop
      (nhds (deriv (fun s ↦ ρLim 0 s 0) 0)) := by
    rw [hhas_ρLimt.deriv]
    simpa [fun α ↦ (hhas_ρt α).deriv, m, div_eq_mul_inv, mul_comm] using
      (tendsto_const_nhds (x := (-243 / 1600 : ℝ))).sub
        (hinv100.mul (tendsto_const_nhds (x := (8 : ℝ)⁻¹)))
  have hρ_dx : Tendsto (fun α ↦ deriv (ρ α 0 0) 0) atTop (nhds (deriv (ρLim 0 0) 0)) := by
    rw [(hhas_ρLim 0).deriv]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun α ↦ (hhas_ρ α 0).deriv.symm)
  have hv_diff : ∀ α > 0, ∀ y ∈ Metric.ball (0 : ℝ) 1, DifferentiableAt ℝ (v α 0 0) y :=
    fun α _ y hy ↦ (hhas_v α y hy).differentiableAt
  have hv_dx_unif : ∃ w : ℝ → ℝ,
      TendstoUniformlyOn (fun α y ↦ deriv (v α 0 0) y) w atTop (Metric.ball (0 : ℝ) 1) :=
    ⟨fun y ↦ -1 / 8 + RLim' y, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      Eventually.of_forall fun α y hy ↦ by rw [(hhas_v α y hy).deriv, dist_self]; exact hε⟩
  have hmass (α : ℝ) (hα : 0 < α) :
      deriv (fun s ↦ ρ α 0 s 0) 0 + deriv (fun y ↦ ρ α 0 0 y * v α 0 0 y) 0 =
        ν * massSource (prob (fun k ↦ ρ α k 0 0) (fun k ↦ v α k 0 0) 0) A
          (fun k ↦ ρ α k 0 0) 0 := by
    change deriv (fun s ↦ ρ α 0 s 0) 0 + deriv (ρ α 0 0 * v α 0 0) 0 = _
    rw [(hhas_ρt α).deriv, ((hhas_ρ α 0).mul (hhas_v α 0 (Metric.mem_ball_self one_pos))).deriv,
      (hcoup hα.le (Metric.mem_ball_self one_pos)).2.2]
    have h100 : (100 + α : ℝ) ≠ 0 := by linarith
    dsimp only [ρ, v, v₀, RLim, RLim', ρ₀, m, ν]; simp only [↓reduceIte]; field_simp [h100]; ring
  have hS : Tendsto (fun α ↦ massSource (prob (fun k ↦ ρ α k 0 0) (fun k ↦ v α k 0 0) 0) A
      (fun k ↦ ρ α k 0 0) 0) atTop (nhds SLim) := tendsto_const_nhds.congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun α hα ↦ by
      dsimp only; rw [(hcoup hα (Metric.mem_ball_self one_pos)).2.2]; norm_num [RLim, SLim])
  exact ⟨hnondeg, one_pos, hvel, hbdd, hρ, hVcont, hR, hρ_diff, hρLim_diff, hρ_dt, hρ_dx, hv_diff,
    hv_dx_unif, hmass, hS, model1_relaxation_limit_pde one_pos hvel hbdd hρ hVcont hR hρ_diff
      hρLim_diff hρ_dt hρ_dx hv_diff hv_dx_unif hmass hS⟩

/-! ### Greenshields and three-parameter fundamental diagrams -/

/-- Greenshields linear desired velocity profile $V(\rho) = v^{\max} (1 - \rho / \rho^{\max})$. -/
noncomputable def greenshieldsVelocity (vmax ρmax ρ : ℝ) : ℝ := vmax * (1 - ρ / ρmax)
@[simp, grind =] theorem greenshieldsVelocity_apply (vmax ρmax ρ : ℝ) :
    greenshieldsVelocity vmax ρmax ρ = vmax * (1 - ρ / ρmax) := by rfl

/-- Greenshields parabolic fundamental-diagram flux $f(\rho) = \rho \, V(\rho)$. -/
noncomputable def greenshieldsFlux (vmax ρmax ρ : ℝ) : ℝ := ρ * greenshieldsVelocity vmax ρmax ρ
@[simp, grind =] theorem greenshieldsFlux_apply (vmax ρmax ρ : ℝ) :
    greenshieldsFlux vmax ρmax ρ = ρ * greenshieldsVelocity vmax ρmax ρ := by rfl

/-- Exact agreement of `greenshieldsFlux` with `TrafficNetwork.greenshieldsFlux`. -/
theorem greenshieldsFlux_eq_trafficNetwork (vmax ρmax ρ : ℝ) :
    greenshieldsFlux vmax ρmax ρ = TrafficNetwork.greenshieldsFlux vmax ρmax ρ := by
  rw [greenshieldsFlux_apply, greenshieldsVelocity_apply, TrafficNetwork.greenshieldsFlux_apply]
  ring

/-- `greenshieldsFlux` satisfies `TrafficNetwork.IsConcaveTrafficFlux` on $[0, \rho^{\max}]$ when
$v^{\max}, \rho^{\max} > 0$. -/
theorem isConcaveTrafficFlux_greenshieldsFlux {vmax ρmax : ℝ}
    (hvmax : 0 < vmax) (hρmax : 0 < ρmax) :
    TrafficNetwork.IsConcaveTrafficFlux ρmax (greenshieldsFlux vmax ρmax) := by
  rw [show greenshieldsFlux vmax ρmax = TrafficNetwork.greenshieldsFlux vmax ρmax from
    funext (greenshieldsFlux_eq_trafficNetwork vmax ρmax)]
  exact TrafficNetwork.isConcaveTrafficFlux_greenshieldsFlux hvmax hρmax

theorem greenshieldsFlux_zero (vmax ρmax : ℝ) : greenshieldsFlux vmax ρmax 0 = 0 := by simp
theorem greenshieldsFlux_rhomax (vmax : ℝ) {ρmax : ℝ} (hρmax : ρmax ≠ 0) :
    greenshieldsFlux vmax ρmax ρmax = 0 := by simp [div_self hρmax]

/-- Strict concavity of `greenshieldsFlux` on $\mathbb{R}$ when $v^{\max}, \rho^{\max} > 0$. -/
theorem strictConcaveOn_greenshieldsFlux {vmax ρmax : ℝ} (hvmax : 0 < vmax) (hρmax : 0 < ρmax) :
    StrictConcaveOn ℝ univ (greenshieldsFlux vmax ρmax) := by
  refine LinearOrder.strictConcaveOn_of_lt convex_univ fun x _ y _ hxy a b ha hb hab ↦ ?_
  have hb_eq : b = 1 - a := by linarith
  have hdiff : greenshieldsFlux vmax ρmax (a • x + b • y) -
      (a • greenshieldsFlux vmax ρmax x + b • greenshieldsFlux vmax ρmax y) =
      (vmax / ρmax) * a * b * (y - x) ^ 2 := by
    simp only [smul_eq_mul, greenshieldsFlux_apply, greenshieldsVelocity_apply, hb_eq]
    field_simp [hρmax.ne']; ring
  have hpos : 0 < (vmax / ρmax) * a * b * (y - x) ^ 2 :=
    mul_pos (mul_pos (mul_pos (div_pos hvmax hρmax) ha) hb) (sq_pos_of_pos (sub_pos.mpr hxy))
  linarith

/-- Unique global maximum of `greenshieldsFlux` at critical density $\rho^{\max} / 2$ with road
capacity $v^{\max} \rho^{\max} / 4$. -/
theorem greenshieldsFlux_max {vmax ρmax : ℝ} (hvmax : 0 < vmax) (hρmax : 0 < ρmax) :
    greenshieldsFlux vmax ρmax (ρmax / 2) = vmax * ρmax / 4 ∧
      ∀ ρ : ℝ, greenshieldsFlux vmax ρmax ρ ≤ vmax * ρmax / 4 ∧
        (greenshieldsFlux vmax ρmax ρ = vmax * ρmax / 4 ↔ ρ = ρmax / 2) := by
  have hid (ρ : ℝ) : vmax * ρmax / 4 - greenshieldsFlux vmax ρmax ρ =
      (vmax / ρmax) * (ρ - ρmax / 2) ^ 2 := by
    rw [greenshieldsFlux_apply, greenshieldsVelocity_apply]; field_simp [hρmax.ne']; ring
  have hc : 0 < vmax / ρmax := div_pos hvmax hρmax
  refine ⟨by have h := hid (ρmax / 2); ring_nf at h ⊢; linarith, fun ρ ↦ ⟨?_, ?_, ?_⟩⟩
  · nlinarith [hid ρ, sq_nonneg (ρ - ρmax / 2)]
  · intro heq; linarith [sq_eq_zero_iff.mp (by nlinarith [hid ρ] : (ρ - ρmax / 2) ^ 2 = 0)]
  · rintro rfl; have h := hid (ρmax / 2); ring_nf at h ⊢; linarith

/-- Three-parameter smooth fundamental-diagram flow curve $f_{\alpha, \lambda, p}(\rho)$. -/
noncomputable def threeParamFlux (α lam p ρmax ρ : ℝ) : ℝ :=
  α * (Real.sqrt (1 + (lam * p) ^ 2) +
    (Real.sqrt (1 + (lam * (1 - p)) ^ 2) - Real.sqrt (1 + (lam * p) ^ 2)) * (ρ / ρmax) -
    Real.sqrt (1 + (lam * (ρ / ρmax - p)) ^ 2))
theorem threeParamFlux_def (α lam p ρmax : ℝ) :
    threeParamFlux α lam p ρmax = fun ρ ↦
      α * (Real.sqrt (1 + (lam * p) ^ 2) +
        (Real.sqrt (1 + (lam * (1 - p)) ^ 2) - Real.sqrt (1 + (lam * p) ^ 2)) * (ρ / ρmax) -
        Real.sqrt (1 + (lam * (ρ / ρmax - p)) ^ 2)) := by rfl
@[simp, grind =] theorem threeParamFlux_apply (α lam p ρmax ρ : ℝ) :
    threeParamFlux α lam p ρmax ρ =
      α * (Real.sqrt (1 + (lam * p) ^ 2) +
        (Real.sqrt (1 + (lam * (1 - p)) ^ 2) - Real.sqrt (1 + (lam * p) ^ 2)) * (ρ / ρmax) -
        Real.sqrt (1 + (lam * (ρ / ρmax - p)) ^ 2)) := by rfl

/-- First derivative $f'_{\alpha, \lambda, p}(\rho)$ of `threeParamFlux`. -/
noncomputable def threeParamFluxDeriv (α lam p ρmax ρ : ℝ) : ℝ :=
  (α / ρmax) * (Real.sqrt (1 + (lam * (1 - p)) ^ 2) - Real.sqrt (1 + (lam * p) ^ 2) -
    lam * (lam * (ρ / ρmax - p)) / Real.sqrt (1 + (lam * (ρ / ρmax - p)) ^ 2))
@[simp, grind =] theorem threeParamFluxDeriv_apply (α lam p ρmax ρ : ℝ) :
    threeParamFluxDeriv α lam p ρmax ρ =
      (α / ρmax) * (Real.sqrt (1 + (lam * (1 - p)) ^ 2) - Real.sqrt (1 + (lam * p) ^ 2) -
        lam * (lam * (ρ / ρmax - p)) / Real.sqrt (1 + (lam * (ρ / ρmax - p)) ^ 2)) := by rfl

theorem threeParamFlux_zero (α lam p ρmax : ℝ) : threeParamFlux α lam p ρmax 0 = 0 := by simp
theorem threeParamFlux_rhomax (α lam p : ℝ) {ρmax : ℝ} (hρmax : ρmax ≠ 0) :
    threeParamFlux α lam p ρmax ρmax = 0 := by rw [threeParamFlux_apply, div_self hρmax]; ring

private theorem hasDerivAt_threeParamAffine (lam p ρmax ρ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ lam * (r / ρmax - p)) (lam / ρmax) ρ :=
  (((hasDerivAt_id ρ).div_const ρmax).sub_const p |>.const_mul lam).congr_deriv (by ring)

private theorem hasDerivAt_sqrt_one_add_sq (u : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.sqrt (1 + z ^ 2)) (u / Real.sqrt (1 + u ^ 2)) u := by
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hquad : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add 1
  refine ((Real.hasDerivAt_sqrt hpos.ne').comp u hquad).congr_deriv ?_
  field_simp [(Real.sqrt_pos.mpr hpos).ne']

/-- Exact differentiation of `threeParamFlux` on $\mathbb{R}$ when $\rho^{\max} \ne 0$. -/
theorem hasDerivAt_threeParamFlux (α lam p : ℝ) {ρmax : ℝ} (hρmax : ρmax ≠ 0) (ρ : ℝ) :
    HasDerivAt (threeParamFlux α lam p ρmax) (threeParamFluxDeriv α lam p ρmax ρ) ρ := by
  rw [threeParamFlux_def, threeParamFluxDeriv_apply]
  let c0 := Real.sqrt (1 + (lam * p) ^ 2); let c1 := Real.sqrt (1 + (lam * (1 - p)) ^ 2) - c0
  let u : ℝ → ℝ := fun r ↦ lam * (r / ρmax - p)
  have hsqrt := (hasDerivAt_sqrt_one_add_sq (u ρ)).comp ρ (hasDerivAt_threeParamAffine lam p ρmax ρ)
  have haff : HasDerivAt (fun r : ℝ ↦ c0 + c1 * (r / ρmax)) (c1 / ρmax) ρ := by
    simpa [div_eq_mul_inv] using (((hasDerivAt_id ρ).div_const ρmax).const_mul c1).const_add c0
  refine ((haff.sub hsqrt).const_mul α).congr_deriv ?_; dsimp [c0, c1, u]
  field_simp [hρmax, (Real.sqrt_pos.mpr (by positivity : 0 < 1 + (lam * (ρ / ρmax - p)) ^ 2)).ne']

private theorem hasDerivAt_div_sqrt_one_add_sq (u : ℝ) :
    HasDerivAt (fun z : ℝ ↦ z / Real.sqrt (1 + z ^ 2))
      (1 / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))) u := by
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr hpos
  refine ((hasDerivAt_id' u).div (hasDerivAt_sqrt_one_add_sq u) hs_pos.ne').congr_deriv ?_
  have hsq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt hpos.le
  rw [hsq]; field_simp [hs_pos.ne', hpos.ne']; nlinarith [hsq]

private theorem strictAnti_threeParamFluxDeriv {α lam : ℝ} (p : ℝ) {ρmax : ℝ}
    (hα : 0 < α) (hlam : lam ≠ 0) (hρmax : 0 < ρmax) :
    StrictAnti (threeParamFluxDeriv α lam p ρmax) := by
  refine strictAnti_of_deriv_neg fun ρ ↦ ?_
  let u : ℝ → ℝ := fun r ↦ lam * (r / ρmax - p)
  have hphi :=
    (hasDerivAt_div_sqrt_one_add_sq (u ρ)).comp ρ (hasDerivAt_threeParamAffine lam p ρmax ρ)
  let c := Real.sqrt (1 + (lam * (1 - p)) ^ 2) - Real.sqrt (1 + (lam * p) ^ 2)
  have hd2 : HasDerivAt (threeParamFluxDeriv α lam p ρmax) ((α / ρmax) * (0 - lam *
      ((1 / ((1 + (u ρ) ^ 2) * Real.sqrt (1 + (u ρ) ^ 2))) * (lam / ρmax)))) ρ := by
    have hrewrite : threeParamFluxDeriv α lam p ρmax =
        fun r ↦ (α / ρmax) * (c - lam * (u r / Real.sqrt (1 + (u r) ^ 2))) := by
      ext r; simp [threeParamFluxDeriv_apply, c, u, mul_div_assoc]
    rw [hrewrite]; exact ((hasDerivAt_const ρ c).sub (hphi.const_mul lam)).const_mul (α / ρmax)
  rw [hd2.deriv]
  have h1 : 0 < 1 + (u ρ) ^ 2 := by positivity
  have h2 : 0 < Real.sqrt (1 + (u ρ) ^ 2) := Real.sqrt_pos.mpr h1
  have hnum_pos : 0 < (α * lam ^ 2) / (ρmax ^ 2 * ((1 + (u ρ) ^ 2) *
      Real.sqrt (1 + (u ρ) ^ 2))) :=
    div_pos (mul_pos hα (sq_pos_of_ne_zero hlam)) (mul_pos (sq_pos_of_pos hρmax) (mul_pos h1 h2))
  have heq : (α / ρmax) * (0 - lam * ((1 / ((1 + (u ρ) ^ 2) * Real.sqrt (1 + (u ρ) ^ 2))) *
      (lam / ρmax))) = -((α * lam ^ 2) / (ρmax ^ 2 * ((1 + (u ρ) ^ 2) *
      Real.sqrt (1 + (u ρ) ^ 2)))) := by field_simp [hρmax.ne', h1.ne', h2.ne']; ring
  linarith

/-- Strict concavity of `threeParamFlux` on $\mathbb{R}$ when $\alpha > 0$, $\lambda \ne 0$, and
$\rho^{\max} > 0$. -/
theorem strictConcaveOn_threeParamFlux {α lam : ℝ} (p : ℝ) {ρmax : ℝ}
    (hα : 0 < α) (hlam : lam ≠ 0) (hρmax : 0 < ρmax) :
    StrictConcaveOn ℝ univ (threeParamFlux α lam p ρmax) := by
  have hdiff : Differentiable ℝ (threeParamFlux α lam p ρmax) :=
    fun ρ ↦ (hasDerivAt_threeParamFlux α lam p hρmax.ne' ρ).differentiableAt
  have hderiv_eq : deriv (threeParamFlux α lam p ρmax) = threeParamFluxDeriv α lam p ρmax :=
    funext fun ρ ↦ (hasDerivAt_threeParamFlux α lam p hρmax.ne' ρ).deriv
  have hanti := strictAnti_threeParamFluxDeriv p hα hlam hρmax
  rw [← hderiv_eq] at hanti; exact hanti.strictConcaveOn_univ_of_deriv hdiff.continuous

/-- `threeParamFlux` satisfies `TrafficNetwork.IsConcaveTrafficFlux` on $[0, \rho^{\max}]$ when
$\alpha > 0$, $\lambda \ne 0$, and $\rho^{\max} > 0$. -/
theorem isConcaveTrafficFlux_threeParamFlux {α lam : ℝ} (p : ℝ) {ρmax : ℝ}
    (hα : 0 < α) (hlam : lam ≠ 0) (hρmax : 0 < ρmax) :
    TrafficNetwork.IsConcaveTrafficFlux ρmax (threeParamFlux α lam p ρmax) := by
  rw [TrafficNetwork.isConcaveTrafficFlux_iff]
  refine ⟨hρmax, ?_, ⟨convex_Icc (0 : ℝ) ρmax, fun x _ y _ hxy a b ha hb hab ↦
      (strictConcaveOn_threeParamFlux p hα hlam hρmax).2 (mem_univ x) (mem_univ y) hxy ha hb hab⟩,
    threeParamFlux_zero α lam p ρmax, threeParamFlux_rhomax α lam p hρmax.ne'⟩
  have hcont : Continuous (threeParamFluxDeriv α lam p ρmax) := continuous_const.mul
    (continuous_const.sub (Continuous.div (continuous_const.mul (continuous_const.mul
      ((continuous_id.div_const ρmax).sub continuous_const))) (Continuous.sqrt
      (continuous_const.add ((continuous_const.mul ((continuous_id.div_const ρmax).sub
      continuous_const)).pow 2))) fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  let K : NNReal := ⟨max C 0, le_max_right C 0⟩
  refine ⟨K, Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (C := K) (convex_Icc (0 : ℝ) ρmax)
    (fun r _ ↦ (hasDerivAt_threeParamFlux α lam p hρmax.ne' r).hasDerivWithinAt) fun r hr ↦ ?_⟩
  change ‖threeParamFluxDeriv α lam p ρmax r‖ ≤ max C 0; exact (hC r hr).trans (le_max_left C 0)

/-- Existence and uniqueness of the critical density $\sigma \in (0, \rho^{\max})$ maximizing
`threeParamFlux` on $[0, \rho^{\max}]$. -/
theorem existsUnique_criticalDensity_threeParamFlux {α lam : ℝ} (p : ℝ) {ρmax : ℝ}
    (hα : 0 < α) (hlam : lam ≠ 0) (hρmax : 0 < ρmax) :
    ∃! σ, σ ∈ Ioo 0 ρmax ∧ IsMaxOn (threeParamFlux α lam p ρmax) (Icc 0 ρmax) σ := by
  have hf := isConcaveTrafficFlux_threeParamFlux p hα hlam hρmax
  exact ⟨TrafficNetwork.fluxMaximizer (threeParamFlux α lam p ρmax) ρmax,
    ⟨hf.fluxMaximizer_mem_Ioo, hf.isMaxOn_fluxMaximizer⟩,
    fun σ ⟨hσ, hmax⟩ ↦ hf.eq_fluxMaximizer_of_isMaxOn (Ioo_subset_Icc_self hσ) hmax⟩

/-- Strict positivity of `threeParamFlux` on $(0, \rho^{\max})$ when $\alpha, \rho^{\max} > 0$ and
$\lambda \ne 0$. -/
theorem threeParamFlux_pos_on_Ioo {α lam : ℝ} (p : ℝ) {ρmax ρ : ℝ}
    (hα : 0 < α) (hlam : lam ≠ 0) (hρmax : 0 < ρmax) (hρ : ρ ∈ Ioo 0 ρmax) :
    0 < threeParamFlux α lam p ρmax ρ := by
  let a := 1 - ρ / ρmax; let b := ρ / ρmax
  have ha : 0 < a := by dsimp [a]; linarith [(div_lt_one hρmax).mpr hρ.2]
  have hineq := (strictConcaveOn_threeParamFlux p hα hlam hρmax).2 (mem_univ (0 : ℝ))
    (mem_univ ρmax) hρmax.ne ha (div_pos hρ.1 hρmax) (by dsimp [a, b]; ring)
  rw [show a • (0 : ℝ) + b • ρmax = ρ from by dsimp [a, b]; simp [div_mul_cancel₀ _ hρmax.ne'],
    threeParamFlux_zero, threeParamFlux_rhomax α lam p hρmax.ne'] at hineq; simpa using hineq

/-- Desired velocity profile $V_{\alpha, \lambda, p}(\rho)$ associated with `threeParamFlux`. -/
noncomputable def threeParamVelocity (α lam p ρmax ρ : ℝ) : ℝ :=
  if ρ = 0 then threeParamFluxDeriv α lam p ρmax 0 else threeParamFlux α lam p ρmax ρ / ρ
@[simp, grind =] theorem threeParamVelocity_apply (α lam p ρmax ρ : ℝ) :
    threeParamVelocity α lam p ρmax ρ =
      if ρ = 0 then threeParamFluxDeriv α lam p ρmax 0
      else threeParamFlux α lam p ρmax ρ / ρ := by rfl

/-- Jam-density vanishing $V_{\alpha, \lambda, p}(\rho^{\max}) = 0$ when $\rho^{\max} \ne 0$. -/
theorem threeParamVelocity_rhomax {α lam p ρmax : ℝ} (hρmax : ρmax ≠ 0) :
    threeParamVelocity α lam p ρmax ρmax = 0 := by
  simp only [threeParamVelocity_apply, hρmax, ↓reduceIte, threeParamFlux_rhomax α lam p hρmax,
    zero_div]

/-- Strict monotonicity (decreasing) of `threeParamVelocity` on $[0, \rho^{\max}]$ when
$\alpha > 0$, $\lambda \ne 0$, and $\rho^{\max} > 0$. -/
theorem strictAntiOn_threeParamVelocity {α lam : ℝ} (p : ℝ) {ρmax : ℝ}
    (hα : 0 < α) (hlam : lam ≠ 0) (hρmax : 0 < ρmax) :
    StrictAntiOn (threeParamVelocity α lam p ρmax) (Icc 0 ρmax) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rcases eq_or_lt_of_le hr₁.1 with rfl | hr₁_pos
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (threeParamFlux α lam p ρmax)
      (threeParamFluxDeriv α lam p ρmax) hlt
      (fun r _ ↦ (hasDerivAt_threeParamFlux α lam p hρmax.ne' r).continuousAt.continuousWithinAt)
      (fun r _ ↦ hasDerivAt_threeParamFlux α lam p hρmax.ne' r)
    rw [threeParamFlux_zero, sub_zero, sub_zero] at hslope
    simp only [threeParamVelocity_apply, hlt.ne', ↓reduceIte, ← hslope]
    exact strictAnti_threeParamFluxDeriv p hα hlam hρmax hc.1
  · have hr₂_pos : 0 < r₂ := hr₁_pos.trans hlt
    let a := 1 - r₁ / r₂; let b := r₁ / r₂
    have ha : 0 < a := by dsimp [a]; linarith [(div_lt_one hr₂_pos).mpr hlt]
    have hineq := (strictConcaveOn_threeParamFlux p hα hlam hρmax).2 (mem_univ (0 : ℝ))
      (mem_univ r₂) hr₂_pos.ne ha (div_pos hr₁_pos hr₂_pos) (by dsimp [a, b]; ring)
    rw [show a • (0 : ℝ) + b • r₂ = r₁ from by dsimp [a, b]; simp [div_mul_cancel₀ _ hr₂_pos.ne'],
      threeParamFlux_zero, smul_zero, zero_add, smul_eq_mul] at hineq
    simp only [threeParamVelocity_apply, hr₂_pos.ne', hr₁_pos.ne', ↓reduceIte]
    exact (lt_div_iff₀ hr₁_pos).mpr (by
      rw [show threeParamFlux α lam p ρmax r₂ / r₂ * r₁ =
        b * threeParamFlux α lam p ρmax r₂ from by dsimp [b]; ring]; linarith)

/-- Free-flow positivity $V_{\alpha, \lambda, p}(0) > 0$ when $\alpha > 0$, $\lambda \ne 0$, and
$\rho^{\max} > 0$. -/
theorem threeParamVelocity_zero_pos {α lam : ℝ} (p : ℝ) {ρmax : ℝ}
    (hα : 0 < α) (hlam : lam ≠ 0) (hρmax : 0 < ρmax) :
    0 < threeParamVelocity α lam p ρmax 0 := by
  have hlt := strictAntiOn_threeParamVelocity p hα hlam hρmax
    ⟨le_rfl, hρmax.le⟩ ⟨hρmax.le, le_rfl⟩ hρmax
  rwa [threeParamVelocity_rhomax hρmax.ne'] at hlt

/-- Continuity of `threeParamVelocity` at $\rho = 0$ when $\rho^{\max} \ne 0$. -/
theorem continuousAt_threeParamVelocity_zero (α lam p : ℝ) {ρmax : ℝ} (hρmax : ρmax ≠ 0) :
    ContinuousAt (threeParamVelocity α lam p ρmax) 0 := by
  rw [← continuousWithinAt_compl_self]
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_threeParamFlux α lam p hρmax 0)
  have hzero : threeParamVelocity α lam p ρmax 0 = threeParamFluxDeriv α lam p ρmax 0 := by simp
  rw [ContinuousWithinAt, hzero]; refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp [threeParamVelocity_apply, mem_compl_singleton_iff.mp hr, smul_eq_mul, inv_mul_eq_div]

/-- Least-squares objective $\sum_i |f_{\alpha, \lambda, p}(\tilde{\rho}_i) - \tilde{f}_i|^2$. -/
noncomputable def threeParamLeastSquaresObj {n : ℕ} (ρObs fObs : Fin n → ℝ)
    (ρmax α lam p : ℝ) : ℝ :=
  ∑ i : Fin n, (threeParamFlux α lam p ρmax (ρObs i) - fObs i) ^ 2
@[simp, grind =] theorem threeParamLeastSquaresObj_apply {n : ℕ} (ρObs fObs : Fin n → ℝ)
    (ρmax α lam p : ℝ) : threeParamLeastSquaresObj ρObs fObs ρmax α lam p =
      ∑ i : Fin n, (threeParamFlux α lam p ρmax (ρObs i) - fObs i) ^ 2 := by rfl

theorem threeParamLeastSquaresObj_eq_zero_iff {n : ℕ} (ρObs fObs : Fin n → ℝ) (ρmax α lam p : ℝ) :
    threeParamLeastSquaresObj ρObs fObs ρmax α lam p = 0 ↔
      ∀ i : Fin n, threeParamFlux α lam p ρmax (ρObs i) = fObs i := by
  rw [threeParamLeastSquaresObj_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

/-! ### Global equilibria, stationary-state conditions, and $\alpha = 0$ remark -/

/-- Global steady-state equilibrium of Model 1 ($S_j = C_j = R_j = 0$ in every lane). -/
def IsModel1GlobalEquilibrium {J : ℕ}
    (prob : (Fin J → ℝ) → (Fin J → ℝ) → Fin J → Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ)
    (V : Fin J → ℝ → ℝ) (ρmax : ℝ) (vmax ρBar vBar : Fin J → ℝ) : Prop :=
  ∀ j : Fin J, ρBar j ∈ Ioc 0 ρmax ∧ vBar j ∈ Ioc 0 (vmax j) ∧
    massSource (prob ρBar vBar j) A ρBar j = 0 ∧ convectiveCoupling (prob ρBar vBar j) j = 0 ∧
    relaxationShift (prob ρBar vBar j) A V ρBar j = 0
@[simp, grind =] theorem isModel1GlobalEquilibrium_iff {J : ℕ}
    (prob : (Fin J → ℝ) → (Fin J → ℝ) → Fin J → Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ)
    (V : Fin J → ℝ → ℝ) (ρmax : ℝ) (vmax ρBar vBar : Fin J → ℝ) :
    IsModel1GlobalEquilibrium prob A V ρmax vmax ρBar vBar ↔
      ∀ j : Fin J, ρBar j ∈ Ioc 0 ρmax ∧ vBar j ∈ Ioc 0 (vmax j) ∧
        massSource (prob ρBar vBar j) A ρBar j = 0 ∧ convectiveCoupling (prob ρBar vBar j) j = 0 ∧
        relaxationShift (prob ρBar vBar j) A V ρBar j = 0 := by rfl

/-- Global steady-state equilibrium of Model 2 ($S_j = Q_j = 0$ in every lane). -/
def IsModel2GlobalEquilibrium {J : ℕ}
    (prob : (Fin J → ℝ) → (Fin J → ℝ) → Fin J → Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ)
    (P : ℝ → ℝ) (ρmax : ℝ) (vmax ρBar vBar : Fin J → ℝ) : Prop :=
  ∀ j : Fin J, ρBar j ∈ Ioc 0 ρmax ∧ vBar j ∈ Ioc 0 (vmax j) ∧
    massSource (prob ρBar vBar j) A ρBar j = 0 ∧
    momentumSource (prob ρBar vBar j) A P ρBar vBar j = 0
@[simp, grind =] theorem isModel2GlobalEquilibrium_iff {J : ℕ}
    (prob : (Fin J → ℝ) → (Fin J → ℝ) → Fin J → Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ)
    (P : ℝ → ℝ) (ρmax : ℝ) (vmax ρBar vBar : Fin J → ℝ) :
    IsModel2GlobalEquilibrium prob A P ρmax vmax ρBar vBar ↔
      ∀ j : Fin J, ρBar j ∈ Ioc 0 ρmax ∧ vBar j ∈ Ioc 0 (vmax j) ∧
        massSource (prob ρBar vBar j) A ρBar j = 0 ∧
        momentumSource (prob ρBar vBar j) A P ρBar vBar j = 0 := by rfl

/-- Sufficient stationary-state theorem under spatial flux constancy $\partial_x (\rho_j v_j) = 0$,
desired-velocity balance $v_j = V_j(\rho_j)$, and spatial velocity constancy $\partial_x v_j = 0$
in an inactive lane-changing regime. -/
theorem stationary_equilibrium_of_conditions_C1_C3 {J : ℕ}
    (g : ℝ → ℝ) (η μ : ℝ) (A : ℝ → ℝ → ℝ) (P P' : ℝ → ℝ) (V : Fin J → ℝ → ℝ)
    (ρmax α ν : ℝ) (vmax : Fin J → ℝ) {ρ v : Fin J → ℝ → ℝ}
    (hDiffρ : ∀ j, Differentiable ℝ (ρ j)) (hDiffv : ∀ j, Differentiable ℝ (v j))
    (hC1 : ∀ j x, deriv (fun y ↦ ρ j y * v j y) x = 0)
    (hC2 : ∀ j x, v j x = V j (ρ j x)) (hC3 : ∀ j x, deriv (v j) x = 0)
    (hρRange : ∀ j x, ρ j x ∈ Ioc 0 ρmax) (hvRange : ∀ j x, v j x ∈ Ioc 0 (vmax j))
    (hNoLC : ∀ x : ℝ, ∀ h : Fin J, ∀ k ∈ interactingLanes h,
      ¬ ((1 + η) * v h x < v k x ∧ ρ k x < μ)) :
    ((∀ j x, v j x = v j 0) ∧ (∀ j x, ρ j x = ρ j 0)) ∧
      (IsModel1GlobalEquilibrium (laneEventProb g η μ) A V ρmax vmax
          (fun j ↦ ρ j 0) (fun j ↦ v j 0) ∧
        IsModel2GlobalEquilibrium (laneEventProb g η μ) A P ρmax vmax
          (fun j ↦ ρ j 0) (fun j ↦ v j 0)) ∧
      ∀ j t x,
        deriv (fun _ : ℝ ↦ ρ j x) t = 0 ∧ deriv (fun _ : ℝ ↦ v j x) t = 0 ∧
          quasilinearMassResidual (laneEventProb g η μ) A ν
            (fun k _ y ↦ ρ k y) (fun k _ y ↦ v k y) j t x = 0 ∧
          model1QuasilinearVelResidual (laneEventProb g η μ) A P' V α
            (fun k _ y ↦ ρ k y) (fun k _ y ↦ v k y) j t x = 0 ∧
          model2QuasilinearVelResidual (laneEventProb g η μ) A P P' V α ν
            (fun k _ y ↦ ρ k y) (fun k _ y ↦ v k y) j t x = 0 := by
  have hvConst (j : Fin J) (x : ℝ) := is_const_of_deriv_eq_zero (hDiffv j) (hC3 j) x 0
  have hderivρ (j : Fin J) (x : ℝ) : deriv (ρ j) x = 0 := by
    have hprod := deriv_mul (hDiffρ j x) (hDiffv j x)
    change deriv (fun y ↦ ρ j y * v j y) x = deriv (ρ j) x * v j x + ρ j x * deriv (v j) x at hprod
    rw [hC1 j x, hC3 j x, mul_zero, add_zero] at hprod
    exact (mul_eq_zero.mp hprod.symm).resolve_right (hvRange j x).1.ne'
  have hρConst (j : Fin J) (x : ℝ) := is_const_of_deriv_eq_zero (hDiffρ j) (hderivρ j) x 0
  have hcoup := fun x j ↦ coupling_terms_eq_zero_of_prob_zero A P V (fun m ↦ ρ m x) (fun m ↦ v m x)
    (prob := laneEventProb g η μ (fun m ↦ ρ m x) (fun m ↦ v m x) j)
    (fun j' _ ↦ ⟨laneEventProb_eq_zero_of_inactive g η μ (hNoLC x) j j' j,
      laneEventProb_eq_zero_of_inactive g η μ (hNoLC x) j j j'⟩)
  refine ⟨⟨hvConst, hρConst⟩, ⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun j t x ↦ ?_⟩
  · rcases hcoup 0 j with ⟨hS, hC, hR, _⟩; exact ⟨hρRange j 0, hvRange j 0, hS, hC, hR⟩
  · rcases hcoup 0 j with ⟨hS, _, _, hQ⟩; exact ⟨hρRange j 0, hvRange j 0, hS, hQ⟩
  · rcases hcoup x j with ⟨hS, hC, hR, hQ⟩
    refine ⟨deriv_const t (ρ j x), deriv_const t (v j x), ?_, ?_, ?_⟩
    · rw [quasilinearMassResidual_apply, deriv_const, hderivρ j x, hC3 j x, hS]; ring
    · rw [model1QuasilinearVelResidual_apply, deriv_const, hC3 j x, hC2 j x, hC, hR]; ring
    · rw [model2QuasilinearVelResidual_apply, model2NonRelaxVelSource_apply, deriv_const,
        hC3 j x, hC2 j x, hS, hQ]; ring

/-- Non-degenerate two-lane ($J = 2$) intended-domain global equilibrium witness with distinct
lane speed limits $v^{\max} = (7/10, 1)$, Greenshields desired velocities, $\overline{\rho} =
(3/5, 3/5)$, $\overline{v} = (7/25, 2/5)$, $\eta = 1/10$, and $\mu = 1/2$. -/
theorem twoLane_greenshields_globalEquilibrium_witness
    (A : ℝ → ℝ → ℝ) (P P' : ℝ → ℝ) (α ν : ℝ) :
    let vmax : Fin 2 → ℝ := ![7 / 10, 1]
    let V : Fin 2 → ℝ → ℝ := fun j r ↦ greenshieldsVelocity (vmax j) 1 r
    let ρBar : Fin 2 → ℝ := ![3 / 5, 3 / 5]; let vBar : Fin 2 → ℝ := ![7 / 25, 2 / 5]
    let ρProf : Fin 2 → ℝ → ℝ := fun j _ ↦ ρBar j; let vProf : Fin 2 → ℝ → ℝ := fun j _ ↦ vBar j
    let prob := laneEventProb (linearTransferFraction 1) (1 / 10) (1 / 2)
    (∀ j, Differentiable ℝ (ρProf j)) ∧ (∀ j, Differentiable ℝ (vProf j)) ∧
      (∀ j x, deriv (fun y ↦ ρProf j y * vProf j y) x = 0) ∧
      (∀ j x, vProf j x = V j (ρProf j x)) ∧ (∀ j x, deriv (vProf j) x = 0) ∧
      (∀ j x, ρProf j x ∈ Ioc 0 1) ∧ (∀ j x, vProf j x ∈ Ioc 0 (vmax j)) ∧
      (∀ x : ℝ, ∀ h : Fin 2, ∀ k ∈ interactingLanes h,
        ¬ ((1 + 1 / 10) * vProf h x < vProf k x ∧ ρProf k x < 1 / 2)) ∧
      IsModel1GlobalEquilibrium prob A V 1 vmax ρBar vBar ∧
      IsModel2GlobalEquilibrium prob A P 1 vmax ρBar vBar ∧
      ∀ j t x,
        quasilinearMassResidual prob A ν
          (fun k _ y ↦ ρProf k y) (fun k _ y ↦ vProf k y) j t x = 0 ∧
        model1QuasilinearVelResidual prob A P' V α
          (fun k _ y ↦ ρProf k y) (fun k _ y ↦ vProf k y) j t x = 0 ∧
        model2QuasilinearVelResidual prob A P P' V α ν
          (fun k _ y ↦ ρProf k y) (fun k _ y ↦ vProf k y) j t x = 0 := by
  intro vmax V ρBar vBar ρProf vProf prob
  have hDiffρ (j : Fin 2) : Differentiable ℝ (ρProf j) := differentiable_const (ρBar j)
  have hDiffv (j : Fin 2) : Differentiable ℝ (vProf j) := differentiable_const (vBar j)
  have hC1 (j : Fin 2) (x : ℝ) := deriv_const x (ρBar j * vBar j)
  have hC2 (j : Fin 2) (x : ℝ) : vProf j x = V j (ρProf j x) := by
    fin_cases j <;> norm_num [ρProf, vProf, ρBar, vBar, V, vmax, greenshieldsVelocity_apply]
  have hC3 (j : Fin 2) (x : ℝ) := deriv_const x (vBar j)
  have hρRange (j : Fin 2) (x : ℝ) : ρProf j x ∈ Ioc 0 1 := by
    fin_cases j <;> norm_num [ρProf, ρBar]
  have hvRange (j : Fin 2) (x : ℝ) : vProf j x ∈ Ioc 0 (vmax j) := by
    fin_cases j <;> norm_num [vProf, vBar, vmax]
  have hNoLC (x : ℝ) (h k : Fin 2) (_ : k ∈ interactingLanes h) :
      ¬ ((1 + 1 / 10) * vProf h x < vProf k x ∧ ρProf k x < 1 / 2) := by
    fin_cases h <;> fin_cases k <;> norm_num [ρProf, vProf, ρBar, vBar]
  have hmain := stationary_equilibrium_of_conditions_C1_C3 (linearTransferFraction 1) (1 / 10)
    (1 / 2) A P P' V 1 α ν vmax hDiffρ hDiffv hC1 hC2 hC3 hρRange hvRange hNoLC
  exact ⟨hDiffρ, hDiffv, hC1, hC2, hC3, hρRange, hvRange, hNoLC, hmain.2.1.1, hmain.2.1.2,
    fun j t x ↦ ⟨(hmain.2.2 j t x).2.2.1, (hmain.2.2 j t x).2.2.2.1, (hmain.2.2 j t x).2.2.2.2⟩⟩

/-- When $\alpha = 0$, the models admit spatially homogeneous global equilibria with zero PDE
residuals whose velocities differ from the desired velocity profile ($\overline{v}_j \ne
V_j(\overline{\rho}_j)$). -/
theorem exists_off_desired_equilibrium_of_alpha_zero (A : ℝ → ℝ → ℝ) (P P' : ℝ → ℝ) (ν : ℝ) :
    let vmax : Fin 2 → ℝ := ![7 / 10, 1]
    let V : Fin 2 → ℝ → ℝ := fun j r ↦ greenshieldsVelocity (vmax j) 1 r
    let prob := laneEventProb (linearTransferFraction 1) (1 / 10) (1 / 2)
    ∃ ρBar vBar : Fin 2 → ℝ,
      IsModel1GlobalEquilibrium prob A V 1 vmax ρBar vBar ∧
      IsModel2GlobalEquilibrium prob A P 1 vmax ρBar vBar ∧
      (∀ j : Fin 2, vBar j ≠ V j (ρBar j)) ∧
      ∀ j t x,
        quasilinearMassResidual prob A ν (fun k _ _ ↦ ρBar k) (fun k _ _ ↦ vBar k) j t x = 0 ∧
        model1QuasilinearVelResidual prob A P' V 0
          (fun k _ _ ↦ ρBar k) (fun k _ _ ↦ vBar k) j t x = 0 ∧
        model2QuasilinearVelResidual prob A P P' V 0 ν
          (fun k _ _ ↦ ρBar k) (fun k _ _ ↦ vBar k) j t x = 0 := by
  intro vmax V prob
  let ρBar : Fin 2 → ℝ := ![3 / 5, 3 / 5]; let vBar : Fin 2 → ℝ := ![1 / 2, 3 / 5]
  have hNoLC (h k : Fin 2) (_ : k ∈ interactingLanes h) :
      ¬ ((1 + 1 / 10) * vBar h < vBar k ∧ ρBar k < 1 / 2) := by
    fin_cases h <;> fin_cases k <;> norm_num [ρBar, vBar]
  have hcoup := fun j : Fin 2 ↦ coupling_terms_eq_zero_of_prob_zero A P V ρBar vBar
    (prob := prob ρBar vBar j) (fun j' _ ↦ ⟨laneEventProb_eq_zero_of_inactive _ _ _ hNoLC j j' j,
      laneEventProb_eq_zero_of_inactive _ _ _ hNoLC j j j'⟩)
  refine ⟨ρBar, vBar, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j t x ↦ ?_⟩
  · rcases hcoup j with ⟨hS, hC, hR, _⟩
    exact ⟨by fin_cases j <;> norm_num [ρBar], by fin_cases j <;> norm_num [vBar, vmax], hS, hC, hR⟩
  · rcases hcoup j with ⟨hS, _, _, hQ⟩
    exact ⟨by fin_cases j <;> norm_num [ρBar], by fin_cases j <;> norm_num [vBar, vmax], hS, hQ⟩
  · fin_cases j <;> norm_num [ρBar, vBar, V, vmax, greenshieldsVelocity_apply]
  · rcases hcoup j with ⟨hS, _, _, hQ⟩
    exact ⟨by rw [quasilinearMassResidual_apply, deriv_const, deriv_const, deriv_const]; exact (by
        change _ - ν * massSource (prob ρBar vBar j) A ρBar j = 0; rw [hS]; ring),
      by rw [model1QuasilinearVelResidual_apply, deriv_const, deriv_const]; ring,
      by rw [model2QuasilinearVelResidual_apply, model2NonRelaxVelSource_apply, deriv_const,
        deriv_const]; change 0 + _ * 0 - (0 * _ + (momentumSource (prob ρBar vBar j) A P ρBar vBar
        j / ρBar j - ν * massSource (prob ρBar vBar j) A ρBar j * _)) = 0; rw [hS, hQ]; ring⟩

/-! ### Numerical scheme: Roe wave-strength projection and semi-implicit IMEX velocity update -/

/-- Courant-Friedrichs-Lewy (CFL) time-step condition $\lambda_{\max} \Delta t \le \Delta x$. -/
def SatisfiesCFL (sMax Δt Δx : ℝ) : Prop := sMax * Δt ≤ Δx
@[simp, grind =] theorem satisfiesCFL_iff (sMax Δt Δx : ℝ) :
    SatisfiesCFL sMax Δt Δx ↔ sMax * Δt ≤ Δx := by rfl

/-- Arithmetic cell-interface Roe average $\bar{u} = \frac{1}{2}(u_L + u_R)$. -/
noncomputable def roeInterfaceMean (uLeft uRight : ℝ) : ℝ := (uLeft + uRight) / 2
@[simp, grind =] theorem roeInterfaceMean_apply (uLeft uRight : ℝ) :
    roeInterfaceMean uLeft uRight = (uLeft + uRight) / 2 := by rfl

/-- Local $2 \times 2$ Roe-linearized Jacobian block covering Model 1
($\sigma = P'(\bar{\rho})(1 - C_j)$) and Model 2 ($\sigma = P'(\bar{\rho})$). -/
def roeLinearizedBlock (ρBar vBar σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![vBar, ρBar], ![0, vBar - ρBar * σ]]
@[simp, grind =] theorem roeLinearizedBlock_apply (ρBar vBar σ : ℝ) :
    roeLinearizedBlock ρBar vBar σ = ![![vBar, ρBar], ![0, vBar - ρBar * σ]] := by rfl

/-- Characteristic speeds $(\bar{v} - \bar{\rho} \sigma, \bar{v})$ of `roeLinearizedBlock`. -/
def roeEigenvalues (ρBar vBar σ : ℝ) : Fin 2 → ℝ := ![vBar - ρBar * σ, vBar]
@[simp, grind =] theorem roeEigenvalues_apply (ρBar vBar σ : ℝ) :
    roeEigenvalues ρBar vBar σ = ![vBar - ρBar * σ, vBar] := by rfl

/-- Right characteristic eigenvectors $\bar{r}_0 = (1, -\sigma)^T$ and $\bar{r}_1 = (1, 0)^T$. -/
def roeEigenvector (σ : ℝ) : Fin 2 → Fin 2 → ℝ := ![![1, -σ], ![1, 0]]
@[simp] theorem roeEigenvector_zero (σ : ℝ) : roeEigenvector σ 0 = ![1, -σ] := by rfl
@[simp] theorem roeEigenvector_one (σ : ℝ) : roeEigenvector σ 1 = ![1, 0] := by rfl

/-- Exact right-eigenvector identity $A \bar{r}_k = \bar{\lambda}_k \bar{r}_k$. -/
theorem roeLinearizedBlock_mulVec_eigenvector (ρBar vBar σ : ℝ) (k : Fin 2) :
    (roeLinearizedBlock ρBar vBar σ).mulVec (roeEigenvector σ k) =
      roeEigenvalues ρBar vBar σ k • roeEigenvector σ k := by
  ext i; fin_cases k <;> fin_cases i <;>
    simp [roeLinearizedBlock_apply, roeEigenvalues_apply, Matrix.mulVec, dotProduct]; ring

/-- Roe characteristic wave-strength weights
$\zeta = (-\Delta U_1 / \sigma,\; \Delta U_0 + \Delta U_1 / \sigma)$. -/
noncomputable def roeWaveStrengths (σ : ℝ) (ΔU : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-ΔU 1 / σ, ΔU 0 + ΔU 1 / σ]
@[simp, grind =] theorem roeWaveStrengths_apply (σ : ℝ) (ΔU : Fin 2 → ℝ) :
    roeWaveStrengths σ ΔU = ![-ΔU 1 / σ, ΔU 0 + ΔU 1 / σ] := by rfl

/-- Existence and uniqueness of the Roe characteristic wave-strength projection
$\sum_k \zeta_k \bar{r}_k = \Delta U$ whenever $\sigma \ne 0$. -/
theorem roeWaveStrengths_decomp_iff {σ : ℝ} (hσ : σ ≠ 0) (ζ ΔU : Fin 2 → ℝ) :
    (∑ k : Fin 2, ζ k • roeEigenvector σ k) = ΔU ↔ ζ = roeWaveStrengths σ ΔU := by
  rw [Fin.sum_univ_two, roeEigenvector_zero, roeEigenvector_one]; constructor
  · intro h; have h0 := congr_fun h 0; have h1 := congr_fun h 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, add_zero] at h0 h1
    ext k; fin_cases k <;> [ (simp only [Fin.zero_eta, roeWaveStrengths_apply,
        Matrix.cons_val_zero]; field_simp [hσ]; nlinarith);
      (simp only [Fin.mk_one, roeWaveStrengths_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
       have h0σ : (ζ 0 + ζ 1) * σ = ΔU 0 * σ := congr_arg (· * σ) h0
       field_simp [hσ]; linarith) ]
  · rintro rfl; ext i; fin_cases i <;> simp [roeWaveStrengths_apply] <;> [ring; field_simp [hσ]]

/-- Right-going Roe upwind fluctuation
$A^+(\Delta U) = \sum_k \zeta_k \max(\bar{\lambda}_k, 0) \bar{r}_k$. -/
noncomputable def roePlusFluctuation (ρBar vBar σ : ℝ) (ΔU : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ∑ k : Fin 2, (roeWaveStrengths σ ΔU k * max (roeEigenvalues ρBar vBar σ k) 0) • roeEigenvector σ k
@[simp, grind =] theorem roePlusFluctuation_apply (ρBar vBar σ : ℝ) (ΔU : Fin 2 → ℝ) :
    roePlusFluctuation ρBar vBar σ ΔU =
      ∑ k : Fin 2, (roeWaveStrengths σ ΔU k * max (roeEigenvalues ρBar vBar σ k) 0) •
        roeEigenvector σ k := by rfl

/-- Left-going Roe upwind fluctuation
$A^-(\Delta U) = \sum_k \zeta_k \min(\bar{\lambda}_k, 0) \bar{r}_k$. -/
noncomputable def roeMinusFluctuation (ρBar vBar σ : ℝ) (ΔU : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ∑ k : Fin 2, (roeWaveStrengths σ ΔU k * min (roeEigenvalues ρBar vBar σ k) 0) • roeEigenvector σ k
@[simp, grind =] theorem roeMinusFluctuation_apply (ρBar vBar σ : ℝ) (ΔU : Fin 2 → ℝ) :
    roeMinusFluctuation ρBar vBar σ ΔU =
      ∑ k : Fin 2, (roeWaveStrengths σ ΔU k * min (roeEigenvalues ρBar vBar σ k) 0) •
        roeEigenvector σ k := by rfl

/-- Agreement of `roePlusFluctuation` with $\sum_{\bar{\lambda}_k > 0} \zeta_k \bar{\lambda}_k
\bar{r}_k$. -/
theorem roePlusFluctuation_eq_sum_pos (ρBar vBar σ : ℝ) (ΔU : Fin 2 → ℝ) :
    roePlusFluctuation ρBar vBar σ ΔU =
      ∑ k : Fin 2, if 0 < roeEigenvalues ρBar vBar σ k then
        (roeWaveStrengths σ ΔU k * roeEigenvalues ρBar vBar σ k) • roeEigenvector σ k else 0 := by
  rw [roePlusFluctuation_apply]; exact Finset.sum_congr rfl fun k _ ↦ by
    split_ifs with hpos <;> [rw [max_eq_left hpos.le];
      rw [max_eq_right (not_lt.mp hpos), mul_zero, zero_smul]]

/-- Agreement of `roeMinusFluctuation` with $\sum_{\bar{\lambda}_k < 0} \zeta_k \bar{\lambda}_k
\bar{r}_k$. -/
theorem roeMinusFluctuation_eq_sum_neg (ρBar vBar σ : ℝ) (ΔU : Fin 2 → ℝ) :
    roeMinusFluctuation ρBar vBar σ ΔU =
      ∑ k : Fin 2, if roeEigenvalues ρBar vBar σ k < 0 then
        (roeWaveStrengths σ ΔU k * roeEigenvalues ρBar vBar σ k) • roeEigenvector σ k else 0 := by
  rw [roeMinusFluctuation_apply]; exact Finset.sum_congr rfl fun k _ ↦ by
    split_ifs with hneg <;> [rw [min_eq_left hneg.le];
      rw [min_eq_right (not_lt.mp hneg), mul_zero, zero_smul]]

/-- Fundamental Roe fluctuation conservation and consistency identity
$A^+(\Delta U) + A^-(\Delta U) = A(\bar{\rho}, \bar{v}, \sigma) \Delta U$ for $\sigma \ne 0$. -/
theorem roePlusFluctuation_add_roeMinusFluctuation (ρBar vBar : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (ΔU : Fin 2 → ℝ) :
    roePlusFluctuation ρBar vBar σ ΔU + roeMinusFluctuation ρBar vBar σ ΔU =
      (roeLinearizedBlock ρBar vBar σ).mulVec ΔU := by
  rw [roePlusFluctuation_apply, roeMinusFluctuation_apply, ← Finset.sum_add_distrib]
  have hsum : (∑ k : Fin 2, ((roeWaveStrengths σ ΔU k * max (roeEigenvalues ρBar vBar σ k) 0) •
      roeEigenvector σ k + (roeWaveStrengths σ ΔU k * min (roeEigenvalues ρBar vBar σ k) 0) •
      roeEigenvector σ k)) = ∑ k : Fin 2, roeWaveStrengths σ ΔU k •
      (roeLinearizedBlock ρBar vBar σ).mulVec (roeEigenvector σ k) := Finset.sum_congr rfl fun k _ ↦
    by rw [← add_smul, ← mul_add, max_add_min, add_zero, mul_smul,
      roeLinearizedBlock_mulVec_eigenvector]
  rw [hsum, Fin.sum_univ_two, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add,
    show roeWaveStrengths σ ΔU 0 • roeEigenvector σ 0 +
      roeWaveStrengths σ ΔU 1 • roeEigenvector σ 1 = ΔU from by
      simpa [Fin.sum_univ_two] using
        (roeWaveStrengths_decomp_iff hσ (roeWaveStrengths σ ΔU) ΔU).mpr rfl]

/-- Roe-type homogeneous hyperbolic cell update
$\tilde{U}_{j,i}^n = U_{j,i}^n - \frac{\Delta t^n}{\Delta x}
\bigl((A^+(\Delta U_j))^n_{i - 1/2} + (A^-(\Delta U_j))^n_{i + 1/2}\bigr)$. -/
noncomputable def roeHomogeneousStep (Δt Δx : ℝ) (U AplusPrev AminusNext : Fin 2 → ℝ) :
    Fin 2 → ℝ := U - (Δt / Δx) • (AplusPrev + AminusNext)
@[simp, grind =] theorem roeHomogeneousStep_apply
    (Δt Δx : ℝ) (U AplusPrev AminusNext : Fin 2 → ℝ) :
    roeHomogeneousStep Δt Δx U AplusPrev AminusNext =
      U - (Δt / Δx) • (AplusPrev + AminusNext) := by rfl

/-- Well-balanced preservation of spatially constant states ($\Delta U = 0$) by the Roe
homogeneous update: $A^+(0) = 0$, $A^-(0) = 0$, and $\tilde{U}_{j,i}^n = U_{j,i}^n$. -/
theorem roeHomogeneousStep_const (Δt Δx ρBar vBar σ : ℝ) (U : Fin 2 → ℝ) :
    roePlusFluctuation ρBar vBar σ 0 = 0 ∧ roeMinusFluctuation ρBar vBar σ 0 = 0 ∧
      roeHomogeneousStep Δt Δx U (roePlusFluctuation ρBar vBar σ 0)
        (roeMinusFluctuation ρBar vBar σ 0) = U := by
  have hp : roePlusFluctuation ρBar vBar σ 0 = 0 := by
    rw [roePlusFluctuation_apply]; exact Finset.sum_eq_zero fun k _ ↦ by fin_cases k <;> simp
  have hm : roeMinusFluctuation ρBar vBar σ 0 = 0 := by
    rw [roeMinusFluctuation_apply]; exact Finset.sum_eq_zero fun k _ ↦ by fin_cases k <;> simp
  exact ⟨hp, hm, by rw [hp, hm, roeHomogeneousStep_apply, add_zero, smul_zero, sub_zero]⟩

/-- Closed-form semi-implicit IMEX velocity update of Model 1:
$v^{n+1} = \frac{\tilde{v}^n + \Delta t \, \alpha V_j(\rho^{n+1})}{1 + \Delta t \, \alpha
(1 - R^n / v^n)}$. -/
noncomputable def model1IMEXVelocityUpdate (Δt α vTilde VρNext vCurr RCurr : ℝ) : ℝ :=
  (vTilde + Δt * α * VρNext) / (1 + Δt * α * (1 - RCurr / vCurr))
@[simp, grind =] theorem model1IMEXVelocityUpdate_apply (Δt α vTilde VρNext vCurr RCurr : ℝ) :
    model1IMEXVelocityUpdate Δt α vTilde VρNext vCurr RCurr =
      (vTilde + Δt * α * VρNext) / (1 + Δt * α * (1 - RCurr / vCurr)) := by rfl

/-- Exact equivalence between the semi-implicit fractional-step equation of Model 1 and
`model1IMEXVelocityUpdate` when $v^n \ne 0$ and $1 + \Delta t \, \alpha (1 - R^n / v^n) \ne 0$. -/
theorem model1IMEXVelocityUpdate_iff {Δt α vTilde VρNext vCurr RCurr vNext : ℝ}
    (hv : vCurr ≠ 0) (hden : 1 + Δt * α * (1 - RCurr / vCurr) ≠ 0) :
    vNext = vTilde + Δt * α * (VρNext - vNext + (vNext / vCurr) * RCurr) ↔
      vNext = model1IMEXVelocityUpdate Δt α vTilde VρNext vCurr RCurr := by
  rw [model1IMEXVelocityUpdate_apply, eq_div_iff hden]
  have hid : vCurr * (vNext - (vTilde + Δt * α * (VρNext - vNext + (vNext / vCurr) * RCurr))) =
      vCurr * (vNext * (1 + Δt * α * (1 - RCurr / vCurr)) - (vTilde + Δt * α * VρNext)) := by
    field_simp [hv]; ring
  rw [← sub_eq_zero, ← mul_eq_zero_iff_left hv, hid, mul_eq_zero_iff_left hv, sub_eq_zero]

/-- Full two-component semi-implicit IMEX state update
$U_{j,i}^{n+1} = (\tilde{\rho}_{j,i}^n + \Delta t^n \nu S_{j,i}^n,\; v_{j,i}^{n+1})^T$
of Model 1. -/
noncomputable def model1IMEXStateUpdate
    (Δt α ν ρTilde vTilde VρNext vCurr SCurr RCurr : ℝ) : Fin 2 → ℝ :=
  ![ρTilde + Δt * ν * SCurr, model1IMEXVelocityUpdate Δt α vTilde VρNext vCurr RCurr]
@[simp, grind =] theorem model1IMEXStateUpdate_apply
    (Δt α ν ρTilde vTilde VρNext vCurr SCurr RCurr : ℝ) :
    model1IMEXStateUpdate Δt α ν ρTilde vTilde VρNext vCurr SCurr RCurr =
      ![ρTilde + Δt * ν * SCurr, model1IMEXVelocityUpdate Δt α vTilde VρNext vCurr RCurr] := by rfl

/-- Exact equivalence between the full two-component IMEX fractional-step equation of Model 1
and `model1IMEXStateUpdate` when $v^n \ne 0$ and $1 + \Delta t \, \alpha (1 - R^n / v^n) \ne 0$. -/
theorem model1IMEXStateUpdate_iff
    {Δt α ν ρTilde vTilde VρNext vCurr SCurr RCurr : ℝ} {UNext : Fin 2 → ℝ}
    (hv : vCurr ≠ 0) (hden : 1 + Δt * α * (1 - RCurr / vCurr) ≠ 0) :
    UNext = ![ρTilde, vTilde] +
        Δt • ![ν * SCurr, α * (VρNext - UNext 1 + (UNext 1 / vCurr) * RCurr)] ↔
      UNext = model1IMEXStateUpdate Δt α ν ρTilde vTilde VρNext vCurr SCurr RCurr := by
  rw [model1IMEXStateUpdate_apply]; simp_rw [funext_iff, Fin.forall_fin_two]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← mul_assoc, ← mul_assoc Δt α, model1IMEXVelocityUpdate_iff hv hden]

/-- Closed-form semi-implicit IMEX velocity update of Model 2:
$v^{n+1} = \frac{\tilde{v}^n + \Delta t (\alpha V_j(\rho^{n+1}) + Q^n / \rho^n -
\nu S^n (P'(\rho^n) + (v^n + P(\rho^n)) / \rho^n))}{1 + \Delta t \, \alpha}$. -/
noncomputable def model2IMEXVelocityUpdate
    (Δt α ν vTilde VρNext ρCurr vCurr PρCurr P'ρCurr SCurr QCurr : ℝ) : ℝ :=
  (vTilde + Δt * (α * VρNext + QCurr / ρCurr -
      ν * SCurr * (P'ρCurr + (vCurr + PρCurr) / ρCurr))) / (1 + Δt * α)
@[simp, grind =] theorem model2IMEXVelocityUpdate_apply
    (Δt α ν vTilde VρNext ρCurr vCurr PρCurr P'ρCurr SCurr QCurr : ℝ) :
    model2IMEXVelocityUpdate Δt α ν vTilde VρNext ρCurr vCurr PρCurr P'ρCurr SCurr QCurr =
      (vTilde + Δt * (α * VρNext + QCurr / ρCurr -
          ν * SCurr * (P'ρCurr + (vCurr + PρCurr) / ρCurr))) / (1 + Δt * α) := by rfl

/-- Exact unconditional equivalence between the semi-implicit fractional-step equation of Model 2
and `model2IMEXVelocityUpdate` for every time step $\Delta t > 0$ and relaxation rate
$\alpha \ge 0$. -/
theorem model2IMEXVelocityUpdate_iff
    {Δt α ν vTilde VρNext ρCurr vCurr PρCurr P'ρCurr SCurr QCurr vNext : ℝ}
    (hΔt : 0 < Δt) (hα : 0 ≤ α) :
    vNext = vTilde + Δt * (α * (VρNext - vNext) + QCurr / ρCurr -
        ν * SCurr * (P'ρCurr + (vCurr + PρCurr) / ρCurr)) ↔
      vNext = model2IMEXVelocityUpdate Δt α ν vTilde VρNext ρCurr vCurr PρCurr P'ρCurr
        SCurr QCurr := by
  rw [model2IMEXVelocityUpdate_apply,
    eq_div_iff (by linarith [mul_nonneg hΔt.le hα] : 1 + Δt * α ≠ 0)]
  constructor <;> intro h <;> linarith

/-- Full two-component semi-implicit IMEX state update
$U_{j,i}^{n+1} = (\tilde{\rho}_{j,i}^n + \Delta t^n \nu S_{j,i}^n,\; v_{j,i}^{n+1})^T$
of Model 2. -/
noncomputable def model2IMEXStateUpdate
    (Δt α ν ρTilde vTilde VρNext ρCurr vCurr PρCurr P'ρCurr SCurr QCurr : ℝ) : Fin 2 → ℝ :=
  ![ρTilde + Δt * ν * SCurr,
    model2IMEXVelocityUpdate Δt α ν vTilde VρNext ρCurr vCurr PρCurr P'ρCurr SCurr QCurr]
@[simp, grind =] theorem model2IMEXStateUpdate_apply
    (Δt α ν ρTilde vTilde VρNext ρCurr vCurr PρCurr P'ρCurr SCurr QCurr : ℝ) :
    model2IMEXStateUpdate Δt α ν ρTilde vTilde VρNext ρCurr vCurr PρCurr P'ρCurr SCurr QCurr =
      ![ρTilde + Δt * ν * SCurr,
        model2IMEXVelocityUpdate Δt α ν vTilde VρNext ρCurr vCurr PρCurr P'ρCurr
          SCurr QCurr] := by rfl

/-- Exact unconditional equivalence between the full two-component IMEX fractional-step equation
of Model 2 and `model2IMEXStateUpdate` for every $\Delta t > 0$ and $\alpha \ge 0$. -/
theorem model2IMEXStateUpdate_iff
    {Δt α ν ρTilde vTilde VρNext ρCurr vCurr PρCurr P'ρCurr SCurr QCurr : ℝ}
    {UNext : Fin 2 → ℝ} (hΔt : 0 < Δt) (hα : 0 ≤ α) :
    UNext = ![ρTilde, vTilde] + Δt • ![ν * SCurr,
        α * (VρNext - UNext 1) + QCurr / ρCurr -
          ν * SCurr * (P'ρCurr + (vCurr + PρCurr) / ρCurr)] ↔
      UNext = model2IMEXStateUpdate Δt α ν ρTilde vTilde VρNext ρCurr vCurr PρCurr P'ρCurr
        SCurr QCurr := by
  rw [model2IMEXStateUpdate_apply]; simp_rw [funext_iff, Fin.forall_fin_two]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← mul_assoc, model2IMEXVelocityUpdate_iff hΔt hα]

end Papers.arxiv_2509_06083
