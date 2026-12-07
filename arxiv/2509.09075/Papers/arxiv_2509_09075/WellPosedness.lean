module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chloe Ngo, Christian Parkinson, Weinan
   Wang, "Optimal Control of an SIR Model with Noncompliance as a Social Contagion",
   arXiv:2509.09075 (v3), https://arxiv.org/abs/2509.09075. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09075.Defs

/-!
# Global Carathéodory Well-Posedness and Control-to-State Operator

Global existence, uniqueness, nonnegativity, and total-population conservation for Carathéodory
solutions of the controlled behavioral SIR system (`\eqref{eq:SIRwithCompliance}`) in Section 2
(`\label{sec:OurModel}`) of Ngo, Parkinson, and Wang (`arXiv:2509.09075v3`).

## Main declarations

* `Papers.«arxiv-2509.09075».IsBehavioralCaratheodorySol`: Carathéodory a.e. solution predicate
  for `\eqref{eq:SIRwithCompliance}` on $[0, T]$.
* `Papers.«arxiv-2509.09075».IsBehavioralCaratheodorySol.eqOn`: pathwise uniqueness on $[0, T]$
  under a.e.-equal admissible controls.
* `Papers.«arxiv-2509.09075».IsBehavioralCaratheodorySol.totalPop_eq`,
  `Papers.«arxiv-2509.09075».IsBehavioralCaratheodorySol.totalPop_le`: exact total-population
  trajectory and uniform upper bound (`\eqref{eq:TOTALPOP}`).
* `Papers.«arxiv-2509.09075».existsUnique_behavioralCaratheodorySol`: Proposition 2.1
  (`\label{prop:exist}`), establishing global existence, uniqueness, and nonnegativity on $[0, T]$.
* `Papers.«arxiv-2509.09075».controlToState`: canonical control-to-state map $\mathcal{S}$.

## Source correspondence

* `Revised_Manuscript1_clean.tex`,
  Section 2 (`\label{sec:OurModel}`):
  * Proposition 2.1 (`\label{prop:exist}`, lines 247–249): `IsBehavioralCaratheodorySol`,
    `existsUnique_behavioralCaratheodorySol`, `controlToState`,
    `isBehavioralCaratheodorySol_controlToState`, `controlToState_eqOn_of_ae_eq`.
  * Total population conservation and bound (`\eqref{eq:TOTALPOP}`, line 251):
    `IsBehavioralCaratheodorySol.totalPop_eq`, `IsBehavioralCaratheodorySol.totalPop_le`.

## Formalization notes

None in this module.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2509_09075

/-! ### Carathéodory Solutions, Proposition 2.1, and Total Population Bound -/

/-- A trajectory `x : ℝ → EuclideanSpace ℝ (Fin 6)` is a Carathéodory a.e. solution of
`\eqref{eq:SIRwithCompliance}` on `[0, T]` starting at `x₀` under control `u` if `0 ≤ T`,
`x 0 = x₀`, `x` is absolutely continuous on `[0, T]`, and `HasDerivAt x (f(x(t), u(t))) t`
holds for Lebesgue-a.e. `t ∈ [0, T]`. -/
def IsBehavioralCaratheodorySol (b δ β γ ξ μStar T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 6)) (u : ℝ → EuclideanSpace ℝ (Fin 4))
    (x : ℝ → EuclideanSpace ℝ (Fin 6)) : Prop :=
  0 ≤ T ∧ x 0 = x₀ ∧ AbsolutelyContinuousOnInterval x 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt x (behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)) t

theorem isBehavioralCaratheodorySol_def (b δ β γ ξ μStar T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 6)) (u : ℝ → EuclideanSpace ℝ (Fin 4))
    (x : ℝ → EuclideanSpace ℝ (Fin 6)) :
    IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u x =
      (0 ≤ T ∧ x 0 = x₀ ∧ AbsolutelyContinuousOnInterval x 0 T ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt x (behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)) t) := by rfl

@[grind =] theorem isBehavioralCaratheodorySol_iff {b δ β γ ξ μStar T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 6)} {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} :
    IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u x ↔
      0 ≤ T ∧ x 0 = x₀ ∧ AbsolutelyContinuousOnInterval x 0 T ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt x (behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)) t := by rfl

theorem IsBehavioralCaratheodorySol.nonneg_horizon {b δ β γ ξ μStar T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 6)} {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u x) : 0 ≤ T :=
  hx.1

theorem IsBehavioralCaratheodorySol.initial {b δ β γ ξ μStar T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 6)} {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u x) : x 0 = x₀ :=
  hx.2.1

theorem IsBehavioralCaratheodorySol.absolutelyContinuousOnInterval {b δ β γ ξ μStar T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 6)} {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u x) :
    AbsolutelyContinuousOnInterval x 0 T :=
  hx.2.2.1

theorem IsBehavioralCaratheodorySol.ae_hasDerivAt {b δ β γ ξ μStar T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 6)} {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u x) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt x (behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)) t :=
  hx.2.2.2

theorem IsBehavioralCaratheodorySol.continuousOn {b δ β γ ξ μStar T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 6)} {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u x) :
    ContinuousOn x (Icc 0 T) :=
  uIcc_of_le hx.1 ▸ hx.2.2.1.continuousOn

theorem IsBehavioralCaratheodorySol.integrableOn_drift {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 6)} {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u)
    (hx : IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u x) :
    IntegrableOn (fun t ↦ behavioralSIRDrift b δ β γ ξ μStar (x t) (u t)) (Icc 0 T) := by
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.bddAbove_image hx.continuousOn.norm
  let R : ℝ := max 0 R₀
  have hx_box : ∀ t ∈ Icc 0 T, x t ∈ ODE.boxCube (Fin 6) (-R) R := by
    intro t ht i
    have hni : |x t i| ≤ R := calc
      |x t i| ≤ ‖x t‖ := PiLp.norm_apply_le (x t) i
      _ ≤ R₀ := hR₀ ⟨t, ht, rfl⟩
      _ ≤ R := le_max_right 0 R₀
    exact abs_le.mp hni
  obtain ⟨_, M, hM, _⟩ :=
    exists_lipschitz_bound_behavioralSIRDrift b δ β γ ξ μStar αMax ηMax μMax νMax R
  have hmeas : AEStronglyMeasurable
      (fun t ↦ behavioralSIRDrift b δ β γ ξ μStar (x t) (u t))
      (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_behavioralSIRDrift b δ β γ ξ μStar
      (hx.continuousOn.aestronglyMeasurable measurableSet_Icc) hu.aestronglyMeasurable
  have hconst : IntegrableOn (fun _ : ℝ ↦ (M : ℝ)) (Icc 0 T) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hu.ae_mem] with t ht hut
  exact hM (x t) (hx_box t ht) (u t) hut

theorem IsBehavioralCaratheodorySol.eq_add_intervalIntegral
    {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 6)} {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u)
    (hx : IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u x) :
    ∀ t ∈ Icc 0 T,
      x t = x₀ + ∫ s in 0..t, behavioralSIRDrift b δ β γ ξ μStar (x s) (u s) := by
  have hint := hx.integrableOn_drift hu
  have hiff := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hx.1 hint).mp ⟨hx.2.2.1, hx.2.2.2⟩
  intro t ht
  rw [← hx.2.1]
  exact hiff t ht

/-- Carathéodory-Lipschitz property of `behavioralSIRDrift` when the state is clamped to
`ODE.boxCube (Fin 6) l R` and the control is clamped to `admissibleControlBox`. -/
private theorem isCaratheodoryLipschitzOn_clamped
    {b δ β γ ξ μStar αMax ηMax μMax νMax l R T : ℝ}
    (hlR : l ≤ R) (hT : 0 ≤ T)
    (hα : 0 ≤ αMax) (hη : 0 ≤ ηMax) (hμ : 0 ≤ μMax) (hν : 0 ≤ νMax)
    {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    ∃ K : ℝ≥0, ODE.IsCaratheodoryLipschitzOn
      (fun t x ↦ behavioralSIRDrift b δ β γ ξ μStar (ODE.clampCube hlR x)
        (clampControl hα hη hμ hν (u t)))
      0 T (fun _ ↦ (K : ℝ)) := by
  let B : ℝ := max (|l|) (|R|)
  obtain ⟨L, M, hM, hL⟩ :=
    exists_lipschitz_bound_behavioralSIRDrift b δ β γ ξ μStar αMax ηMax μMax νMax B
  have hsub : ODE.boxCube (Fin 6) l R ⊆ ODE.boxCube (Fin 6) (-B) B := by
    intro x hx i
    refine ⟨?_, ?_⟩
    · calc -B ≤ -|l| := neg_le_neg (le_max_left _ _)
        _ ≤ l := neg_abs_le l
        _ ≤ x i := (hx i).1
    · calc x i ≤ R := (hx i).2
        _ ≤ |R| := le_abs_self R
        _ ≤ B := le_max_right _ _
  have hu_cl : AEStronglyMeasurable (fun t ↦ clampControl hα hη hμ hν (u t))
      (volume.restrict (Icc 0 T)) :=
    (continuous_clampControl hα hη hμ hν).comp_aestronglyMeasurable hu_meas
  have hconst_L : IntegrableOn (fun _ : ℝ ↦ (L : ℝ)) (Icc 0 T) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hconst_M : IntegrableOn (fun _ : ℝ ↦ (M : ℝ)) (Icc 0 T) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  refine ⟨L, (ODE.isCaratheodoryLipschitzOn_iff _ 0 T _).mpr ⟨hT, hconst_L,
    Eventually.of_forall fun _ ↦ L.coe_nonneg,
    fun _ ↦ aestronglyMeasurable_behavioralSIRDrift b δ β γ ξ μStar aestronglyMeasurable_const
      hu_cl,
    hconst_M.mono'
      (aestronglyMeasurable_behavioralSIRDrift b δ β γ ξ μStar aestronglyMeasurable_const hu_cl)
      (Eventually.of_forall fun t ↦
        hM _ (hsub (ODE.clampCube_mem_boxCube hlR 0)) _
          (clampControl_mem_admissibleControlBox hα hη hμ hν (u t))),
    Eventually.of_forall fun t x y ↦ ?_⟩⟩
  have h1 := hL (ODE.clampCube hlR x) (hsub (ODE.clampCube_mem_boxCube hlR x))
    (ODE.clampCube hlR y) (hsub (ODE.clampCube_mem_boxCube hlR y))
    (clampControl hα hη hμ hν (u t))
    (clampControl_mem_admissibleControlBox hα hη hμ hν (u t))
    (clampControl hα hη hμ hν (u t))
    (clampControl_mem_admissibleControlBox hα hη hμ hν (u t))
  have hcl : ‖ODE.clampCube hlR x - ODE.clampCube hlR y‖ ≤ ‖x - y‖ := by
    simpa [dist_eq_norm] using (ODE.lipschitzWith_one_clampCube hlR).dist_le_mul x y
  rw [sub_self, norm_zero, add_zero] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hcl L.coe_nonneg)

/-- Uniqueness of Carathéodory solutions on `[0, T]`: any two Carathéodory solutions with the
same initial state `x₀` under a.e.-equal admissible controls agree everywhere on `[0, T]`. -/
theorem IsBehavioralCaratheodorySol.eqOn {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 6)} {u v : ℝ → EuclideanSpace ℝ (Fin 4)}
    {x y : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u)
    (hv : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T v)
    (huv : u =ᵐ[volume.restrict (Icc 0 T)] v)
    (hx : IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u x)
    (hy : IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ v y) :
    EqOn x y (Icc 0 T) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hTpos
  · intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [ht0, hx.2.1, hy.2.1]
  · have hne_meas : (ae (volume.restrict (Icc 0 T))).NeBot := by
      rw [ae_neBot]
      intro hzero
      have hvol : volume (Icc (0 : ℝ) T) = 0 := by
        simpa [Measure.restrict_apply_univ] using congrArg (fun m ↦ m univ) hzero
      rw [Real.volume_Icc] at hvol
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne' hvol
    obtain ⟨t_w, hut₀, _⟩ :=
      @Filter.Eventually.exists _ _ _ hne_meas (hu.ae_mem.and (ae_restrict_mem measurableSet_Icc))
    obtain ⟨hu0, hu1, hu2, hu3⟩ := mem_admissibleControlBox_iff.mp hut₀
    have hα : 0 ≤ αMax := hu0.1.trans hu0.2
    have hη : 0 ≤ ηMax := hu1.1.trans hu1.2
    have hμ : 0 ≤ μMax := hu2.1.trans hu2.2
    have hν : 0 ≤ νMax := hu3.1.trans hu3.2
    obtain ⟨Rx, hRx⟩ := isCompact_Icc.bddAbove_image hx.continuousOn.norm
    obtain ⟨Ry, hRy⟩ := isCompact_Icc.bddAbove_image hy.continuousOn.norm
    let R : ℝ := max 0 (max Rx Ry)
    have hR0 : -R ≤ R := by linarith [le_max_left 0 (max Rx Ry)]
    have hx_box (t : ℝ) (ht : t ∈ Icc 0 T) : x t ∈ ODE.boxCube (Fin 6) (-R) R := fun i ↦
      abs_le.mp <| (PiLp.norm_apply_le (x t) i).trans <|
        (hRx ⟨t, ht, rfl⟩).trans ((le_max_left Rx Ry).trans (le_max_right 0 _))
    have hy_box (t : ℝ) (ht : t ∈ Icc 0 T) : y t ∈ ODE.boxCube (Fin 6) (-R) R := fun i ↦
      abs_le.mp <| (PiLp.norm_apply_le (y t) i).trans <|
        (hRy ⟨t, ht, rfl⟩).trans ((le_max_right Rx Ry).trans (le_max_right 0 _))
    obtain ⟨K, hLip⟩ := isCaratheodoryLipschitzOn_clamped
      (b := b) (δ := δ) (β := β) (γ := γ) (ξ := ξ) (μStar := μStar)
      hR0 hx.1 hα hη hμ hν hu.aestronglyMeasurable
    have hx_sol : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in 0..t,
        behavioralSIRDrift b δ β γ ξ μStar (ODE.clampCube hR0 (x s))
          (clampControl hα hη hμ hν (u s)) := by
      intro t ht
      rw [hx.eq_add_intervalIntegral hu t ht]
      congr 1
      refine integral_congr_ae ?_
      have hsub : uIoc 0 t ⊆ Icc 0 T := uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, hx.1⟩ ht)
      have hae : ∀ᵐ s ∂volume, s ∈ Icc 0 T → u s ∈ admissibleControlBox αMax ηMax μMax νMax :=
        (ae_restrict_iff' measurableSet_Icc).mp hu.ae_mem
      filter_upwards [hae] with s hs hst
      have hsT := hsub hst
      rw [ODE.clampCube_eq_self hR0 (hx_box s hsT), clampControl_eq_self hα hη hμ hν (hs hsT)]
    have hy_sol : ∀ t ∈ Icc 0 T, y t = x₀ + ∫ s in 0..t,
        behavioralSIRDrift b δ β γ ξ μStar (ODE.clampCube hR0 (y s))
          (clampControl hα hη hμ hν (u s)) := by
      intro t ht
      rw [hy.eq_add_intervalIntegral hv t ht]
      congr 1
      refine integral_congr_ae ?_
      have hsub : uIoc 0 t ⊆ Icc 0 T := uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, hx.1⟩ ht)
      have hae : ∀ᵐ s ∂volume, s ∈ Icc 0 T →
          u s = v s ∧ v s ∈ admissibleControlBox αMax ηMax μMax νMax :=
        (ae_restrict_iff' measurableSet_Icc).mp (huv.and hv.ae_mem)
      filter_upwards [hae] with s hs hst
      have hsT := hsub hst
      obtain ⟨huvs, hvs⟩ := hs hsT
      rw [ODE.clampCube_eq_self hR0 (hy_box s hsT), huvs, clampControl_eq_self hα hη hμ hν hvs]
    have hx_eq := hLip.eqOn_forwardSol_of_eq_add_intervalIntegral hx.continuousOn hx_sol
    have hy_eq := hLip.eqOn_forwardSol_of_eq_add_intervalIntegral hy.continuousOn hy_sol
    exact fun t ht ↦ (hx_eq ht).trans (hy_eq ht).symm

/-- Closed-form total population law `\eqref{eq:TOTALPOP}` along any Carathéodory solution:
$N_{\mathrm{total}}(t) = \frac{b}{\delta} + (N_{\mathrm{total}}(0) - \frac{b}{\delta})
e^{-\delta t}$. -/
theorem IsBehavioralCaratheodorySol.totalPop_eq {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    (hδ : 0 < δ) {x₀ : EuclideanSpace ℝ (Fin 6)} {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u)
    (hx : IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u x) :
    ∀ t ∈ Icc 0 T,
      totalPop (x t) = b / δ + (totalPop x₀ - b / δ) * Real.exp (-δ * t) := by
  let g : ℝ → ℝ → ℝ := fun _ z ↦ b - δ * z
  have hconst_δ : IntegrableOn (fun _ : ℝ ↦ δ) (Icc 0 T) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hconst_b : IntegrableOn (fun _ : ℝ ↦ g 0 0) (Icc 0 T) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hg_lip : ODE.IsCaratheodoryLipschitzOn g 0 T (fun _ ↦ δ) := by
    refine (ODE.isCaratheodoryLipschitzOn_iff g 0 T _).mpr ⟨hx.1, hconst_δ,
      Eventually.of_forall fun _ ↦ hδ.le, fun _ ↦ aestronglyMeasurable_const, hconst_b,
      Eventually.of_forall fun _ z₁ z₂ ↦ ?_⟩
    simp only [g, Real.norm_eq_abs]
    rw [show b - δ * z₁ - (b - δ * z₂) = -δ * (z₁ - z₂) by ring, abs_mul, abs_neg,
      abs_of_pos hδ]
  have hz₁_cont : ContinuousOn (fun t ↦ totalPop (x t)) (Icc 0 T) :=
    continuous_totalPop.comp_continuousOn hx.continuousOn
  have hz₁_sol : ∀ t ∈ Icc 0 T,
      totalPop (x t) = totalPop x₀ + ∫ s in 0..t, g s (totalPop (x s)) := by
    intro t ht
    have hint : IntervalIntegrable
        (fun s ↦ behavioralSIRDrift b δ β γ ξ μStar (x s) (u s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hx.integrableOn_drift hu).mono_set (Icc_subset_Icc_right ht.2))
    have h1 := congrArg totalPopCLM (hx.eq_add_intervalIntegral hu t ht)
    rw [map_add, ← totalPopCLM.intervalIntegral_comp_comm hint] at h1
    simpa only [totalPopCLM_apply, totalPop_behavioralSIRDrift, g] using h1
  let w : ℝ → ℝ := fun t ↦ b / δ + (totalPop x₀ - b / δ) * Real.exp (-δ * t)
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (b - δ * w t) t := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ ↦ -δ * s) (-δ) t := by
      simpa using (hasDerivAt_id t).const_mul (-δ)
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-δ * s)) (Real.exp (-δ * t) * (-δ)) t :=
      hd1.exp
    have hd3 : HasDerivAt w (0 + (totalPop x₀ - b / δ) * (Real.exp (-δ * t) * (-δ))) t :=
      (hasDerivAt_const t (b / δ)).add (hd2.const_mul (totalPop x₀ - b / δ))
    convert hd3 using 1
    simp only [w]
    field_simp [hδ.ne']
    ring
  have hw_cont : ContinuousOn w (Icc 0 T) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hw_deriv t).continuousAt).continuousOn
  have hw_sol : ∀ t ∈ Icc 0 T, w t = totalPop x₀ + ∫ s in 0..t, g s (w s) := by
    intro t _
    have hint : IntervalIntegrable (fun s ↦ b - δ * w s) volume 0 t :=
      ((continuous_const.sub (continuous_const.mul
        (continuous_iff_continuousAt.mpr fun s ↦ (hw_deriv s).continuousAt)))).intervalIntegrable
        0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hw_deriv s) hint
    have hw0 : w 0 = totalPop x₀ := by simp [w]
    linarith
  have h1 := hg_lip.eqOn_forwardSol_of_eq_add_intervalIntegral hz₁_cont hz₁_sol
  have h2 := hg_lip.eqOn_forwardSol_of_eq_add_intervalIntegral hw_cont hw_sol
  exact fun t ht ↦ (h1 ht).trans (h2 ht).symm

/-- Total population upper bound $N_{\mathrm{total}}(t) \le \max\{N_{\mathrm{total}}(0),
b/\delta\}$ (`\eqref{eq:TOTALPOP}`). -/
theorem IsBehavioralCaratheodorySol.totalPop_le {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    (hδ : 0 < δ) {x₀ : EuclideanSpace ℝ (Fin 6)} {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u)
    (hx : IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u x) :
    ∀ t ∈ Icc 0 T, totalPop (x t) ≤ max (totalPop x₀) (b / δ) := by
  intro t ht
  rw [hx.totalPop_eq hδ hu t ht]
  let M := max (totalPop x₀) (b / δ)
  have hexp_pos : 0 < Real.exp (-δ * t) := Real.exp_pos _
  have hexp_le : Real.exp (-δ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) ht.1)
  have h1 : totalPop x₀ ≤ M := le_max_left _ _
  have h2 : b / δ ≤ M := le_max_right _ _
  nlinarith

/-- **Proposition 2.1 (`\label{prop:exist}`)** and **`\eqref{eq:TOTALPOP}`**:
Assuming positive demographic/epidemiological rates `b, δ, β, γ > 0`, `ξ ∈ [0, 1]`,
`0 ≤ μStar`, admissible control bounds `0 ≤ αMax ≤ 1`, `0 ≤ ηMax`, `0 ≤ μMax ≤ μStar`,
`0 ≤ νMax`, horizon `0 ≤ T`, nonnegative initial state `x₀ ∈ ODE.nonnegOrthant (Fin 6)`, and
measurable admissible control `u ∈ L^\infty([0, T]; U_{\mathrm{ad}})`, the system
`\eqref{eq:SIRwithCompliance}` admits a Carathéodory a.e. solution `x` on `[0, T]` that
remains in `ODE.nonnegOrthant (Fin 6)` on `[0, T]`, obeys `\eqref{eq:TOTALPOP}`, and is
unique on `[0, T]` among all Carathéodory solutions. -/
theorem existsUnique_behavioralCaratheodorySol
    {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ)
    (hξ : ξ ∈ Icc 0 1) (hα0 : 0 ≤ αMax) (hα1 : αMax ≤ 1)
    (hη0 : 0 ≤ ηMax) (hμ0 : 0 ≤ μMax) (hμS : μMax ≤ μStar) (hν0 : 0 ≤ νMax)
    (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6))
    {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 6),
      IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u x ∧
      (∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 6)) ∧
      (∀ t ∈ Icc 0 T,
        totalPop (x t) = b / δ + (totalPop x₀ - b / δ) * Real.exp (-δ * t)) ∧
      (∀ t ∈ Icc 0 T, totalPop (x t) ≤ max (totalPop x₀) (b / δ)) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 6),
        IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u y → EqOn y x (Icc 0 T) := by
  let B : ℝ := max (totalPop x₀) (b / δ)
  let R : ℝ := B + 1
  have hB0 : 0 ≤ B := (totalPop_nonneg hx₀).trans (le_max_left _ _)
  have h0R : (0 : ℝ) ≤ R := by linarith
  obtain ⟨K, hLip⟩ := isCaratheodoryLipschitzOn_clamped
    (b := b) (δ := δ) (β := β) (γ := γ) (ξ := ξ) (μStar := μStar)
    h0R hT hα0 hη0 hμ0 hν0 hu.aestronglyMeasurable
  let x : ℝ → EuclideanSpace ℝ (Fin 6) := hLip.forwardSol x₀
  have hx_cont : ContinuousOn x (Icc 0 T) := hLip.continuousOn_forwardSol x₀
  have hx_init : x 0 = x₀ := hLip.forwardSol_initial x₀
  have hx_int : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in 0..t,
      behavioralSIRDrift b δ β γ ξ μStar (ODE.clampCube h0R (x s))
        (clampControl hα0 hη0 hμ0 hν0 (u s)) :=
    hLip.forwardSol_eq_add_intervalIntegral x₀
  have hcl_int : IntegrableOn (fun s ↦
      behavioralSIRDrift b δ β γ ξ μStar (ODE.clampCube h0R (x s))
        (clampControl hα0 hη0 hμ0 hν0 (u s))) (Icc 0 T) :=
    hLip.integrableOn_comp hx_cont
  -- Step 1: Nonnegativity on `[0, T]`
  have hx_nonneg : ∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 6) := by
    intro t₁ ht₁ i
    by_contra hneg
    push Not at hneg
    let S : Set ℝ := {s ∈ Icc 0 t₁ | 0 ≤ x s i}
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht₁.1⟩, hx_init.symm ▸ hx₀ i⟩
    have hS_bdd : BddAbove S := ⟨t₁, fun s hs ↦ hs.1.2⟩
    have hS_closed : IsClosed S := by
      have hcoord : ContinuousOn (fun s ↦ x s i) (Icc 0 t₁) :=
        (EuclideanSpace.proj i).continuous.comp_continuousOn
          (hx_cont.mono (Icc_subset_Icc_right ht₁.2))
      exact hcoord.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let t₀ : ℝ := sSup S
    have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
    have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by
      have hge : 0 ≤ x t₁ i := heq ▸ ht₀_mem.2
      linarith
    have hx_t₀ : x t₀ i = 0 := by
      refine le_antisymm ?_ ht₀_mem.2
      by_contra hpos
      push Not at hpos
      have hcont_at : ContinuousWithinAt (fun s ↦ x s i) (Icc 0 t₁) t₀ :=
        ((EuclideanSpace.proj i).continuous.comp_continuousOn
          (hx_cont.mono (Icc_subset_Icc_right ht₁.2))) t₀ ht₀_mem.1
      obtain ⟨δ₀, hδ₀, hnhd⟩ := Metric.continuousWithinAt_iff.mp hcont_at (x t₀ i / 2)
        (half_pos hpos)
      let t₂ : ℝ := min t₁ (t₀ + δ₀ / 2)
      have ht₂_Icc : t₂ ∈ Icc 0 t₁ := ⟨ht₀_mem.1.1.trans
        (le_min ht₀_lt.le (by linarith)), min_le_left _ _⟩
      have ht₀_lt_t₂ : t₀ < t₂ := lt_min ht₀_lt (by linarith)
      have hdist : dist t₂ t₀ < δ₀ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₀_lt_t₂)]
        linarith [min_le_right t₁ (t₀ + δ₀ / 2)]
      have hval := Real.dist_eq (x t₂ i) (x t₀ i) ▸ hnhd ht₂_Icc hdist
      have hge : 0 ≤ x t₂ i := by linarith [(abs_lt.mp hval).1]
      exact not_lt_of_ge (le_csSup hS_bdd ⟨ht₂_Icc, hge⟩) ht₀_lt_t₂
    have hs_neg : ∀ s ∈ Ioc t₀ t₁, x s i < 0 := by
      intro s hs
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩, hge⟩) hs.1
    have ht₀_IccT : t₀ ∈ Icc 0 T := ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans ht₁.2⟩
    have hi1 : IntervalIntegrable (fun s ↦
        behavioralSIRDrift b δ β γ ξ μStar (ODE.clampCube h0R (x s))
          (clampControl hα0 hη0 hμ0 hν0 (u s))) volume 0 t₀ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀_IccT.1).mpr
        (hcl_int.mono_set (Icc_subset_Icc_right ht₀_IccT.2))
    have hi2 : IntervalIntegrable (fun s ↦
        behavioralSIRDrift b δ β γ ξ μStar (ODE.clampCube h0R (x s))
          (clampControl hα0 hη0 hμ0 hν0 (u s))) volume t₀ t₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀_lt.le).mpr
        (hcl_int.mono_set (Icc_subset_Icc ht₀_IccT.1 ht₁.2))
    have hsub_int : x t₁ - x t₀ = ∫ s in t₀..t₁,
        behavioralSIRDrift b δ β γ ξ μStar (ODE.clampCube h0R (x s))
          (clampControl hα0 hη0 hμ0 hν0 (u s)) := by
      have h1 := hx_int t₁ ht₁
      have h2 := hx_int t₀ ht₀_IccT
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2] at h1
      calc x t₁ - x t₀ = (x₀ + ((∫ s in 0..t₀,
            behavioralSIRDrift b δ β γ ξ μStar (ODE.clampCube h0R (x s))
              (clampControl hα0 hη0 hμ0 hν0 (u s))) +
            ∫ s in t₀..t₁,
            behavioralSIRDrift b δ β γ ξ μStar (ODE.clampCube h0R (x s))
              (clampControl hα0 hη0 hμ0 hν0 (u s)))) -
            (x₀ + ∫ s in 0..t₀,
            behavioralSIRDrift b δ β γ ξ μStar (ODE.clampCube h0R (x s))
              (clampControl hα0 hη0 hμ0 hν0 (u s))) := by rw [← h1, ← h2]
        _ = _ := by abel
    have hcoord_int : x t₁ i - x t₀ i = ∫ s in t₀..t₁,
        behavioralSIRDrift b δ β γ ξ μStar (ODE.clampCube h0R (x s))
          (clampControl hα0 hη0 hμ0 hν0 (u s)) i := by
      have hp := congrArg (EuclideanSpace.proj i) hsub_int
      rw [map_sub, ← (EuclideanSpace.proj i).intervalIntegral_comp_comm hi2] at hp
      exact hp
    have hint_nonneg : 0 ≤ ∫ s in t₀..t₁,
        behavioralSIRDrift b δ β γ ξ μStar (ODE.clampCube h0R (x s))
          (clampControl hα0 hη0 hμ0 hν0 (u s)) i := by
      refine intervalIntegral.integral_nonneg ht₀_lt.le fun s hs ↦ ?_
      have hcl_nn : ODE.clampCube h0R (x s) ∈ ODE.nonnegOrthant (Fin 6) := fun j ↦
        (ODE.clampCube_mem_boxCube h0R (x s) j).1
      have hxsi : x s i ≤ 0 := by
        rcases eq_or_lt_of_le hs.1 with hse | hslt
        · exact (hse ▸ hx_t₀).le
        · exact (hs_neg s ⟨hslt, hs.2⟩).le
      have hcl_zero : ODE.clampCube h0R (x s) i = 0 :=
        ODE.clampCube_apply_eq_left_of_le h0R hxsi
      exact behavioralSIRDrift_inward hb.le hβ.le hγ.le hξ hα1 hμS hcl_nn
        (clampControl_mem_admissibleControlBox hα0 hη0 hμ0 hν0 (u s)) i hcl_zero
    linarith
  -- Step 2: `totalPop (x t) < B + 1/2`, hence `x t ∈ boxCube 0 R`, on `[0, T]`
  have hx_tot_lt : ∀ t ∈ Icc 0 T, totalPop (x t) < B + 1 / 2 := by
    by_contra hex
    push Not at hex
    obtain ⟨t_bad, ht_bad, hge_bad⟩ := hex
    let S₂ : Set ℝ := {s ∈ Icc 0 T | B + 1 / 2 ≤ totalPop (x s)}
    have hS₂_ne : S₂.Nonempty := ⟨t_bad, ht_bad, hge_bad⟩
    have hS₂_bdd : BddBelow S₂ := ⟨0, fun s hs ↦ hs.1.1⟩
    have hS₂_closed : IsClosed S₂ :=
      (continuous_totalPop.comp_continuousOn hx_cont).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    let t₁ : ℝ := sInf S₂
    have ht₁_mem : t₁ ∈ S₂ := hS₂_closed.csInf_mem hS₂_ne hS₂_bdd
    have hx₀_lt : totalPop x₀ < B + 1 / 2 := by linarith [le_max_left (totalPop x₀) (b / δ)]
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun heq ↦ by
      have : B + 1 / 2 ≤ totalPop x₀ := by simpa [← heq, hx_init] using ht₁_mem.2
      linarith
    have hx_box_t₁ : ∀ s ∈ Icc 0 t₁, x s ∈ ODE.boxCube (Fin 6) 0 R := by
      intro s hs j
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht₁_mem.1.2⟩
      refine ⟨hx_nonneg s hsT j, ?_⟩
      rcases eq_or_lt_of_le hs.2 with hse | hslt
      · by_cases hgt : totalPop (x s) ≤ B + 1 / 2
        · linarith [coord_le_totalPop (hx_nonneg s hsT) j]
        · push Not at hgt
          have hcont_tot : ContinuousWithinAt (fun τ ↦ totalPop (x τ)) (Icc 0 T) s :=
            (continuous_totalPop.comp_continuousOn hx_cont) s hsT
          obtain ⟨δ₀, hδ₀, hnhd⟩ := Metric.continuousWithinAt_iff.mp hcont_tot
            ((totalPop (x s) - (B + 1 / 2)) / 2) (by linarith)
          let τ : ℝ := max 0 (s - δ₀ / 2)
          have hs_pos : 0 < s := by linarith [hse]
          have hτT : τ ∈ Icc 0 T := ⟨le_max_left _ _,
            (max_le hs_pos.le (by linarith)).trans hsT.2⟩
          have hτ_lt : τ < s := max_lt hs_pos (by linarith)
          have hdist : dist τ s < δ₀ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hτ_lt)]
            linarith [le_max_right 0 (s - δ₀ / 2)]
          have hval := Real.dist_eq (totalPop (x τ)) (totalPop (x s)) ▸ hnhd hτT hdist
          have hτ_ge : B + 1 / 2 ≤ totalPop (x τ) := by linarith [(abs_lt.mp hval).1]
          have hle_inf : t₁ ≤ τ := csInf_le hS₂_bdd ⟨hτT, hτ_ge⟩
          linarith
      · have hslt_tot : totalPop (x s) < B + 1 / 2 := by
          by_contra hge
          push Not at hge
          exact not_lt_of_ge (csInf_le hS₂_bdd ⟨hsT, hge⟩) hslt
        linarith [coord_le_totalPop (hx_nonneg s hsT) j]
    have hx_sol_t₁ : IsBehavioralCaratheodorySol b δ β γ ξ μStar t₁ x₀ u x := by
      have hint_u : IntegrableOn (fun s ↦ behavioralSIRDrift b δ β γ ξ μStar (x s) (u s))
          (Icc 0 t₁) := by
        refine (hcl_int.mono_set (Icc_subset_Icc_right ht₁_mem.1.2)).congr_fun_ae ?_
        have hae : ∀ᵐ s ∂volume.restrict (Icc 0 t₁),
            u s ∈ admissibleControlBox αMax ηMax μMax νMax :=
          ae_mono (Measure.restrict_mono (Icc_subset_Icc_right ht₁_mem.1.2) le_rfl) hu.ae_mem
        filter_upwards [ae_restrict_mem measurableSet_Icc, hae] with s hs hus
        rw [ODE.clampCube_eq_self h0R (hx_box_t₁ s hs),
          clampControl_eq_self hα0 hη0 hμ0 hν0 hus]
      have h_eq_int : ∀ t ∈ Icc 0 t₁,
          x t = x 0 + ∫ s in 0..t, behavioralSIRDrift b δ β γ ξ μStar (x s) (u s) := by
        intro t ht
        rw [hx_init, hx_int t ⟨ht.1, ht.2.trans ht₁_mem.1.2⟩]
        congr 1
        refine integral_congr_ae ?_
        have hsub : uIoc 0 t ⊆ Icc 0 t₁ :=
          uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, ht₁_pos.le⟩ ht)
        have hae : ∀ᵐ s ∂volume, s ∈ Icc 0 T →
            u s ∈ admissibleControlBox αMax ηMax μMax νMax :=
          (ae_restrict_iff' measurableSet_Icc).mp hu.ae_mem
        filter_upwards [hae] with s hs hst
        have hs1 := hsub hst
        rw [ODE.clampCube_eq_self h0R (hx_box_t₁ s hs1),
          clampControl_eq_self hα0 hη0 hμ0 hν0 (hs ⟨hs1.1, hs1.2.trans ht₁_mem.1.2⟩)]
      obtain ⟨hac, hderiv⟩ :=
        (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
          ht₁_pos.le hint_u).mpr h_eq_int
      exact ⟨ht₁_pos.le, hx_init, hac, hderiv⟩
    have hu_t₁ : IsMeasurableAdmissibleControl αMax ηMax μMax νMax t₁ u :=
      hu.mono_right ht₁_mem.1.2
    have hle_B := hx_sol_t₁.totalPop_le hδ hu_t₁ t₁ ⟨ht₁_pos.le, le_rfl⟩
    linarith [ht₁_mem.2]
  -- Step 3: On all of `[0, T]`, `x t ∈ boxCube 0 R`, so `x` solves the unclamped ODE
  have hx_box : ∀ t ∈ Icc 0 T, x t ∈ ODE.boxCube (Fin 6) 0 R := fun t ht j ↦
    ⟨hx_nonneg t ht j, by linarith [coord_le_totalPop (hx_nonneg t ht) j, hx_tot_lt t ht]⟩
  have hx_unclamped : IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u x := by
    have hint_u : IntegrableOn (fun s ↦ behavioralSIRDrift b δ β γ ξ μStar (x s) (u s))
        (Icc 0 T) := by
      refine hcl_int.congr_fun_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hu.ae_mem] with s hs hus
      rw [ODE.clampCube_eq_self h0R (hx_box s hs), clampControl_eq_self hα0 hη0 hμ0 hν0 hus]
    have h_eq_int : ∀ t ∈ Icc 0 T,
        x t = x 0 + ∫ s in 0..t, behavioralSIRDrift b δ β γ ξ μStar (x s) (u s) := by
      intro t ht
      rw [hx_init, hx_int t ht]
      congr 1
      refine integral_congr_ae ?_
      have hsub : uIoc 0 t ⊆ Icc 0 T := uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, hT⟩ ht)
      have hae : ∀ᵐ s ∂volume, s ∈ Icc 0 T →
          u s ∈ admissibleControlBox αMax ηMax μMax νMax :=
        (ae_restrict_iff' measurableSet_Icc).mp hu.ae_mem
      filter_upwards [hae] with s hs hst
      have hsT := hsub hst
      rw [ODE.clampCube_eq_self h0R (hx_box s hsT),
        clampControl_eq_self hα0 hη0 hμ0 hν0 (hs hsT)]
    obtain ⟨hac, hderiv⟩ :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT hint_u).mpr h_eq_int
    exact ⟨hT, hx_init, hac, hderiv⟩
  exact ⟨x, hx_unclamped, hx_nonneg, hx_unclamped.totalPop_eq hδ hu,
    hx_unclamped.totalPop_le hδ hu,
    fun y hy ↦ hy.eqOn hu hu EventuallyEq.rfl hx_unclamped⟩

/-- Canonical control-to-state map $\mathcal{S}(u)$ on `[0, T]`, selecting the unique
nonnegative Carathéodory trajectory of `\eqref{eq:SIRwithCompliance}` starting from `x₀`
under control `u`. -/
noncomputable def controlToState (b δ β γ ξ μStar T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 6)) (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    ℝ → EuclideanSpace ℝ (Fin 6) :=
  Classical.epsilon fun x ↦
    IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u x ∧
      ∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 6)

/-- Under the standing hypotheses of Proposition 2.1 (`\label{prop:exist}`), `controlToState`
is a Carathéodory solution on `[0, T]`, stays in `ODE.nonnegOrthant (Fin 6)`, and satisfies
`\eqref{eq:TOTALPOP}`. -/
theorem isBehavioralCaratheodorySol_controlToState
    {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ)
    (hξ : ξ ∈ Icc 0 1) (hα0 : 0 ≤ αMax) (hα1 : αMax ≤ 1)
    (hη0 : 0 ≤ ηMax) (hμ0 : 0 ≤ μMax) (hμS : μMax ≤ μStar) (hν0 : 0 ≤ νMax)
    (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6))
    {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u) :
    IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u
      (controlToState b δ β γ ξ μStar T x₀ u) ∧
    (∀ t ∈ Icc 0 T,
      controlToState b δ β γ ξ μStar T x₀ u t ∈ ODE.nonnegOrthant (Fin 6)) ∧
    (∀ t ∈ Icc 0 T,
      totalPop (controlToState b δ β γ ξ μStar T x₀ u t) =
        b / δ + (totalPop x₀ - b / δ) * Real.exp (-δ * t)) ∧
    (∀ t ∈ Icc 0 T,
      totalPop (controlToState b δ β γ ξ μStar T x₀ u t) ≤
        max (totalPop x₀) (b / δ)) := by
  obtain ⟨x, hx_sol, hx_nn, _, _, _⟩ :=
    existsUnique_behavioralCaratheodorySol hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hu
  have hspec := Classical.epsilon_spec
    (p := fun y ↦ IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u y ∧
      ∀ t ∈ Icc 0 T, y t ∈ ODE.nonnegOrthant (Fin 6)) ⟨x, hx_sol, hx_nn⟩
  exact ⟨hspec.1, hspec.2, hspec.1.totalPop_eq hδ hu, hspec.1.totalPop_le hδ hu⟩

/-- `controlToState` depends only on the Lebesgue-a.e. equivalence class of `u` on `[0, T]`. -/
theorem controlToState_eqOn_of_ae_eq
    {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ)
    (hξ : ξ ∈ Icc 0 1) (hα0 : 0 ≤ αMax) (hα1 : αMax ≤ 1)
    (hη0 : 0 ≤ ηMax) (hμ0 : 0 ≤ μMax) (hμS : μMax ≤ μStar) (hν0 : 0 ≤ νMax)
    (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6))
    {u v : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u)
    (huv : u =ᵐ[volume.restrict (Icc 0 T)] v) :
    EqOn (controlToState b δ β γ ξ μStar T x₀ u)
      (controlToState b δ β γ ξ μStar T x₀ v) (Icc 0 T) := by
  have hv := hu.congr_ae huv
  have hsu := (isBehavioralCaratheodorySol_controlToState hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS
    hν0 hT hx₀ hu).1
  have hsv := (isBehavioralCaratheodorySol_controlToState hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS
    hν0 hT hx₀ hv).1
  exact hsu.eqOn hu hv huv hsv

/-- Generic Bolza/Lagrange policy-maker cost functional
$J(x, u) = \int_0^T (r(x(t)) + \ell(u(t))) \, dt$ (`\eqref{eq:costFunc}`). -/
noncomputable def costFunctional (r : EuclideanSpace ℝ (Fin 6) → ℝ)
    (ℓ : EuclideanSpace ℝ (Fin 4) → ℝ) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 6)) (u : ℝ → EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ∫ t in 0..T, (r (x t) + ℓ (u t))

theorem costFunctional_def (r : EuclideanSpace ℝ (Fin 6) → ℝ)
    (ℓ : EuclideanSpace ℝ (Fin 4) → ℝ) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 6)) (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    costFunctional r ℓ T x u = ∫ t in 0..T, (r (x t) + ℓ (u t)) := by rfl

theorem costFunctional_congr_ae {r : EuclideanSpace ℝ (Fin 6) → ℝ}
    {ℓ : EuclideanSpace ℝ (Fin 4) → ℝ} {T : ℝ} (hT : 0 ≤ T)
    {x y : ℝ → EuclideanSpace ℝ (Fin 6)} {u v : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hxy : x =ᵐ[volume.restrict (Icc 0 T)] y)
    (huv : u =ᵐ[volume.restrict (Icc 0 T)] v) :
    costFunctional r ℓ T x u = costFunctional r ℓ T y v := by
  rw [costFunctional_def, costFunctional_def]
  refine intervalIntegral.integral_congr_ae ?_
  have hx' : ∀ᵐ t ∂volume, t ∈ Icc 0 T → x t = y t :=
    (ae_restrict_iff' measurableSet_Icc).mp hxy
  have hu' : ∀ᵐ t ∂volume, t ∈ Icc 0 T → u t = v t :=
    (ae_restrict_iff' measurableSet_Icc).mp huv
  filter_upwards [hx', hu'] with t hxt hut ht
  have htIcc : t ∈ Icc 0 T := Ioc_subset_Icc_self (uIoc_of_le hT ▸ ht)
  rw [hxt htIcc, hut htIcc]

end Papers.arxiv_2509_09075
