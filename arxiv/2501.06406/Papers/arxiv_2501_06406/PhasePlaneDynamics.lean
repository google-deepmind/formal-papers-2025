module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kashvi Srivastava, Justin Eilertsen,
   Victoria Booth, Santiago Schnell, "Accuracy versus Predominance: Reassessing the validity of
   the quasi-steady-state approximation", arXiv:2501.06406 (v2),
   https://arxiv.org/abs/2501.06406. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06406.Defs
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.CompactExit

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.PiecewiseSmooth
import PaperLib.Analysis.ODE.PlanarNodeDichotomy
import PaperLib.Analysis.ODE.PlanarSeparatrix
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Phase-Plane Dynamics, Trapping Region $\Gamma$, and Origin Slow-Slope Tangency

Global existence, positivity, asymptotic convergence, nullcline trapping, origin node tangency,
and Figure 2 trajectory witness for the Michaelis--Menten mass-action system in Srivastava,
Eilertsen, Booth, and Schnell, *"Accuracy versus Predominance: Reassessing the validity of the
quasi-steady-state approximation"* (`arXiv:2501.06406v2`).

## Main declarations

1. **Global MM trajectories & asymptotic behavior**: `existsUnique_mmTraj`, `mmTraj`,
   `mmTraj_def`, `mmTraj_zero`, `mmTraj_spec`, `isGlobalForwardODESol_mmTraj`,
   `mmTraj_eq_of_isGlobalForwardODESol`, `mmTraj_nonneg_fst`, `mmTraj_nonneg_snd`,
   `mmTraj_snd_le`, `mmTraj_sum_le`, `mmTraj_pos_of_pos`, `tendsto_mmTraj_zero`,
   `strictAntiOn_fst_of_mem_regionGamma`.
2. **Nullcline inwardness & positive invariance of $\Gamma$**: `hasDerivAt_gammaC`,
   `hasDerivAt_gammaS`, `mmDc_on_gammaC`, `mmDs_on_gammaC`, `mmDs_on_gammaC_neg`,
   `mmDs_on_gammaS`, `mmDc_on_gammaS`, `mmDc_on_gammaS_neg`, `gammaC_inward_gt_zero`,
   `gammaS_inward_lt_zero`, `isPositivelyInvariant_regionGamma`.
3. **Crossing $\gamma_c$**: `exists_crossing_gammaC`, `tCross`, `tCross_def`, `tCross_spec`,
   `strictAntiOn_mmTraj_fst_from_tCross`.
4. **Origin Jacobian, fast separatrix, & origin slow-slope tangency**: `mmJacobianZero`,
   `mmJacobianZero_def`, `mmJacobianZero_apply`, `hasFDerivAt_mmField_zero`,
   `fderiv_mmField_zero`, `origin_eigenvector_slow`, `origin_eigenvector_fast`,
   `exists_unique_analyticAt_fastSeparatrix`, `tendsto_slope_phaseCurve_of_mem_regionGamma`,
   `tendsto_slope_phaseCurve_of_hasDerivAt`, `tendsto_slope_of_mem_regionGamma`,
   `tendsto_slope_mmTraj_atTop`.
5. **Figure 2 benchmark witness**: `fig2_parameters_witness`.

## Source correspondence

- `sm145_6-preprint.tex`, `\label{sec:preliminaries}`:
  - `\eqref{mmMA}`, `\label{fig:isoclines_solutions}` (`L557-566`, `L583-594`): `mmTraj`,
    `mmTraj_spec`, `isPositivelyInvariant_regionGamma`, `exists_crossing_gammaC`, `tCross`,
    `fig2_parameters_witness`.
  - `\eqref{TangentO}`, `\eqref{eq:alpha}` (`L596-614`): `mmJacobianZero`,
    `origin_eigenvector_slow`, `origin_eigenvector_fast`,
    `exists_unique_analyticAt_fastSeparatrix`, `tendsto_slope_phaseCurve_of_mem_regionGamma`,
    `tendsto_slope_of_mem_regionGamma`, `tendsto_slope_mmTraj_atTop`.

## Formalization Notes

None for the phase-plane trapping and origin tangency results formalized here.
-/

public section

namespace Papers.arxiv_2501_06406

noncomputable section

open Filter Real Set
open scoped Topology NNReal

/-! ## 1. Global Michaelis--Menten Trajectories, Positivity, and Convergence -/

private lemma hasDerivAt_fst_mm {k₁ km₁ k₂ e₀ : ℝ} {x : ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ x₀ x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ (x τ).1) (mmDs k₁ km₁ e₀ (x t)) t :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt ht)).congr_deriv
    (mmField_fst k₁ km₁ k₂ e₀ (x t))

private lemma hasDerivAt_snd_mm {k₁ km₁ k₂ e₀ : ℝ} {x : ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ x₀ x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ (x τ).2) (mmDc k₁ km₁ k₂ e₀ (x t)) t :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt ht)).congr_deriv
    (mmField_snd k₁ km₁ k₂ e₀ (x t))

private lemma hasDerivWithinAt_fst_mm {k₁ km₁ k₂ e₀ : ℝ} {x : ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ (x τ).1) (mmDs k₁ km₁ e₀ (x t)) (Ici t) t :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    (hx.hasDerivWithinAt_Ici ht)).congr_deriv (mmField_fst k₁ km₁ k₂ e₀ (x t))

private lemma hasDerivWithinAt_snd_mm {k₁ km₁ k₂ e₀ : ℝ} {x : ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ (x τ).2) (mmDc k₁ km₁ k₂ e₀ (x t)) (Ici t) t :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    (hx.hasDerivWithinAt_Ici ht)).congr_deriv (mmField_snd k₁ km₁ k₂ e₀ (x t))

private def mmSimplex (e₀ s₀ c₀ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ e₀ ∧ p.1 + p.2 ≤ s₀ + c₀}

private lemma isCompact_mmSimplex (e₀ s₀ c₀ : ℝ) : IsCompact (mmSimplex e₀ s₀ c₀) := by
  have heq : mmSimplex e₀ s₀ c₀ =
      (Icc 0 (s₀ + c₀) ×ˢ Icc 0 e₀) ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ s₀ + c₀} := by
    ext ⟨s, c⟩
    simp only [mmSimplex, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Icc]
    exact ⟨fun ⟨hs, hc, hce, hsum⟩ ↦ ⟨⟨⟨hs, by linarith⟩, ⟨hc, hce⟩⟩, hsum⟩,
      fun ⟨⟨⟨hs, _⟩, ⟨hc, hce⟩⟩, hsum⟩ ↦ ⟨hs, hc, hce, hsum⟩⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const)

private lemma locallyLipschitzOn_mmField (k₁ km₁ k₂ e₀ : ℝ) :
    LocallyLipschitzOn univ (mmField k₁ km₁ k₂ e₀) :=
  ((contDiff_mmField k₁ km₁ k₂ e₀).of_le (by simp)).locallyLipschitz.locallyLipschitzOn

private lemma mem_mmSimplex_of_localSol {k₁ km₁ k₂ e₀ s₀ c₀ T : ℝ} {x : ℝ → ℝ × ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (hs₀ : 0 ≤ s₀) (hc₀ : 0 ≤ c₀) (hce₀ : c₀ ≤ e₀)
    (hx : ODE.IsLocalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (s₀, c₀) T x) :
    ∀ t ∈ Icc 0 T, x t ∈ mmSimplex e₀ s₀ c₀ := by
  let X : ℝ → Fin 4 → ℝ := fun t ↦ mmState e₀ (x t).1 (x t).2 (s₀ + c₀ - ((x t).1 + (x t).2))
  have hX_eq : X = fun t ↦
      ![e₀ - (x t).2, (x t).1, (x t).2, s₀ + c₀ - ((x t).1 + (x t).2)] := by
    funext t; exact mmState_def _ _ _ _
  have hX_cont : ContinuousOn X (Icc 0 T) := by
    rw [hX_eq]
    refine continuousOn_pi.mpr fun i ↦ ?_
    have h1 : ContinuousOn (fun t ↦ (x t).1) (Icc 0 T) :=
      continuous_fst.comp_continuousOn hx.continuousOn
    have h2 : ContinuousOn (fun t ↦ (x t).2) (Icc 0 T) :=
      continuous_snd.comp_continuousOn hx.continuousOn
    fin_cases i
    · simpa using continuousOn_const.fun_sub h2
    · simpa using h1
    · simpa using h2
    · simpa using continuousOn_const.fun_sub (h1.fun_add h2)
  have hX_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt X ((ODE.michaelisMentenNetwork k₁ km₁ k₂ 0).massActionDrift (X t)) t := by
    intro t ht
    have hxd := hx.hasDerivAt ht
    have hd1 : HasDerivAt (fun τ ↦ (x τ).1) (mmDs k₁ km₁ e₀ (x t)) t :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hxd).congr_deriv
        (mmField_fst k₁ km₁ k₂ e₀ (x t))
    have hd2 : HasDerivAt (fun τ ↦ (x τ).2) (mmDc k₁ km₁ k₂ e₀ (x t)) t :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hxd).congr_deriv
        (mmField_snd k₁ km₁ k₂ e₀ (x t))
    rw [show (ODE.michaelisMentenNetwork k₁ km₁ k₂ 0).massActionDrift (X t) =
          ![-mmDc k₁ km₁ k₂ e₀ (x t), mmDs k₁ km₁ e₀ (x t), mmDc k₁ km₁ k₂ e₀ (x t),
            k₂ * (x t).2] from
        massActionDrift_michaelisMentenNetwork_mmState k₁ km₁ k₂ e₀ (x t).1 (x t).2 _,
      hX_eq, hasDerivAt_pi]
    intro i; fin_cases i
    · simpa using (hasDerivAt_const t e₀).fun_sub hd2
    · simpa using hd1
    · simpa using hd2
    · refine ((hasDerivAt_const t (s₀ + c₀)).fun_sub (hd1.fun_add hd2)).congr_deriv ?_
      simp
      linarith [mmDs_add_mmDc k₁ km₁ k₂ e₀ (x t)]
  have hX0 : ∀ i : Fin 4, 0 ≤ X 0 i := fun i ↦ by
    dsimp [X]; rw [hx.apply_zero]; fin_cases i <;> simp <;> linarith
  have hrates : (ODE.michaelisMentenNetwork k₁ km₁ k₂ 0).HasNonnegRates := fun j ↦ by
    change 0 ≤ (![k₁, km₁, k₂, 0] : Fin 4 → ℝ) j
    fin_cases j <;> simp [hk₁, hkm₁, hk₂]
  have hnn := (ODE.michaelisMentenNetwork k₁ km₁ k₂ 0).nonneg_along_trajectory_of_hasDerivAt
    hrates hX_cont hX_deriv hX0
  intro t ht
  have h0 := hnn t ht 0; have h1 := hnn t ht 1; have h2 := hnn t ht 2; have h3 := hnn t ht 3
  simp only [X, mmState_zero, mmState_one, mmState_two, mmState_three] at h0 h1 h2 h3
  exact ⟨h1, h2, by linarith, by linarith⟩

/-- Existence and uniqueness of a global forward Michaelis--Menten trajectory in the invariant
conservation simplex for nonnegative parameters and initial data `0 ≤ s₀`, `0 ≤ c₀ ≤ e₀`. -/
theorem existsUnique_mmTraj {k₁ km₁ k₂ e₀ s₀ c₀ : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (hs₀ : 0 ≤ s₀) (hc₀ : 0 ≤ c₀) (hce₀ : c₀ ≤ e₀) :
    ∃ x : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (s₀, c₀) x ∧
      (∀ t ∈ Ici 0, 0 ≤ (x t).1 ∧ 0 ≤ (x t).2 ∧ (x t).2 ≤ e₀ ∧ (x t).1 + (x t).2 ≤ s₀ + c₀) ∧
      ∀ y : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (s₀, c₀) y →
        EqOn y x (Ici 0) :=
  ODE.existsUnique_globalForwardODESol_of_compact_trap isOpen_univ
    (locallyLipschitzOn_mmField k₁ km₁ k₂ e₀) (isCompact_mmSimplex e₀ s₀ c₀) (subset_univ _)
    ⟨hs₀, hc₀, hce₀, le_rfl⟩
    (fun _ _ _ hx t ht ↦ mem_mmSimplex_of_localSol hk₁ hkm₁ hk₂ hs₀ hc₀ hce₀ hx t ht)

/-- Unique global forward trajectory `t ↦ (s(t), c(t))` of the Michaelis--Menten mass-action
system `\eqref{mmMA}` starting at `(s₀, c₀)` on `[0, ∞)`. -/
def mmTraj (k₁ km₁ k₂ e₀ s₀ c₀ : ℝ) : ℝ → ℝ × ℝ :=
  if h : 0 ≤ k₁ ∧ 0 ≤ km₁ ∧ 0 ≤ k₂ ∧ 0 ≤ s₀ ∧ 0 ≤ c₀ ∧ c₀ ≤ e₀ then
    Classical.choose (existsUnique_mmTraj h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
  else fun _ ↦ (s₀, c₀)

/-- Defining equality for `mmTraj`. -/
theorem mmTraj_def (k₁ km₁ k₂ e₀ s₀ c₀ : ℝ) :
    mmTraj k₁ km₁ k₂ e₀ s₀ c₀ =
      if h : 0 ≤ k₁ ∧ 0 ≤ km₁ ∧ 0 ≤ k₂ ∧ 0 ≤ s₀ ∧ 0 ≤ c₀ ∧ c₀ ≤ e₀ then
        Classical.choose (existsUnique_mmTraj h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
      else fun _ ↦ (s₀, c₀) := by rfl

/-- Initial condition `(s(0), c(0)) = (s₀, c₀)` for `mmTraj`. -/
@[simp]
theorem mmTraj_zero (k₁ km₁ k₂ e₀ s₀ c₀ : ℝ) : mmTraj k₁ km₁ k₂ e₀ s₀ c₀ 0 = (s₀, c₀) := by
  rw [mmTraj_def]; split_ifs with h
  · exact (Classical.choose_spec
      (existsUnique_mmTraj h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)).1.apply_zero
  · rfl

/-- Specification of `mmTraj`: global forward ODE solution in the invariant conservation simplex,
unique among global forward solutions starting at `(s₀, c₀)`. -/
theorem mmTraj_spec {k₁ km₁ k₂ e₀ s₀ c₀ : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂)
    (hs₀ : 0 ≤ s₀) (hc₀ : 0 ≤ c₀) (hce₀ : c₀ ≤ e₀) :
    ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (s₀, c₀)
      (mmTraj k₁ km₁ k₂ e₀ s₀ c₀) ∧
    (∀ t ≥ 0, 0 ≤ (mmTraj k₁ km₁ k₂ e₀ s₀ c₀ t).1 ∧ 0 ≤ (mmTraj k₁ km₁ k₂ e₀ s₀ c₀ t).2 ∧
      (mmTraj k₁ km₁ k₂ e₀ s₀ c₀ t).2 ≤ e₀ ∧
      (mmTraj k₁ km₁ k₂ e₀ s₀ c₀ t).1 + (mmTraj k₁ km₁ k₂ e₀ s₀ c₀ t).2 ≤ s₀ + c₀) ∧
    ∀ y : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (s₀, c₀) y →
      EqOn y (mmTraj k₁ km₁ k₂ e₀ s₀ c₀) (Ici 0) := by
  have h : 0 ≤ k₁ ∧ 0 ≤ km₁ ∧ 0 ≤ k₂ ∧ 0 ≤ s₀ ∧ 0 ≤ c₀ ∧ c₀ ≤ e₀ :=
    ⟨hk₁, hkm₁, hk₂, hs₀, hc₀, hce₀⟩
  rw [mmTraj_def]; split_ifs
  exact Classical.choose_spec
    (existsUnique_mmTraj h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)

/-- `mmTraj` is a global forward ODE solution of `mmField`. -/
theorem isGlobalForwardODESol_mmTraj {k₁ km₁ k₂ e₀ s₀ c₀ : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂)
    (hs₀ : 0 ≤ s₀) (hc₀ : 0 ≤ c₀) (hce₀ : c₀ ≤ e₀) :
    ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (s₀, c₀)
      (mmTraj k₁ km₁ k₂ e₀ s₀ c₀) :=
  (mmTraj_spec hk₁ hkm₁ hk₂ hs₀ hc₀ hce₀).1

private lemma isGlobalForwardODESol_mmTraj_zero {k₁ km₁ k₂ e₀ s₀ c₀ : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂)
    (hs₀ : 0 ≤ s₀) (hc₀ : 0 ≤ c₀) (hce₀ : c₀ ≤ e₀) :
    ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ
      (mmTraj k₁ km₁ k₂ e₀ s₀ c₀ 0) (mmTraj k₁ km₁ k₂ e₀ s₀ c₀) := by
  simpa only [mmTraj_zero] using isGlobalForwardODESol_mmTraj hk₁ hkm₁ hk₂ hs₀ hc₀ hce₀

/-- Any global forward ODE solution of `mmField` starting at `(s₀, c₀)` equals `mmTraj` on
`[0, ∞)`. -/
theorem mmTraj_eq_of_isGlobalForwardODESol {k₁ km₁ k₂ e₀ s₀ c₀ : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂)
    (hs₀ : 0 ≤ s₀) (hc₀ : 0 ≤ c₀) (hce₀ : c₀ ≤ e₀)
    {y : ℝ → ℝ × ℝ} (hy : ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (s₀, c₀) y) :
    EqOn y (mmTraj k₁ km₁ k₂ e₀ s₀ c₀) (Ici 0) :=
  (mmTraj_spec hk₁ hkm₁ hk₂ hs₀ hc₀ hce₀).2.2 y hy

/-- Nonnegativity `0 ≤ s(t)` along `mmTraj`. -/
theorem mmTraj_nonneg_fst {k₁ km₁ k₂ e₀ s₀ c₀ t : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂)
    (hs₀ : 0 ≤ s₀) (hc₀ : 0 ≤ c₀) (hce₀ : c₀ ≤ e₀) (ht : 0 ≤ t) :
    0 ≤ (mmTraj k₁ km₁ k₂ e₀ s₀ c₀ t).1 :=
  ((mmTraj_spec hk₁ hkm₁ hk₂ hs₀ hc₀ hce₀).2.1 t ht).1

/-- Nonnegativity `0 ≤ c(t)` along `mmTraj`. -/
theorem mmTraj_nonneg_snd {k₁ km₁ k₂ e₀ s₀ c₀ t : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂)
    (hs₀ : 0 ≤ s₀) (hc₀ : 0 ≤ c₀) (hce₀ : c₀ ≤ e₀) (ht : 0 ≤ t) :
    0 ≤ (mmTraj k₁ km₁ k₂ e₀ s₀ c₀ t).2 :=
  ((mmTraj_spec hk₁ hkm₁ hk₂ hs₀ hc₀ hce₀).2.1 t ht).2.1

/-- Enzyme conservation bound `c(t) ≤ e₀` along `mmTraj`. -/
theorem mmTraj_snd_le {k₁ km₁ k₂ e₀ s₀ c₀ t : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂)
    (hs₀ : 0 ≤ s₀) (hc₀ : 0 ≤ c₀) (hce₀ : c₀ ≤ e₀) (ht : 0 ≤ t) :
    (mmTraj k₁ km₁ k₂ e₀ s₀ c₀ t).2 ≤ e₀ :=
  ((mmTraj_spec hk₁ hkm₁ hk₂ hs₀ hc₀ hce₀).2.1 t ht).2.2.1

/-- Total substrate-complex conservation bound `s(t) + c(t) ≤ s₀ + c₀` along `mmTraj`. -/
theorem mmTraj_sum_le {k₁ km₁ k₂ e₀ s₀ c₀ t : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂)
    (hs₀ : 0 ≤ s₀) (hc₀ : 0 ≤ c₀) (hce₀ : c₀ ≤ e₀) (ht : 0 ≤ t) :
    (mmTraj k₁ km₁ k₂ e₀ s₀ c₀ t).1 + (mmTraj k₁ km₁ k₂ e₀ s₀ c₀ t).2 ≤ s₀ + c₀ :=
  ((mmTraj_spec hk₁ hkm₁ hk₂ hs₀ hc₀ hce₀).2.1 t ht).2.2.2

private lemma deriv_nonpos_of_nonneg_left {g : ℝ → ℝ} {t₀ t d : ℝ} (ht : t₀ < t)
    (hd : HasDerivAt g d t) (hg : ∀ τ ≥ t₀, 0 ≤ g τ) (hgt : g t = 0) : d ≤ 0 := by
  refine le_of_tendsto hd.tendsto_slope_zero_left ?_
  filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr ht)] with h hh
  rw [smul_eq_mul, hgt, sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hh.2.le) (hg (t + h) (by linarith [hh.1]))

private lemma globalSol_mem_mmSimplex {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (x 0) x)
    (hs₀ : 0 ≤ (x 0).1) (hc₀ : 0 ≤ (x 0).2) (hce₀ : (x 0).2 ≤ e₀) :
    ∀ t ≥ 0, x t ∈ mmSimplex e₀ (x 0).1 (x 0).2 := fun t ht ↦
  mem_mmSimplex_of_localSol hk₁ hkm₁ hk₂ hs₀ hc₀ hce₀ (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩

private lemma globalSol_pos_of_pos {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 ≤ k₂) (he₀ : 0 < e₀) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (x 0) x)
    (hs₀ : 0 < (x 0).1) (hc₀ : 0 ≤ (x 0).2) (hce₀ : (x 0).2 ≤ e₀) :
    (∀ t ≥ 0, 0 < (x t).1) ∧ ∀ t > 0, 0 < (x t).2 ∧ (x t).2 < e₀ := by
  have hmem := globalSol_mem_mmSimplex hk₁.le hkm₁.le hk₂ hx hs₀.le hc₀ hce₀
  have hfst_pos : ∀ t ≥ 0, 0 < (x t).1 := fun t ht ↦ by
    have hV_le : ∀ τ ∈ Ici (0 : ℝ), -mmDs k₁ km₁ e₀ (x τ) ≤ -(k₁ * e₀) * (-(x τ).1) :=
      fun τ hτ ↦ by
        have hm := hmem τ hτ; rw [mmDs_apply]
        nlinarith [hk₁.le, hkm₁.le, hm.1, hm.2.1, mul_nonneg hm.2.1 hm.1]
    have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (continuous_fst.comp_continuousOn hx.continuousOn).neg
      (fun τ hτ ↦ (hasDerivWithinAt_fst_mm hx hτ).fun_neg) hV_le ht
    dsimp only [Function.comp_def, Pi.neg_apply] at hgr
    linarith [mul_pos hs₀ (Real.exp_pos (-(k₁ * e₀) * (t - 0)))]
  refine ⟨hfst_pos, fun t ht ↦ ?_⟩
  have hxt := hmem t ht.le
  have hdc := hasDerivAt_snd_mm hx ht
  refine ⟨lt_of_le_of_ne hxt.2.1 fun heq ↦ ?_, lt_of_le_of_ne hxt.2.2.1 fun heq ↦ ?_⟩
  · have hle := deriv_nonpos_of_nonneg_left ht hdc (fun τ hτ ↦ (hmem τ hτ).2.1) heq.symm
    rw [mmDc_apply, ← heq] at hle
    linarith [mul_pos (mul_pos hk₁ he₀) (hfst_pos t ht.le)]
  · have hle := deriv_nonpos_of_nonneg_left ht ((hasDerivAt_const t e₀).fun_sub hdc)
      (fun τ hτ ↦ sub_nonneg.mpr (hmem τ hτ).2.2.1) (by simp [heq])
    rw [mmDc_apply, heq] at hle
    linarith [mul_pos (by linarith : 0 < km₁ + k₂) he₀]

/-- Strict positivity `0 < s(t)` for `t ≥ 0` and `0 < c(t) < e₀` for `t > 0` along `mmTraj`
whenever `0 < s₀` and `0 ≤ c₀ ≤ e₀` (including `c₀ = 0`). -/
theorem mmTraj_pos_of_pos {k₁ km₁ k₂ e₀ s₀ c₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 ≤ k₂) (he₀ : 0 < e₀)
    (hs₀ : 0 < s₀) (hc₀ : 0 ≤ c₀) (hce₀ : c₀ ≤ e₀) :
    (∀ t ≥ 0, 0 < (mmTraj k₁ km₁ k₂ e₀ s₀ c₀ t).1) ∧
    ∀ t > 0, 0 < (mmTraj k₁ km₁ k₂ e₀ s₀ c₀ t).2 ∧ (mmTraj k₁ km₁ k₂ e₀ s₀ c₀ t).2 < e₀ :=
  globalSol_pos_of_pos hk₁ hkm₁ hk₂ he₀
    (isGlobalForwardODESol_mmTraj_zero hk₁.le hkm₁.le hk₂ hs₀.le hc₀ hce₀)
    (by simpa only [mmTraj_zero] using hs₀) (by simpa only [mmTraj_zero] using hc₀)
    (by simpa only [mmTraj_zero] using hce₀)

private lemma tendsto_globalSol_zero {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (x 0) x)
    (hs₀ : 0 ≤ (x 0).1) (hc₀ : 0 ≤ (x 0).2) (hce₀ : (x 0).2 ≤ e₀) :
    Tendsto x atTop (𝓝 (0, 0)) := by
  let K := mmSimplex e₀ (x 0).1 (x 0).2
  have hmem : ∀ t ≥ 0, x t ∈ K := globalSol_mem_mmSimplex hk₁.le hkm₁ hk₂.le hx hs₀ hc₀ hce₀
  obtain ⟨M, hM⟩ := (isCompact_mmSimplex e₀ (x 0).1 (x 0).2).exists_bound_of_continuousOn
    (continuous_mmField k₁ km₁ k₂ e₀).continuousOn
  have hx_uc : UniformContinuousOn x (Ici 0) :=
    ((convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (C := ⟨max M 0, le_max_right _ _⟩)
      (fun t ht ↦ hx.hasDerivWithinAt ht) fun t ht ↦
        Subtype.mk_le_mk.mpr ((hM (x t) (hmem t ht)).trans (le_max_left _ _))).uniformContinuousOn
  let E : ℝ → ℝ := fun t ↦ (x t).1 + (x t).2
  have hE_cont : ContinuousOn E (Ici 0) :=
    (continuous_fst.add continuous_snd).comp_continuousOn hx.continuousOn
  have hE_deriv : ∀ t ≥ 0, HasDerivWithinAt E (-k₂ * (x t).2) (Ici t) t := fun t ht ↦
    ((hasDerivWithinAt_fst_mm hx ht).fun_add (hasDerivWithinAt_snd_mm hx ht)).congr_deriv
      (mmDs_add_mmDc k₁ km₁ k₂ e₀ (x t))
  have hE_hasDeriv : ∀ t > 0, HasDerivAt E (-k₂ * (x t).2) t := fun t ht ↦
    ((hasDerivAt_fst_mm hx ht).fun_add (hasDerivAt_snd_mm hx ht)).congr_deriv
      (mmDs_add_mmDc k₁ km₁ k₂ e₀ (x t))
  have hE_anti : AntitoneOn E (Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0) hE_cont
    (fun t ht ↦ by
      rw [interior_Ici] at ht
      exact (hE_hasDeriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht
      rw [(hE_hasDeriv t ht).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk₂.le) (hmem t ht.le).2.1)
  let Eext : ℝ → ℝ := fun t ↦ E (max t 0)
  have hEext_anti : Antitone Eext := fun a b hab ↦
    hE_anti (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
  have hEext_bdd : BddBelow (range Eext) := ⟨0, by
    rintro _ ⟨t, rfl⟩; exact add_nonneg (hmem (max t 0) (le_max_right _ _)).1
      (hmem (max t 0) (le_max_right _ _)).2.1⟩
  have hE_lim : Tendsto E atTop (𝓝 (⨅ t, Eext t)) :=
    (tendsto_atTop_ciInf hEext_anti hEext_bdd).congr' <| by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; simp [Eext, max_eq_left ht]
  have hk₂c_zero : Tendsto (fun t ↦ -k₂ * (x t).2) atTop (𝓝 0) :=
    ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt hE_cont hE_lim hE_deriv
      (((isCompact_mmSimplex e₀ (x 0).1 (x 0).2).uniformContinuousOn_of_continuous
        (continuous_const.mul continuous_snd).continuousOn).comp hx_uc (fun t ht ↦ hmem t ht))
  have hc_zero : Tendsto (fun t ↦ (x t).2) atTop (𝓝 0) := by
    simpa [hk₂.ne'] using hk₂c_zero.const_mul (-k₂)⁻¹
  have hs_lim : Tendsto (fun t ↦ (x t).1) atTop (𝓝 (⨅ t, Eext t)) := by
    simpa [E] using hE_lim.sub hc_zero
  have hDc_cont : Continuous (mmDc k₁ km₁ k₂ e₀) := by rw [mmDc_def]; fun_prop
  have hDc_zero : Tendsto (fun t ↦ mmDc k₁ km₁ k₂ e₀ (x t)) atTop (𝓝 0) :=
    ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt
      (continuous_snd.comp_continuousOn hx.continuousOn) hc_zero
      (fun t ht ↦ hasDerivWithinAt_snd_mm hx ht)
      (((isCompact_mmSimplex e₀ (x 0).1 (x 0).2).uniformContinuousOn_of_continuous
        hDc_cont.continuousOn).comp hx_uc (fun t ht ↦ hmem t ht))
  have hDc_lim : Tendsto (fun t ↦ mmDc k₁ km₁ k₂ e₀ (x t)) atTop
      (𝓝 (k₁ * (e₀ - 0) * (⨅ t, Eext t) - (km₁ + k₂) * 0)) := by
    simp_rw [mmDc_apply]
    exact ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hc_zero)).mul hs_lim).sub
      (tendsto_const_nhds.mul hc_zero)
  have hL_zero : ⨅ t, Eext t = 0 := by
    simpa [mul_ne_zero hk₁.ne' he₀.ne'] using tendsto_nhds_unique hDc_lim hDc_zero
  rw [hL_zero] at hs_lim
  simpa only [nhds_prod_eq] using hs_lim.prodMk hc_zero

/-- Global asymptotic convergence `(s(t), c(t)) → (0, 0)` as `t → ∞` along `mmTraj`. -/
theorem tendsto_mmTraj_zero {k₁ km₁ k₂ e₀ s₀ c₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hs₀ : 0 ≤ s₀) (hc₀ : 0 ≤ c₀) (hce₀ : c₀ ≤ e₀) :
    Tendsto (mmTraj k₁ km₁ k₂ e₀ s₀ c₀) atTop (𝓝 (0, 0)) :=
  tendsto_globalSol_zero hk₁ hkm₁ hk₂ he₀
    (isGlobalForwardODESol_mmTraj_zero hk₁.le hkm₁ hk₂.le hs₀ hc₀ hce₀)
    (by simpa only [mmTraj_zero] using hs₀) (by simpa only [mmTraj_zero] using hc₀)
    (by simpa only [mmTraj_zero] using hce₀)

/-! ## 2. Nullcline Derivatives, Vector-Field Inwardness, and Positive Invariance of $\Gamma$ -/

/-- Derivative of the $c$-nullcline $\gamma_c(s) = e_0 s / (K_M + s)$ whenever $K_M + s \ne 0$. -/
theorem hasDerivAt_gammaC {k₁ km₁ k₂ e₀ s : ℝ} (hden : kmConst k₁ km₁ k₂ + s ≠ 0) :
    HasDerivAt (gammaC k₁ km₁ k₂ e₀)
      (kmConst k₁ km₁ k₂ * e₀ / (kmConst k₁ km₁ k₂ + s) ^ 2) s := by
  rw [gammaC_def]
  refine (((hasDerivAt_id s).const_mul e₀).div ((hasDerivAt_id s).const_add _) hden).congr_deriv ?_
  simp only [id_eq]; ring

/-- Derivative of the $s$-nullcline $\gamma_s(s) = e_0 s / (K_S + s)$ whenever $K_S + s \ne 0$. -/
theorem hasDerivAt_gammaS {k₁ km₁ e₀ s : ℝ} (hden : ksConst k₁ km₁ + s ≠ 0) :
    HasDerivAt (gammaS k₁ km₁ e₀)
      (ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2) s := by
  rw [gammaS_def]
  refine (((hasDerivAt_id s).const_mul e₀).div ((hasDerivAt_id s).const_add _) hden).congr_deriv ?_
  simp only [id_eq]; ring

/-- Vanishing of $\dot{c}$ on the $c$-nullcline $\gamma_c$. -/
theorem mmDc_on_gammaC {k₁ km₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0)
    (e₀ : ℝ) {s : ℝ} (hden : kmConst k₁ km₁ k₂ + s ≠ 0) :
    mmDc k₁ km₁ k₂ e₀ (s, gammaC k₁ km₁ k₂ e₀ s) = 0 := by
  rw [mmDc_eq_km hk₁, gammaC_apply]; field_simp [hden]; ring

/-- Value $\dot{s}(s, \gamma_c(s)) = -\frac{k_2 e_0 s}{K_M + s} = \mathrm{sQSSARate}(s)$. -/
theorem mmDs_on_gammaC {k₁ km₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0)
    (e₀ : ℝ) {s : ℝ} (hden : kmConst k₁ km₁ k₂ + s ≠ 0) :
    mmDs k₁ km₁ e₀ (s, gammaC k₁ km₁ k₂ e₀ s) = sQSSARate k₁ km₁ k₂ e₀ s := by
  rw [mmDs_eq_ks hk₁, gammaC_apply, sQSSARate_apply]
  have hk₂ : k₁ * (kmConst k₁ km₁ k₂ - ksConst k₁ km₁) = k₂ := by
    rw [kmConst_eq_add, add_sub_cancel_left, mul_vanSlykeConst hk₁]
  field_simp [hden]
  linear_combination -e₀ * s * hk₂

/-- Strict negativity of $\dot{s}$ along $\gamma_c$ for $s > 0$. -/
theorem mmDs_on_gammaC_neg {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs : 0 < s) :
    mmDs k₁ km₁ e₀ (s, gammaC k₁ km₁ k₂ e₀ s) < 0 := by
  have hden : 0 < kmConst k₁ km₁ k₂ + s := by linarith [kmConst_pos hk₁ hkm₁ hk₂]
  rw [mmDs_on_gammaC hk₁.ne' e₀ hden.ne', sQSSARate_apply, neg_div]
  exact neg_lt_zero.mpr (div_pos (mul_pos (mul_pos hk₂ he₀) hs) hden)

/-- Vanishing of $\dot{s}$ on the $s$-nullcline $\gamma_s$. -/
theorem mmDs_on_gammaS {k₁ : ℝ} (hk₁ : k₁ ≠ 0)
    (km₁ e₀ : ℝ) {s : ℝ} (hden : ksConst k₁ km₁ + s ≠ 0) :
    mmDs k₁ km₁ e₀ (s, gammaS k₁ km₁ e₀ s) = 0 := by
  rw [mmDs_eq_ks hk₁, gammaS_apply]; field_simp [hden]; ring

/-- Value $\dot{c}(s, \gamma_s(s)) = -\frac{k_2 e_0 s}{K_S + s}$. -/
theorem mmDc_on_gammaS {k₁ : ℝ} (hk₁ : k₁ ≠ 0)
    (km₁ k₂ e₀ : ℝ) {s : ℝ} (hden : ksConst k₁ km₁ + s ≠ 0) :
    mmDc k₁ km₁ k₂ e₀ (s, gammaS k₁ km₁ e₀ s) = -(k₂ * e₀ * s) / (ksConst k₁ km₁ + s) := by
  rw [mmDc_eq_km hk₁, gammaS_apply]
  have hk₂ : k₁ * (kmConst k₁ km₁ k₂ - ksConst k₁ km₁) = k₂ := by
    rw [kmConst_eq_add, add_sub_cancel_left, mul_vanSlykeConst hk₁]
  field_simp [hden]
  linear_combination -e₀ * s * hk₂

/-- Strict negativity of $\dot{c}$ along $\gamma_s$ for $s > 0$. -/
theorem mmDc_on_gammaS_neg {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs : 0 < s) :
    mmDc k₁ km₁ k₂ e₀ (s, gammaS k₁ km₁ e₀ s) < 0 := by
  have hden : 0 < ksConst k₁ km₁ + s := by linarith [ksConst_pos hk₁ hkm₁]
  rw [mmDc_on_gammaS hk₁.ne' km₁ k₂ e₀ hden.ne', neg_div]
  exact neg_lt_zero.mpr (div_pos (mul_pos (mul_pos hk₂ he₀) hs) hden)

/-- Vector-field inwardness on $\gamma_c$: $\dot{c}(s, \gamma_c(s)) - \gamma_c'(s) \dot{s}(s,
\gamma_c(s)) > 0$ for $s > 0$. -/
theorem gammaC_inward_gt_zero {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs : 0 < s) :
    0 < mmDc k₁ km₁ k₂ e₀ (s, gammaC k₁ km₁ k₂ e₀ s) -
      deriv (gammaC k₁ km₁ k₂ e₀) s * mmDs k₁ km₁ e₀ (s, gammaC k₁ km₁ k₂ e₀ s) := by
  have hden : 0 < kmConst k₁ km₁ k₂ + s := by linarith [kmConst_pos hk₁ hkm₁ hk₂]
  rw [mmDc_on_gammaC hk₁.ne' e₀ hden.ne', (hasDerivAt_gammaC hden.ne').deriv, zero_sub,
    neg_mul_eq_mul_neg]
  exact mul_pos (div_pos (mul_pos (kmConst_pos hk₁ hkm₁ hk₂) he₀) (sq_pos_of_pos hden))
    (neg_pos.mpr (mmDs_on_gammaC_neg hk₁ hkm₁ hk₂ he₀ hs))

/-- Vector-field inwardness on $\gamma_s$: $\dot{c}(s, \gamma_s(s)) - \gamma_s'(s) \dot{s}(s,
\gamma_s(s)) < 0$ for $s > 0$. -/
theorem gammaS_inward_lt_zero {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs : 0 < s) :
    mmDc k₁ km₁ k₂ e₀ (s, gammaS k₁ km₁ e₀ s) -
      deriv (gammaS k₁ km₁ e₀) s * mmDs k₁ km₁ e₀ (s, gammaS k₁ km₁ e₀ s) < 0 := by
  have hden : 0 < ksConst k₁ km₁ + s := by linarith [ksConst_pos hk₁ hkm₁]
  rw [mmDs_on_gammaS hk₁.ne' km₁ e₀ hden.ne', mul_zero, sub_zero]
  exact mmDc_on_gammaS_neg hk₁ hkm₁ hk₂ he₀ hs

private lemma gammaC_le_gammaS {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 ≤ e₀) (hs : 0 ≤ s) :
    gammaC k₁ km₁ k₂ e₀ s ≤ gammaS k₁ km₁ e₀ s := by
  rw [gammaC_apply, gammaS_apply]
  exact div_le_div_of_nonneg_left (mul_nonneg he₀ hs)
    (by linarith [ksConst_pos hk₁ hkm₁]) (by linarith [ksConst_lt_kmConst hk₁ km₁ hk₂])

private lemma gammaS_lt_e₀ {k₁ km₁ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (he₀ : 0 < e₀) (hs : 0 ≤ s) :
    gammaS k₁ km₁ e₀ s < e₀ := by
  rw [gammaS_apply, div_lt_iff₀ (by linarith [ksConst_pos hk₁ hkm₁])]
  nlinarith [ksConst_pos hk₁ hkm₁]

private lemma globalSol_zero_eq_zero {k₁ km₁ k₂ e₀ : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (0, 0) x) :
    ∀ t ≥ 0, x t = (0, 0) := by
  have hconst : ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (0, 0) (fun _ ↦ (0, 0)) :=
    ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ by
      rw [show mmField k₁ km₁ k₂ e₀ (0, 0) = (0, 0) by simp [mmField_apply, mmDs_apply, mmDc_apply]]
      exact hasDerivWithinAt_const t (Ici 0) (0, 0)⟩
  exact fun t ht ↦
    ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_mmField k₁ km₁ k₂ e₀) hx hconst ht

private lemma continuousOn_gammaC {k₁ km₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂)
    (e₀ : ℝ) : ContinuousOn (gammaC k₁ km₁ k₂ e₀) (Ici 0) := by
  simp_rw [gammaC_def]
  exact (continuousOn_const.fun_mul continuousOn_id).div
    (continuousOn_const.fun_add continuousOn_id)
    fun s hs ↦ by linarith [kmConst_pos hk₁ hkm₁ hk₂, mem_Ici.mp hs]

private lemma continuousOn_gammaS {k₁ km₁ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (e₀ : ℝ) :
    ContinuousOn (gammaS k₁ km₁ e₀) (Ici 0) := by
  simp_rw [gammaS_def]
  exact (continuousOn_const.fun_mul continuousOn_id).div
    (continuousOn_const.fun_add continuousOn_id)
    fun s hs ↦ by linarith [ksConst_pos hk₁ hkm₁, mem_Ici.mp hs]

private lemma ge_gammaC_of_init {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (x 0) x)
    (hs_pos : ∀ t ≥ 0, 0 < (x t).1) (hinit : gammaC k₁ km₁ k₂ e₀ (x 0).1 ≤ (x 0).2) :
    ∀ t ≥ 0, gammaC k₁ km₁ k₂ e₀ (x t).1 ≤ (x t).2 := by
  intro t ht
  let g : ℝ → ℝ := fun τ ↦ (x τ).2 - gammaC k₁ km₁ k₂ e₀ (x τ).1
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (continuous_snd.comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self)).fun_sub
      ((continuousOn_gammaC hk₁ hkm₁ hk₂ e₀).comp
        (continuous_fst.comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self))
        fun τ hτ ↦ (hs_pos τ hτ.1).le)
  have hg_deriv : ∀ τ ∈ Ico 0 t, HasDerivWithinAt g
      (mmDc k₁ km₁ k₂ e₀ (x τ) -
        (kmConst k₁ km₁ k₂ * e₀ / (kmConst k₁ km₁ k₂ + (x τ).1) ^ 2) *
          mmDs k₁ km₁ e₀ (x τ)) (Ici τ) τ := fun τ hτ ↦
    (hasDerivWithinAt_snd_mm hx hτ.1).fun_sub
      ((hasDerivAt_gammaC (by linarith [hs_pos τ hτ.1])).comp_hasDerivWithinAt τ
        (hasDerivWithinAt_fst_mm hx hτ.1))
  have hg_sign : ∀ τ ∈ Ico 0 t, g τ < 0 →
      0 ≤ mmDc k₁ km₁ k₂ e₀ (x τ) -
        (kmConst k₁ km₁ k₂ * e₀ / (kmConst k₁ km₁ k₂ + (x τ).1) ^ 2) *
          mmDs k₁ km₁ e₀ (x τ) := fun τ hτ hlt ↦ by
    have hsτ := hs_pos τ hτ.1
    have hc_lt : (x τ).2 < gammaC k₁ km₁ k₂ e₀ (x τ).1 := sub_lt_zero.mp hlt
    have hcs_lt : (x τ).2 < gammaS k₁ km₁ e₀ (x τ).1 :=
      hc_lt.trans_le (gammaC_le_gammaS hk₁ hkm₁ hk₂ he₀.le hsτ.le)
    have hdc_pos : 0 < mmDc k₁ km₁ k₂ e₀ (x τ) := by
      rw [mmDc_eq_km hk₁.ne']; rw [gammaC_apply, lt_div_iff₀ (by linarith)] at hc_lt; nlinarith
    have hds_neg : mmDs k₁ km₁ e₀ (x τ) < 0 := by
      rw [mmDs_eq_ks hk₁.ne']
      rw [gammaS_apply, lt_div_iff₀ (by linarith [ksConst_pos hk₁ hkm₁])] at hcs_lt; nlinarith
    have hd_pos : 0 < kmConst k₁ km₁ k₂ * e₀ / (kmConst k₁ km₁ k₂ + (x τ).1) ^ 2 := by positivity
    nlinarith
  have hres := ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg_Icc hg_cont (sub_nonneg.mpr hinit)
    hg_deriv hg_sign t ⟨ht, le_rfl⟩
  exact sub_nonneg.mp hres

private lemma le_gammaS_of_init {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (x 0) x)
    (hs_pos : ∀ t ≥ 0, 0 < (x t).1) (hinit : (x 0).2 ≤ gammaS k₁ km₁ e₀ (x 0).1) :
    ∀ t ≥ 0, (x t).2 ≤ gammaS k₁ km₁ e₀ (x t).1 := by
  intro t ht
  let g : ℝ → ℝ := fun τ ↦ gammaS k₁ km₁ e₀ (x τ).1 - (x τ).2
  have hks := ksConst_pos hk₁ hkm₁
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    ((continuousOn_gammaS hk₁ hkm₁ e₀).comp
      (continuous_fst.comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self))
      fun τ hτ ↦ (hs_pos τ hτ.1).le).fun_sub
      (continuous_snd.comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self))
  have hg_deriv : ∀ τ ∈ Ico 0 t, HasDerivWithinAt g
      ((ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + (x τ).1) ^ 2) *
        mmDs k₁ km₁ e₀ (x τ) - mmDc k₁ km₁ k₂ e₀ (x τ)) (Ici τ) τ := fun τ hτ ↦
    ((hasDerivAt_gammaS (by linarith [hs_pos τ hτ.1])).comp_hasDerivWithinAt τ
      (hasDerivWithinAt_fst_mm hx hτ.1)).fun_sub (hasDerivWithinAt_snd_mm hx hτ.1)
  have hg_sign : ∀ τ ∈ Ico 0 t, g τ < 0 →
      0 ≤ (ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + (x τ).1) ^ 2) *
        mmDs k₁ km₁ e₀ (x τ) - mmDc k₁ km₁ k₂ e₀ (x τ) := fun τ hτ hlt ↦ by
    have hsτ := hs_pos τ hτ.1
    have hcs_gt : gammaS k₁ km₁ e₀ (x τ).1 < (x τ).2 := sub_lt_zero.mp hlt
    have hc_gt : gammaC k₁ km₁ k₂ e₀ (x τ).1 < (x τ).2 :=
      (gammaC_le_gammaS hk₁ hkm₁ hk₂ he₀.le hsτ.le).trans_lt hcs_gt
    have hds_pos : 0 < mmDs k₁ km₁ e₀ (x τ) := by
      rw [mmDs_eq_ks hk₁.ne']; rw [gammaS_apply, div_lt_iff₀ (by linarith)] at hcs_gt; nlinarith
    have hdc_neg : mmDc k₁ km₁ k₂ e₀ (x τ) < 0 := by
      rw [mmDc_eq_km hk₁.ne']
      rw [gammaC_apply, div_lt_iff₀ (by linarith [kmConst_pos hk₁ hkm₁ hk₂])] at hc_gt; nlinarith
    have hd_pos : 0 < ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + (x τ).1) ^ 2 := by positivity
    nlinarith
  have hres := ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg_Icc hg_cont (sub_nonneg.mpr hinit)
    hg_deriv hg_sign t ⟨ht, le_rfl⟩
  exact sub_nonneg.mp hres

/-- Positive invariance of the trapping region $\Gamma = \{(s, c) \in \mathbb{R}^2_{\ge 0} :
\gamma_c(s) \le c \le \gamma_s(s)\}$ under the Michaelis--Menten vector field `mmField`. -/
theorem isPositivelyInvariant_regionGamma {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    ODE.IsPositivelyInvariant (mmField k₁ km₁ k₂ e₀) (regionGamma k₁ km₁ k₂ e₀) := by
  intro x hx hx0 t ht
  rw [mem_regionGamma_iff] at hx0 ⊢
  rcases eq_or_lt_of_le hx0.1 with hs0 | hs0_pos
  · have hc0 : (x 0).2 = 0 := by
      have h1 := hx0.2.2.1; have h2 := hx0.2.2.2
      rw [← hs0, gammaC_zero] at h1; rw [← hs0, gammaS_zero] at h2; linarith
    have hxt := globalSol_zero_eq_zero ((Prod.ext hs0.symm hc0 : x 0 = (0, 0)) ▸ hx) t ht
    rw [hxt, gammaC_zero, gammaS_zero]; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · have hce₀ : (x 0).2 ≤ e₀ := hx0.2.2.2.trans (gammaS_lt_e₀ hk₁ hkm₁ he₀ hx0.1).le
    have hpos := globalSol_pos_of_pos hk₁ hkm₁ hk₂.le he₀ hx hs0_pos hx0.2.1 hce₀
    have hmem := globalSol_mem_mmSimplex hk₁.le hkm₁.le hk₂.le hx hs0_pos.le hx0.2.1 hce₀ t ht
    exact ⟨hmem.1, hmem.2.1, ge_gammaC_of_init hk₁ hkm₁ hk₂ he₀ hx hpos.1 hx0.2.2.1 t ht,
      le_gammaS_of_init hk₁ hkm₁ hk₂ he₀ hx hpos.1 hx0.2.2.2 t ht⟩

/-- Strict decrease of $s(t)$ (and strict interior bound $c(t) < \gamma_s(s(t))$ for $t > t_0$)
along any global solution remaining in $\Gamma$ on $[t_0, \infty)$ with $s(t_0) > 0$. -/
theorem strictAntiOn_fst_of_mem_regionGamma {k₁ km₁ k₂ e₀ t₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (ht₀ : 0 ≤ t₀) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (x 0) x)
    (hs₀ : 0 < (x t₀).1) (hgam : ∀ t ≥ t₀, x t ∈ regionGamma k₁ km₁ k₂ e₀) :
    StrictAntiOn (fun t ↦ (x t).1) (Ici t₀) ∧
      ∀ t > t₀, (x t).2 < gammaS k₁ km₁ e₀ (x t).1 := by
  let y : ℝ → ℝ × ℝ := fun u ↦ x (u + t₀)
  have hy : ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (y 0) y := by
    simpa only [y, zero_add] using hx.shift ht₀
  have hy0 := mem_regionGamma_iff.mp (hgam t₀ le_rfl)
  have hpos := globalSol_pos_of_pos hk₁ hkm₁ hk₂.le he₀ hy (by simpa only [y, zero_add] using hs₀)
    (by simpa only [y, zero_add] using hy0.2.1)
    (by simpa only [y, zero_add] using hy0.2.2.2.trans (gammaS_lt_e₀ hk₁ hkm₁ he₀ hs₀.le).le)
  have hs_pos : ∀ t ≥ t₀, 0 < (x t).1 := fun t ht ↦ by
    simpa [y, sub_add_cancel] using hpos.1 (t - t₀) (sub_nonneg.mpr ht)
  have hlt_gamS : ∀ t > t₀, (x t).2 < gammaS k₁ km₁ e₀ (x t).1 := fun t ht ↦ by
    refine lt_of_le_of_ne (mem_regionGamma_iff.mp (hgam t ht.le)).2.2.2 fun heq ↦ ?_
    have hden : ksConst k₁ km₁ + (x t).1 ≠ 0 := by linarith [ksConst_pos hk₁ hkm₁, hs_pos t ht.le]
    have hg_deriv : HasDerivAt (fun τ ↦ gammaS k₁ km₁ e₀ (x τ).1 - (x τ).2)
        ((ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + (x t).1) ^ 2) *
          mmDs k₁ km₁ e₀ (x t) - mmDc k₁ km₁ k₂ e₀ (x t)) t :=
      ((hasDerivAt_gammaS hden).comp t (hasDerivAt_fst_mm hx (ht₀.trans_lt ht))).fun_sub
        (hasDerivAt_snd_mm hx (ht₀.trans_lt ht))
    have hle := deriv_nonpos_of_nonneg_left ht hg_deriv
      (fun τ hτ ↦ sub_nonneg.mpr (mem_regionGamma_iff.mp (hgam τ hτ)).2.2.2) (by simp [heq])
    rw [show x t = ((x t).1, (x t).2) from rfl, heq, mmDs_on_gammaS hk₁.ne' km₁ e₀ hden,
      mul_zero, zero_sub] at hle
    linarith [mmDc_on_gammaS_neg hk₁ hkm₁ hk₂ he₀ (hs_pos t ht.le)]
  refine ⟨strictAntiOn_of_deriv_neg (convex_Ici t₀)
    (continuous_fst.comp_continuousOn (hx.continuousOn.mono (Ici_subset_Ici.mpr ht₀)))
    fun t ht ↦ ?_, hlt_gamS⟩
  rw [interior_Ici] at ht
  rw [(hasDerivAt_fst_mm hx (ht₀.trans_lt ht)).deriv, mmDs_eq_ks hk₁.ne']
  have hcs := hlt_gamS t ht
  rw [gammaS_apply, lt_div_iff₀ (by linarith [ksConst_pos hk₁ hkm₁, hs_pos t ht.le])] at hcs
  nlinarith

/-! ## 3. Crossing the $c$-Nullcline (`tCross`) -/

/-- Every trajectory starting on the $s$-axis at `(s₀, 0)` with `s₀ > 0` crosses the $c$-nullcline
$\gamma_c$ in finite time `t_cross > 0` and remains inside $\Gamma$ for all `t ≥ t_cross`. -/
theorem exists_crossing_gammaC {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs₀ : 0 < s₀) :
    let traj := mmTraj k₁ km₁ k₂ e₀ s₀ 0
    ∃ t_cross > (0 : ℝ),
      (traj t_cross).2 = gammaC k₁ km₁ k₂ e₀ (traj t_cross).1 ∧
      (∀ t ∈ Ico 0 t_cross, (traj t).2 < gammaC k₁ km₁ k₂ e₀ (traj t).1) ∧
      ∀ t ≥ t_cross, traj t ∈ regionGamma k₁ km₁ k₂ e₀ := by
  intro traj
  have hx := isGlobalForwardODESol_mmTraj hk₁.le hkm₁.le hk₂.le hs₀.le le_rfl he₀.le
  have hpos := mmTraj_pos_of_pos hk₁ hkm₁ hk₂.le he₀ hs₀ le_rfl he₀.le
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  let g : ℝ → ℝ := fun t ↦ (traj t).2 - gammaC k₁ km₁ k₂ e₀ (traj t).1
  have hg0 : g 0 < 0 := by
    dsimp [g, traj]
    rw [mmTraj_zero, gammaC_apply, zero_sub, neg_lt_zero]
    exact div_pos (mul_pos he₀ hs₀) (by linarith)
  have hex_ge : ∃ t ≥ (0 : ℝ), 0 ≤ g t := by
    by_contra hall
    push Not at hall
    have hc_strict : StrictMonoOn (fun t ↦ (traj t).2) (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        (continuous_snd.comp_continuousOn hx.continuousOn) fun t ht ↦ ?_
      rw [interior_Ici] at ht
      have hd : HasDerivAt (fun τ ↦ (traj τ).2) (mmDc k₁ km₁ k₂ e₀ (traj t)) t :=
        hasDerivAt_snd_mm hx ht
      rw [hd.deriv, mmDc_eq_km hk₁.ne']
      have hlt : (traj t).2 < gammaC k₁ km₁ k₂ e₀ (traj t).1 := sub_lt_zero.mp (hall t ht.le)
      have hden : 0 < kmConst k₁ km₁ k₂ + (traj t).1 := by linarith [hpos.1 t ht.le]
      rw [gammaC_apply, lt_div_iff₀ hden] at hlt
      nlinarith
    have hc1_pos : 0 < (traj 1).2 := (hpos.2 1 zero_lt_one).1
    have hlim_c : Tendsto (fun t ↦ (traj t).2) atTop (𝓝 0) :=
      continuous_snd.continuousAt.tendsto.comp
        (tendsto_mmTraj_zero hk₁ hkm₁.le hk₂ he₀ hs₀.le le_rfl he₀.le)
    have hge1 : ∀ t ≥ (1 : ℝ), (traj 1).2 ≤ (traj t).2 := fun t ht ↦
      (hc_strict.monotoneOn) zero_le_one (zero_le_one.trans ht) ht
    have hle0 := ge_of_tendsto hlim_c ((eventually_ge_atTop (1 : ℝ)).mono hge1)
    linarith
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ 0 ≤ g t}
  have hg_cont : ContinuousOn g (Ici 0) :=
    (continuous_snd.comp_continuousOn hx.continuousOn).fun_sub
      ((continuousOn_gammaC hk₁ hkm₁ hk₂ e₀).comp
        (continuous_fst.comp_continuousOn hx.continuousOn) fun t ht ↦ (hpos.1 t ht).le)
  have hS_closed : IsClosed S := by
    rw [show S = Ici 0 ∩ (Ici 0 ∩ g ⁻¹' Ici 0) by ext t; simp [S]]
    exact isClosed_Ici.inter (hg_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici)
  have hmem : sInf S ∈ S := hS_closed.csInf_mem hex_ge ⟨0, fun _ h ↦ h.1⟩
  have ht_pos : 0 < sInf S := lt_of_le_of_ne hmem.1 fun h0 ↦ by
    have h0mem : 0 ∈ S := h0 ▸ hmem; linarith [h0mem.2]
  have hbelow : ∀ t ∈ Ico 0 (sInf S), (traj t).2 < gammaC k₁ km₁ k₂ e₀ (traj t).1 := fun t ht ↦ by
    by_contra hge; push Not at hge
    exact not_le_of_gt ht.2 (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨ht.1, sub_nonneg.mpr hge⟩)
  have hgt_eq : g (sInf S) = 0 := by
    refine le_antisymm ?_ hmem.2
    have hlim : Tendsto g (𝓝[Ioo 0 (sInf S)] (sInf S)) (𝓝 (g (sInf S))) :=
      (hg_cont (sInf S) hmem.1).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self |>.trans
        (nhdsWithin_mono _ (fun _ h ↦ h.1)))
    have : (𝓝[Ioo (0 : ℝ) (sInf S)] (sInf S)).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsLT ht_pos]; infer_instance
    exact le_of_tendsto hlim <| by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (sub_lt_zero.mpr (hbelow t ⟨ht.1.le, ht.2⟩)).le
  refine ⟨sInf S, ht_pos, sub_eq_zero.mp hgt_eq, hbelow, fun t ht ↦ ?_⟩
  have hcross_mem : traj (sInf S) ∈ regionGamma k₁ km₁ k₂ e₀ := by
    have hs_pos := hpos.1 (sInf S) hmem.1
    rw [mem_regionGamma_iff]
    exact ⟨hs_pos.le, (hpos.2 (sInf S) ht_pos).1.le, (sub_eq_zero.mp hgt_eq).symm.le,
      (sub_eq_zero.mp hgt_eq).le.trans (gammaC_le_gammaS hk₁ hkm₁ hk₂ he₀.le hs_pos.le)⟩
  have hsh : ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (traj (0 + sInf S))
      (fun u ↦ traj (u + sInf S)) := by simpa only [zero_add] using hx.shift hmem.1
  simpa [traj, sub_add_cancel] using
    isPositivelyInvariant_regionGamma hk₁ hkm₁ hk₂ he₀ (fun u ↦ traj (u + sInf S))
      hsh (by simpa only [zero_add] using hcross_mem) (t - sInf S) (sub_nonneg.mpr ht)

/-- First crossing time $t_{\mathrm{cross}} > 0$ at which the trajectory `mmTraj` starting at
`(s₀, 0)` meets the $c$-nullcline $c = \gamma_c(s)$. -/
def tCross (k₁ km₁ k₂ e₀ s₀ : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧
    gammaC k₁ km₁ k₂ e₀ (mmTraj k₁ km₁ k₂ e₀ s₀ 0 t).1 ≤ (mmTraj k₁ km₁ k₂ e₀ s₀ 0 t).2}

/-- Defining equality for `tCross`. -/
theorem tCross_def (k₁ km₁ k₂ e₀ s₀ : ℝ) :
    tCross k₁ km₁ k₂ e₀ s₀ = sInf {t : ℝ | 0 ≤ t ∧
      gammaC k₁ km₁ k₂ e₀ (mmTraj k₁ km₁ k₂ e₀ s₀ 0 t).1 ≤
        (mmTraj k₁ km₁ k₂ e₀ s₀ 0 t).2} := by rfl

/-- Characterization of `tCross`: `0 < tCross`, crossing equality on `gammaC`, strict positivity
below `gammaC` on `[0, tCross)`, and trapping in `regionGamma` for `t ≥ tCross`. -/
theorem tCross_spec {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs₀ : 0 < s₀) :
    let traj := mmTraj k₁ km₁ k₂ e₀ s₀ 0
    let tc := tCross k₁ km₁ k₂ e₀ s₀
    0 < tc ∧
      (traj tc).2 = gammaC k₁ km₁ k₂ e₀ (traj tc).1 ∧
      (∀ t ∈ Ico 0 tc, (traj t).2 < gammaC k₁ km₁ k₂ e₀ (traj t).1) ∧
      ∀ t ≥ tc, traj t ∈ regionGamma k₁ km₁ k₂ e₀ := by
  obtain ⟨t₁, ht₁_pos, ht₁_eq, ht₁_lt, ht₁_gam⟩ :=
    exists_crossing_gammaC hk₁ hkm₁ hk₂ he₀ hs₀
  have htc_eq : tCross k₁ km₁ k₂ e₀ s₀ = t₁ := by
    rw [tCross_def]
    refine le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨ht₁_pos.le, ht₁_eq.ge⟩) ?_
    refine le_csInf ⟨t₁, ht₁_pos.le, ht₁_eq.ge⟩ fun t ht ↦ ?_
    by_contra hlt; push Not at hlt
    exact not_le_of_gt (ht₁_lt t ⟨ht.1, hlt⟩) ht.2
  rw [htc_eq]; exact ⟨ht₁_pos, ht₁_eq, ht₁_lt, ht₁_gam⟩

/-- Strict decrease of $s(t)$ for all $t \ge t_{\mathrm{cross}}$ along `mmTraj`. -/
theorem strictAntiOn_mmTraj_fst_from_tCross {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs₀ : 0 < s₀) :
    StrictAntiOn (fun t ↦ (mmTraj k₁ km₁ k₂ e₀ s₀ 0 t).1) (Ici (tCross k₁ km₁ k₂ e₀ s₀)) := by
  have hspec := tCross_spec hk₁ hkm₁ hk₂ he₀ hs₀
  have hpos := mmTraj_pos_of_pos hk₁ hkm₁ hk₂.le he₀ hs₀ le_rfl he₀.le
  exact (strictAntiOn_fst_of_mem_regionGamma hk₁ hkm₁ hk₂ he₀ hspec.1.le
    (isGlobalForwardODESol_mmTraj_zero hk₁.le hkm₁.le hk₂.le hs₀.le le_rfl he₀.le)
    (hpos.1 _ hspec.1.le) hspec.2.2.2).1

/-! ## 4. Analytic Fast Separatrix and Origin Slow-Slope Tangency -/

/-- Existence and germ-uniqueness of the real-analytic fast separatrix `ψ` at `(0, 0)` with
`ψ 0 = 0` and slope `deriv ψ 0 = fastSlope k₁ km₁ k₂ e₀ < 0`. -/
theorem exists_unique_analyticAt_fastSeparatrix {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    ∃ ψ : ℝ → ℝ,
      AnalyticAt ℝ ψ 0 ∧ ψ 0 = 0 ∧ deriv ψ 0 = fastSlope k₁ km₁ k₂ e₀ ∧
      (∀ᶠ s in 𝓝 0, mmPhaseG k₁ km₁ e₀ (s, ψ s) * deriv ψ s = mmPhaseF k₁ km₁ k₂ e₀ (s, ψ s)) ∧
      ∀ ψ' : ℝ → ℝ,
        AnalyticAt ℝ ψ' 0 → ψ' 0 = 0 → deriv ψ' 0 = fastSlope k₁ km₁ k₂ e₀ →
        (∀ᶠ s in 𝓝 0,
          mmPhaseG k₁ km₁ e₀ (s, ψ' s) * deriv ψ' s = mmPhaseF k₁ km₁ k₂ e₀ (s, ψ' s)) →
        ψ' =ᶠ[𝓝 0] ψ := by
  obtain ⟨hFan, hGan, hdG, hdF⟩ := analyticAt_and_fderiv_mmPhase_zero k₁ km₁ k₂ e₀
  obtain ⟨hm₁, hm₂⟩ := slope_quad_ks hk₁.ne' hkm₁.ne' (originDisc_pos hk₁ hkm₁ k₂ he₀).le
  have hquad : ksConst k₁ km₁ * fastSlope k₁ km₁ k₂ e₀ ^ 2 +
      (-e₀ - (-kmConst k₁ km₁ k₂)) * fastSlope k₁ km₁ k₂ e₀ - e₀ = 0 := by linear_combination hm₂
  obtain ⟨hlt, hplus_neg, hplus_eq, hminus_eq⟩ := originEigen_lt_and_eq_slope hk₁ hkm₁ hk₂ he₀
  have hlam_neg : -e₀ + ksConst k₁ km₁ * fastSlope k₁ km₁ k₂ e₀ < 0 :=
    (mul_lt_mul_iff_right₀ hk₁).mp (by linarith [hminus_eq, hlt, hplus_neg])
  have hplus_a : -e₀ + ksConst k₁ km₁ * slowSlope k₁ km₁ k₂ e₀ < 0 :=
    (mul_lt_mul_iff_right₀ hk₁).mp (by linarith [hplus_eq, hplus_neg])
  have hvieta : ksConst k₁ km₁ * (slowSlope k₁ km₁ k₂ e₀ + fastSlope k₁ km₁ k₂ e₀) =
      -kmConst k₁ km₁ k₂ - (-e₀) := by
    have hne : fastSlope k₁ km₁ k₂ e₀ - slowSlope k₁ km₁ k₂ e₀ ≠ 0 :=
      sub_ne_zero.mpr (ne_of_lt ((fastSlope_neg hk₁ hkm₁ k₂ he₀).trans
        (slowSlope_pos hk₁ hkm₁ k₂ he₀)))
    have hdiff : (fastSlope k₁ km₁ k₂ e₀ - slowSlope k₁ km₁ k₂ e₀) *
        (ksConst k₁ km₁ * (slowSlope k₁ km₁ k₂ e₀ + fastSlope k₁ km₁ k₂ e₀) -
          (-kmConst k₁ km₁ k₂ - (-e₀))) = 0 := by linear_combination hm₂ - hm₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)
  have htrans_lt : (-kmConst k₁ km₁ k₂ - ksConst k₁ km₁ * fastSlope k₁ km₁ k₂ e₀) /
      (-e₀ + ksConst k₁ km₁ * fastSlope k₁ km₁ k₂ e₀) < 1 := by
    have heq_num : -kmConst k₁ km₁ k₂ - ksConst k₁ km₁ * fastSlope k₁ km₁ k₂ e₀ =
        -e₀ + ksConst k₁ km₁ * slowSlope k₁ km₁ k₂ e₀ := by linarith
    rw [heq_num, div_lt_one_of_neg hlam_neg]
    exact (mul_lt_mul_iff_right₀ hk₁).mp (by linarith)
  have hnonres : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≠
      (-kmConst k₁ km₁ k₂ - ksConst k₁ km₁ * fastSlope k₁ km₁ k₂ e₀) /
        (-e₀ + ksConst k₁ km₁ * fastSlope k₁ km₁ k₂ e₀) - 1 := fun k hk ↦ by
    linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
  obtain ⟨ψ, hψ_sol, hψ_uniq⟩ := ODE.exists_unique_analyticAt_planarSingularODE
    hFan hGan (by simp) (by simp) hdG hdF hquad hlam_neg.ne hnonres
  exact ⟨ψ, hψ_sol.analyticAt, hψ_sol.eval, hψ_sol.deriv, hψ_sol.eventually_eq,
    fun ψ' ha he hd hev ↦ hψ_uniq ψ' ⟨ha, he, hd, hev⟩⟩

private lemma mmSlope_gt_ray_of_gt_slowSlope {k₁ km₁ k₂ e₀ r s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (he₀ : 0 < e₀)
    (hm₁r : slowSlope k₁ km₁ k₂ e₀ < r) (hs : 0 < s)
    (hs_ub : s < e₀ / r - ksConst k₁ km₁) :
    r < mmSlope k₁ km₁ k₂ e₀ s (r * s) := by
  have hm₁_pos := slowSlope_pos hk₁ hkm₁ k₂ he₀
  have hr_pos : 0 < r := hm₁_pos.trans hm₁r
  have hm₂_neg := fastSlope_neg hk₁ hkm₁ k₂ he₀
  obtain ⟨hq₁, hq₂⟩ := slope_quad_ks hk₁.ne' hkm₁.ne' (originDisc_pos hk₁ hkm₁ k₂ he₀).le
  set m₁ := slowSlope k₁ km₁ k₂ e₀; set m₂ := fastSlope k₁ km₁ k₂ e₀
  have hvieta : ksConst k₁ km₁ * (m₁ + m₂) = -(kmConst k₁ km₁ k₂ - e₀) := by
    have hdiff : (m₁ - m₂) * (ksConst k₁ km₁ * (m₁ + m₂) + (kmConst k₁ km₁ k₂ - e₀)) = 0 := by
      linear_combination hq₁ - hq₂
    linarith [(mul_eq_zero.mp hdiff).resolve_left (by linarith)]
  have hprod : ksConst k₁ km₁ * m₁ * m₂ = -e₀ := by linear_combination m₁ * hvieta - hq₁
  have hquad_pos : 0 < ksConst k₁ km₁ * r ^ 2 + (kmConst k₁ km₁ k₂ - e₀) * r - e₀ := by
    rw [show ksConst k₁ km₁ * r ^ 2 + (kmConst k₁ km₁ k₂ - e₀) * r - e₀ =
        ksConst k₁ km₁ * (r - m₁) * (r - m₂) by linear_combination r * hvieta - hprod]
    exact mul_pos (mul_pos (ksConst_pos hk₁ hkm₁) (sub_pos.mpr hm₁r)) (by linarith)
  have hden_pos : 0 < e₀ - r * (ksConst k₁ km₁ + s) := by
    have h2 := (lt_div_iff₀' hr_pos).mp (lt_sub_iff_add_lt.mp hs_ub); linarith
  have hden_prod : 0 < e₀ * s - (ksConst k₁ km₁ + s) * (r * s) := by
    nlinarith [mul_pos hs hden_pos]
  rw [mmSlope_apply, lt_div_iff₀ hden_prod]
  nlinarith [mul_pos hs (mul_pos hr_pos (by linarith : 0 < 1 + r))]

private lemma mmSlope_mono_c {k₁ km₁ k₂ e₀ s c₁ c₂ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 ≤ e₀) (hs : 0 < s)
    (hc₁ : c₁ < gammaS k₁ km₁ e₀ s) (hc₂ : c₂ < gammaS k₁ km₁ e₀ s) (hle : c₁ ≤ c₂) :
    mmSlope k₁ km₁ k₂ e₀ s c₁ ≤ mmSlope k₁ km₁ k₂ e₀ s c₂ := by
  have hd1 := phaseDen_pos_of_lt_gammaS hk₁ hkm₁ hs hc₁
  have hd2 := phaseDen_pos_of_lt_gammaS hk₁ hkm₁ hs hc₂
  rw [mmSlope_apply, mmSlope_apply, div_le_div_iff₀ hd1 hd2]
  have hdiff : -(e₀ * s - (kmConst k₁ km₁ k₂ + s) * c₂) * (e₀ * s - (ksConst k₁ km₁ + s) * c₁) -
      -(e₀ * s - (kmConst k₁ km₁ k₂ + s) * c₁) * (e₀ * s - (ksConst k₁ km₁ + s) * c₂) =
      vanSlykeConst k₁ k₂ * e₀ * s * (c₂ - c₁) := by
    linear_combination e₀ * s * (c₂ - c₁) * kmConst_eq_add k₁ km₁ k₂
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (vanSlykeConst_pos hk₁ hk₂).le he₀) hs.le)
    (sub_nonneg.mpr hle)]

/-- Any invariant phase curve `(s, y(s))` in $\Gamma$ over `(0, sMax)` approaches the origin along
the slow eigenspace slope: `y(s) / s → slowSlope` and `deriv y s → slowSlope` as `s → 0⁺`. -/
theorem tendsto_slope_phaseCurve_of_mem_regionGamma {k₁ km₁ k₂ e₀ sMax : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hsMax : 0 < sMax)
    {y : ℝ → ℝ}
    (hy_sol : ∀ s ∈ Ioo 0 sMax,
      DifferentiableAt ℝ y s ∧
        mmPhaseG k₁ km₁ e₀ (s, y s) * deriv y s = mmPhaseF k₁ km₁ k₂ e₀ (s, y s))
    (hy_mem : ∀ s ∈ Ioo 0 sMax, (s, y s) ∈ regionGamma k₁ km₁ k₂ e₀) :
    Tendsto (fun s ↦ y s / s) (𝓝[>] 0) (𝓝 (slowSlope k₁ km₁ k₂ e₀)) ∧
      Tendsto (deriv y) (𝓝[>] 0) (𝓝 (slowSlope k₁ km₁ k₂ e₀)) := by
  obtain ⟨hFan, hGan, hdG, hdF⟩ := analyticAt_and_fderiv_mmPhase_zero k₁ km₁ k₂ e₀
  obtain ⟨hm₁, hm₂⟩ := slope_quad_ks hk₁.ne' hkm₁.ne' (originDisc_pos hk₁ hkm₁ k₂ he₀).le
  obtain ⟨hlt, hplus_neg, hplus_eq, hminus_eq⟩ := originEigen_lt_and_eq_slope hk₁ hkm₁ hk₂ he₀
  set m₁ := slowSlope k₁ km₁ k₂ e₀; set m₂ := fastSlope k₁ km₁ k₂ e₀
  have hm₁_pos : 0 < m₁ := slowSlope_pos hk₁ hkm₁ k₂ he₀
  have hm₂_neg : m₂ < 0 := fastSlope_neg hk₁ hkm₁ k₂ he₀
  have hm₁_lt_ks : m₁ < e₀ / ksConst k₁ km₁ := slowSlope_lt_div_ksConst hk₁ hkm₁ hk₂ he₀
  have hks := ksConst_pos hk₁ hkm₁
  have hks_ub_lt : e₀ / (ksConst k₁ km₁ + sMax) < e₀ / ksConst k₁ km₁ :=
    div_lt_div_of_pos_left he₀ hks (by linarith)
  let R : ℝ := (max m₁ (e₀ / (ksConst k₁ km₁ + sMax)) + e₀ / ksConst k₁ km₁) / 2
  have hm₁_lt_R : m₁ < R := by
    dsimp [R]
    linarith [le_max_left m₁ (e₀ / (ksConst k₁ km₁ + sMax)), max_lt hm₁_lt_ks hks_ub_lt]
  have hR_lt_ks : R < e₀ / ksConst k₁ km₁ := by dsimp [R]; linarith [max_lt hm₁_lt_ks hks_ub_lt]
  have hR_pos : 0 < R := hm₁_pos.trans hm₁_lt_R
  have hks_ub_lt_R : e₀ / (ksConst k₁ km₁ + sMax) < R := by
    dsimp [R]; linarith [le_max_right m₁ (e₀ / (ksConst k₁ km₁ + sMax)), max_lt hm₁_lt_ks hks_ub_lt]
  let s₁ : ℝ := e₀ / R - ksConst k₁ km₁
  have hs₁_pos : 0 < s₁ := by
    have h1 := (lt_div_iff₀ hks).mp hR_lt_ks; dsimp [s₁]; rw [sub_pos, lt_div_iff₀ hR_pos]; linarith
  have hs₁_lt : s₁ < sMax := by
    have h2 := (div_lt_iff₀' hR_pos).mpr
      ((div_lt_iff₀ (by linarith : 0 < ksConst k₁ km₁ + sMax)).mp hks_ub_lt_R)
    dsimp [s₁]; linarith
  have hy_lt_gamS : ∀ s ∈ Ioo 0 sMax, y s < gammaS k₁ km₁ e₀ s := fun s hs ↦ by
    refine lt_of_le_of_ne (mem_regionGamma_iff.mp (hy_mem s hs)).2.2.2 fun heq ↦ ?_
    have hsol := (hy_sol s hs).2
    have hG0 : mmPhaseG k₁ km₁ e₀ (s, y s) = 0 := by
      have hds := mmDs_on_gammaS hk₁.ne' km₁ e₀ (s := s) (by linarith [hks, hs.1])
      rw [mmDs_eq_mul_mmPhaseG hk₁.ne', ← heq] at hds
      exact (mul_eq_zero.mp hds).resolve_left hk₁.ne'
    have hF_ne : mmPhaseF k₁ km₁ k₂ e₀ (s, y s) ≠ 0 := by
      have hdc := mmDc_on_gammaS_neg hk₁ hkm₁ hk₂ he₀ hs.1
      rw [mmDc_eq_mul_mmPhaseF hk₁.ne', ← heq] at hdc
      exact fun h0 ↦ by rw [h0, mul_zero] at hdc; exact lt_irrefl 0 hdc
    rw [hG0, zero_mul] at hsol; exact hF_ne hsol.symm
  have hy_lt_ray : ∀ s ∈ Ioo 0 s₁, y s < R * s := fun s hs ↦ by
    by_contra hge; push Not at hge
    let h : ℝ → ℝ := fun u ↦ y u - R * u
    have hIcc_sub : Icc s s₁ ⊆ Ioo 0 sMax := fun u hu ↦
      ⟨hs.1.trans_le hu.1, hu.2.trans_lt hs₁_lt⟩
    have hh_cont : ContinuousOn h (Icc s s₁) :=
      ContinuousOn.fun_sub (fun u hu ↦ (hy_sol u (hIcc_sub hu)).1.continuousAt.continuousWithinAt)
        (continuousOn_const.fun_mul continuousOn_id)
    let T : Set ℝ := Icc s s₁ ∩ h ⁻¹' Ici 0
    have hT_comp : IsCompact T := isCompact_Icc.of_isClosed_subset
      (hh_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    obtain ⟨u₀, hu₀, hu₀_max⟩ := hT_comp.exists_isMaxOn ⟨s, ⟨⟨le_rfl, hs.2.le⟩, sub_nonneg.mpr hge⟩⟩
      continuousOn_id
    have hu₀_lt : u₀ < s₁ := lt_of_le_of_ne hu₀.1.2 fun heq ↦ by
      have hgamS_eq : R * s₁ = gammaS k₁ km₁ e₀ s₁ := by
        rw [gammaS_apply, show ksConst k₁ km₁ + s₁ = e₀ / R by dsimp [s₁]; ring]
        field_simp [he₀.ne', hR_pos.ne']
      have hmem1 : 0 ≤ y u₀ - R * u₀ := hu₀.2
      rw [heq, hgamS_eq] at hmem1
      linarith [hy_lt_gamS s₁ ⟨hs₁_pos, hs₁_lt⟩]
    have hu₀_oo : u₀ ∈ Ioo 0 sMax := hIcc_sub hu₀.1
    have hden_u₀ : mmPhaseG k₁ km₁ e₀ (u₀, y u₀) ≠ 0 := by
      have h1 := phaseDen_pos_of_lt_gammaS hk₁ hkm₁ hu₀_oo.1 (hy_lt_gamS u₀ hu₀_oo)
      rw [mmPhaseG_apply]; linarith
    have hdy_eq : deriv y u₀ = mmSlope k₁ km₁ k₂ e₀ u₀ (y u₀) := by
      have heq := (hy_sol u₀ hu₀_oo).2
      rw [← mmDc_div_mmDs_eq_mmSlope hk₁.ne', mmDc_eq_mul_mmPhaseF hk₁.ne',
        mmDs_eq_mul_mmPhaseG hk₁.ne', mul_div_mul_left _ _ hk₁.ne', eq_comm, div_eq_iff hden_u₀,
        mul_comm]
      exact heq.symm
    have hRu₀_lt : R * u₀ < gammaS k₁ km₁ e₀ u₀ := by
      have h1 : ksConst k₁ km₁ + u₀ < e₀ / R := by dsimp [s₁] at hu₀_lt; linarith
      have h2 := (lt_div_iff₀' hR_pos).mp h1
      rw [gammaS_apply, lt_div_iff₀ (by linarith [hu₀_oo.1])]
      nlinarith [hu₀_oo.1]
    have hslope_gt : R < deriv y u₀ := by
      rw [hdy_eq]
      exact (mmSlope_gt_ray_of_gt_slowSlope hk₁ hkm₁ he₀ hm₁_lt_R hu₀_oo.1 hu₀_lt).trans_le
        (mmSlope_mono_c hk₁ hkm₁ hk₂ he₀.le hu₀_oo.1 hRu₀_lt (hy_lt_gamS u₀ hu₀_oo)
          (by linarith [show 0 ≤ y u₀ - R * u₀ from hu₀.2]))
    have hh_deriv : HasDerivAt h (deriv y u₀ - R) u₀ :=
      (hy_sol u₀ hu₀_oo).1.hasDerivAt.sub (by simpa using (hasDerivAt_id u₀).const_mul R)
    have hev_pos : ∀ᶠ u in 𝓝[>] u₀, 0 < h u := by
      have hlim := (hasDerivAt_iff_tendsto_slope.mp hh_deriv).mono_left
        (nhdsWithin_mono u₀ (s := Ioi u₀) fun _ hu ↦ ne_of_gt hu)
      filter_upwards [self_mem_nhdsWithin,
        hlim.eventually (lt_mem_nhds (sub_pos.mpr hslope_gt))] with u hu hpos
      rw [slope_def_field] at hpos
      have hsub_pos := (div_pos_iff_of_pos_right (sub_pos.mpr hu)).mp hpos
      have hmem0 : 0 ≤ h u₀ := hu₀.2
      linarith
    obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev_pos
    let u' : ℝ := (u₀ + min b s₁) / 2
    have hmin := lt_min hb hu₀_lt
    have hu'_T : u' ∈ T := ⟨⟨hu₀.1.1.trans (by dsimp [u']; linarith),
      by dsimp [u']; linarith [min_le_right b s₁]⟩,
      (hsub ⟨by dsimp [u']; linarith, by dsimp [u']; linarith [min_le_left b s₁]⟩).le⟩
    have hle : u' ≤ u₀ := hu₀_max hu'_T
    dsimp [u'] at hle; linarith
  obtain ⟨ψ, hψ_an, hψ0, hdψ0, hψ_eq, _⟩ :=
    exists_unique_analyticAt_fastSeparatrix hk₁ hkm₁ hk₂ he₀
  have hlam1_neg : -e₀ + ksConst k₁ km₁ * m₁ < 0 :=
    (mul_lt_mul_iff_right₀ hk₁).mp (by linarith [hplus_eq, hplus_neg])
  have hbeta : 1 < (-e₀ + ksConst k₁ km₁ * m₂) / (-e₀ + ksConst k₁ km₁ * m₁) := by
    rw [one_lt_div_of_neg hlam1_neg]
    exact (mul_lt_mul_iff_right₀ hk₁).mp (by linarith [hlt, hplus_eq, hminus_eq])
  have hden_Icc : ∀ u ∈ Icc (m₂ - 1) R, -e₀ + ksConst k₁ km₁ * u ≠ 0 := fun u hu ↦ by
    have hmul : R * ksConst k₁ km₁ < e₀ := (lt_div_iff₀ hks).mp hR_lt_ks
    have hu_le : ksConst k₁ km₁ * u ≤ ksConst k₁ km₁ * R := mul_le_mul_of_nonneg_left hu.2 hks.le
    linarith
  have hψ_slope : Tendsto (fun s ↦ (ψ s - 0) / (s - 0)) (𝓝[>] 0) (𝓝 m₂) := by
    have hderiv : HasDerivAt ψ m₂ 0 := hψ_an.differentiableAt.hasDerivAt.congr_deriv hdψ0
    exact ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono 0 (s := Ioi 0) fun _ hs ↦ ne_of_gt hs)).congr fun s ↦ by
        simp [slope_def_field, hψ0]
  have hψ_sol : ∀ᶠ s in 𝓝[>] 0,
      DifferentiableAt ℝ ψ s ∧
        mmPhaseG k₁ km₁ e₀ (s, ψ s) * deriv ψ s = mmPhaseF k₁ km₁ k₂ e₀ (s, ψ s) :=
    nhdsWithin_le_nhds ((hψ_an.eventually_analyticAt.and hψ_eq).mono fun _ hs ↦
      ⟨hs.1.differentiableAt, hs.2⟩)
  have hy_sol' : ∀ᶠ s in 𝓝[>] 0,
      DifferentiableAt ℝ y s ∧
        mmPhaseG k₁ km₁ e₀ (s, y s) * deriv y s = mmPhaseF k₁ km₁ k₂ e₀ (s, y s) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT hsMax) hy_sol
  have hy_ne : ∀ᶠ s in 𝓝[>] 0, y s ≠ ψ s := by
    filter_upwards [Ioo_mem_nhdsGT hsMax, hψ_slope.eventually (gt_mem_nhds hm₂_neg)] with s hs hψlt
    have hψs_neg : ψ s < 0 := lt_of_not_ge fun hnn ↦
      (div_nonneg hnn hs.1.le).not_gt (by simpa using hψlt)
    linarith [(mem_regionGamma_iff.mp (hy_mem s hs)).2.1]
  have hy_mem' : ∀ᶠ s in 𝓝[>] 0, (y s - 0) / (s - 0) ∈ Icc (m₂ - 1) R := by
    filter_upwards [Ioo_mem_nhdsGT hs₁_pos] with s hs
    have hy0 : 0 ≤ y s := (mem_regionGamma_iff.mp (hy_mem s ⟨hs.1, hs.2.trans hs₁_lt⟩)).2.1
    have hnn : 0 ≤ (y s - 0) / (s - 0) := by simpa using div_nonneg hy0 hs.1.le
    have hlt' : (y s - 0) / (s - 0) < R := by simpa using (div_lt_iff₀ hs.1).mpr (hy_lt_ray s hs)
    exact ⟨by linarith, hlt'.le⟩
  simpa only [sub_zero] using ODE.tendsto_slope_of_planarNode_invariantCurve_Ioi
    (hFan.contDiffAt (n := 2)) (hGan.contDiffAt (n := 2)) (by simp) (by simp) hdG hdF
    (by linear_combination hm₁) hlam1_neg.ne (by linear_combination hm₂)
    (hm₂_neg.trans hm₁_pos).ne hbeta ⟨by linarith, hm₁_lt_R.le⟩ ⟨by linarith, by linarith⟩
    hden_Icc hψ_slope hψ_sol hy_sol' hy_ne hy_mem'

/-- Scalar-ODE form of origin slow-slope tangency: any solution `y` of `y'(s) = mmSlope s (y s)`
lying in $\Gamma$ on `(0, sMax)` satisfies `y(s)/s → slowSlope` and `deriv y s → slowSlope`. -/
theorem tendsto_slope_phaseCurve_of_hasDerivAt {k₁ km₁ k₂ e₀ sMax : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hsMax : 0 < sMax)
    {y : ℝ → ℝ} (hy_sol : ∀ s ∈ Ioo 0 sMax, HasDerivAt y (mmSlope k₁ km₁ k₂ e₀ s (y s)) s)
    (hy_mem : ∀ s ∈ Ioo 0 sMax, (s, y s) ∈ regionGamma k₁ km₁ k₂ e₀) :
    Tendsto (fun s ↦ y s / s) (𝓝[>] 0) (𝓝 (slowSlope k₁ km₁ k₂ e₀)) ∧
      Tendsto (deriv y) (𝓝[>] 0) (𝓝 (slowSlope k₁ km₁ k₂ e₀)) := by
  refine tendsto_slope_phaseCurve_of_mem_regionGamma hk₁ hkm₁ hk₂ he₀ hsMax (fun s hs ↦ ?_) hy_mem
  have hlt : y s < gammaS k₁ km₁ e₀ s := by
    refine lt_of_le_of_ne (mem_regionGamma_iff.mp (hy_mem s hs)).2.2.2 fun heq ↦ ?_
    have hden : ksConst k₁ km₁ + s ≠ 0 := by linarith [ksConst_pos hk₁ hkm₁, hs.1]
    have hmin : IsLocalMin (fun u ↦ gammaS k₁ km₁ e₀ u - y u) s := by
      refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦ ?_
      dsimp only; linarith [heq, (mem_regionGamma_iff.mp (hy_mem u hu)).2.2.2]
    have hslope0 : mmSlope k₁ km₁ k₂ e₀ s (y s) = 0 := by
      rw [heq, mmSlope_apply, gammaS_apply, mul_div_cancel₀ _ hden, sub_self, div_zero]
    have hzero := hmin.hasDerivAt_eq_zero ((hasDerivAt_gammaS hden).sub (hslope0 ▸ hy_sol s hs))
    have hpos : 0 < ksConst k₁ km₁ * e₀ / (ksConst k₁ km₁ + s) ^ 2 :=
      div_pos (mul_pos (ksConst_pos hk₁ hkm₁) he₀)
        (sq_pos_of_pos (by linarith [ksConst_pos hk₁ hkm₁, hs.1]))
    linarith
  have hG_ne : mmPhaseG k₁ km₁ e₀ (s, y s) ≠ 0 := by
    have h1 := phaseDen_pos_of_lt_gammaS hk₁ hkm₁ hs.1 hlt; rw [mmPhaseG_apply]; linarith
  have hdy : deriv y s = mmSlope k₁ km₁ k₂ e₀ s (y s) := (hy_sol s hs).deriv
  rw [← mmDc_div_mmDs_eq_mmSlope hk₁.ne', mmDc_eq_mul_mmPhaseF hk₁.ne',
    mmDs_eq_mul_mmPhaseG hk₁.ne', mul_div_mul_left _ _ hk₁.ne'] at hdy
  refine ⟨(hy_sol s hs).differentiableAt, ?_⟩
  rw [hdy, mul_comm, div_mul_cancel₀ _ hG_ne]

private lemma tendsto_mmSlope_of_tendsto_div {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) {s c : ℝ → ℝ}
    (hs_pos : ∀ᶠ t in atTop, 0 < s t) (hs0 : Tendsto s atTop (𝓝 0))
    (hdiv : Tendsto (fun t ↦ c t / s t) atTop (𝓝 (slowSlope k₁ km₁ k₂ e₀))) :
    Tendsto (fun t ↦ mmSlope k₁ km₁ k₂ e₀ (s t) (c t)) atTop
      (𝓝 (slowSlope k₁ km₁ k₂ e₀)) := by
  set m₁ := slowSlope k₁ km₁ k₂ e₀
  obtain ⟨hm₁, _⟩ := slope_quad_ks hk₁.ne' hkm₁.ne' (originDisc_pos hk₁ hkm₁ k₂ he₀).le
  obtain ⟨_, hplus_neg, hplus_eq, _⟩ := originEigen_lt_and_eq_slope hk₁ hkm₁ hk₂ he₀
  have hden_ne : e₀ - ksConst k₁ km₁ * m₁ ≠ 0 := by
    have h1 : k₁ * (-e₀ + ksConst k₁ km₁ * m₁) < 0 := by linarith [hplus_eq, hplus_neg]
    nlinarith
  have hlim_num : Tendsto (fun t ↦ -(e₀ - (kmConst k₁ km₁ k₂ + s t) * (c t / s t))) atTop
      (𝓝 (-(e₀ - kmConst k₁ km₁ k₂ * m₁))) := by
    simpa using (tendsto_const_nhds.sub ((tendsto_const_nhds.add hs0).mul hdiv)).neg
  have hlim_den : Tendsto (fun t ↦ e₀ - (ksConst k₁ km₁ + s t) * (c t / s t)) atTop
      (𝓝 (e₀ - ksConst k₁ km₁ * m₁)) := by
    simpa using tendsto_const_nhds.sub ((tendsto_const_nhds.add hs0).mul hdiv)
  have hval : -(e₀ - kmConst k₁ km₁ k₂ * m₁) / (e₀ - ksConst k₁ km₁ * m₁) = m₁ := by
    rw [div_eq_iff hden_ne]; dsimp only [m₁]; linear_combination hm₁
  refine (hval ▸ hlim_num.div hlim_den hden_ne).congr' ?_
  filter_upwards [hs_pos] with t ht
  dsimp only [Pi.div_apply]; rw [mmSlope_apply]; field_simp [ht.ne']

/-- Asymptotic slow-slope tangency along any global forward trajectory remaining in $\Gamma$ on
`[t₀, ∞)` with `(x t₀).1 > 0`: both `c(t) / s(t)` and `mmSlope (s t) (c t)` converge to
`slowSlope k₁ km₁ k₂ e₀` as `t → ∞`. -/
theorem tendsto_slope_of_mem_regionGamma {k₁ km₁ k₂ e₀ t₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (ht₀ : 0 ≤ t₀)
    {x : ℝ → ℝ × ℝ} (hx : ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (x 0) x)
    (hs₀ : 0 < (x t₀).1) (hgam : ∀ t ≥ t₀, x t ∈ regionGamma k₁ km₁ k₂ e₀) :
    Tendsto (fun t ↦ (x t).2 / (x t).1) atTop (𝓝 (slowSlope k₁ km₁ k₂ e₀)) ∧
      Tendsto (fun t ↦ mmSlope k₁ km₁ k₂ e₀ (x t).1 (x t).2) atTop
        (𝓝 (slowSlope k₁ km₁ k₂ e₀)) := by
  let s : ℝ → ℝ := fun t ↦ (x t).1
  set sMax : ℝ := s t₀
  have hanti := strictAntiOn_fst_of_mem_regionGamma hk₁ hkm₁ hk₂ he₀ ht₀ hx hs₀ hgam
  have hs_anti : StrictAntiOn s (Ici t₀) := hanti.1
  have hlt_gamS : ∀ t > t₀, (x t).2 < gammaS k₁ km₁ e₀ (s t) := hanti.2
  let x' : ℝ → ℝ × ℝ := fun u ↦ x (u + t₀)
  have hx' : ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (x' 0) x' := by
    simpa only [x', zero_add] using hx.shift ht₀
  have hx'0 := mem_regionGamma_iff.mp (hgam t₀ le_rfl)
  have hx'ce₀ : (x' 0).2 ≤ e₀ := by
    simpa [x'] using hx'0.2.2.2.trans (gammaS_lt_e₀ hk₁ hkm₁ he₀ hs₀.le).le
  have hpos' := globalSol_pos_of_pos hk₁ hkm₁ hk₂.le he₀ hx' (by simpa [x'] using hs₀)
    (by simpa [x'] using hx'0.2.1) hx'ce₀
  have hs_pos : ∀ t ≥ t₀, 0 < s t := fun t ht ↦ by
    simpa [s, x', sub_add_cancel] using hpos'.1 (t - t₀) (sub_nonneg.mpr ht)
  have hlim' := tendsto_globalSol_zero hk₁ hkm₁.le hk₂ he₀ hx' (by simpa [x'] using hs₀.le)
    (by simpa [x'] using hx'0.2.1) hx'ce₀
  have hs_lim : Tendsto s atTop (𝓝 0) := by
    have hshift : Tendsto (fun t ↦ t - t₀) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + t₀, fun t ht ↦ by linarith⟩
    exact ((continuous_fst.continuousAt.tendsto.comp hlim').comp hshift).congr fun t ↦ by
      simp [s, x', sub_add_cancel]
  have hex : ∀ u ∈ Ioo 0 sMax, ∃ t ∈ Ici t₀, s t = u := fun u hu ↦ by
    obtain ⟨T, hT₀, hTu⟩ :=
      ((eventually_ge_atTop t₀).and (hs_lim.eventually (gt_mem_nhds hu.1))).exists
    have hs_cont : ContinuousOn s (Icc t₀ T) := continuous_fst.comp_continuousOn
      (hx.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀)))
    obtain ⟨t, ht, hst⟩ := intermediate_value_Icc' hT₀ hs_cont ⟨hTu.le, hu.2.le⟩
    exact ⟨t, ht.1, hst⟩
  classical
  let τ : ℝ → ℝ := fun u ↦ if h : ∃ t ∈ Ici t₀, s t = u then Classical.choose h else t₀
  have hτ_spec : ∀ u ∈ Ioo 0 sMax, τ u ∈ Ici t₀ ∧ s (τ u) = u := fun u hu ↦ by
    dsimp only [τ]; split_ifs with h
    · exact Classical.choose_spec h
    · exact absurd (hex u hu) h
  have hτ_gt : ∀ u ∈ Ioo 0 sMax, t₀ < τ u := fun u hu ↦
    lt_of_le_of_ne (hτ_spec u hu).1 fun heq ↦ hu.2.ne ((heq ▸ (hτ_spec u hu).2).symm)
  have hτ_cont : ∀ u₀ ∈ Ioo 0 sMax, ContinuousAt τ u₀ := fun u₀ hu₀ ↦ by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let t₁ : ℝ := max ((t₀ + τ u₀) / 2) (τ u₀ - ε / 2)
    let t₂ : ℝ := τ u₀ + ε / 2
    have ht₀_lt_τ := hτ_gt u₀ hu₀
    have ht₁_gt : t₀ < t₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have ht₁_lt : t₁ < τ u₀ := max_lt (by linarith) (by linarith)
    have ht₂_gt : τ u₀ < t₂ := by dsimp [t₂]; linarith
    have hs_lt₁ : u₀ < s t₁ := (hτ_spec u₀ hu₀).2 ▸ hs_anti ht₁_gt.le (hτ_spec u₀ hu₀).1 ht₁_lt
    have hs_lt₂ : s t₂ < u₀ := (hτ_spec u₀ hu₀).2 ▸
      hs_anti (hτ_spec u₀ hu₀).1 (ht₀_lt_τ.le.trans ht₂_gt.le) ht₂_gt
    let δ : ℝ := min (min (u₀ - s t₂) (s t₁ - u₀)) (min u₀ (sMax - u₀))
    have hδ_pos : 0 < δ := lt_min (lt_min (sub_pos.mpr hs_lt₂) (sub_pos.mpr hs_lt₁))
      (lt_min hu₀.1 (sub_pos.mpr hu₀.2))
    have hδ_a : δ ≤ u₀ - s t₂ := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_b : δ ≤ s t₁ - u₀ := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_c : δ ≤ u₀ := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_d : δ ≤ sMax - u₀ := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨δ, hδ_pos, fun {u} hu_dist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hu_dist
    have hu_oo : u ∈ Ioo 0 sMax := ⟨by linarith, by linarith⟩
    have hst₁ : s (τ u) < s t₁ := by rw [(hτ_spec u hu_oo).2]; linarith
    have hst₂ : s t₂ < s (τ u) := by rw [(hτ_spec u hu_oo).2]; linarith
    have ht₁_lt_u : t₁ < τ u := lt_of_not_ge fun hle ↦
      (hs_anti.antitoneOn (hτ_spec u hu_oo).1 ht₁_gt.le hle).not_gt hst₁
    have hu_lt_t₂ : τ u < t₂ := lt_of_not_ge fun hle ↦
      (hs_anti.antitoneOn (ht₀_lt_τ.le.trans ht₂_gt.le) (hτ_spec u hu_oo).1 hle).not_gt hst₂
    dsimp only [t₁, t₂] at ht₁_lt_u hu_lt_t₂
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right ((t₀ + τ u₀) / 2) (τ u₀ - ε / 2)], by linarith⟩
  let y : ℝ → ℝ := fun u ↦ (x (τ u)).2
  have hy_deriv : ∀ u ∈ Ioo 0 sMax, HasDerivAt y (mmSlope k₁ km₁ k₂ e₀ u (y u)) u := fun u hu ↦ by
    have hτu_pos : 0 < τ u := ht₀.trans_lt (hτ_gt u hu)
    have hds_neg : mmDs k₁ km₁ e₀ (x (τ u)) < 0 := by
      have hden_pos := phaseDen_pos_of_lt_gammaS hk₁ hkm₁ (hs_pos (τ u) (hτ_spec u hu).1)
        (hlt_gamS (τ u) (hτ_gt u hu))
      rw [mmDs_eq_mul_mmPhaseG hk₁.ne', mmPhaseG_apply]; nlinarith
    have hτ_deriv : HasDerivAt τ (mmDs k₁ km₁ e₀ (x (τ u)))⁻¹ u :=
      HasDerivAt.of_local_left_inverse (hτ_cont u hu) (hasDerivAt_fst_mm hx hτu_pos) hds_neg.ne
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun v hv ↦ (hτ_spec v hv).2)
    refine ((hasDerivAt_snd_mm hx hτu_pos).comp u hτ_deriv).congr_deriv ?_
    have hxeq : x (τ u) = (u, y u) := Prod.ext (hτ_spec u hu).2 rfl
    rw [hxeq, ← div_eq_mul_inv, mmDc_div_mmDs_eq_mmSlope hk₁.ne']
  have hy_mem : ∀ u ∈ Ioo 0 sMax, (u, y u) ∈ regionGamma k₁ km₁ k₂ e₀ := fun u hu ↦ by
    have hxeq : (u, y u) = x (τ u) := Prod.ext (hτ_spec u hu).2.symm rfl
    exact hxeq ▸ hgam (τ u) (hτ_spec u hu).1
  have hy_lim := (tendsto_slope_phaseCurve_of_hasDerivAt hk₁ hkm₁ hk₂ he₀ hs₀ hy_deriv hy_mem).1
  have hs_within : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs_lim, (eventually_ge_atTop t₀).mono fun t ht ↦ hs_pos t ht⟩
  have hdiv_lim : Tendsto (fun t ↦ (x t).2 / (x t).1) atTop (𝓝 (slowSlope k₁ km₁ k₂ e₀)) := by
    refine (hy_lim.comp hs_within).congr' ?_
    filter_upwards [eventually_gt_atTop t₀] with t ht
    have hst_oo : s t ∈ Ioo 0 sMax := ⟨hs_pos t ht.le, hs_anti le_rfl ht.le ht⟩
    have hτ_eq : τ (s t) = t :=
      hs_anti.injOn (hτ_spec (s t) hst_oo).1 ht.le (hτ_spec (s t) hst_oo).2
    simp [y, s, hτ_eq]
  exact ⟨hdiv_lim, tendsto_mmSlope_of_tendsto_div hk₁ hkm₁ hk₂ he₀
    ((eventually_ge_atTop t₀).mono fun t ht ↦ hs_pos t ht) hs_lim hdiv_lim⟩

/-- Asymptotic slow-slope tangency for the canonical trajectory `mmTraj` starting at `(s₀, 0)`
with `s₀ > 0`. -/
theorem tendsto_slope_mmTraj_atTop {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs₀ : 0 < s₀) :
    let traj := mmTraj k₁ km₁ k₂ e₀ s₀ 0
    Tendsto (fun t ↦ (traj t).2 / (traj t).1) atTop (𝓝 (slowSlope k₁ km₁ k₂ e₀)) ∧
      Tendsto (fun t ↦ mmSlope k₁ km₁ k₂ e₀ (traj t).1 (traj t).2) atTop
        (𝓝 (slowSlope k₁ km₁ k₂ e₀)) := by
  have hspec := tCross_spec hk₁ hkm₁ hk₂ he₀ hs₀
  have hpos := mmTraj_pos_of_pos hk₁ hkm₁ hk₂.le he₀ hs₀ le_rfl he₀.le
  exact tendsto_slope_of_mem_regionGamma hk₁ hkm₁ hk₂ he₀ hspec.1.le
    (isGlobalForwardODESol_mmTraj_zero hk₁.le hkm₁.le hk₂.le hs₀.le le_rfl he₀.le)
    (hpos.1 _ hspec.1.le) hspec.2.2.2

/-- Jacobian of `mmField` at `(0, 0)` as a continuous linear map on `ℝ × ℝ` (`\eqref{TangentO}`). -/
def mmJacobianZero (k₁ km₁ k₂ e₀ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ODE.prodMatrixCLM <| Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then -k₁ * e₀ else km₁)
    else (if j = 0 then k₁ * e₀ else -(km₁ + k₂))

/-- Defining equality for `mmJacobianZero`. -/
theorem mmJacobianZero_def (k₁ km₁ k₂ e₀ : ℝ) :
    mmJacobianZero k₁ km₁ k₂ e₀ =
      ODE.prodMatrixCLM (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then -k₁ * e₀ else km₁)
        else (if j = 0 then k₁ * e₀ else -(km₁ + k₂))) := by rfl

/-- Pointwise evaluation of `mmJacobianZero`. -/
@[simp, grind =]
theorem mmJacobianZero_apply (k₁ km₁ k₂ e₀ : ℝ) (p : ℝ × ℝ) :
    mmJacobianZero k₁ km₁ k₂ e₀ p =
      (-k₁ * e₀ * p.1 + km₁ * p.2, k₁ * e₀ * p.1 - (km₁ + k₂) * p.2) := by
  rw [mmJacobianZero_def, ODE.prodMatrixCLM_apply]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, sub_eq_add_neg, neg_mul]

/-- Fr\'echet differentiability of `mmField` at `(0, 0)` with derivative `mmJacobianZero`. -/
theorem hasFDerivAt_mmField_zero (k₁ km₁ k₂ e₀ : ℝ) :
    HasFDerivAt (mmField k₁ km₁ k₂ e₀) (mmJacobianZero k₁ km₁ k₂ e₀) (0, 0) := by
  have hprod : HasFDerivAt (fun p : ℝ × ℝ ↦ (e₀ - p.2) * p.1)
      (e₀ • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ e₀ - p.2) (-ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_sub e₀
    refine (h1.mul (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv ?_
    ext <;> simp
  have hfst : HasFDerivAt (mmDs k₁ km₁ e₀)
      ((-k₁ * e₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        km₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
    rw [mmDs_def]
    refine (((hprod.const_mul (-k₁)).add (hasFDerivAt_snd.const_mul km₁)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by dsimp only [Pi.add_apply]; ring)).congr_fderiv ?_
    ext <;> simp
  have hsnd : HasFDerivAt (mmDc k₁ km₁ k₂ e₀)
      ((k₁ * e₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(km₁ + k₂)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
    rw [mmDc_def]
    refine (((hprod.const_mul k₁).sub (hasFDerivAt_snd.const_mul (km₁ + k₂))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by dsimp only [Pi.sub_apply]; ring)).congr_fderiv ?_
    ext <;> simp [sub_eq_add_neg]
  rw [mmField_def]
  refine (hfst.prodMk hsnd).congr_fderiv ?_
  ext <;> simp [mmJacobianZero_apply, sub_eq_add_neg]

/-- Exact value of `fderiv ℝ (mmField k₁ km₁ k₂ e₀) (0, 0)`. -/
theorem fderiv_mmField_zero (k₁ km₁ k₂ e₀ : ℝ) :
    fderiv ℝ (mmField k₁ km₁ k₂ e₀) (0, 0) = mmJacobianZero k₁ km₁ k₂ e₀ :=
  (hasFDerivAt_mmField_zero k₁ km₁ k₂ e₀).fderiv

private lemma origin_eigenvector_aux {k₁ km₁ k₂ e₀ m : ℝ} (hk₁ : k₁ ≠ 0)
    (hm : ksConst k₁ km₁ * m ^ 2 + (kmConst k₁ km₁ k₂ - e₀) * m - e₀ = 0) :
    mmJacobianZero k₁ km₁ k₂ e₀ (1, m) = (k₁ * (-e₀ + ksConst k₁ km₁ * m)) • (1, m) := by
  rw [mmJacobianZero_apply, Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_one]
  refine Prod.ext ?_ ?_
  · rw [mul_add, mul_neg, ← mul_assoc, mul_ksConst hk₁ km₁]; ring
  · have hq : k₁ * (ksConst k₁ km₁ * m ^ 2 + (kmConst k₁ km₁ k₂ - e₀) * m - e₀) = 0 := by
      rw [hm, mul_zero]
    linear_combination -hq + m * mul_kmConst hk₁ km₁ k₂

/-- Slow eigenvector identity `\eqref{TangentO}` at `(0, 0)` for `v⁺ = (1, slowSlope)`. -/
theorem origin_eigenvector_slow {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    mmJacobianZero k₁ km₁ k₂ e₀ (1, slowSlope k₁ km₁ k₂ e₀) =
      originEigenPlus k₁ km₁ k₂ e₀ • (1, slowSlope k₁ km₁ k₂ e₀) := by
  obtain ⟨hm₁, _⟩ := slope_quad_ks hk₁.ne' hkm₁.ne' (originDisc_pos hk₁ hkm₁ k₂ he₀).le
  obtain ⟨_, _, hplus_eq, _⟩ := originEigen_lt_and_eq_slope hk₁ hkm₁ hk₂ he₀
  rw [hplus_eq]
  exact origin_eigenvector_aux hk₁.ne' hm₁

/-- Fast eigenvector identity at `(0, 0)` for `v⁻ = (1, fastSlope)`. -/
theorem origin_eigenvector_fast {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    mmJacobianZero k₁ km₁ k₂ e₀ (1, fastSlope k₁ km₁ k₂ e₀) =
      originEigenMinus k₁ km₁ k₂ e₀ • (1, fastSlope k₁ km₁ k₂ e₀) := by
  obtain ⟨_, hm₂⟩ := slope_quad_ks hk₁.ne' hkm₁.ne' (originDisc_pos hk₁ hkm₁ k₂ he₀).le
  obtain ⟨_, _, _, hminus_eq⟩ := originEigen_lt_and_eq_slope hk₁ hkm₁ hk₂ he₀
  rw [hminus_eq]
  exact origin_eigenvector_aux hk₁.ne' hm₂

/-! ## 5. Figure 2 Trajectory Witness -/

/-- Figure 2 parameter witness (`sm145_6-preprint.tex`): for
`k₁ = km₁ = k₂ = 1`, `e₀ = 6`, `c₀ = 0`, and every `s₀ ∈ {1, 2, 3, 4, 5, 6}`, the trajectory
`mmTraj` stays strictly positive, crosses `γ_c` at `tCross > 0`, remains trapped in $\Gamma$ for
`t ≥ tCross`, converges to `(0, 0)`, and approaches `(0, 0)` along `slowSlope 1 1 1 6`. -/
theorem fig2_parameters_witness :
    ∀ s₀ ∈ ({1, 2, 3, 4, 5, 6} : Set ℝ),
      let traj := mmTraj 1 1 1 6 s₀ 0
      (∀ t ≥ 0, 0 < (traj t).1) ∧
      (∀ t > 0, 0 < (traj t).2 ∧ (traj t).2 < 6) ∧
      0 < tCross 1 1 1 6 s₀ ∧
      (traj (tCross 1 1 1 6 s₀)).2 = gammaC 1 1 1 6 (traj (tCross 1 1 1 6 s₀)).1 ∧
      (∀ t ≥ tCross 1 1 1 6 s₀, traj t ∈ regionGamma 1 1 1 6) ∧
      Tendsto traj atTop (𝓝 (0, 0)) ∧
      Tendsto (fun t ↦ (traj t).2 / (traj t).1) atTop (𝓝 (slowSlope 1 1 1 6)) := by
  intro s₀ hs₀
  have hs₀_pos : 0 < s₀ := by
    simp only [mem_insert_iff, mem_singleton_iff] at hs₀
    rcases hs₀ with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hpos := mmTraj_pos_of_pos (e₀ := 6) (c₀ := 0)
    zero_lt_one zero_lt_one zero_le_one (by norm_num) hs₀_pos le_rfl (by norm_num)
  have hcross := tCross_spec (e₀ := 6) zero_lt_one zero_lt_one zero_lt_one (by norm_num) hs₀_pos
  have hzero := tendsto_mmTraj_zero (e₀ := 6) (c₀ := 0)
    zero_lt_one zero_le_one zero_lt_one (by norm_num) hs₀_pos.le le_rfl (by norm_num)
  have hslope := tendsto_slope_mmTraj_atTop (e₀ := 6)
    zero_lt_one zero_lt_one zero_lt_one (by norm_num) hs₀_pos
  exact ⟨hpos.1, hpos.2, hcross.1, hcross.2.1, hcross.2.2.2, hzero, hslope.1⟩

end

end Papers.arxiv_2501_06406

end
