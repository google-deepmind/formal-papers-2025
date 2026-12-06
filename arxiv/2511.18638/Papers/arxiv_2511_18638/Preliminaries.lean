module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chidi Elijah Nwakpa, Chinedu Izuchukwu,
   Chibueze Christian Okeke, "Forward-Backward-Forward Dynamical System for Solving Mixed
   Variational Inequality Problems", arXiv:2511.18638, https://arxiv.org/abs/2511.18638.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.QuasiFejer
public import Papers.arxiv_2511_18638.Defs
public import TauCeti.Dynamics.Flow.OfLipschitz

import PaperLib.Analysis.Convex.AdjointRangeRepresenter
import PaperLib.Analysis.NormedSpace.Opial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.Convex.Subdifferential
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Analytical Preliminaries for the Forward-Backward-Forward Dynamical System

Formalization of the preliminary lemmas and dynamical-system well-posedness results from
Section 2 and Section 3 of Nwakpa, Izuchukwu, and Okeke (`arXiv:2511.18638`):
- Proximal operator variational inequality (Lemma 2.7),
- Continuous-time quasi-Fejér convergence (Lemma 2.8),
- Continuous-time Opial lemma in Hilbert spaces (Lemma 2.9),
- Differential Gronwall inequality (Lemma 2.10),
- Lipschitz continuity of the forward-backward and forward-backward-forward operators
  (Lemma 2.11), global Picard–Lindelöf well-posedness, and equilibrium characterization.

## Main declarations

* Proximal characterization and domain properties: `inner_sub_proximalOp_le`,
  `proximalOp_mem_of_dom_subset`, `fbfAuxMap_mem`, `fbfAuxMap_ne_bot`, `fbfAuxMap_ne_top`.
* Lipschitz continuity & global well-posedness: `lipschitzWith_fbfAuxMap`,
  `lipschitzWith_fbfVectorField`, `fbfFlow`, `isAutonomousFlowSol_fbfFlow`,
  `isStrongGlobalFBFSol_of_isAutonomousFlowSol`, `eq_fbfFlow_of_isAutonomousFlowSol`,
  `mem_mviSolutionSet_iff_fbfVectorField_eq_zero`.
* Continuous quasi-Fejér, Opial, and Gronwall lemmas: `tendsto_zero_of_quasiFejer_lp`,
  `tendsto_toWeakSpace_of_opial`, `le_mul_exp_add_div_of_ae_deriv_le`.
* Local absolute continuity helpers: `ae_differentiableAt_Ici_of_locallyAC`,
  `locallyAC_fbfAuxMap`, `locallyAC_norm_sq`.

## Source correspondence

- `Dynamical_system_for_MVIP.tex` (`arXiv:2511.18638`):
  - Lemma 2.7: `inner_sub_proximalOp_le`.
  - Lemma 2.8: `tendsto_zero_of_quasiFejer_lp`.
  - Lemma 2.9: `tendsto_toWeakSpace_of_opial`.
  - Lemma 2.10: `le_mul_exp_add_div_of_ae_deriv_le`.
  - Lemma 2.11 and Eq. `(3.2)` well-posedness: `lipschitzWith_fbfAuxMap`,
    `lipschitzWith_fbfVectorField`, `fbfFlow`, `isAutonomousFlowSol_fbfFlow`,
    `isStrongGlobalFBFSol_of_isAutonomousFlowSol`, `eq_fbfFlow_of_isAutonomousFlowSol`,
    `mem_mviSolutionSet_iff_fbfVectorField_eq_zero`.

## Formalization Notes

- Lemma 2.11 contains a typographical codomain $\mathbb{R}$ in the prose statement; the
  operator $\mathrm{prox}_{\lambda h} \circ (I_{\mathcal{H}} - \lambda \mathcal{T})$ maps
  $\mathcal{H} \to \mathcal{H}$, as used throughout its proof and Section 3.
- Lemma 2.10 is stated for $K > 0$ in the source and holds uniformly for all $K \ge 0$,
  covering the homogeneous case $K = 0$ invoked in the exponential stability theorem.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2511_18638

/-! ### 1. Proximal Variational Characterization (Lemma 2.7) -/

section ProximalLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Under `HasMVILyapunovAssumptions`, $h(y(x)) \ne -\infty$. -/
theorem fbfAuxMap_ne_bot {C : Set H} {h : H → EReal} {T : H → H} {β : ℝ}
    (hA : HasMVILyapunovAssumptions C h T β) (lam : ℝ≥0) (x : H) :
    h (fbfAuxMap h T lam x) ≠ ⊥ :=
  hA.2.2.2.2.2.2.1.ne_bot _

variable [CompleteSpace H]

/-- Lemma 2.7: For any proper, convex, lower semicontinuous potential
$h : \mathcal{H} \to \overline{\mathbb{R}}$, $\lambda > 0$, $u \in \mathcal{H}$, and
$v \in \mathrm{dom}\,h$,
$\langle u - \mathrm{prox}_{\lambda h}(u), v - \mathrm{prox}_{\lambda h}(u) \rangle \le
\lambda (h(v) - h(\mathrm{prox}_{\lambda h}(u)))$. -/
theorem inner_sub_proximalOp_le {h : H → EReal}
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    {lam : ℝ≥0} (hlam : 0 < lam) (u : H) {v : H} (hv : h v ≠ ⊤) :
    ⟪u - VariationalAnalysis.proximalOp h lam u,
      v - VariationalAnalysis.proximalOp h lam u⟫_ℝ ≤
      (lam : ℝ) * ((h v).toReal - (h (VariationalAnalysis.proximalOp h lam u)).toReal) := by
  have hsub := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
    hh_prop hh_conv hh_lsc hlam u
  have hineq := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
    (innerₗ H) hh_prop.ne_bot
    (VariationalAnalysis.apply_proximalOp_ne_top hh_prop hh_conv hh_lsc hlam u)).1 hsub v hv
  rw [innerₗ_apply_apply, real_inner_smul_right, real_inner_comm] at hineq
  have hlam_pos : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam
  have hmul := mul_le_mul_of_nonneg_left hineq hlam_pos.le
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul] at hmul
  linarith

/-- If $\mathrm{dom}\,h \subseteq \mathcal{C}$, then $\mathrm{prox}_{\lambda h}(u) \in \mathcal{C}$
for every $u \in \mathcal{H}$. -/
theorem proximalOp_mem_of_dom_subset {h : H → EReal} {C : Set H}
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hdom : ∀ x, h x ≠ ⊤ → x ∈ C)
    {lam : ℝ≥0} (hlam : 0 < lam) (u : H) :
    VariationalAnalysis.proximalOp h lam u ∈ C :=
  hdom _ (VariationalAnalysis.apply_proximalOp_ne_top hh_prop hh_conv hh_lsc hlam u)

/-- Under `HasMVILyapunovAssumptions`, the auxiliary point
$y(x) = \mathrm{fbfAuxMap}\,h\,T\,\lambda\,x$ always lies in $\mathcal{C}$. -/
theorem fbfAuxMap_mem {C : Set H} {h : H → EReal} {T : H → H} {β : ℝ}
    (hA : HasMVILyapunovAssumptions C h T β) {lam : ℝ≥0} (hlam : 0 < lam) (x : H) :
    fbfAuxMap h T lam x ∈ C :=
  proximalOp_mem_of_dom_subset hA.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.1
    hA.2.2.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.2.2.1 hlam _

/-- Under `HasMVILyapunovAssumptions`, $h(y(x)) \ne +\infty$. -/
theorem fbfAuxMap_ne_top {C : Set H} {h : H → EReal} {T : H → H} {β : ℝ}
    (hA : HasMVILyapunovAssumptions C h T β) {lam : ℝ≥0} (hlam : 0 < lam) (x : H) :
    h (fbfAuxMap h T lam x) ≠ ⊤ :=
  VariationalAnalysis.apply_proximalOp_ne_top hA.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.1
    hA.2.2.2.2.2.2.2.2.1 hlam _

end ProximalLemmas

/-! ### 2. Lipschitz Continuity, Global Existence, and Equilibria (Lemma 2.11) -/

section WellPosedness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Lemma 2.11: If $\mathcal{T}$ is $K$-Lipschitz continuous, then
$y(x) = \mathrm{prox}_{\lambda h}(x - \lambda \mathcal{T}x)$ is $(1 + \lambda K)$-Lipschitz. -/
theorem lipschitzWith_fbfAuxMap {h : H → EReal} {T : H → H} {K : ℝ≥0}
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    {lam : ℝ≥0} (hlam : 0 < lam) (hT : LipschitzWith K T) :
    LipschitzWith (1 + lam * K) (fbfAuxMap h T lam) := by
  have hprox := VariationalAnalysis.lipschitzWith_one_proximalOp hh_prop hh_conv hh_lsc hlam
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  calc dist (fbfAuxMap h T lam u) (fbfAuxMap h T lam v)
      ≤ (1 : ℝ≥0) * dist (u - (lam : ℝ) • T u) (v - (lam : ℝ) • T v) :=
        hprox.dist_le_mul _ _
    _ = ‖(u - v) - (lam : ℝ) • (T u - T v)‖ := by
        rw [NNReal.coe_one, one_mul, dist_eq_norm]
        congr 1; module
    _ ≤ ‖u - v‖ + ‖(lam : ℝ) • (T u - T v)‖ := norm_sub_le _ _
    _ = dist u v + (lam : ℝ) * dist (T u) (T v) := by
        rw [norm_smul, Real.norm_of_nonneg lam.coe_nonneg, dist_eq_norm, dist_eq_norm]
    _ ≤ dist u v + (lam : ℝ) * ((K : ℝ) * dist u v) := by
        gcongr; exact hT.dist_le_mul u v
    _ = ((1 + lam * K : ℝ≥0) : ℝ) * dist u v := by
        push_cast; ring

/-- The forward-backward-forward vector field $V(x)$ is globally Lipschitz continuous with
constant $(1 + \lambda K)(2 + \lambda K)$. -/
theorem lipschitzWith_fbfVectorField {h : H → EReal} {T : H → H} {K : ℝ≥0}
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    {lam : ℝ≥0} (hlam : 0 < lam) (hT : LipschitzWith K T) :
    LipschitzWith ((1 + lam * K) * (2 + lam * K)) (fbfVectorField h T lam) := by
  have hy := lipschitzWith_fbfAuxMap hh_prop hh_conv hh_lsc hlam hT
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have h1 : dist (fbfAuxMap h T lam u) (fbfAuxMap h T lam v) ≤
      (1 + (lam : ℝ) * K) * dist u v := by
    simpa using hy.dist_le_mul u v
  have h2 : dist (T u) (T v) ≤ (K : ℝ) * dist u v := hT.dist_le_mul u v
  have h3 : dist (T (fbfAuxMap h T lam u)) (T (fbfAuxMap h T lam v)) ≤
      (K : ℝ) * ((1 + (lam : ℝ) * K) * dist u v) :=
    (hT.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left h1 K.coe_nonneg)
  have htri : dist (fbfVectorField h T lam u) (fbfVectorField h T lam v) ≤
      dist (fbfAuxMap h T lam u) (fbfAuxMap h T lam v) + dist u v +
        (lam : ℝ) * (dist (T u) (T v) +
          dist (T (fbfAuxMap h T lam u)) (T (fbfAuxMap h T lam v))) := by
    simp only [fbfVectorField_def, dist_eq_norm]
    have hrewrite :
        (fbfAuxMap h T lam u - u + (lam : ℝ) • (T u - T (fbfAuxMap h T lam u))) -
        (fbfAuxMap h T lam v - v + (lam : ℝ) • (T v - T (fbfAuxMap h T lam v))) =
        (fbfAuxMap h T lam u - fbfAuxMap h T lam v) - (u - v) +
        (lam : ℝ) • ((T u - T v) - (T (fbfAuxMap h T lam u) - T (fbfAuxMap h T lam v))) := by
      module
    rw [hrewrite]
    calc ‖(fbfAuxMap h T lam u - fbfAuxMap h T lam v) - (u - v) +
            (lam : ℝ) • ((T u - T v) - (T (fbfAuxMap h T lam u) - T (fbfAuxMap h T lam v)))‖
        ≤ ‖(fbfAuxMap h T lam u - fbfAuxMap h T lam v) - (u - v)‖ +
            ‖(lam : ℝ) • ((T u - T v) -
              (T (fbfAuxMap h T lam u) - T (fbfAuxMap h T lam v)))‖ := norm_add_le _ _
      _ ≤ (‖fbfAuxMap h T lam u - fbfAuxMap h T lam v‖ + ‖u - v‖) +
            (lam : ℝ) * (‖T u - T v‖ +
              ‖T (fbfAuxMap h T lam u) - T (fbfAuxMap h T lam v)‖) := by
          rw [norm_smul, Real.norm_of_nonneg lam.coe_nonneg]
          gcongr
          · exact norm_sub_le _ _
          · exact norm_sub_le _ _
  calc dist (fbfVectorField h T lam u) (fbfVectorField h T lam v)
      ≤ (1 + (lam : ℝ) * K) * dist u v + dist u v +
          (lam : ℝ) * ((K : ℝ) * dist u v + (K : ℝ) * ((1 + (lam : ℝ) * K) * dist u v)) := by
        nlinarith [lam.coe_nonneg]
    _ = (((1 + lam * K) * (2 + lam * K) : ℝ≥0) : ℝ) * dist u v := by
        push_cast; ring

/-- Global Picard–Lindelöf flow generated by the forward-backward-forward vector field. -/
@[nolint defsWithUnderscore]
noncomputable def fbfFlow {h : H → EReal} {T : H → H} {K : ℝ≥0}
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    {lam : ℝ≥0} (hlam : 0 < lam) (hT : LipschitzWith K T) : Flow ℝ H :=
  TauCeti.flowOfLipschitz (fbfVectorField h T lam)
    (lipschitzWith_fbfVectorField hh_prop hh_conv hh_lsc hlam hT)

/-- Every trajectory $t \mapsto \mathrm{fbfFlow}\,t\,x_0$ is a global classical solution of
Eq. `(3.2)` starting at $x_0$. -/
theorem isAutonomousFlowSol_fbfFlow {h : H → EReal} {T : H → H} {K : ℝ≥0}
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    {lam : ℝ≥0} (hlam : 0 < lam) (hT : LipschitzWith K T) (x₀ : H) :
    IsAutonomousFlowSol (fbfVectorField h T lam)
      (fun t ↦ fbfFlow hh_prop hh_conv hh_lsc hlam hT t x₀) :=
  fun t _ ↦ TauCeti.hasDerivAt_flowOfLipschitz _ x₀ t

/-- Every classical global trajectory starting at $x_0$ is a strong global solution
(Remark 3.3) of Eq. `(3.2)`. -/
theorem isStrongGlobalFBFSol_of_isAutonomousFlowSol {h : H → EReal} {T : H → H} {K : ℝ≥0}
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    {lam : ℝ≥0} (hlam : 0 < lam) (hT : LipschitzWith K T)
    {x : ℝ → H} (hx_sol : IsAutonomousFlowSol (fbfVectorField h T lam) x) :
    IsStrongGlobalFBFSol h T lam (x 0) x := by
  have hV_lip := lipschitzWith_fbfVectorField hh_prop hh_conv hh_lsc hlam hT
  refine ⟨fun ρ hρ ↦ ?_, ?_, rfl⟩
  · have hx_cont : ContinuousOn x (uIcc 0 ρ) := by
      rw [uIcc_of_le hρ.le]
      intro t ht
      exact (hx_sol t ht.1).continuousAt.continuousWithinAt
    have hV_cont : ContinuousOn (fun t ↦ fbfVectorField h T lam (x t)) (uIcc 0 ρ) :=
      hV_lip.continuous.comp_continuousOn hx_cont
    refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      hx_cont countable_empty (fun t ht ↦ ?_) hV_cont.intervalIntegrable
    rw [min_eq_left hρ.le] at ht
    exact hx_sol t ht.1.1.le
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact hx_sol t ht

/-- Global uniqueness of classical FBF trajectories: any global classical solution starting at
$x_0$ coincides with `fbfFlow`. -/
theorem eq_fbfFlow_of_isAutonomousFlowSol {h : H → EReal} {T : H → H} {K : ℝ≥0}
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    {lam : ℝ≥0} (hlam : 0 < lam) (hT : LipschitzWith K T)
    {x : ℝ → H} (hx_all : ∀ t, HasDerivAt x (fbfVectorField h T lam (x t)) t) (t : ℝ) :
    x t = fbfFlow hh_prop hh_conv hh_lsc hlam hT t (x 0) :=
  TauCeti.eq_flowOfLipschitz _ hx_all t

/-- Equilibrium characterization: for $0 < \lambda K < 1$, a point $\bar{c} \in \mathcal{H}$ solves
the mixed variational inequality if and only if $\bar{c}$ is an equilibrium point of the FBF
dynamical system (`fbfVectorField h T lam cBar = 0`). -/
theorem mem_mviSolutionSet_iff_fbfVectorField_eq_zero {C : Set H} {h : H → EReal} {T : H → H}
    {K : ℝ≥0} (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hdom : ∀ x, h x ≠ ⊤ → x ∈ C)
    {lam : ℝ≥0} (hlam : 0 < lam) (hT : LipschitzWith K T)
    (hlamK : (lam : ℝ) * (K : ℝ) < 1) (cBar : H) :
    cBar ∈ mviSolutionSet T h C ↔ fbfVectorField h T lam cBar = 0 := by
  have hlam_pos : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam
  set yBar : H := fbfAuxMap h T lam cBar
  have hyBar_top : h yBar ≠ ⊤ :=
    VariationalAnalysis.apply_proximalOp_ne_top hh_prop hh_conv hh_lsc hlam _
  have hyBar_bot : h yBar ≠ ⊥ := hh_prop.ne_bot yBar
  have hyBar_C : yBar ∈ C := hdom yBar hyBar_top
  constructor
  · intro hcBar
    have hprox_le := inner_sub_proximalOp_le hh_prop hh_conv hh_lsc hlam
      (cBar - (lam : ℝ) • T cBar) hcBar.2.2.1
    change ⟪cBar - (lam : ℝ) • T cBar - yBar, cBar - yBar⟫_ℝ ≤
      (lam : ℝ) * ((h cBar).toReal - (h yBar).toReal) at hprox_le
    have hvec : cBar - (lam : ℝ) • T cBar - yBar = (cBar - yBar) - (lam : ℝ) • T cBar := by
      module
    rw [hvec, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left] at hprox_le
    have hmvi := hcBar.2.2.2 yBar hyBar_C hyBar_bot hyBar_top
    have hneg : ⟪T cBar, yBar - cBar⟫_ℝ = -⟪T cBar, cBar - yBar⟫_ℝ := by
      rw [← inner_neg_right]; congr 1; abel
    rw [hneg] at hmvi
    have hmul_mvi : 0 ≤ (lam : ℝ) * (-⟪T cBar, cBar - yBar⟫_ℝ +
        ((h yBar).toReal - (h cBar).toReal)) :=
      mul_nonneg hlam_pos.le hmvi
    have hsq_le : ‖cBar - yBar‖ ^ 2 ≤ 0 := by linarith
    have heq : yBar = cBar := by
      have hzero : ‖cBar - yBar‖ = 0 := by nlinarith [norm_nonneg (cBar - yBar)]
      exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
    simp only [fbfVectorField_def]
    change yBar - cBar + (lam : ℝ) • (T cBar - T yBar) = 0
    rw [heq, sub_self, sub_self, smul_zero, add_zero]
  · intro hV0
    simp only [fbfVectorField_def] at hV0
    change yBar - cBar + (lam : ℝ) • (T cBar - T yBar) = 0 at hV0
    have hdiff : cBar - yBar = (lam : ℝ) • (T cBar - T yBar) := by
      have h1 := congrArg (fun z ↦ z + (cBar - yBar)) hV0
      rw [zero_add] at h1
      calc cBar - yBar = yBar - cBar + (lam : ℝ) • (T cBar - T yBar) + (cBar - yBar) := h1.symm
        _ = (lam : ℝ) • (T cBar - T yBar) := by module
    have hnorm_le : ‖cBar - yBar‖ ≤ ((lam : ℝ) * (K : ℝ)) * ‖cBar - yBar‖ := by
      calc ‖cBar - yBar‖ = ‖(lam : ℝ) • (T cBar - T yBar)‖ := by rw [hdiff]
        _ = (lam : ℝ) * dist (T cBar) (T yBar) := by
            rw [norm_smul, Real.norm_of_nonneg lam.coe_nonneg, dist_eq_norm]
        _ ≤ (lam : ℝ) * ((K : ℝ) * dist cBar yBar) :=
            mul_le_mul_of_nonneg_left (hT.dist_le_mul cBar yBar) lam.coe_nonneg
        _ = ((lam : ℝ) * (K : ℝ)) * ‖cBar - yBar‖ := by
            rw [dist_eq_norm]; ring
    have heq : yBar = cBar := by
      have hzero : ‖cBar - yBar‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖cBar - yBar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        nlinarith
      exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
    have hcBar_C : cBar ∈ C := heq ▸ hyBar_C
    have hcBar_bot : h cBar ≠ ⊥ := heq ▸ hyBar_bot
    have hcBar_top : h cBar ≠ ⊤ := heq ▸ hyBar_top
    refine ⟨hcBar_C, hcBar_bot, hcBar_top, fun u _ _ hut ↦ ?_⟩
    have hprox_le := inner_sub_proximalOp_le hh_prop hh_conv hh_lsc hlam
      (cBar - (lam : ℝ) • T cBar) hut
    change ⟪cBar - (lam : ℝ) • T cBar - yBar, u - yBar⟫_ℝ ≤
      (lam : ℝ) * ((h u).toReal - (h yBar).toReal) at hprox_le
    rw [heq] at hprox_le
    have hvec : cBar - (lam : ℝ) • T cBar - cBar = -((lam : ℝ) • T cBar) := by module
    rw [hvec, inner_neg_left, real_inner_smul_left] at hprox_le
    have hmul : 0 ≤ (lam : ℝ) * (⟪T cBar, u - cBar⟫_ℝ + ((h u).toReal - (h cBar).toReal)) := by
      linarith
    exact nonneg_of_mul_nonneg_right hmul hlam_pos

end WellPosedness

/-! ### 3. Continuous Quasi-Fejér, Opial, and Gronwall Lemmas (Lemmas 2.8–2.10) -/

section AnalysisLemmas

/-- Lemma 2.8: Continuous-time quasi-Fejér convergence lemma of Abbas–Attouch
and Boț–Csetnek–Vuong. If $1 \le p < \infty$, $1 \le r < \infty$,
$\phi : [0, \infty) \to [0, \infty)$ is locally absolutely continuous with
$\phi \in L^p([0, \infty))$, $\omega \in L^r([0, \infty))$, and $\phi'(t) \le \omega(t)$ a.e.
on $[0, \infty)$, then $\lim_{t \to \infty} \phi(t) = 0$. -/
theorem tendsto_zero_of_quasiFejer_lp {φ ω : ℝ → ℝ} {p r : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (hr : 1 ≤ r)
    (hφ_ac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval φ a b)
    (hφ_nonneg : ∀ t ≥ 0, 0 ≤ φ t)
    (hφ_lp : MemLp φ p (volume.restrict (Set.Ici 0)))
    (hω_lr : MemLp ω r (volume.restrict (Set.Ici 0)))
    (hderiv : ∀ᵐ t ∂volume.restrict (Set.Ici 0), deriv φ t ≤ ω t) :
    Tendsto φ atTop (𝓝 0) :=
  ODE.tendsto_zero_of_memLp_ae_deriv_le_memLp hp hp_top hr hφ_ac hφ_nonneg hφ_lp hω_lr hderiv

/-- Lemma 2.9 (Continuous-time Opial Lemma): Let
$\mathcal{S} \subseteq \mathcal{H}$ be a nonempty subset of a real Hilbert space and
$x : \mathbb{R} \to \mathcal{H}$ satisfy:
(i) $\lim_{t \to +\infty} \|x(t) - \bar{x}\|$ exists for every $\bar{x} \in \mathcal{S}$;
(ii) every weak sequential cluster point of $x$ as $t \to +\infty$ belongs to $\mathcal{S}$.
Then there exists $x_\infty \in \mathcal{S}$ such that $x(t) \rightharpoonup x_\infty$ as
$t \to +\infty$. -/
theorem tendsto_toWeakSpace_of_opial {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : Set H} (hS : S.Nonempty) {x : ℝ → H}
    (hlim : ∀ xBar ∈ S, ∃ L : ℝ, Tendsto (fun t ↦ ‖x t - xBar‖) atTop (𝓝 L))
    (hclust : ∀ (t : ℕ → ℝ) (cBar : H), Tendsto t atTop atTop →
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (t n))) atTop (𝓝 (toWeakSpace ℝ H cBar)) →
      cBar ∈ S) :
    ∃ xInf ∈ S, Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop
      (𝓝 (toWeakSpace ℝ H xInf)) := by
  have _ : NormedSpace.HasUniformOpialLiminf ℝ H := InnerProductSpace.toHasUniformOpialLiminf
  obtain ⟨x₀, hx₀⟩ := hS
  obtain ⟨L₀, hL₀⟩ := hlim x₀ hx₀
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hL₀.eventually (Iio_mem_nhds (lt_add_one L₀)))
  let T₁ : ℝ := max T₀ 0
  let R : ℝ := max (L₀ + 1) 1
  have hx_ball : ∀ t ≥ T₁, x t ∈ Metric.closedBall x₀ R := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hT₀ t ((le_max_left _ _).trans ht)).le.trans (le_max_left _ _)
  have hK_seq : IsSeqCompact (toWeakSpace ℝ H '' Metric.closedBall x₀ R) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (InnerProductSpace.isCompact_toWeakSpace_closedBall x₀ R)
  have hseq0 : ∀ n : ℕ, toWeakSpace ℝ H (x (max T₁ (n : ℝ))) ∈
      toWeakSpace ℝ H '' Metric.closedBall x₀ R :=
    fun n ↦ mem_image_of_mem _ (hx_ball _ (le_max_left _ _))
  obtain ⟨w₁, hw₁_mem, φ, hφ_mono, hφ_lim⟩ := hK_seq hseq0
  obtain ⟨x₁, -, rfl⟩ := hw₁_mem
  have ht₁_top : Tendsto (fun n : ℕ ↦ max T₁ ((φ n : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge B
      exact ⟨N, fun n hn ↦ hN.trans ((Nat.cast_le.mpr (hn.trans (hφ_mono.id_le n))).trans
        (le_max_right T₁ _))⟩
  have hx₁_S : x₁ ∈ S := hclust _ x₁ ht₁_top hφ_lim
  have huniq : ∀ (t₂ : ℕ → ℝ) (z₂ : H), Tendsto t₂ atTop atTop →
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (t₂ n))) atTop (𝓝 (toWeakSpace ℝ H z₂)) →
      z₂ = x₁ := by
    intro t₂ z₂ ht₂_top hz₂_lim
    by_contra hne
    have hz₂_S : z₂ ∈ S := hclust t₂ z₂ ht₂_top hz₂_lim
    obtain ⟨L₁, hL₁⟩ := hlim x₁ hx₁_S
    obtain ⟨L₂, hL₂⟩ := hlim z₂ hz₂_S
    have hliminf_t₁_x₁ :
        liminf (fun n ↦ ‖x (max T₁ ((φ n : ℕ) : ℝ)) - x₁‖) atTop = L₁ :=
      Filter.Tendsto.liminf_eq (hL₁.comp ht₁_top)
    have hliminf_t₁_z₂ :
        liminf (fun n ↦ ‖x (max T₁ ((φ n : ℕ) : ℝ)) - z₂‖) atTop = L₂ :=
      Filter.Tendsto.liminf_eq (hL₂.comp ht₁_top)
    have hliminf_t₂_z₂ :
        liminf (fun n ↦ ‖x (t₂ n) - z₂‖) atTop = L₂ :=
      Filter.Tendsto.liminf_eq (hL₂.comp ht₂_top)
    have hliminf_t₂_x₁ :
        liminf (fun n ↦ ‖x (t₂ n) - x₁‖) atTop = L₁ :=
      Filter.Tendsto.liminf_eq (hL₁.comp ht₂_top)
    have hop₁ := NormedSpace.HasOpialShifted.liminf_sub_lt_liminf_sub (𝕜 := ℝ) hφ_lim hne
    have hop₂ := NormedSpace.HasOpialShifted.liminf_sub_lt_liminf_sub (𝕜 := ℝ) hz₂_lim
      (Ne.symm hne)
    rw [hliminf_t₁_x₁, hliminf_t₁_z₂] at hop₁
    rw [hliminf_t₂_z₂, hliminf_t₂_x₁] at hop₂
    linarith
  refine ⟨x₁, hx₁_S, ?_⟩
  by_contra hnot
  rw [Filter.tendsto_atTop'] at hnot
  push Not at hnot
  obtain ⟨U, hU_nhds, hfreq⟩ := hnot
  choose t ht_ge ht_notMem using fun n : ℕ ↦ hfreq (max T₁ (n : ℝ))
  have ht_top : Tendsto t atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge B
      exact ⟨N, fun n hn ↦ hN.trans ((Nat.cast_le.mpr hn).trans
        ((le_max_right T₁ (n : ℝ)).trans (ht_ge n)))⟩
  have hseq_ball : ∀ n : ℕ, toWeakSpace ℝ H (x (t n)) ∈
      toWeakSpace ℝ H '' Metric.closedBall x₀ R :=
    fun n ↦ mem_image_of_mem _ (hx_ball _ ((le_max_left T₁ (n : ℝ)).trans (ht_ge n)))
  obtain ⟨w₂, hw₂_mem, ψ, hψ_mono, hψ_lim⟩ := hK_seq hseq_ball
  obtain ⟨z₂, -, rfl⟩ := hw₂_mem
  have hz₂_eq : z₂ = x₁ := huniq (t ∘ ψ) z₂ (ht_top.comp hψ_mono.tendsto_atTop) hψ_lim
  subst hz₂_eq
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hψ_lim.eventually hU_nhds)
  exact ht_notMem (ψ N) (hN N le_rfl)

/-- Lemma 2.10 (Gronwall's Differential Lemma): If
$\varphi : [0, \infty) \to \mathbb{R}$ is locally absolutely continuous and satisfies
$\dot{\varphi}(t) \le -\alpha \varphi(t) + K$ almost everywhere on $[0, \infty)$ for $\alpha > 0$
and $K \ge 0$, then $\varphi(t) \le \varphi(0) e^{-\alpha t} + \frac{K}{\alpha}$ for all
$t \ge 0$. -/
theorem le_mul_exp_add_div_of_ae_deriv_le {φ : ℝ → ℝ} {α K : ℝ}
    (hφ_ac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval φ a b)
    (hα : 0 < α) (hK : 0 ≤ K)
    (hderiv : ∀ᵐ t ∂volume.restrict (Set.Ici 0), deriv φ t ≤ -α * φ t + K)
    {t : ℝ} (ht : 0 ≤ t) :
    φ t ≤ φ 0 * Real.exp (-α * t) + K / α := by
  let ψ : ℝ → ℝ := fun s ↦ φ s - K / α
  have hconst_ac : ∀ a b, AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ K / α) a b :=
    fun a b ↦ (LipschitzWith.const (K / α)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hψ_ac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval ψ a b :=
    fun a b ha hab ↦ (hφ_ac a b ha hab).sub (hconst_ac a b)
  have hψ_deriv : ∀ᵐ s ∂volume.restrict (Set.Ici 0), deriv ψ s ≤ -α * ψ s := by
    filter_upwards [hderiv] with s hs
    have hderiv_eq : deriv ψ s = deriv φ s := by
      dsimp only [ψ]
      rw [deriv_sub_const]
    rw [hderiv_eq]
    dsimp only [ψ]
    have hcancel : α * (K / α) = K := mul_div_cancel₀ K hα.ne'
    linarith
  have hbound := ODE.le_mul_exp_of_ae_deriv_le_neg_mul hψ_ac hψ_deriv ht
  dsimp only [ψ] at hbound
  rw [sub_zero] at hbound
  have hKdiv : 0 ≤ K / α := div_nonneg hK hα.le
  have hmul : 0 ≤ (K / α) * Real.exp (-α * t) := mul_nonneg hKdiv (Real.exp_nonneg _)
  calc φ t ≤ (φ 0 - K / α) * Real.exp (-α * t) + K / α := by linarith
    _ = φ 0 * Real.exp (-α * t) + K / α - (K / α) * Real.exp (-α * t) := by ring
    _ ≤ φ 0 * Real.exp (-α * t) + K / α := by linarith

end AnalysisLemmas

/-! ### 4. Local Absolute Continuity Helpers -/

section LocalACHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A real-valued locally absolutely continuous function on $[0, \infty)$ is differentiable almost
everywhere on $[0, \infty)$. -/
theorem ae_differentiableAt_Ici_of_locallyAC {f : ℝ → ℝ}
    (hf : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ t ∂volume.restrict (Set.Ici 0), DifferentiableAt ℝ f t := by
  have hcover : Set.Ici (0 : ℝ) ⊆ ⋃ n : ℕ, uIcc (0 : ℝ) ((n + 1 : ℕ) : ℝ) := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_ge t
    refine mem_iUnion.mpr ⟨n, ?_⟩
    rw [uIcc_of_le (by positivity)]
    exact ⟨ht, hn.trans (by exact_mod_cast Nat.le_succ n)⟩
  refine ae_restrict_of_ae_restrict_of_subset hcover ?_
  rw [ae_restrict_iff' (MeasurableSet.iUnion fun n ↦ measurableSet_uIcc)]
  have hstep (n : ℕ) : ∀ᵐ t, t ∈ uIcc (0 : ℝ) ((n + 1 : ℕ) : ℝ) → DifferentiableAt ℝ f t :=
    (hf 0 ((n + 1 : ℕ) : ℝ) le_rfl (by positivity)).ae_differentiableAt
  filter_upwards [ae_all_iff.mpr hstep] with t hall ht
  obtain ⟨n, htn⟩ := mem_iUnion.mp ht
  exact hall n htn

/-- If $x : \mathbb{R} \to \mathcal{H}$ is locally absolutely continuous on $[0, \infty)$, then
$y(t) = \mathrm{fbfAuxMap}\,h\,T\,\lambda\,(x(t))$ is locally absolutely continuous on
$[0, \infty)$. -/
theorem locallyAC_fbfAuxMap {h : H → EReal} {T : H → H} {K : ℝ≥0}
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    {lam : ℝ≥0} (hlam : 0 < lam) (hT : LipschitzWith K T)
    {x : ℝ → H} (hx_ac : ∀ ρ : ℝ, 0 < ρ → AbsolutelyContinuousOnInterval x 0 ρ)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun t ↦ fbfAuxMap h T lam (x t)) a b := by
  have hy_lip : LocallyLipschitzOn Set.univ (fbfAuxMap h T lam) :=
    (lipschitzWith_fbfAuxMap hh_prop hh_conv hh_lsc hlam hT).locallyLipschitz.locallyLipschitzOn
  have hx_ab : AbsolutelyContinuousOnInterval x a b := by
    have hρ : 0 < b + 1 := by linarith
    refine (hx_ac (b + 1) hρ).mono ?_
    rw [uIcc_of_le hab, uIcc_of_le hρ.le]
    exact Icc_subset_Icc ha (by linarith)
  exact hy_lip.comp_absolutelyContinuousOnInterval (fun _ _ ↦ trivial) hx_ab

omit [CompleteSpace H] in
/-- If $u : \mathbb{R} \to \mathcal{H}$ is locally absolutely continuous on $[0, \infty)$, then
$t \mapsto \|u(t)\|^2$ is locally absolutely continuous on $[0, \infty)$. -/
theorem locallyAC_norm_sq {u : ℝ → H}
    (hu_ac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval u a b)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ‖u t‖ ^ 2) a b := by
  have hsmooth : ContDiff ℝ 1 (fun z : H ↦ ‖z‖ ^ 2) := by
    have h1 : ContDiff ℝ 1 (fun z : H ↦ ⟪id z, id z⟫_ℝ) :=
      (ContDiff.inner ℝ contDiff_id contDiff_id).of_le le_top
    simpa only [id_eq, real_inner_self_eq_norm_sq] using h1
  exact (hu_ac a b ha hab).comp_of_contDiffAt (fun x _ ↦ hsmooth.contDiffAt)

end LocalACHelpers

end Papers.arxiv_2511_18638
