module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, Alessandro Scagliotti,
   "Approximation of diffeomorphisms for quantum state transfers", arXiv:2503.14450,
   https://arxiv.org/abs/2503.14450. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Papers.arxiv_2503_14450.CircleDiffeomorphisms
public import Papers.arxiv_2503_14450.ControlAffineContinuity
public import Papers.arxiv_2503_14450.ControlAffineFlow
public import Papers.arxiv_2503_14450.DiffeomorphismApproximation
public import Papers.arxiv_2503_14450.GaugeTransportPulses
public import Papers.arxiv_2503_14450.PhaseReachability

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.MeasureTheory.Measure.QuasiMeasurePreserving
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Diffeomorphic State-Transfer Reachability and Ensemble Optimal Control on $\mathbb{T}$

This module formalizes under standard Lean axioms the small-time approximate reachability of
half-density diffeomorphic state transfers on $\mathbb{T}$, the radial Moser reachability
corollary, the $L^2$-regularized ensemble optimal control functional $\mathcal{J}^\alpha$,
existence of minimizers via the Direct Method of Calculus of Variations, the vanishing-penalty
error limit $\kappa(\alpha) \to 0$, and boundary examples illustrating the sharpness of the
$\mathcal{U} = L^2$ and approximate-reachability hypotheses in Eugenio Pozzoli and Alessandro
Scagliotti, *Approximation of diffeomorphisms for quantum state transfers* (`arXiv:2503.14450v3`).

## Main declarations

* `Papers.«arxiv-2503.14450».isTorusSmallTimeApproxReachable_halfDensityVolEquiv`,
  `Papers.«arxiv-2503.14450».isTorusPhaseSmallTimeApproxReachable_halfDensityVolEquiv`,
  `Papers.«arxiv-2503.14450».isTorusSmallTimeApproxReachable_of_nonneg_real_norm_eq`: small-time
  approximate reachability of $|DP|^{1/2}(\psi_0 \circ P)$ for every
  $P \in \mathrm{Diff}^0(\mathbb{T})$ and radial Moser reachability for nonnegative real states
  of equal $L^2$ norm.
* `Papers.«arxiv-2503.14450».phaseTransferErrHaar`,
  `Papers.«arxiv-2503.14450».exists_phaseTransferErrHaar_eq`,
  `Papers.«arxiv-2503.14450».tendsto_phaseTransferErrHaar_of_weak`: phase-minimized $L^2$
  transfer error $\min_{\theta \in [0, 2\pi)} \|U_{\Phi_u^1}\psi_0 - e^{i\theta}\psi_1\|_{L^2}^2$,
  its attainment on $[0, 2\pi]$, and continuity along weakly convergent sequences in
  `ControlSpace`.
* `Papers.«arxiv-2503.14450».ensembleFunctional`,
  `Papers.«arxiv-2503.14450».exists_isMinOn_ensembleFunctional`,
  `Papers.«arxiv-2503.14450».ensembleArgMin`,
  `Papers.«arxiv-2503.14450».kappaOptError`: the ensemble optimal control functional
  $\mathcal{J}^\alpha(u) = \frac{\alpha}{2}\|u\|_{L^2}^2 + E(\psi_0, \psi_1, u)$, existence of
  minimizers on any closed subspace $U \subseteq L^2([0, 1], \mathbb{R}^3)$ for $\alpha > 0$, and
  the worst-case minimizer transfer error $\kappa(\alpha)$.
* `Papers.«arxiv-2503.14450».tendsto_kappaOptError_nhdsGT_zero`,
  `Papers.«arxiv-2503.14450».tendsto_kappaOptError_top_eq_zero`,
  `Papers.«arxiv-2503.14450».countable_not_forall_kappaOptError_eq`: asymptotic limit
  $\lim_{\alpha \to 0^+} \kappa(\alpha) = \inf_{u \in U} E(\psi_0, \psi_1, u)$, vanishing
  limit $\lim_{\alpha \to 0^+} \kappa(\alpha) = 0$ when $U = L^2([0, 1], \mathbb{R}^3)$ and
  $\psi_1 = |DP|^{1/2}(\psi_0 \circ P)$, and at-most-countability of exceptional $\alpha > 0$
  where the minimizer transfer error is non-constant on $\arg\min \mathcal{J}^\alpha$.
* `Papers.«arxiv-2503.14450».exists_closedSubspace_not_tendsto_kappaOptError_zero`,
  `Papers.«arxiv-2503.14450».exists_nonReachable_state_inf_phaseTransferErrHaar_eq_zero`:
  boundary examples on $L^2(\mathbb{T}, \mathbb{C})$ showing that the vanishing limit
  $\lim_{\alpha \to 0^+} \kappa(\alpha) = 0$ fails on non-controllable proper closed subspaces such
  as $U = \{0\}$, and that targets outside the exact $\mathrm{Diff}^0(\mathbb{T})$-orbit can
  still be approximately reachable with zero infimal transfer error.

## Source correspondence

* `main.tex`, Section 2 (Theorem 2.1, Remark 1, lines 266–297) and Section 3
  (Eq. (3.2), Proposition 3.1, Remark 2, Remark 4 / Eq. (3.3), lines 298–376).
-/

public section

noncomputable section

open Complex ContinuousMap Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Real

namespace Papers.arxiv_2503_14450

/-! ### 1. Diffeomorphic State-Transfer Reachability and Radial Moser Corollary -/

/-- **Small-time approximate reachability of diffeomorphic half-density state transfers**:
for every bounded potential $V \in L^\infty(\mathbb{T}, \mathbb{R})$, every orientation-preserving
smooth circle diffeomorphism $P \in \mathrm{Diff}^0(\mathbb{T})$, and every initial state
$\psi_0 \in L^2(\mathbb{T}, \mathbb{C})$, the transformed state $|DP|^{1/2}(\psi_0 \circ P)$ is
small-time approximately reachable for the simplified 4-mode Schrödinger system. -/
theorem isTorusSmallTimeApproxReachable_halfDensityVolEquiv
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) (P : DiffZero)
    (ψ₀ : Lp ℂ 2 (volume : Measure Torus1)) :
    IsTorusSmallTimeApproxReachable V simplifiedPotentials ψ₀ (halfDensityVolEquiv P ψ₀) := by
  obtain ⟨W, hW⟩ := exists_seq_genFlowWord_tendsto_halfDensityVolEquiv P
  exact IsTorusSmallTimeApproxReachable.of_tendsto_right
    (fun n ↦ isTorusSmallTimeApproxReachable_foldr_ctrlField V (W n) ψ₀) (hW ψ₀)

/-- **Phase-modulo small-time approximate reachability of diffeomorphic state transfers**:
for every $V \in L^\infty(\mathbb{T}, \mathbb{R})$, $P \in \mathrm{Diff}^0(\mathbb{T})$, and
$\psi_0 \in L^2(\mathbb{T}, \mathbb{C})$, $|DP|^{1/2}(\psi_0 \circ P)$ is phase-modulo
small-time approximately reachable for the simplified 4-mode Schrödinger system. -/
theorem isTorusPhaseSmallTimeApproxReachable_halfDensityVolEquiv
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) (P : DiffZero)
    (ψ₀ : Lp ℂ 2 (volume : Measure Torus1)) :
    IsTorusPhaseSmallTimeApproxReachable V simplifiedPotentials ψ₀
      (halfDensityVolEquiv P ψ₀) :=
  (isTorusSmallTimeApproxReachable_halfDensityVolEquiv V P ψ₀).isTorusPhaseSmallTimeApproxReachable

/-- **Radial Moser small-time approximate reachability**: any two nonnegative-real-valued states
$\psi_0, \psi_1 \in L^2(\mathbb{T}, [0, \infty))$ with $\|\psi_0\|_{L^2} = \|\psi_1\|_{L^2}$ are
intertwined by small-time approximate reachability under the simplified 4-mode Schrödinger
system. -/
theorem isTorusSmallTimeApproxReachable_of_nonneg_real_norm_eq
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1))
    (ψ₀ ψ₁ : Lp ℂ 2 (volume : Measure Torus1))
    (hψ₀_real : ∀ᵐ x ∂(volume : Measure Torus1), (ψ₀ x).im = 0 ∧ 0 ≤ (ψ₀ x).re)
    (hψ₁_real : ∀ᵐ x ∂(volume : Measure Torus1), (ψ₁ x).im = 0 ∧ 0 ≤ (ψ₁ x).re)
    (hnorm : ‖ψ₀‖ = ‖ψ₁‖) :
    IsTorusSmallTimeApproxReachable V simplifiedPotentials ψ₀ ψ₁ := by
  intro ε hε T₀ hT₀
  obtain ⟨P, hP⟩ := exists_diffZero_l2_approx_vol ψ₀ ψ₁ hψ₀_real hψ₁_real hnorm (half_pos hε)
  obtain ⟨T, hT0, hTle, u, hu, hreach⟩ :=
    isTorusSmallTimeApproxReachable_halfDensityVolEquiv V P ψ₀ (ε / 2) (half_pos hε) T₀ hT₀
  exact ⟨T, hT0, hTle, u, hu, (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add hreach hP).trans_eq (add_halves ε))⟩

/-! ### 2. Phase-Minimized Transfer Error and Weak-$L^2$ Continuity -/

private def phaseTransferObj
    (ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) (u : ControlSpace)
    (θ : ℝ) : ℝ :=
  ‖halfDensityHaarEquiv (ctrlFlowDiffZero u) ψ₀ -
    Complex.exp (Complex.I * (θ : ℂ)) • ψ₁‖ ^ 2

private lemma continuous_phaseTransferObj
    (ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) (u : ControlSpace) :
    Continuous (phaseTransferObj ψ₀ ψ₁ u) := by
  unfold phaseTransferObj
  have hexp : Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  exact ((continuous_const.sub (hexp.smul continuous_const)).norm).pow 2

private lemma norm_exp_I_ofReal (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I θ

private lemma phaseTransferObj_periodic
    (ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) (u : ControlSpace) :
    Function.Periodic (phaseTransferObj ψ₀ ψ₁ u) (2 * Real.pi) := fun θ ↦ by
  dsimp [phaseTransferObj]
  have hexp : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp]

/-- Phase-minimized squared $L^2(\mathbb{T}, \mathrm{haar})$ transfer error
$\inf_{\theta \in [0, 2\pi]} \|U_{\Phi_u^1}\psi_0 - e^{i\theta}\psi_1\|_{L^2}^2$. -/
@[expose] def phaseTransferErrHaar (ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1))
    (u : ControlSpace) : ℝ :=
  sInf ((fun θ : ℝ ↦
    ‖halfDensityHaarEquiv (ctrlFlowDiffZero u) ψ₀ -
      Complex.exp (Complex.I * (θ : ℂ)) • ψ₁‖ ^ 2) '' Icc (0 : ℝ) (2 * Real.pi))

/-- Explicit `sInf` formula for `phaseTransferErrHaar`. -/
theorem phaseTransferErrHaar_def
    (ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) (u : ControlSpace) :
    phaseTransferErrHaar ψ₀ ψ₁ u =
      sInf ((fun θ : ℝ ↦
        ‖halfDensityHaarEquiv (ctrlFlowDiffZero u) ψ₀ -
          Complex.exp (Complex.I * (θ : ℂ)) • ψ₁‖ ^ 2) '' Icc (0 : ℝ) (2 * Real.pi)) := rfl

/-- Attainment of `phaseTransferErrHaar` at a phase $\theta \in [0, 2\pi]$. -/
theorem exists_phaseTransferErrHaar_eq
    (ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) (u : ControlSpace) :
    ∃ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      phaseTransferErrHaar ψ₀ ψ₁ u =
        ‖halfDensityHaarEquiv (ctrlFlowDiffZero u) ψ₀ -
          Complex.exp (Complex.I * (θ : ℂ)) • ψ₁‖ ^ 2 := by
  obtain ⟨θ, hθ_mem, hθ_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr Real.two_pi_pos.le) (continuous_phaseTransferObj ψ₀ ψ₁ u).continuousOn
  refine ⟨θ, hθ_mem, ?_⟩
  rw [phaseTransferErrHaar_def]
  change sInf (phaseTransferObj ψ₀ ψ₁ u '' Icc (0 : ℝ) (2 * Real.pi)) = phaseTransferObj ψ₀ ψ₁ u θ
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ ⟨θ, hθ_mem, rfl⟩
    rintro _ ⟨_, _, rfl⟩
    exact sq_nonneg _
  · refine le_csInf ⟨phaseTransferObj ψ₀ ψ₁ u θ, θ, hθ_mem, rfl⟩ ?_
    rintro _ ⟨θ', hθ', rfl⟩
    exact hθ_min hθ'

/-- Nonnegativity of `phaseTransferErrHaar`. -/
theorem phaseTransferErrHaar_nonneg
    (ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) (u : ControlSpace) :
    0 ≤ phaseTransferErrHaar ψ₀ ψ₁ u := by
  obtain ⟨θ, _, hθ⟩ := exists_phaseTransferErrHaar_eq ψ₀ ψ₁ u
  rw [hθ]
  exact sq_nonneg _

/-- Upper bound on `phaseTransferErrHaar` by evaluation at any phase $\theta \in [0, 2\pi]$. -/
theorem phaseTransferErrHaar_le_of_mem_Icc
    (ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) (u : ControlSpace)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    phaseTransferErrHaar ψ₀ ψ₁ u ≤
      ‖halfDensityHaarEquiv (ctrlFlowDiffZero u) ψ₀ -
        Complex.exp (Complex.I * (θ : ℂ)) • ψ₁‖ ^ 2 := by
  rw [phaseTransferErrHaar_def]
  refine csInf_le ⟨0, ?_⟩ ⟨θ, hθ, rfl⟩
  rintro _ ⟨_, _, rfl⟩
  exact sq_nonneg _

/-- Upper bound on `phaseTransferErrHaar` by evaluation at an arbitrary phase
$\theta \in \mathbb{R}$. -/
theorem phaseTransferErrHaar_le
    (ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) (u : ControlSpace) (θ : ℝ) :
    phaseTransferErrHaar ψ₀ ψ₁ u ≤
      ‖halfDensityHaarEquiv (ctrlFlowDiffZero u) ψ₀ -
        Complex.exp (Complex.I * (θ : ℂ)) • ψ₁‖ ^ 2 := by
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hθ₀_mem : θ₀ ∈ Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨by have h := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (θ / (2 * Real.pi)))
        dsimp [θ₀, k] at h ⊢; linarith,
     by have h := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
        dsimp [θ₀, k] at h ⊢; linarith⟩
  have hper := (phaseTransferObj_periodic ψ₀ ψ₁ u).int_mul k θ₀
  dsimp [θ₀] at hper
  rw [sub_add_cancel] at hper
  change phaseTransferObj ψ₀ ψ₁ u θ = phaseTransferObj ψ₀ ψ₁ u θ₀ at hper
  calc phaseTransferErrHaar ψ₀ ψ₁ u
    _ ≤ phaseTransferObj ψ₀ ψ₁ u θ₀ := phaseTransferErrHaar_le_of_mem_Icc ψ₀ ψ₁ u hθ₀_mem
    _ = phaseTransferObj ψ₀ ψ₁ u θ := hper.symm

/-- **Weak-$L^2$ sequential continuity of `phaseTransferErrHaar`**: if `u_seq n ⇀ u` weakly in
`ControlSpace`, then `phaseTransferErrHaar ψ₀ ψ₁ (u_seq n) → phaseTransferErrHaar ψ₀ ψ₁ u`. -/
theorem tendsto_phaseTransferErrHaar_of_weak
    (ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1))
    {u_seq : ℕ → ControlSpace} {u : ControlSpace}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ ControlSpace (u_seq n)) atTop
      (𝓝 (toWeakSpace ℝ ControlSpace u))) :
    Tendsto (fun n ↦ phaseTransferErrHaar ψ₀ ψ₁ (u_seq n)) atTop
      (𝓝 (phaseTransferErrHaar ψ₀ ψ₁ u)) := by
  let φ : ℕ → Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1) := fun n ↦
    halfDensityHaarEquiv (ctrlFlowDiffZero (u_seq n)) ψ₀
  let φ₀ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1) :=
    halfDensityHaarEquiv (ctrlFlowDiffZero u) ψ₀
  have hφ_tend : Tendsto φ atTop (𝓝 φ₀) :=
    tendsto_halfDensityHaarEquiv_ctrlFlowDiffZero_of_weak hweak ψ₀
  let B : ℕ → ℝ := fun n ↦ ‖φ n - φ₀‖ * (‖φ n - φ₀‖ + 2 * (‖φ₀‖ + ‖ψ₁‖))
  have hB_tend : Tendsto B atTop (𝓝 0) := by
    have hnorm_tend : Tendsto (fun n ↦ ‖φ n - φ₀‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hφ_tend
    simpa [B] using hnorm_tend.mul (hnorm_tend.add tendsto_const_nhds)
  have hunif : ∀ (n : ℕ) (θ : ℝ),
      |phaseTransferObj ψ₀ ψ₁ (u_seq n) θ - phaseTransferObj ψ₀ ψ₁ u θ| ≤ B n := fun n θ ↦ by
    set a := ‖φ n - Complex.exp (Complex.I * (θ : ℂ)) • ψ₁‖
    set b := ‖φ₀ - Complex.exp (Complex.I * (θ : ℂ)) • ψ₁‖
    have hab_diff : |a - b| ≤ ‖φ n - φ₀‖ := by
      have h1 : a - b ≤ ‖φ n - φ₀‖ := by
        have htri := norm_sub_norm_le (φ n - Complex.exp (Complex.I * (θ : ℂ)) • ψ₁)
          (φ₀ - Complex.exp (Complex.I * (θ : ℂ)) • ψ₁)
        simpa [a, b, sub_sub_sub_cancel_right] using htri
      have h2 : b - a ≤ ‖φ n - φ₀‖ := by
        have htri := norm_sub_norm_le (φ₀ - Complex.exp (Complex.I * (θ : ℂ)) • ψ₁)
          (φ n - Complex.exp (Complex.I * (θ : ℂ)) • ψ₁)
        have hrev : ‖φ₀ - φ n‖ = ‖φ n - φ₀‖ := norm_sub_rev _ _
        rw [sub_sub_sub_cancel_right, hrev] at htri
        exact htri
      exact abs_le.mpr ⟨by linarith, h1⟩
    have hb_le : b ≤ ‖φ₀‖ + ‖ψ₁‖ := by
      calc b ≤ ‖φ₀‖ + ‖Complex.exp (Complex.I * (θ : ℂ)) • ψ₁‖ := norm_sub_le _ _
        _ = ‖φ₀‖ + ‖ψ₁‖ := by rw [norm_smul, norm_exp_I_ofReal, one_mul]
    have ha_le : a ≤ ‖φ n - φ₀‖ + (‖φ₀‖ + ‖ψ₁‖) := by
      have h1 : a - b ≤ ‖φ n - φ₀‖ := (le_abs_self _).trans hab_diff
      linarith
    have hab_sum : a + b ≤ ‖φ n - φ₀‖ + 2 * (‖φ₀‖ + ‖ψ₁‖) := by linarith
    change |a ^ 2 - b ^ 2| ≤ B n
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul hab_diff hab_sum (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := exists_phaseTransferErrHaar_eq ψ₀ ψ₁ u
  have hbound : ∀ n : ℕ,
      |phaseTransferErrHaar ψ₀ ψ₁ (u_seq n) - phaseTransferErrHaar ψ₀ ψ₁ u| ≤ B n :=
    fun n ↦ by
      obtain ⟨θn, hθn_mem, hθn_eq⟩ := exists_phaseTransferErrHaar_eq ψ₀ ψ₁ (u_seq n)
      have h1 : phaseTransferErrHaar ψ₀ ψ₁ (u_seq n) - phaseTransferErrHaar ψ₀ ψ₁ u ≤ B n := by
        have hle1 := phaseTransferErrHaar_le_of_mem_Icc ψ₀ ψ₁ (u_seq n) hθ₀_mem
        have hdiff := (le_abs_self _).trans (hunif n θ₀)
        change phaseTransferObj ψ₀ ψ₁ (u_seq n) θ₀ - phaseTransferObj ψ₀ ψ₁ u θ₀ ≤ B n at hdiff
        change phaseTransferErrHaar ψ₀ ψ₁ (u_seq n) ≤ phaseTransferObj ψ₀ ψ₁ (u_seq n) θ₀ at hle1
        change phaseTransferErrHaar ψ₀ ψ₁ u = phaseTransferObj ψ₀ ψ₁ u θ₀ at hθ₀_eq
        linarith
      have h2 : phaseTransferErrHaar ψ₀ ψ₁ u - phaseTransferErrHaar ψ₀ ψ₁ (u_seq n) ≤ B n := by
        have hle2 := phaseTransferErrHaar_le_of_mem_Icc ψ₀ ψ₁ u hθn_mem
        have hdiff := (neg_le_abs _).trans (hunif n θn)
        change -(phaseTransferObj ψ₀ ψ₁ (u_seq n) θn - phaseTransferObj ψ₀ ψ₁ u θn) ≤ B n at hdiff
        change phaseTransferErrHaar ψ₀ ψ₁ u ≤ phaseTransferObj ψ₀ ψ₁ u θn at hle2
        change phaseTransferErrHaar ψ₀ ψ₁ (u_seq n) = phaseTransferObj ψ₀ ψ₁ (u_seq n) θn at hθn_eq
        linarith
      exact abs_le.mpr ⟨by linarith, h1⟩
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_tend
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hbound n

/-! ### 3. Ensemble Optimal Control Functional $\mathcal{J}^\alpha$ and Existence of Minimizers -/

/-- The $L^2$-regularized ensemble optimal control functional
$\mathcal{J}^\alpha(u) = \frac{\alpha}{2}\|u\|_{L^2}^2 +
\min_{\theta \in [0, 2\pi]} \|U_{\Phi_u^1}\psi_0 - e^{i\theta}\psi_1\|_{L^2}^2$
restricted to a subspace $U \subseteq L^2([0, 1], \mathbb{R}^3)$
(`main.tex`, Eq. (3.2)). -/
@[expose] def ensembleFunctional (U : Submodule ℝ ControlSpace)
    (ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) (α : ℝ) (u : U) : ℝ :=
  (α / 2) * ‖(u : ControlSpace)‖ ^ 2 + phaseTransferErrHaar ψ₀ ψ₁ (u : ControlSpace)

/-- Definitional unfolding of `ensembleFunctional`. -/
theorem ensembleFunctional_def (U : Submodule ℝ ControlSpace)
    (ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) (α : ℝ) (u : U) :
    ensembleFunctional U ψ₀ ψ₁ α u =
      (α / 2) * ‖(u : ControlSpace)‖ ^ 2 + phaseTransferErrHaar ψ₀ ψ₁ (u : ControlSpace) := rfl

/-- Evaluation of `ensembleFunctional`. -/
@[simp, grind =]
theorem ensembleFunctional_apply (U : Submodule ℝ ControlSpace)
    (ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) (α : ℝ) (u : U) :
    ensembleFunctional U ψ₀ ψ₁ α u =
      (α / 2) * ‖(u : ControlSpace)‖ ^ 2 + phaseTransferErrHaar ψ₀ ψ₁ (u : ControlSpace) := rfl

private lemma two_mul_inner_sub_norm_sq_le (u v : ControlSpace) :
    2 * ⟪u, v⟫_ℝ - ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hsq : 0 ≤ ‖v - u‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, real_inner_comm] at hsq
  linarith

private lemma tendsto_inner_of_tendsto_weak {u_seq : ℕ → ControlSpace} {u : ControlSpace}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ ControlSpace (u_seq n)) atTop
      (𝓝 (toWeakSpace ℝ ControlSpace u))) (w : ControlSpace) :
    Tendsto (fun n ↦ ⟪w, u_seq n⟫_ℝ) atTop (𝓝 ⟪w, u⟫_ℝ) := by
  let f : StrongDual ℝ ControlSpace := InnerProductSpace.toDual ℝ ControlSpace w
  simpa [f] using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) f

private lemma surjective_inclusionInDoubleDual_controlSpace :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ControlSpace) :=
  MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
    (p := 2) (μ := ControlMeasure) (by norm_num) (by simp)

/-- **Existence of global minimizers of $\mathcal{J}^\alpha$** (`main.tex`, line 318,
`[Thm. 3.2]{Scag23}`): for any closed subspace $U \subseteq L^2([0, 1], \mathbb{R}^3)$, any
$\psi_0, \psi_1 \in L^2(\mathbb{T}, \mathbb{C})$, and any penalty parameter $\alpha > 0$,
$\mathcal{J}^\alpha$ attains its global minimum on $U$. -/
theorem exists_isMinOn_ensembleFunctional (U : Submodule ℝ ControlSpace)
    (hU : IsClosed (U : Set ControlSpace))
    (ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) {α : ℝ} (hα : 0 < α) :
    ∃ u_star : U, IsMinOn (ensembleFunctional U ψ₀ ψ₁ α) Set.univ u_star := by
  let S : Set ℝ := Set.range (ensembleFunctional U ψ₀ ψ₁ α)
  have hS_ne : S.Nonempty := ⟨ensembleFunctional U ψ₀ ψ₁ α 0, 0, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (phaseTransferErrHaar_nonneg ψ₀ ψ₁ (u : ControlSpace))
  set m := sInf S
  have hm_nonneg : 0 ≤ m := by
    refine le_csInf hS_ne ?_
    rintro _ ⟨u, rfl⟩
    exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (phaseTransferErrHaar_nonneg ψ₀ ψ₁ (u : ControlSpace))
  have hm_le : ∀ u : U, m ≤ ensembleFunctional U ψ₀ ψ₁ α u := fun u ↦
    csInf_le hS_bdd ⟨u, rfl⟩
  have hex_seq : ∀ n : ℕ, ∃ u : U,
      ensembleFunctional U ψ₀ ψ₁ α u < m + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : m < m + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right m (by positivity)
    obtain ⟨y, ⟨u, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨u, hy⟩
  choose u_seq hu_seq using hex_seq
  set R : ℝ := Real.sqrt (2 * (m + 1) / α)
  have hu_norm_le : ∀ n : ℕ, ‖(u_seq n : ControlSpace)‖ ≤ R := fun n ↦ by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : (α / 2) * ‖(u_seq n : ControlSpace)‖ ^ 2 ≤ m + 1 := by
      have herr := phaseTransferErrHaar_nonneg ψ₀ ψ₁ (u_seq n : ControlSpace)
      have hfn := hu_seq n
      rw [ensembleFunctional_apply] at hfn
      linarith
    have h3 : ‖(u_seq n : ControlSpace)‖ ^ 2 ≤ 2 * (m + 1) / α := by
      rw [le_div_iff₀ hα]
      linarith
    rw [← Real.sqrt_sq (norm_nonneg (u_seq n : ControlSpace))]
    exact Real.sqrt_le_sqrt h3
  let K : Set ControlSpace := (U : Set ControlSpace) ∩ Metric.closedBall (0 : ControlSpace) R
  have hK_closed : IsClosed K := hU.inter Metric.isClosed_closedBall
  have hK_conv : Convex ℝ K := U.convex.inter (convex_closedBall 0 R)
  have hK_bdd : Bornology.IsBounded K := Metric.isBounded_closedBall.subset Set.inter_subset_right
  have hK_comp : IsCompact (toWeakSpace ℝ ControlSpace '' K) :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      surjective_inclusionInDoubleDual_controlSpace hK_closed hK_conv hK_bdd
  have hK_seq : IsSeqCompact (toWeakSpace ℝ ControlSpace '' K) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hK_comp
  have hu_mem_K : ∀ n : ℕ, toWeakSpace ℝ ControlSpace (u_seq n : ControlSpace) ∈
      toWeakSpace ℝ ControlSpace '' K := fun n ↦
    ⟨(u_seq n : ControlSpace), ⟨(u_seq n).2, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hu_norm_le n⟩, rfl⟩
  obtain ⟨v_lim, ⟨u_lim, hu_lim_K, rfl⟩, φ, hφ_mono, hφ_tend⟩ := hK_seq hu_mem_K
  let u_star : U := ⟨u_lim, hu_lim_K.1⟩
  have herr_tend : Tendsto (fun k ↦ phaseTransferErrHaar ψ₀ ψ₁ (u_seq (φ k) : ControlSpace)) atTop
      (𝓝 (phaseTransferErrHaar ψ₀ ψ₁ (u_star : ControlSpace))) :=
    tendsto_phaseTransferErrHaar_of_weak ψ₀ ψ₁ hφ_tend
  have hinner_tend : Tendsto (fun k ↦ ⟪(u_star : ControlSpace), (u_seq (φ k) : ControlSpace)⟫_ℝ)
      atTop (𝓝 ⟪(u_star : ControlSpace), (u_star : ControlSpace)⟫_ℝ) :=
    tendsto_inner_of_tendsto_weak hφ_tend (u_star : ControlSpace)
  let L : ℕ → ℝ := fun k ↦
    (α / 2) * (2 * ⟪(u_star : ControlSpace), (u_seq (φ k) : ControlSpace)⟫_ℝ -
      ‖(u_star : ControlSpace)‖ ^ 2) + phaseTransferErrHaar ψ₀ ψ₁ (u_seq (φ k) : ControlSpace)
  let U_rhs : ℕ → ℝ := fun k ↦ m + 1 / ((φ k : ℝ) + 1)
  have hL_tend : Tendsto L atTop (𝓝 (ensembleFunctional U ψ₀ ψ₁ α u_star)) := by
    have h1 : Tendsto (fun k ↦ (α / 2) *
        (2 * ⟪(u_star : ControlSpace), (u_seq (φ k) : ControlSpace)⟫_ℝ -
          ‖(u_star : ControlSpace)‖ ^ 2)) atTop
        (𝓝 ((α / 2) * (2 * ⟪(u_star : ControlSpace), (u_star : ControlSpace)⟫_ℝ -
          ‖(u_star : ControlSpace)‖ ^ 2))) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.mul hinner_tend).sub tendsto_const_nhds)
    have h2 : (α / 2) * (2 * ⟪(u_star : ControlSpace), (u_star : ControlSpace)⟫_ℝ -
        ‖(u_star : ControlSpace)‖ ^ 2) + phaseTransferErrHaar ψ₀ ψ₁ (u_star : ControlSpace) =
        ensembleFunctional U ψ₀ ψ₁ α u_star := by
      rw [real_inner_self_eq_norm_sq, ensembleFunctional_apply]
      ring
    rw [← h2]
    exact h1.add herr_tend
  have hU_tend : Tendsto U_rhs atTop (𝓝 m) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    simpa [U_rhs, one_div] using tendsto_const_nhds.add hinv
  have hL_le_U : ∀ k : ℕ, L k ≤ U_rhs k := fun k ↦ by
    have hnorm_lb :=
      two_mul_inner_sub_norm_sq_le (u_star : ControlSpace) (u_seq (φ k) : ControlSpace)
    have hmul : (α / 2) * (2 * ⟪(u_star : ControlSpace), (u_seq (φ k) : ControlSpace)⟫_ℝ -
        ‖(u_star : ControlSpace)‖ ^ 2) ≤ (α / 2) * ‖(u_seq (φ k) : ControlSpace)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hnorm_lb (by positivity)
    have hfn := (hu_seq (φ k)).le
    rw [ensembleFunctional_apply] at hfn
    dsimp [L, U_rhs]
    linarith
  have hstar_le_m : ensembleFunctional U ψ₀ ψ₁ α u_star ≤ m :=
    le_of_tendsto_of_tendsto hL_tend hU_tend (Eventually.of_forall hL_le_U)
  exact ⟨u_star, fun u _ ↦ hstar_le_m.trans (hm_le u)⟩

/-- Set $\arg\min_{u \in U} \mathcal{J}^\alpha(u)$ of global minimizers of `ensembleFunctional`. -/
@[expose] def ensembleArgMin (U : Submodule ℝ ControlSpace)
    (ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) (α : ℝ) : Set U :=
  {u_star : U | IsMinOn (ensembleFunctional U ψ₀ ψ₁ α) Set.univ u_star}

/-- Definitional unfolding of `ensembleArgMin`. -/
theorem ensembleArgMin_def (U : Submodule ℝ ControlSpace)
    (ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) (α : ℝ) :
    ensembleArgMin U ψ₀ ψ₁ α =
      {u_star : U | IsMinOn (ensembleFunctional U ψ₀ ψ₁ α) Set.univ u_star} := rfl

/-- Worst-case phase-minimized $L^2$ state-transfer error $\kappa(\alpha)$ across all global
minimizers $u^\star \in \arg\min_{u \in U} \mathcal{J}^\alpha(u)$ (`main.tex`, lines 325–330). -/
@[expose] def kappaOptError (U : Submodule ℝ ControlSpace)
    (ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) (α : ℝ) : ℝ :=
  sSup ((fun u_star : U ↦ phaseTransferErrHaar ψ₀ ψ₁ (u_star : ControlSpace)) ''
    ensembleArgMin U ψ₀ ψ₁ α)

/-- Definitional unfolding of `kappaOptError`. -/
theorem kappaOptError_def (U : Submodule ℝ ControlSpace)
    (ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) (α : ℝ) :
    kappaOptError U ψ₀ ψ₁ α =
      sSup ((fun u_star : U ↦ phaseTransferErrHaar ψ₀ ψ₁ (u_star : ControlSpace)) ''
        ensembleArgMin U ψ₀ ψ₁ α) := rfl

/-! ### 4. Vanishing-Penalty Asymptotics (`prop:argmin` and `rmk:non_reach`) -/

private lemma bddAbove_image_ensembleArgMin (U : Submodule ℝ ControlSpace)
    (ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) {α : ℝ} (hα : 0 < α) :
    BddAbove ((fun u_star : U ↦ phaseTransferErrHaar ψ₀ ψ₁ (u_star : ControlSpace)) ''
      ensembleArgMin U ψ₀ ψ₁ α) := by
  refine ⟨phaseTransferErrHaar ψ₀ ψ₁ 0, ?_⟩
  rintro _ ⟨u_star, hu_star, rfl⟩
  have hmin : ensembleFunctional U ψ₀ ψ₁ α u_star ≤ ensembleFunctional U ψ₀ ψ₁ α 0 :=
    hu_star trivial
  rw [ensembleFunctional_apply, ensembleFunctional_apply] at hmin
  have hnn : 0 ≤ (α / 2) * ‖(u_star : ControlSpace)‖ ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  simp only [Submodule.coe_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_add] at hmin
  linarith

/-- **Asymptotic optimal transfer error as $\alpha \to 0^+$** (`main.tex`, Remark 2,
lines 349–362): for every closed subspace $U \subseteq L^2([0, 1], \mathbb{R}^3)$ and every pair
of states $\psi_0, \psi_1 \in L^2(\mathbb{T}, \mathbb{C})$, $\kappa(\alpha)$ converges as
$\alpha \to 0^+$ to $\inf_{u \in U} \min_{\theta \in [0, 2\pi]}
\|U_{\Phi_u^1}\psi_0 - e^{i\theta}\psi_1\|_{L^2}^2$. -/
theorem tendsto_kappaOptError_nhdsGT_zero (U : Submodule ℝ ControlSpace)
    (hU : IsClosed (U : Set ControlSpace))
    (ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) :
    Tendsto (kappaOptError U ψ₀ ψ₁) (𝓝[>] 0)
      (𝓝 (sInf (Set.range fun u : U ↦ phaseTransferErrHaar ψ₀ ψ₁ (u : ControlSpace)))) := by
  let R_err : Set ℝ := Set.range fun u : U ↦ phaseTransferErrHaar ψ₀ ψ₁ (u : ControlSpace)
  have hR_ne : R_err.Nonempty := ⟨phaseTransferErrHaar ψ₀ ψ₁ 0, 0, rfl⟩
  have hR_bdd : BddBelow R_err := ⟨0, by rintro _ ⟨u, rfl⟩; exact phaseTransferErrHaar_nonneg _ _ _⟩
  set E_inf := sInf R_err
  rw [(nhdsGT_basis (0 : ℝ)).tendsto_iff Metric.nhds_basis_ball]
  intro ε hε
  obtain ⟨y, ⟨u_hat, rfl⟩, hy_lt⟩ :=
    exists_lt_of_csInf_lt hR_ne (by linarith : E_inf < E_inf + ε / 2)
  set C_hat := ‖(u_hat : ControlSpace)‖ ^ 2 + 1
  have hC_pos : 0 < C_hat := by positivity
  refine ⟨ε / C_hat, by positivity, fun α hα_mem ↦ ?_⟩
  have hα_pos : 0 < α := hα_mem.1
  have hα_lt : α < ε / C_hat := hα_mem.2
  obtain ⟨u_star, hu_star⟩ := exists_isMinOn_ensembleFunctional U hU ψ₀ ψ₁ hα_pos
  have h_lower : E_inf ≤ kappaOptError U ψ₀ ψ₁ α := by
    have h1 : E_inf ≤ phaseTransferErrHaar ψ₀ ψ₁ (u_star : ControlSpace) :=
      csInf_le hR_bdd ⟨u_star, rfl⟩
    have h2 : phaseTransferErrHaar ψ₀ ψ₁ (u_star : ControlSpace) ≤ kappaOptError U ψ₀ ψ₁ α :=
      le_csSup (bddAbove_image_ensembleArgMin U ψ₀ ψ₁ hα_pos) ⟨u_star, hu_star, rfl⟩
    exact h1.trans h2
  have h_upper :
      kappaOptError U ψ₀ ψ₁ α ≤ E_inf + ε / 2 + (α / 2) * ‖(u_hat : ControlSpace)‖ ^ 2 := by
    rw [kappaOptError_def]
    refine csSup_le ⟨phaseTransferErrHaar ψ₀ ψ₁ (u_star : ControlSpace), u_star, hu_star, rfl⟩ ?_
    rintro _ ⟨w_star, hw_star, rfl⟩
    have hmin : ensembleFunctional U ψ₀ ψ₁ α w_star ≤ ensembleFunctional U ψ₀ ψ₁ α u_hat :=
      hw_star trivial
    rw [ensembleFunctional_apply, ensembleFunctional_apply] at hmin
    have hnn : 0 ≤ (α / 2) * ‖(w_star : ControlSpace)‖ ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    linarith
  have h_pen : (α / 2) * ‖(u_hat : ControlSpace)‖ ^ 2 < ε / 2 := by
    have h1 : (α / 2) * ‖(u_hat : ControlSpace)‖ ^ 2 ≤ (α * C_hat) / 2 := by
      have : ‖(u_hat : ControlSpace)‖ ^ 2 ≤ C_hat := by dsimp [C_hat]; linarith
      nlinarith
    have h2 : α * C_hat < ε := (lt_div_iff₀ hC_pos).mp hα_lt
    linarith
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Vanishing-penalty optimality for $\mathrm{Diff}^0(\mathbb{T})$-reachable targets**
(`main.tex`, Proposition 3.1, lines 321–333): when $U = L^2([0, 1], \mathbb{R}^3)$ (`⊤`)
and $\psi_1 = |DP|^{1/2}(\psi_0 \circ P)$ for some $P \in \mathrm{Diff}^0(\mathbb{T})$, the
worst-case minimizer transfer error satisfies $\lim_{\alpha \to 0^+} \kappa(\alpha) = 0$. -/
theorem tendsto_kappaOptError_top_eq_zero
    (ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1))
    (hreach : ∃ P : DiffZero, ψ₁ = halfDensityHaarEquiv P ψ₀) :
    Tendsto (kappaOptError (⊤ : Submodule ℝ ControlSpace) ψ₀ ψ₁) (𝓝[>] 0) (𝓝 0) := by
  let R_err : Set ℝ :=
    Set.range fun u : (⊤ : Submodule ℝ ControlSpace) ↦ phaseTransferErrHaar ψ₀ ψ₁ (u : ControlSpace)
  have hR_bdd : BddBelow R_err := ⟨0, by rintro _ ⟨u, rfl⟩; exact phaseTransferErrHaar_nonneg _ _ _⟩
  have hR_ne : R_err.Nonempty := ⟨phaseTransferErrHaar ψ₀ ψ₁ 0, 0, rfl⟩
  have h_inf_zero : sInf R_err = 0 := by
    refine le_antisymm ?_ (le_csInf hR_ne fun _ ⟨u, hu⟩ ↦ hu ▸ phaseTransferErrHaar_nonneg _ _ _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨P, rfl⟩ := hreach
    obtain ⟨L, hL⟩ := exists_genFlowWord_halfDensityHaarEquiv_approx P ψ₀ (Real.sqrt_pos.mpr hε)
    obtain ⟨u, hu⟩ := exists_control_ctrlFlowDiffZero_eq_genProdDiffZero L
    have herr0 : phaseTransferErrHaar ψ₀ (halfDensityHaarEquiv P ψ₀) u ≤ ε := by
      have hle := phaseTransferErrHaar_le ψ₀ (halfDensityHaarEquiv P ψ₀) u 0
      simp only [ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at hle
      have hdiff : ‖halfDensityHaarEquiv (ctrlFlowDiffZero u) ψ₀ - halfDensityHaarEquiv P ψ₀‖ ≤
          Real.sqrt ε := by
        rw [hu]
        exact hL.le
      calc phaseTransferErrHaar ψ₀ (halfDensityHaarEquiv P ψ₀) u
        _ ≤ ‖halfDensityHaarEquiv (ctrlFlowDiffZero u) ψ₀ - halfDensityHaarEquiv P ψ₀‖ ^ 2 := hle
        _ ≤ (Real.sqrt ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
        _ = ε := Real.sq_sqrt hε.le
    exact (csInf_le hR_bdd ⟨(⟨u, trivial⟩ : (⊤ : Submodule ℝ ControlSpace)), rfl⟩).trans herr0
  have ht := tendsto_kappaOptError_nhdsGT_zero (⊤ : Submodule ℝ ControlSpace) isClosed_univ ψ₀ ψ₁
  rwa [h_inf_zero] at ht

/-- **At most countably many exceptional regularization parameters** (`main.tex`, Remark 4,
Eq. (3.3), lines 368–376): for every closed subspace $U \subseteq L^2([0, 1], \mathbb{R}^3)$ and
every pair of states $\psi_0, \psi_1 \in L^2(\mathbb{T}, \mathbb{C})$, excluding at most
countably many exceptional values of $\alpha > 0$, every global minimizer
$u^\star \in \arg\min_{u \in U} \mathcal{J}^\alpha(u)$ attains the same phase-minimized
transfer error $\kappa(\alpha)$. -/
theorem countable_not_forall_kappaOptError_eq (U : Submodule ℝ ControlSpace)
    (hU : IsClosed (U : Set ControlSpace))
    (ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) :
    Set.Countable {α : ℝ | 0 < α ∧ ¬ ∀ u_star ∈ ensembleArgMin U ψ₀ ψ₁ α,
      kappaOptError U ψ₀ ψ₁ α = phaseTransferErrHaar ψ₀ ψ₁ (u_star : ControlSpace)} := by
  let E : U → ℝ := fun u ↦ phaseTransferErrHaar ψ₀ ψ₁ (u : ControlSpace)
  have hmono_err : ∀ {α₁ α₂ : ℝ}, 0 < α₁ → 0 < α₂ → α₁ < α₂ →
      ∀ {u₁ u₂ : U}, u₁ ∈ ensembleArgMin U ψ₀ ψ₁ α₁ → u₂ ∈ ensembleArgMin U ψ₀ ψ₁ α₂ →
        E u₁ ≤ E u₂ := by
    intro α₁ α₂ hα₁ _ hlt u₁ u₂ hu₁ hu₂
    have h1 : ensembleFunctional U ψ₀ ψ₁ α₁ u₁ ≤ ensembleFunctional U ψ₀ ψ₁ α₁ u₂ :=
      hu₁ trivial
    have h2 : ensembleFunctional U ψ₀ ψ₁ α₂ u₂ ≤ ensembleFunctional U ψ₀ ψ₁ α₂ u₁ :=
      hu₂ trivial
    rw [ensembleFunctional_apply, ensembleFunctional_apply] at h1 h2
    have hdiff : ((α₂ - α₁) / 2) *
        (‖(u₂ : ControlSpace)‖ ^ 2 - ‖(u₁ : ControlSpace)‖ ^ 2) ≤ 0 := by linarith
    have hnorm_le : ‖(u₂ : ControlSpace)‖ ^ 2 ≤ ‖(u₁ : ControlSpace)‖ ^ 2 := by
      have hpos : 0 < (α₂ - α₁) / 2 := by linarith
      nlinarith
    have hpen_le : (α₁ / 2) * ‖(u₂ : ControlSpace)‖ ^ 2 ≤
        (α₁ / 2) * ‖(u₁ : ControlSpace)‖ ^ 2 := by nlinarith
    change E u₁ ≤ E u₂
    dsimp [E]
    linarith
  let minErr : ℝ → ℝ := fun α ↦ sInf (E '' ensembleArgMin U ψ₀ ψ₁ α)
  have h_sup_le_inf : ∀ {α₁ α₂ : ℝ}, 0 < α₁ → 0 < α₂ → α₁ < α₂ →
      kappaOptError U ψ₀ ψ₁ α₁ ≤ minErr α₂ := by
    intro α₁ α₂ hα₁ hα₂ hlt
    obtain ⟨u₁₀, hu₁₀⟩ := exists_isMinOn_ensembleFunctional U hU ψ₀ ψ₁ hα₁
    obtain ⟨u₂₀, hu₂₀⟩ := exists_isMinOn_ensembleFunctional U hU ψ₀ ψ₁ hα₂
    rw [kappaOptError_def]
    refine csSup_le ⟨E u₁₀, u₁₀, hu₁₀, rfl⟩ ?_
    rintro _ ⟨u₁, hu₁, rfl⟩
    refine le_csInf ⟨E u₂₀, u₂₀, hu₂₀, rfl⟩ ?_
    rintro _ ⟨u₂, hu₂, rfl⟩
    exact hmono_err hα₁ hα₂ hlt hu₁ hu₂
  let S_exc : Set ℝ := {α : ℝ | 0 < α ∧ ¬ ∀ u_star ∈ ensembleArgMin U ψ₀ ψ₁ α,
    kappaOptError U ψ₀ ψ₁ α = E u_star}
  have hrat : ∀ α ∈ S_exc, ∃ q : ℚ,
      minErr α < (q : ℝ) ∧ (q : ℝ) < kappaOptError U ψ₀ ψ₁ α := by
    intro α hα_mem
    obtain ⟨hα_pos, hnot⟩ := hα_mem
    push Not at hnot
    obtain ⟨u_star, hu_star, hne⟩ := hnot
    have hle_sup : E u_star ≤ kappaOptError U ψ₀ ψ₁ α :=
      le_csSup (bddAbove_image_ensembleArgMin U ψ₀ ψ₁ hα_pos) ⟨u_star, hu_star, rfl⟩
    have hlt_sup : E u_star < kappaOptError U ψ₀ ψ₁ α := lt_of_le_of_ne hle_sup hne.symm
    have hbdd_below : BddBelow (E '' ensembleArgMin U ψ₀ ψ₁ α) :=
      ⟨0, by rintro _ ⟨u, _, rfl⟩; exact phaseTransferErrHaar_nonneg _ _ _⟩
    have hinf_le : minErr α ≤ E u_star := csInf_le hbdd_below ⟨u_star, hu_star, rfl⟩
    exact exists_rat_btwn (lt_of_le_of_lt hinf_le hlt_sup)
  let qMap : S_exc → ℚ := fun α ↦ Classical.choose (hrat α.1 α.2)
  have hqMap_inj : Function.Injective qMap := by
    intro α₁ α₂ hq
    by_contra hne
    have hne_val : (α₁ : ℝ) ≠ (α₂ : ℝ) := fun h ↦ hne (Subtype.ext h)
    have h1 := Classical.choose_spec (hrat α₁.1 α₁.2)
    have h2 := Classical.choose_spec (hrat α₂.1 α₂.2)
    have hq_real : (qMap α₁ : ℝ) = (qMap α₂ : ℝ) := congrArg ((↑) : ℚ → ℝ) hq
    rcases lt_trichotomy (α₁ : ℝ) (α₂ : ℝ) with hlt | heq | hgt
    · have hle := h_sup_le_inf α₁.2.1 α₂.2.1 hlt
      linarith [h1.2, h2.1, hq_real]
    · exact hne_val heq
    · have hle := h_sup_le_inf α₂.2.1 α₁.2.1 hgt
      linarith [h1.1, h2.2, hq_real]
  exact Set.countable_coe_iff.mp (hqMap_inj.countable)

/-! ### 5. Counterexamples to Unqualified Statements in Section 3 -/

private def unitConstHaarState : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1) :=
  ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure Torus1) ℂ 1

private lemma unitConstHaarState_coeFn :
    ∀ᵐ z ∂(AddCircle.haarAddCircle : Measure Torus1), unitConstHaarState z = 1 :=
  ContinuousMap.coeFn_toLp (p := 2) (μ := (AddCircle.haarAddCircle : Measure Torus1)) (𝕜 := ℂ) 1

private lemma norm_unitConstHaarState : ‖unitConstHaarState‖ = 1 := by
  have hsq : ‖unitConstHaarState‖ ^ 2 = 1 := by
    have h1 := congrArg RCLike.re
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x := unitConstHaarState))
    rw [L2.inner_def, ← integral_re (L2.integrable_inner _ _), ← map_pow, RCLike.ofReal_re] at h1
    have hint : (∫ z : Torus1, RCLike.re ⟪unitConstHaarState z, unitConstHaarState z⟫_ℂ
        ∂AddCircle.haarAddCircle) = 1 := by
      have hc : (∫ z : Torus1, RCLike.re ⟪unitConstHaarState z, unitConstHaarState z⟫_ℂ
          ∂AddCircle.haarAddCircle) =
          ∫ _z : Torus1, (1 : ℝ) ∂AddCircle.haarAddCircle := by
        refine integral_congr_ae ?_
        filter_upwards [unitConstHaarState_coeFn] with z hz
        rw [hz]
        simp
      rw [hc]
      simp
    exact h1.symm.trans hint
  nlinarith [norm_nonneg unitConstHaarState]

/-- **Sharpness of Proposition 3.1's $\mathcal{U} = L^2$ hypothesis** (`main.tex`,
Proposition 3.1, lines 321–333): for the trivial closed subspace
$U = \{0\} \subseteq L^2([0, 1], \mathbb{R}^3)$, the constant unit state $\psi_0 \equiv 1$, and
$\psi_1 = |DP|^{1/2}(\psi_0 \circ P)$ induced by $P(x) = x + \frac{1}{2}\sin x$, we have
$\kappa(\alpha) = \min_{\theta \in [0, 2\pi]}
\|U_{\Phi_0^1}\psi_0 - e^{i\theta}\psi_1\|_{L^2}^2 > 0$
for every $\alpha > 0$, so $\lim_{\alpha \to 0^+} \kappa(\alpha) \ne 0$. -/
theorem exists_closedSubspace_not_tendsto_kappaOptError_zero :
    ∃ (U : Submodule ℝ ControlSpace) (_ : IsClosed (U : Set ControlSpace))
      (ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)),
      ‖ψ₀‖ = 1 ∧ ‖ψ₁‖ = 1 ∧ (∃ P : DiffZero, ψ₁ = halfDensityHaarEquiv P ψ₀) ∧
      (∀ α > 0, kappaOptError U ψ₀ ψ₁ α = phaseTransferErrHaar ψ₀ ψ₁ 0) ∧
      0 < phaseTransferErrHaar ψ₀ ψ₁ 0 := by
  let F : ℝ → ℝ := fun x ↦ x + (1 / 2) * Real.sin x
  have hF_smooth : ContDiff ℝ ∞ F :=
    contDiff_id.add (contDiff_const.mul Real.contDiff_sin)
  have hF_per : ∀ x : ℝ, F (x + 2 * Real.pi) = F x + 2 * Real.pi := fun x ↦ by
    dsimp [F]
    rw [Real.sin_add_two_pi]
    ring
  have hF_deriv (x : ℝ) : HasDerivAt F (1 + (1 / 2) * Real.cos x) x := by
    have hd := (hasDerivAt_id x).add ((Real.hasDerivAt_sin x).const_mul (1 / 2 : ℝ))
    exact hd.congr_deriv (by ring)
  have hF_pos (x : ℝ) : 0 < deriv F x := by
    rw [(hF_deriv x).deriv]
    nlinarith [Real.neg_one_le_cos x]
  let P : DiffZero := diffZeroOfLift F hF_smooth hF_per hF_pos
  let ψ₀ := unitConstHaarState
  let ψ₁ := halfDensityHaarEquiv P ψ₀
  refine ⟨⊥, isClosed_singleton, ψ₀, ψ₁, norm_unitConstHaarState, ?_, ⟨P, rfl⟩, ?_, ?_⟩
  · dsimp [ψ₁, ψ₀]
    rw [LinearIsometryEquiv.norm_map, norm_unitConstHaarState]
  · intro α _
    rw [kappaOptError_def]
    have himg : ((fun u_star : (⊥ : Submodule ℝ ControlSpace) ↦
        phaseTransferErrHaar ψ₀ ψ₁ (u_star : ControlSpace)) ''
        ensembleArgMin (⊥ : Submodule ℝ ControlSpace) ψ₀ ψ₁ α) =
        {phaseTransferErrHaar ψ₀ ψ₁ 0} := by
      ext y
      simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u_star, _, rfl⟩
        have hu0 : (u_star : ControlSpace) = 0 := (Submodule.mem_bot (R := ℝ)).mp u_star.2
        rw [hu0]
      · rintro rfl
        refine ⟨0, fun u _ ↦ ?_, rfl⟩
        have hu0 : u = 0 := Subtype.ext ((Submodule.mem_bot (R := ℝ)).mp u.2)
        rw [hu0]
        exact le_rfl
    rw [himg, csSup_singleton]
  · by_contra hle
    have herr0 : phaseTransferErrHaar ψ₀ ψ₁ 0 = 0 :=
      le_antisymm (not_lt.mp hle) (phaseTransferErrHaar_nonneg ψ₀ ψ₁ 0)
    obtain ⟨θ, _, hθ_eq⟩ := exists_phaseTransferErrHaar_eq ψ₀ ψ₁ 0
    rw [herr0, ctrlFlowDiffZero_zero, halfDensityHaarEquiv_one] at hθ_eq
    change 0 = ‖ψ₀ - Complex.exp (Complex.I * (θ : ℂ)) • ψ₁‖ ^ 2 at hθ_eq
    have hnorm0 : ‖ψ₀ - Complex.exp (Complex.I * (θ : ℂ)) • ψ₁‖ = 0 :=
      sq_eq_zero_iff.mp hθ_eq.symm
    have heq_Lp : ψ₀ = Complex.exp (Complex.I * (θ : ℂ)) • ψ₁ :=
      sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hqmp : QuasiMeasurePreserving P.1
        (AddCircle.haarAddCircle : Measure Torus1) (AddCircle.haarAddCircle : Measure Torus1) := by
      obtain ⟨c, -, hc, hcF, -⟩ := AddCircle.exists_pos_le_deriv_le_of_lift
        (fun x ↦ (hF_smooth.differentiable (by simp) x).hasDerivAt) hF_per
        (contDiff_infty_iff_deriv.mp hF_smooth).2.continuous hF_pos
      exact QuasiMeasurePreserving.of_map_le_smul P.1.continuous.measurable
        (AddCircle.map_haarAddCircle_le_of_lift
          (fun x ↦ (hF_smooth.differentiable (by simp) x).hasDerivAt) hF_per
          (diffZeroOfLift_apply_coe F hF_smooth hF_per hF_pos) hc hcF)
    have hae_J : ∀ᵐ z ∂(AddCircle.haarAddCircle : Measure Torus1),
        (jacobianDiffZero P z).sqrt = 1 := by
      have hae_eq := Lp.ext_iff.mp heq_Lp
      filter_upwards [hae_eq, unitConstHaarState_coeFn,
        Lp.coeFn_smul (Complex.exp (Complex.I * (θ : ℂ))) ψ₁,
        halfDensityHaarEquiv_coeFn P ψ₀, hqmp.ae_eq_comp unitConstHaarState_coeFn]
        with z hz hψ₀z hsmul hhd hψ₀Pz
      have hψ₀Pz' : ψ₀ (P.1 z) = 1 := hψ₀Pz
      rw [hψ₀z, hsmul, Pi.smul_apply, hhd, hψ₀Pz', mul_one] at hz
      have hnorm_z := congrArg norm hz
      simp only [norm_one, smul_eq_mul, norm_mul, norm_exp_I_ofReal, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hnorm_z
      exact hnorm_z.symm
    have hcont_J : Continuous (fun z : Torus1 ↦ (jacobianDiffZero P z).sqrt) :=
      Real.continuous_sqrt.comp (jacobianDiffZero P).continuous
    have hall_J : ∀ z : Torus1, (jacobianDiffZero P z).sqrt = 1 :=
      fun z ↦ congrFun ((hcont_J.ae_eq_iff_eq AddCircle.haarAddCircle continuous_const).mp hae_J) z
    have h0_J := hall_J (0 : Torus1)
    have hJ0_val : jacobianDiffZero P (0 : Torus1) = 3 / 2 := by
      change jacobianDiffZero P ((0 : ℝ) : Torus1) = 3 / 2
      rw [jacobianDiffZero_diffZeroOfLift_coe, (hF_deriv 0).deriv, Real.cos_zero]
      norm_num
    rw [hJ0_val] at h0_J
    have hsq0 : ((3 / 2 : ℝ).sqrt) ^ 2 = (1 : ℝ) ^ 2 := congrArg (· ^ 2) h0_J
    rw [Real.sq_sqrt (by norm_num)] at hsq0
    norm_num at hsq0

private lemma coe_torus1_injOn_Ioo_two_pi {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (2 * Real.pi)) (hy : y ∈ Ioo (0 : ℝ) (2 * Real.pi))
    (heq : (x : Torus1) = (y : Torus1)) : x = y := by
  rw [QuotientAddGroup.eq] at heq
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp heq
  rw [zsmul_eq_mul] at hk
  have hk_lt1 : (k : ℝ) < 1 := by
    have : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [hx.1, hy.2]
    exact (mul_lt_mul_iff_of_pos_right Real.two_pi_pos).mp this
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by
    have : (-1 : ℝ) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith [hx.2, hy.1]
    exact (mul_lt_mul_iff_of_pos_right Real.two_pi_pos).mp this
  have hk0 : k = 0 := by
    have hk_lt1' : k < 1 := by exact_mod_cast hk_lt1
    have hk_gt' : -1 < k := by exact_mod_cast hk_gt
    omega
  subst hk0
  simp at hk
  linarith

/-- **Non-$\mathrm{Diff}^0(\mathbb{T})$-orbit approximately reachable target** (`main.tex`,
Remark 2, lines 349–362): for the constant
unit state $\psi_0 \equiv 1$ and the normalized step state
$\psi_1 = \sqrt{2}\,\mathbf{1}_{(0, \pi)}$, there is no $P \in \mathrm{Diff}^0(\mathbb{T})$ with
$\psi_1 = |DP|^{1/2}(\psi_0 \circ P)$ (since $|DP| > 0$ everywhere), yet the infimum of the
phase-minimized transfer error over $u \in L^2([0, 1], \mathbb{R}^3)$ is equal to $0$. -/
theorem exists_nonReachable_state_inf_phaseTransferErrHaar_eq_zero :
    ∃ ψ₀ ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1),
      ‖ψ₀‖ = 1 ∧ ‖ψ₁‖ = 1 ∧
      (¬ ∃ P : DiffZero, ψ₁ = halfDensityHaarEquiv P ψ₀) ∧
      sInf (Set.range fun u : (⊤ : Submodule ℝ ControlSpace) ↦
        phaseTransferErrHaar ψ₀ ψ₁ (u : ControlSpace)) = 0 := by
  let S_half : Set Torus1 := ((↑) : ℝ → Torus1) '' Ioo (0 : ℝ) Real.pi
  let S_other : Set Torus1 := ((↑) : ℝ → Torus1) '' Ioo Real.pi (2 * Real.pi)
  have hopen_coe : IsOpenMap ((↑) : ℝ → Torus1) :=
    (AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) ∞).isOpenMap
  have hS_half_open : IsOpen S_half := hopen_coe _ isOpen_Ioo
  have hS_other_open : IsOpen S_other := hopen_coe _ isOpen_Ioo
  have hdisj : Disjoint S_half S_other := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hxy := coe_torus1_injOn_Ioo_two_pi
      ⟨hx.1, hx.2.trans (by linarith [Real.pi_pos])⟩ ⟨Real.pi_pos.trans hy.1, hy.2⟩ heq.symm
    linarith [hx.2, hy.1]
  let f₁ : Torus1 → ℂ := S_half.indicator (fun _ ↦ ((Real.sqrt 2 : ℝ) : ℂ))
  have hf₁_mem : MemLp f₁ 2 (AddCircle.haarAddCircle : Measure Torus1) :=
    MemLp.of_bound (aestronglyMeasurable_const.indicator hS_half_open.measurableSet)
      (Real.sqrt 2) (Eventually.of_forall fun z ↦ by
        by_cases hz : z ∈ S_half
        · simp [f₁, hz, abs_of_nonneg (Real.sqrt_nonneg _)]
        · simp [f₁, hz, Real.sqrt_nonneg])
  let ψ₀ := unitConstHaarState
  let ψ₁ := hf₁_mem.toLp f₁
  have hψ₁_norm : ‖ψ₁‖ = 1 := by
    have hsq : ‖ψ₁‖ ^ 2 = 1 := by
      have h1 := congrArg RCLike.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x := ψ₁))
      rw [L2.inner_def, ← integral_re (L2.integrable_inner _ _), ← map_pow, RCLike.ofReal_re] at h1
      have hint : (∫ z : Torus1, RCLike.re ⟪ψ₁ z, ψ₁ z⟫_ℂ ∂AddCircle.haarAddCircle) =
          ∫ z : Torus1, S_half.indicator (fun _ ↦ (2 : ℝ)) z ∂AddCircle.haarAddCircle := by
        refine integral_congr_ae ?_
        filter_upwards [hf₁_mem.coeFn_toLp] with z hz
        rw [hz]
        by_cases hmem : z ∈ S_half
        · simp only [f₁, indicator_of_mem hmem, RCLike.inner_apply, Complex.conj_ofReal]
          norm_cast
          exact Real.mul_self_sqrt (by norm_num)
        · simp [f₁, hmem]
      rw [hint, AddCircle.integral_haarAddCircle, smul_eq_mul] at h1
      have hpre := AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
        (S_half.indicator (fun _ ↦ (2 : ℝ)))
      rw [zero_add] at hpre
      have hint_pi :
          (∫ x in (0 : ℝ)..2 * Real.pi, S_half.indicator (fun _ ↦ (2 : ℝ)) (x : Torus1)) =
            2 * Real.pi := by
        have hcoe_cont : Continuous ((↑) : ℝ → Torus1) := continuous_quotient_mk'
        have hmeas : Measurable (fun x : ℝ ↦ S_half.indicator (fun _ ↦ (2 : ℝ)) (x : Torus1)) :=
          (measurable_const.indicator hS_half_open.measurableSet).comp hcoe_cont.measurable
        have hii : ∀ a b : ℝ,
            IntervalIntegrable (fun x : ℝ ↦ S_half.indicator (fun _ ↦ (2 : ℝ)) (x : Torus1))
              volume a b := fun a b ↦
          IntegrableOn.intervalIntegrable
            ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (2 : ℝ))).mono'
              hmeas.aestronglyMeasurable
              (Eventually.of_forall fun x ↦ by
                by_cases hx : (x : Torus1) ∈ S_half <;> simp [hx]))
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hii 0 Real.pi) (hii Real.pi (2 * Real.pi))]
        have hleft : (∫ x in (0 : ℝ)..Real.pi, S_half.indicator (fun _ ↦ (2 : ℝ)) (x : Torus1)) =
            2 * Real.pi := by
          rw [intervalIntegral.integral_of_le Real.pi_pos.le]
          have hc : (∫ x in Ioc (0 : ℝ) Real.pi, S_half.indicator (fun _ ↦ (2 : ℝ)) (x : Torus1)) =
              ∫ _x in Ioc (0 : ℝ) Real.pi, (2 : ℝ) := by
            refine setIntegral_congr_ae measurableSet_Ioc ?_
            filter_upwards [volume.ae_ne Real.pi] with x hxpi hxmem
            have hlt : x < Real.pi := lt_of_le_of_ne hxmem.2 hxpi
            have hmem_half : (x : Torus1) ∈ S_half := ⟨x, ⟨hxmem.1, hlt⟩, rfl⟩
            simp [hmem_half]
          rw [hc]
          simp [Real.volume_real_Ioc_of_le Real.pi_pos.le]
          ring
        have hright :
            (∫ x in Real.pi..(2 * Real.pi),
              S_half.indicator (fun _ ↦ (2 : ℝ)) (x : Torus1)) = 0 := by
          rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
          refine setIntegral_eq_zero_of_ae_eq_zero ?_
          filter_upwards [volume.ae_ne (2 * Real.pi)] with x hx2pi hxmem
          have hx_lt2 : x < 2 * Real.pi := lt_of_le_of_ne hxmem.2 hx2pi
          have hmem_other : (x : Torus1) ∈ S_other := ⟨x, ⟨hxmem.1, hx_lt2⟩, rfl⟩
          have hnot_half : (x : Torus1) ∉ S_half := Set.disjoint_right.mp hdisj hmem_other
          simp [hnot_half]
        rw [hleft, hright, add_zero]
      rw [← hpre, hint_pi, inv_mul_cancel₀ Real.two_pi_pos.ne'] at h1
      exact h1.symm
    nlinarith [norm_nonneg ψ₁]
  refine ⟨ψ₀, ψ₁, norm_unitConstHaarState, hψ₁_norm, ?_, ?_⟩
  · rintro ⟨P, hP⟩
    obtain ⟨F, hF, hP_coe, hper, hpos⟩ := exists_lift_of_diffZero P
    obtain ⟨c, -, hc, hcF, -⟩ := AddCircle.exists_pos_le_deriv_le_of_lift
      (fun x ↦ (hF.differentiable (by simp) x).hasDerivAt) hper
      (contDiff_infty_iff_deriv.mp hF).2.continuous hpos
    have hqmp : QuasiMeasurePreserving P.1
        (AddCircle.haarAddCircle : Measure Torus1) (AddCircle.haarAddCircle : Measure Torus1) :=
      QuasiMeasurePreserving.of_map_le_smul P.1.continuous.measurable
        (AddCircle.map_haarAddCircle_le_of_lift
          (fun x ↦ (hF.differentiable (by simp) x).hasDerivAt) hper hP_coe hc hcF)
    have hS_other_ne : S_other.Nonempty :=
      ⟨((3 * Real.pi / 2 : ℝ) : Torus1), 3 * Real.pi / 2, ⟨by linarith [Real.pi_pos],
        by linarith [Real.pi_pos]⟩, rfl⟩
    have hS_other_pos : 0 < (AddCircle.haarAddCircle : Measure Torus1) S_other :=
      hS_other_open.measure_pos AddCircle.haarAddCircle hS_other_ne
    have hae_all : ∀ᵐ z ∂(AddCircle.haarAddCircle : Measure Torus1),
        ψ₁ z = halfDensityHaarEquiv P ψ₀ z ∧ ψ₁ z = f₁ z ∧
          halfDensityHaarEquiv P ψ₀ z = ((jacobianDiffZero P z).sqrt : ℂ) * ψ₀ (P.1 z) ∧
          ψ₀ (P.1 z) = 1 := by
      filter_upwards [Lp.ext_iff.mp hP, hf₁_mem.coeFn_toLp, halfDensityHaarEquiv_coeFn P ψ₀,
        hqmp.ae_eq_comp unitConstHaarState_coeFn] with z h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    have hae_rest : ∀ᵐ z ∂((AddCircle.haarAddCircle : Measure Torus1).restrict S_other),
        z ∈ S_other ∧ ψ₁ z = halfDensityHaarEquiv P ψ₀ z ∧ ψ₁ z = f₁ z ∧
          halfDensityHaarEquiv P ψ₀ z = ((jacobianDiffZero P z).sqrt : ℂ) * ψ₀ (P.1 z) ∧
          ψ₀ (P.1 z) = 1 := by
      rw [ae_restrict_iff' hS_other_open.measurableSet]
      filter_upwards [hae_all] with z hz hzS
      exact ⟨hzS, hz⟩
    have hne0 : ((AddCircle.haarAddCircle : Measure Torus1).restrict S_other) ≠ 0 := by
      intro h0
      have := congrArg (fun μ : Measure Torus1 ↦ μ S_other) h0
      simp [Measure.restrict_apply_self, hS_other_pos.ne'] at this
    have : NeZero ((AddCircle.haarAddCircle : Measure Torus1).restrict S_other) := ⟨hne0⟩
    obtain ⟨z, hzS, h1, h2, h3, h4⟩ := hae_rest.exists
    have hnot_half : z ∉ S_half := Set.disjoint_right.mp hdisj hzS
    have hf₁z : f₁ z = 0 := indicator_of_notMem hnot_half _
    rw [h2, hf₁z, h3, h4, mul_one] at h1
    have hsqrt0 : (jacobianDiffZero P z).sqrt = 0 := Complex.ofReal_eq_zero.mp h1.symm
    have hJ0 : jacobianDiffZero P z = 0 := by
      rw [← Real.sq_sqrt (jacobianDiffZero_nonneg P z), hsqrt0]
      norm_num
    exact (jacobianDiffZero_pos P z).ne' hJ0
  · let R_err : Set ℝ := Set.range fun u : (⊤ : Submodule ℝ ControlSpace) ↦
      phaseTransferErrHaar ψ₀ ψ₁ (u : ControlSpace)
    have hR_bdd : BddBelow R_err :=
      ⟨0, by rintro _ ⟨u, rfl⟩; exact phaseTransferErrHaar_nonneg _ _ _⟩
    have hR_ne : R_err.Nonempty := ⟨phaseTransferErrHaar ψ₀ ψ₁ 0, 0, rfl⟩
    refine le_antisymm ?_ (le_csInf hR_ne fun _ ⟨u, hu⟩ ↦ hu ▸ phaseTransferErrHaar_nonneg _ _ _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hψ₀_real : ∀ᵐ z ∂(AddCircle.haarAddCircle : Measure Torus1),
        (ψ₀ z).im = 0 ∧ 0 ≤ (ψ₀ z).re := by
      filter_upwards [unitConstHaarState_coeFn] with z hz
      rw [hz]
      simp
    have hψ₁_real : ∀ᵐ z ∂(AddCircle.haarAddCircle : Measure Torus1),
        (ψ₁ z).im = 0 ∧ 0 ≤ (ψ₁ z).re := by
      filter_upwards [hf₁_mem.coeFn_toLp] with z hz
      rw [hz]
      by_cases hmem : z ∈ S_half
      · simp [f₁, hmem, Real.sqrt_nonneg]
      · simp [f₁, hmem]
    set δ := Real.sqrt ε / 2
    have hδ : 0 < δ := by positivity
    obtain ⟨P, hP⟩ := exists_diffZero_l2_approx_haar ψ₀ ψ₁ hψ₀_real hψ₁_real
      (norm_unitConstHaarState.trans hψ₁_norm.symm) hδ
    obtain ⟨L, hL⟩ := exists_genFlowWord_halfDensityHaarEquiv_approx P ψ₀ hδ
    obtain ⟨u, hu⟩ := exists_control_ctrlFlowDiffZero_eq_genProdDiffZero L
    have herr_le : phaseTransferErrHaar ψ₀ ψ₁ u ≤ ε := by
      have hle := phaseTransferErrHaar_le ψ₀ ψ₁ u 0
      simp only [ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at hle
      have htri : ‖halfDensityHaarEquiv (ctrlFlowDiffZero u) ψ₀ - ψ₁‖ ≤ Real.sqrt ε := by
        rw [hu]
        calc ‖halfDensityHaarEquiv (genFlowWordDiffZero L) ψ₀ - ψ₁‖
          _ ≤ ‖halfDensityHaarEquiv (genFlowWordDiffZero L) ψ₀ - halfDensityHaarEquiv P ψ₀‖ +
                ‖halfDensityHaarEquiv P ψ₀ - ψ₁‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ δ + δ := add_le_add hL.le hP.le
          _ = Real.sqrt ε := by dsimp [δ]; ring
      calc phaseTransferErrHaar ψ₀ ψ₁ u
        _ ≤ ‖halfDensityHaarEquiv (ctrlFlowDiffZero u) ψ₀ - ψ₁‖ ^ 2 := hle
        _ ≤ (Real.sqrt ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ = ε := Real.sq_sqrt hε.le
    exact (csInf_le hR_bdd ⟨(⟨u, trivial⟩ : (⊤ : Submodule ℝ ControlSpace)), rfl⟩).trans herr_le

end Papers.arxiv_2503_14450

end
