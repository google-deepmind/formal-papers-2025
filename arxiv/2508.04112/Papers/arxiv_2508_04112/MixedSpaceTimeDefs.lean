module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Giesselmann, Hendrik Ranocha,
   "Convergence of hyperbolic approximations to higher-order PDEs for smooth solutions",
   arXiv:2508.04112v2, https://arxiv.org/abs/2508.04112, DOI: https://doi.org/10.5802/jcm.144.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2508_04112.CutoffTestBridge

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Mixed Space-Time Dispersive Equations: Relaxation System, Hyperbolicity, and Approximate State

Develops the mixed space-time dispersive PDE definitions, hyperbolic relaxation system, global
flux-Jacobian hyperbolicity, and perturbed state `mixedApproxState` for Giesselmann and Ranocha
(`arXiv:2508.04112v2`):
* `IsMixedLimitSolution`, `IsBBMSolution`, `isMixedLimitSolution_of_classical`,
  `isBBMSolution_iff_explicit`, `isBBMSolution_add_one_iff`: periodic `H^4` solutions of
  `∂_t u + f'(u) ∂_x u - ∂_x^2 ∂_t u = 0`, BBM specialization (`f = burgersFlux`), and `u ↦ u + 1`
  drift shift (Section 2, Eq. (2.1), Eq. (2.2)).
* `mixedWeights`, `mixedFlux`, `mixedSource`, `mixedEntropyFlux`, `IsMixedEntropySolution`,
  `hasDerivAt_mixedEnergy_of_classical`, `isMixedEntropySolution_of_classical`: three-component
  hyperbolic relaxation (Eq. (2.3)), spatial energy conservation, and `C^1`
  classical consistency.
* `mixedFluxJacobian`, `mixedEigenval`, `mixedEigenvec`, `mixedFluxJacobian_mulVec_mixedEigenvec`,
  `linearIndependent_mixedEigenvec`, `det_mixedFluxJacobian_sub_smul`,
  `not_eigenvalue_printed_mixed_formula`: global hyperbolicity for all `a : ℝ` and `τ > 0`, and
  counterexample to the line-318 printed eigenvalue formula.
* `mixedApproxState`, `mixedResidual`, `isBoundedSmoothApproxTestField_mixedApproxState_zero`,
  `isSmoothApproxTestField_mixedApproxState_one`, `isSmoothApproxTestField_mixedApproxState_two`,
  `mixedApproxState_pde_relations`, `memLinfL2_mixedApproxState`,
  `not_remark_printed_zero_rhs_burgersFlux`: perturbed state `\bar q`
  (Eq. (2.6)) and quadratic Taylor remainder counterexample for the
  `C |q_0 - q_0|^2` typo (Remark 3.4, line 1307; Remark 2.2
  at line 454 prints `C |q_0 - \bar q_0|^2` in `arXiv:2508.04112v2`).
-/

public section
noncomputable section

namespace Papers.arxiv_2508_04112

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Matrix NNReal Topology

/-! ### Section 1: Limit PDE, BBM equation, and `u ↦ u + 1` shift -/

/-- Periodic `H^4` solution predicate for `∂_t u + f'(u) ∂_x u - ∂_x^2 ∂_t u = 0` on
`(0, T) × AddCircle L` with `L^2` initial trace `u₀`. -/
def IsMixedLimitSolution (L T : ℝ) [Fact (0 < L)] (f : ℝ → ℝ) (u₀ : AddCircle L → ℝ)
    (u : ℝ → AddCircle L → ℝ) : Prop :=
  HasInitialL2Trace L u u₀ ∧ ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod volume),
    weakPartial L T 2 4 1 0 u z.1 z.2 + deriv f (u z.1 z.2) * weakPartial L T 2 4 0 1 u z.1 z.2 -
      weakPartial L T 2 4 1 2 u z.1 z.2 = 0

theorem isMixedLimitSolution_def (L T : ℝ) [Fact (0 < L)] (f : ℝ → ℝ) (u₀ : AddCircle L → ℝ)
    (u : ℝ → AddCircle L → ℝ) : IsMixedLimitSolution L T f u₀ u = (HasInitialL2Trace L u u₀ ∧
      ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod volume),
        weakPartial L T 2 4 1 0 u z.1 z.2 + deriv f (u z.1 z.2) *
          weakPartial L T 2 4 0 1 u z.1 z.2 - weakPartial L T 2 4 1 2 u z.1 z.2 = 0) := by rfl

@[simp] theorem isMixedLimitSolution_iff {L T : ℝ} [Fact (0 < L)] {f : ℝ → ℝ}
    {u₀ : AddCircle L → ℝ} {u : ℝ → AddCircle L → ℝ} : IsMixedLimitSolution L T f u₀ u ↔
      HasInitialL2Trace L u u₀ ∧ ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod volume),
        weakPartial L T 2 4 1 0 u z.1 z.2 + deriv f (u z.1 z.2) *
          weakPartial L T 2 4 0 1 u z.1 z.2 - weakPartial L T 2 4 1 2 u z.1 z.2 = 0 := by rfl

/-- Any `C^4` periodic spacetime field solving `∂_t u + f'(u) ∂_x u - ∂_x^2 ∂_t u = 0` classically
on `(0, T) × AddCircle L` with `u 0 = u₀` satisfies `IsMixedLimitSolution`. -/
theorem isMixedLimitSolution_of_classical {L T : ℝ} [Fact (0 < L)] {f : ℝ → ℝ}
    {u₀ : AddCircle L → ℝ} {u : ℝ → AddCircle L → ℝ} (hu : ContDiff ℝ 4 (spacetimeCover u))
    (hu₀ : ∀ x, u 0 x = u₀ x) (hpde : ∀ t ∈ Ioo 0 T, ∀ x : AddCircle L,
      iteratedPeriodicPartial 1 0 u t x + deriv f (u t x) * iteratedPeriodicPartial 0 1 u t x -
        iteratedPeriodicPartial 1 2 u t x = 0) : IsMixedLimitSolution L T f u₀ u := by
  have hm : ((4 : ℕ) : WithTop ℕ∞) ≤ 4 := le_rfl
  refine ⟨(funext hu₀) ▸ hasInitialL2Trace_of_contDiff hu, ?_⟩
  rw [weakPartial_eq_iteratedPeriodicPartial_of_contDiff hu hm (by omega),
      weakPartial_eq_iteratedPeriodicPartial_of_contDiff hu hm (by omega),
      weakPartial_eq_iteratedPeriodicPartial_of_contDiff hu hm (by omega)]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (self_mem_ae_restrict measurableSet_Ioo)]
    with z hz using hpde z.1 hz z.2

/-- Periodic `H^4` solution predicate for the Benjamin-Bona-Mahony equation (`f = burgersFlux`). -/
def IsBBMSolution (L T : ℝ) [Fact (0 < L)] (u₀ : AddCircle L → ℝ) (u : ℝ → AddCircle L → ℝ) :
    Prop := IsMixedLimitSolution L T burgersFlux u₀ u

theorem isBBMSolution_def (L T : ℝ) [Fact (0 < L)] (u₀ : AddCircle L → ℝ)
    (u : ℝ → AddCircle L → ℝ) : IsBBMSolution L T u₀ u =
      IsMixedLimitSolution L T burgersFlux u₀ u := by rfl

@[simp] theorem isBBMSolution_iff {L T : ℝ} [Fact (0 < L)] {u₀ : AddCircle L → ℝ}
    {u : ℝ → AddCircle L → ℝ} : IsBBMSolution L T u₀ u ↔
      IsMixedLimitSolution L T burgersFlux u₀ u := by rfl

/-- Explicit `u ∂_x u` form of `IsBBMSolution`. -/
theorem isBBMSolution_iff_explicit {L T : ℝ} [Fact (0 < L)] {u₀ : AddCircle L → ℝ}
    {u : ℝ → AddCircle L → ℝ} : IsBBMSolution L T u₀ u ↔ HasInitialL2Trace L u u₀ ∧
      ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod volume),
        weakPartial L T 2 4 1 0 u z.1 z.2 + u z.1 z.2 * weakPartial L T 2 4 0 1 u z.1 z.2 -
          weakPartial L T 2 4 1 2 u z.1 z.2 = 0 := by
  simp only [isBBMSolution_iff, isMixedLimitSolution_iff, deriv_burgersFlux]

/-- Under `u ↦ u + 1`, `IsBBMSolution` on `u + 1` is equivalent to `IsMixedLimitSolution` on `u`
with flux `a ↦ a + a^2 / 2` (adding the linear drift `+ ∂_x u`). -/
theorem isBBMSolution_add_one_iff {L T : ℝ} [Fact (0 < L)] {u₀ : AddCircle L → ℝ}
    {u : ℝ → AddCircle L → ℝ} (hu : MemPeriodicWkp L T 2 4 u) :
    IsBBMSolution L T (fun x ↦ u₀ x + 1) (fun t x ↦ u t x + 1) ↔
      IsMixedLimitSolution L T (fun a ↦ a + burgersFlux a) u₀ u := by
  let c1 : ℝ → AddCircle L → ℝ := fun _ _ ↦ 1
  have hc1_smooth : ContDiff ℝ 4 (spacetimeCover c1) :=
    (show spacetimeCover c1 = fun _ ↦ 1 from funext fun _ ↦ by simp [c1]) ▸ contDiff_const
  have hc1_wkp : MemPeriodicWkp L T 2 4 c1 := memPeriodicWkp_of_contDiff hc1_smooth le_rfl
  have hc1_tr : HasInitialL2Trace L c1 (fun _ ↦ 1) := hasInitialL2Trace_of_contDiff hc1_smooth
  have hc1_iter : ∀ α β : ℕ, (α ≠ 0 ∨ β ≠ 0) → iteratedPeriodicPartial α β c1 = 0 := by
    intro α β hne; induction β with
    | zero =>
      rcases α with _ | α
      · exact absurd ⟨rfl, rfl⟩ (not_and_or.2 hne)
      · rw [iteratedPeriodicPartial_succ_zero]; rcases α with _ | α
        · ext s y; simp [c1]
        · rw [show iteratedPeriodicPartial (α + 1) 0 c1 = 0 from by
            clear hne; induction α with
            | zero => ext s y; simp [c1]
            | succ _ ih => rw [iteratedPeriodicPartial_succ_zero, ih]; ext s y; simp]
          ext s y; simp
    | succ β ih =>
      rw [iteratedPeriodicPartial_succ_right]; by_cases h0 : α = 0 ∧ β = 0
      · rcases h0 with ⟨rfl, rfl⟩; ext s y; induction y using QuotientAddGroup.induction_on with
        | H r => simp [periodicSpaceDeriv_coe, spaceCover_def, c1]
      · rw [ih (not_and_or.1 h0)]; ext s y; induction y using QuotientAddGroup.induction_on with
        | H r => simp [periodicSpaceDeriv_coe, spaceCover_def]
  have hc1_zero : ∀ α β : ℕ, α + β ≤ 4 → (α ≠ 0 ∨ β ≠ 0) → weakPartial L T 2 4 α β c1 = 0 :=
    fun α β hle hne ↦ (weakPartial_eq_iteratedPeriodicPartial_of_contDiff hc1_smooth le_rfl
      hle).trans (hc1_iter α β hne)
  have hae10 := weakPartial_add_ae_eq hu hc1_wkp (α := 1) (β := 0) (by omega)
  have hae01 := weakPartial_add_ae_eq hu hc1_wkp (α := 0) (β := 1) (by omega)
  have hae12 := weakPartial_add_ae_eq hu hc1_wkp (α := 1) (β := 2) (by omega)
  rw [hc1_zero 1 0 (by omega) (Or.inl one_ne_zero), add_zero] at hae10
  rw [hc1_zero 0 1 (by omega) (Or.inr one_ne_zero), add_zero] at hae01
  rw [hc1_zero 1 2 (by omega) (Or.inl one_ne_zero), add_zero] at hae12
  have htr_iff : HasInitialL2Trace L (u + c1) (fun x ↦ u₀ x + 1) ↔ HasInitialL2Trace L u u₀ :=
    ⟨fun h ↦ by
      have hs := h.sub hc1_tr
      rwa [add_sub_cancel_right, show ((fun x ↦ u₀ x + 1) - fun _ : AddCircle L ↦ (1 : ℝ)) = u₀
        from funext fun x ↦ add_sub_cancel_right (u₀ x) 1] at hs, fun h ↦ h.add hc1_tr⟩
  have hderiv : ∀ a : ℝ, deriv (fun s ↦ s + burgersFlux s) a = a + 1 := fun a ↦ by
    have hd := ((hasDerivAt_id a).add
      ((contDiff_burgersFlux (n := 1)).differentiable one_ne_zero a).hasDerivAt).deriv
    rw [deriv_burgersFlux, show id + burgersFlux = fun s ↦ s + burgersFlux s from rfl] at hd
    linarith
  simp only [isBBMSolution_iff_explicit, isMixedLimitSolution_iff]
  change (HasInitialL2Trace L (u + c1) (fun x ↦ u₀ x + 1) ∧ _) ↔ _
  rw [htr_iff]; refine and_congr_right fun _ ↦ eventually_congr ?_
  filter_upwards [hae10, hae01, hae12] with z h10 h01 h12
  dsimp [Function.uncurry] at h10 h01 h12
  change weakPartial L T 2 4 1 0 (u + c1) z.1 z.2 + (u z.1 z.2 + 1) *
      weakPartial L T 2 4 0 1 (u + c1) z.1 z.2 - weakPartial L T 2 4 1 2 (u + c1) z.1 z.2 = 0 ↔ _
  rw [h10, h01, h12, hderiv (u z.1 z.2)]

/-! ### Section 2: Hyperbolic relaxation system and classical energy conservation -/

/-- Relaxation energy weights `(1, 1, τ)` for the three-component mixed space-time system. -/
def mixedWeights (τ : ℝ) : Fin 3 → ℝ := ![1, 1, τ]
theorem mixedWeights_def (τ : ℝ) : mixedWeights τ = ![1, 1, τ] := by rfl
@[simp] theorem mixedWeights_zero (τ : ℝ) : mixedWeights τ 0 = 1 := by rfl
@[simp] theorem mixedWeights_one (τ : ℝ) : mixedWeights τ 1 = 1 := by rfl
@[simp] theorem mixedWeights_two (τ : ℝ) : mixedWeights τ 2 = τ := by rfl

/-- Flux vector `(f(q₀) + q₂, τ q₁, τ⁻¹ q₀)` of the mixed hyperbolic relaxation system. -/
def mixedFlux (f : ℝ → ℝ) (τ : ℝ) : Fin 3 → (Fin 3 → ℝ) → ℝ :=
  ![fun q ↦ f (q 0) + q 2, fun q ↦ τ * q 1, fun q ↦ τ⁻¹ * q 0]
theorem mixedFlux_def (f : ℝ → ℝ) (τ : ℝ) :
    mixedFlux f τ = ![fun q ↦ f (q 0) + q 2, fun q ↦ τ * q 1, fun q ↦ τ⁻¹ * q 0] := by rfl
@[simp] theorem mixedFlux_zero (f : ℝ → ℝ) (τ : ℝ) (q : Fin 3 → ℝ) :
    mixedFlux f τ 0 q = f (q 0) + q 2 := by rfl
@[simp] theorem mixedFlux_one (f : ℝ → ℝ) (τ : ℝ) (q : Fin 3 → ℝ) :
    mixedFlux f τ 1 q = τ * q 1 := by rfl
@[simp] theorem mixedFlux_two (f : ℝ → ℝ) (τ : ℝ) (q : Fin 3 → ℝ) :
    mixedFlux f τ 2 q = τ⁻¹ * q 0 := by rfl

/-- Source vector `(0, -q₂, τ⁻¹ q₁)` of the mixed hyperbolic relaxation system. -/
def mixedSource (τ : ℝ) : Fin 3 → (Fin 3 → ℝ) → ℝ :=
  ![fun _ ↦ 0, fun q ↦ -q 2, fun q ↦ τ⁻¹ * q 1]
theorem mixedSource_def (τ : ℝ) :
    mixedSource τ = ![fun _ ↦ 0, fun q ↦ -q 2, fun q ↦ τ⁻¹ * q 1] := by rfl
@[simp] theorem mixedSource_zero (τ : ℝ) (q : Fin 3 → ℝ) : mixedSource τ 0 q = 0 := by rfl
@[simp] theorem mixedSource_one (τ : ℝ) (q : Fin 3 → ℝ) : mixedSource τ 1 q = -q 2 := by rfl
@[simp] theorem mixedSource_two (τ : ℝ) (q : Fin 3 → ℝ) : mixedSource τ 2 q = τ⁻¹ * q 1 := by rfl

/-- Entropy flux `ψ(q) = ψ_f(q₀) + q₀ q₂ + (τ / 2) q₁^2` paired with
`weightedQuadraticEntropy (mixedWeights τ)`. -/
def mixedEntropyFlux (f : ℝ → ℝ) (τ : ℝ) (q : Fin 3 → ℝ) : ℝ :=
  scalarEntropyFlux f (q 0) + q 0 * q 2 + (τ / 2) * (q 1) ^ 2
theorem mixedEntropyFlux_def (f : ℝ → ℝ) (τ : ℝ) (q : Fin 3 → ℝ) :
    mixedEntropyFlux f τ q = scalarEntropyFlux f (q 0) + q 0 * q 2 + (τ / 2) * (q 1) ^ 2 := by rfl

/-- Dafermos periodic weak entropy solution predicate for the mixed hyperbolic relaxation system. -/
def IsMixedEntropySolution (L T : ℝ) [Fact (0 < L)] (f : ℝ → ℝ) (τ : ℝ)
    (qInit : Fin 3 → AddCircle L → ℝ) (q : Fin 3 → ℝ → AddCircle L → ℝ) : Prop :=
  IsPeriodicEntropySolution L T (mixedFlux f τ) (mixedSource τ)
    (weightedQuadraticEntropy (mixedWeights τ)) (mixedEntropyFlux f τ) (fun _ ↦ 0) qInit q

theorem isMixedEntropySolution_def (L T : ℝ) [Fact (0 < L)] (f : ℝ → ℝ) (τ : ℝ)
    (qInit : Fin 3 → AddCircle L → ℝ) (q : Fin 3 → ℝ → AddCircle L → ℝ) :
    IsMixedEntropySolution L T f τ qInit q = IsPeriodicEntropySolution L T (mixedFlux f τ)
      (mixedSource τ) (weightedQuadraticEntropy (mixedWeights τ)) (mixedEntropyFlux f τ)
      (fun _ ↦ 0) qInit q := by rfl

@[simp] theorem isMixedEntropySolution_iff {L T : ℝ} [Fact (0 < L)] {f : ℝ → ℝ} {τ : ℝ}
    {qInit : Fin 3 → AddCircle L → ℝ} {q : Fin 3 → ℝ → AddCircle L → ℝ} :
    IsMixedEntropySolution L T f τ qInit q ↔ IsPeriodicEntropySolution L T (mixedFlux f τ)
      (mixedSource τ) (weightedQuadraticEntropy (mixedWeights τ)) (mixedEntropyFlux f τ)
      (fun _ ↦ 0) qInit q := by rfl

private lemma contDiff_coord (i : Fin 3) : ContDiff ℝ 1 (fun q : Fin 3 → ℝ ↦ q i) :=
  contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i

private theorem contDiff_weightedQuadraticEntropy_mixed (τ : ℝ) :
    ContDiff ℝ 1 (weightedQuadraticEntropy (mixedWeights τ)) := by
  rw [show weightedQuadraticEntropy (mixedWeights τ) = fun q : Fin 3 → ℝ ↦
      (1 / 2 : ℝ) * (q 0) ^ 2 + (1 / 2 : ℝ) * (q 1) ^ 2 + (τ / 2) * (q 2) ^ 2 by
    ext q; simp [weightedQuadraticEntropy_apply, Fin.sum_univ_three]]
  exact ((contDiff_const.mul ((contDiff_coord 0).pow 2)).add
    (contDiff_const.mul ((contDiff_coord 1).pow 2))).add
      (contDiff_const.mul ((contDiff_coord 2).pow 2))

private theorem contDiff_mixedEntropyFlux {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (τ : ℝ) :
    ContDiff ℝ 1 (mixedEntropyFlux f τ) := by
  rw [funext (mixedEntropyFlux_def f τ)]
  exact (((contDiff_one_scalarEntropyFlux hf).comp (contDiff_coord 0)).add
    ((contDiff_coord 0).mul (contDiff_coord 2))).add (contDiff_const.mul ((contDiff_coord 1).pow 2))

private theorem mixed_classical_entropy_conservation_pt {L τ : ℝ} (hτ : 0 < τ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {q : Fin 3 → ℝ → AddCircle L → ℝ}
    (hq_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q j z.1 z.2)) {t : ℝ}
    (hbal : ∀ (j : Fin 3) (x : ℝ), deriv (fun s ↦ q j s (x : AddCircle L)) t +
      deriv (fun y : ℝ ↦ mixedFlux f τ j (fun i ↦ q i t (y : AddCircle L))) x =
        mixedSource τ j (fun i ↦ q i t (x : AddCircle L))) (x : ℝ) :
    deriv (fun s ↦ weightedQuadraticEntropy (mixedWeights τ) (fun i ↦ q i s (x : AddCircle L))) t +
      deriv (fun y : ℝ ↦ mixedEntropyFlux f τ (fun i ↦ q i t (y : AddCircle L))) x = 0 := by
  have hd_t : ∀ j, DifferentiableAt ℝ (fun s ↦ q j s (x : AddCircle L)) t := fun j ↦
    ((hq_c1 j).comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero t
  have hd_x : ∀ j, DifferentiableAt ℝ (fun y : ℝ ↦ q j t (y : AddCircle L)) x := fun j ↦
    ((hq_c1 j).comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero x
  have hdt_eta : HasDerivAt (fun s ↦ weightedQuadraticEntropy (mixedWeights τ)
      (fun i ↦ q i s (x : AddCircle L))) (q 0 t x * deriv (fun s ↦ q 0 s (x : AddCircle L)) t +
        q 1 t x * deriv (fun s ↦ q 1 s (x : AddCircle L)) t +
        τ * q 2 t x * deriv (fun s ↦ q 2 s (x : AddCircle L)) t) t := by
    rw [show (fun s ↦ weightedQuadraticEntropy (mixedWeights τ)
        (fun i ↦ q i s (x : AddCircle L))) = fun s ↦ (1 / 2 : ℝ) * (q 0 s x) ^ 2 +
        (1 / 2 : ℝ) * (q 1 s x) ^ 2 + (τ / 2) * (q 2 s x) ^ 2 by
      ext s; simp [weightedQuadraticEntropy_apply, Fin.sum_univ_three]]
    exact (((((hd_t 0).hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)).add
      (((hd_t 1).hasDerivAt.pow 2).const_mul (1 / 2 : ℝ))).add
      (((hd_t 2).hasDerivAt.pow 2).const_mul (τ / 2))).congr_deriv (by ring)
  have hdx_psi : HasDerivAt
      (fun y : ℝ ↦ mixedEntropyFlux f τ (fun i ↦ q i t (y : AddCircle L)))
      ((q 0 t x * deriv f (q 0 t x)) * deriv (fun y : ℝ ↦ q 0 t (y : AddCircle L)) x +
        (deriv (fun y : ℝ ↦ q 0 t (y : AddCircle L)) x * q 2 t x +
          q 0 t x * deriv (fun y : ℝ ↦ q 2 t (y : AddCircle L)) x) +
        τ * q 1 t x * deriv (fun y : ℝ ↦ q 1 t (y : AddCircle L)) x) x :=
    ((((hasDerivAt_scalarEntropyFlux hf (q 0 t x)).comp x (hd_x 0).hasDerivAt).add
      ((hd_x 0).hasDerivAt.mul (hd_x 2).hasDerivAt)).add
      (((hd_x 1).hasDerivAt.pow 2).const_mul (τ / 2))).congr_deriv (by ring)
  have hd0 : HasDerivAt (fun y : ℝ ↦ mixedFlux f τ 0 (fun i ↦ q i t (y : AddCircle L)))
      (deriv f (q 0 t x) * deriv (fun y : ℝ ↦ q 0 t (y : AddCircle L)) x +
        deriv (fun y : ℝ ↦ q 2 t (y : AddCircle L)) x) x :=
    ((hf.differentiable one_ne_zero (q 0 t x)).hasDerivAt.comp x (hd_x 0).hasDerivAt).add
      (hd_x 2).hasDerivAt
  have hb0 := hbal 0 x; rw [hd0.deriv, mixedSource_zero] at hb0
  have hd1 : HasDerivAt (fun y : ℝ ↦ mixedFlux f τ 1 (fun i ↦ q i t (y : AddCircle L)))
      (τ * deriv (fun y : ℝ ↦ q 1 t (y : AddCircle L)) x) x := (hd_x 1).hasDerivAt.const_mul τ
  have hb1 := hbal 1 x; rw [hd1.deriv, mixedSource_one] at hb1
  have hd2 : HasDerivAt (fun y : ℝ ↦ mixedFlux f τ 2 (fun i ↦ q i t (y : AddCircle L)))
      (τ⁻¹ * deriv (fun y : ℝ ↦ q 0 t (y : AddCircle L)) x) x := (hd_x 0).hasDerivAt.const_mul τ⁻¹
  have hb2 := hbal 2 x; rw [hd2.deriv, mixedSource_two] at hb2
  have h2_mul : τ * deriv (fun s ↦ q 2 s (x : AddCircle L)) t =
      -deriv (fun y : ℝ ↦ q 0 t (y : AddCircle L)) x + q 1 t x := by
    have h := congrArg (τ * ·) hb2; field_simp [hτ.ne'] at h; linarith
  rw [hdt_eta.deriv, hdx_psi.deriv,
    show deriv (fun s ↦ q 0 s (x : AddCircle L)) t = -(deriv f (q 0 t x) *
      deriv (fun y : ℝ ↦ q 0 t (y : AddCircle L)) x +
      deriv (fun y : ℝ ↦ q 2 t (y : AddCircle L)) x) by linarith,
    show deriv (fun s ↦ q 1 s (x : AddCircle L)) t =
      -(τ * deriv (fun y : ℝ ↦ q 1 t (y : AddCircle L)) x) - q 2 t x by linarith,
    show τ * q 2 t x * deriv (fun s ↦ q 2 s (x : AddCircle L)) t =
      q 2 t x * (τ * deriv (fun s ↦ q 2 s (x : AddCircle L)) t) by ring, h2_mul]
  ring

/-- Classical spatial energy conservation `d/dt ∫_Ω η(q(t, x)) dx = 0` for `C^1` periodic solutions
of the hyperbolic relaxation system (`τ > 0`, `f ∈ C^1(ℝ)`). -/
theorem hasDerivAt_mixedEnergy_of_classical {L τ t : ℝ} [Fact (0 < L)] (hτ : 0 < τ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {q : Fin 3 → ℝ → AddCircle L → ℝ}
    (hq_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q j z.1 z.2))
    (hbal : ∀ (j : Fin 3) (x : ℝ), deriv (fun s ↦ q j s (x : AddCircle L)) t +
      deriv (fun y : ℝ ↦ mixedFlux f τ j (fun i ↦ q i t (y : AddCircle L))) x =
        mixedSource τ j (fun i ↦ q i t (x : AddCircle L))) :
    HasDerivAt
      (fun s ↦ ∫ x : AddCircle L, weightedQuadraticEntropy (mixedWeights τ) (fun i ↦ q i s x))
      0 t := by
  let F : ℝ → AddCircle L → ℝ := fun s x ↦
    weightedQuadraticEntropy (mixedWeights τ) (fun i ↦ q i s x)
  let F' : ℝ → AddCircle L → ℝ := fun s x ↦ deriv (fun r ↦ F r x) s
  have hQ_c1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ fun i : Fin 3 ↦ q i z.1 z.2) := contDiff_pi.2 hq_c1
  have hF_c1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ F z.1 z.2) :=
    (contDiff_weightedQuadraticEntropy_mixed τ).comp hQ_c1
  have hF_cont : Continuous (fun z : ℝ × AddCircle L ↦ F z.1 z.2) :=
    continuous_uncurry_lift hF_c1.continuous
  have hF'_cont : Continuous (fun z : ℝ × AddCircle L ↦ F' z.1 z.2) := by
    refine continuous_uncurry_lift ?_
    rw [show (fun z : ℝ × ℝ ↦ F' z.1 (z.2 : AddCircle L)) =
        fun z : ℝ × ℝ ↦ fderiv ℝ (fun w : ℝ × ℝ ↦ F w.1 w.2) z (1, 0) from funext fun ⟨s, y⟩ ↦ by
      have hfF : HasFDerivAt (fun z : ℝ × ℝ ↦ F z.1 z.2)
          (fderiv ℝ (fun z : ℝ × ℝ ↦ F z.1 z.2) (s, y)) (s, y) :=
        (hF_c1.differentiable one_ne_zero (s, y)).hasFDerivAt
      exact (hfF.comp_hasDerivAt s
        (HasDerivAt.prodMk (hasDerivAt_id' s) (hasDerivAt_const s y))).deriv]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
      (hF_c1.continuous_fderiv one_ne_zero)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_univ (X := AddCircle L)))
    |>.exists_bound_of_continuousOn (s := Icc (t - 1) (t + 1) ×ˢ univ) hF'_cont.continuousOn
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (AddCircle L))) (F := F) (F' := F') (x₀ := t)
    (s := Icc (t - 1) (t + 1)) (bound := fun _ ↦ C) (Icc_mem_nhds (by linarith) (by linarith))
    (.of_forall fun s ↦ (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (.of_forall fun x s hs ↦ hC (s, x) ⟨hs, mem_univ x⟩) (integrable_const C)
    (.of_forall fun x s _ ↦ by
      induction x using QuotientAddGroup.induction_on with
      | H y =>
        exact ((hF_c1.comp (contDiff_id.prodMk contDiff_const)).differentiable
          one_ne_zero s).hasDerivAt)).2
  let ψt : AddCircle L → ℝ := fun x ↦ mixedEntropyFlux f τ (fun i ↦ q i t x)
  have hψt_c1 : ContDiff ℝ 1 (spaceCover ψt) := by
    rw [spaceCover_def]
    exact ((contDiff_mixedEntropyFlux hf τ).comp hQ_c1).comp (contDiff_const.prodMk contDiff_id)
  have hpt : ∀ x : AddCircle L, F' t x = -periodicSpaceDeriv ψt x := fun x ↦ by
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      rw [periodicSpaceDeriv_coe, spaceCover_def]
      linarith [mixed_classical_entropy_conservation_pt hτ hf hq_c1 hbal y]
  have hint0 : ∫ x : AddCircle L, F' t x = 0 := by
    rw [integral_congr_ae (.of_forall hpt), integral_neg,
      integral_periodicSpaceDeriv_eq_zero hψt_c1, neg_zero]
  exact hint0 ▸ hd_int

/-- Every `C^1` classical periodic solution of the mixed hyperbolic relaxation system (`τ > 0`,
`f ∈ C^1(ℝ)`) satisfies `IsMixedEntropySolution`. -/
theorem isMixedEntropySolution_of_classical {L T τ : ℝ} [Fact (0 < L)] (hT : 0 < T) (hτ : 0 < τ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {qInit : Fin 3 → AddCircle L → ℝ}
    {q : Fin 3 → ℝ → AddCircle L → ℝ}
    (hq_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q j z.1 z.2))
    (hq_init : ∀ (j : Fin 3) (x : AddCircle L), q j 0 x = qInit j x)
    (hbal : ∀ (j : Fin 3), ∀ t ∈ Icc 0 T, ∀ x : ℝ, deriv (fun s ↦ q j s (x : AddCircle L)) t +
      deriv (fun y : ℝ ↦ mixedFlux f τ j (fun i ↦ q i t (y : AddCircle L))) x =
        mixedSource τ j (fun i ↦ q i t (x : AddCircle L))) :
    IsMixedEntropySolution L T f τ qInit q := by
  refine isPeriodicEntropySolution_of_classical hT hq_c1 ?_ ?_
    (contDiff_weightedQuadraticEntropy_mixed τ) (contDiff_mixedEntropyFlux hf τ)
    continuous_const hq_init hbal fun t ht x ↦
      (mixed_classical_entropy_conservation_pt hτ hf hq_c1 (fun j y ↦ hbal j t ht y) x).le
  · intro j; fin_cases j
    · exact (hf.comp (contDiff_coord 0)).add (contDiff_coord 2)
    · exact contDiff_const.mul (contDiff_coord 1)
    · exact contDiff_const.mul (contDiff_coord 0)
  · intro j; fin_cases j
    · exact continuous_const
    · exact (continuous_apply 2).neg
    · exact continuous_const.mul (continuous_apply 1)

/-! ### Section 3: Flux Jacobian hyperbolicity and printed-eigenvalue counterexample -/

/-- The `3 × 3` flux Jacobian matrix of `mixedFlux f τ` evaluated at `a = f'(q₀)`. -/
def mixedFluxJacobian (a τ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![a, 0, 1], ![0, τ, 0], ![τ⁻¹, 0, 0]]
theorem mixedFluxJacobian_def (a τ : ℝ) :
    mixedFluxJacobian a τ = Matrix.of ![![a, 0, 1], ![0, τ, 0], ![τ⁻¹, 0, 0]] := by rfl

/-- Coordinatewise `HasDerivAt` of `mixedFlux f τ` equals `mixedFluxJacobian (deriv f (q 0)) τ`. -/
theorem hasDerivAt_mixedFlux_eq_mixedFluxJacobian {f : ℝ → ℝ} (q : Fin 3 → ℝ)
    (hf : DifferentiableAt ℝ f (q 0)) (τ : ℝ) (i j : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ mixedFlux f τ i (Function.update q j s))
      (mixedFluxJacobian (deriv f (q 0)) τ i j) (q j) := by
  fin_cases i <;> fin_cases j
  · simpa [mixedFluxJacobian, Function.update] using hf.hasDerivAt.add_const (q 2)
  · simpa [mixedFluxJacobian, Function.update] using hasDerivAt_const (q 1) (f (q 0) + q 2)
  · simpa [mixedFluxJacobian, Function.update] using (hasDerivAt_id (q 2)).const_add (f (q 0))
  · simpa [mixedFluxJacobian, Function.update] using hasDerivAt_const (q 0) (τ * q 1)
  · simpa [mixedFluxJacobian, Function.update] using (hasDerivAt_id (q 1)).const_mul τ
  · simpa [mixedFluxJacobian, Function.update] using hasDerivAt_const (q 2) (τ * q 1)
  · simpa [mixedFluxJacobian, Function.update] using (hasDerivAt_id (q 0)).const_mul τ⁻¹
  · simpa [mixedFluxJacobian, Function.update] using hasDerivAt_const (q 1) (τ⁻¹ * q 0)
  · simpa [mixedFluxJacobian, Function.update] using hasDerivAt_const (q 2) (τ⁻¹ * q 0)

/-- Exact real eigenvalues `(τ, (a - √(a^2 + 4 / τ)) / 2, (a + √(a^2 + 4 / τ)) / 2)` of
`mixedFluxJacobian a τ`. -/
def mixedEigenval (a τ : ℝ) : Fin 3 → ℝ :=
  ![τ, (a - Real.sqrt (a ^ 2 + 4 / τ)) / 2, (a + Real.sqrt (a ^ 2 + 4 / τ)) / 2]
theorem mixedEigenval_def (a τ : ℝ) : mixedEigenval a τ =
    ![τ, (a - Real.sqrt (a ^ 2 + 4 / τ)) / 2, (a + Real.sqrt (a ^ 2 + 4 / τ)) / 2] := by rfl
@[simp] theorem mixedEigenval_zero (a τ : ℝ) : mixedEigenval a τ 0 = τ := by rfl
@[simp] theorem mixedEigenval_one (a τ : ℝ) :
    mixedEigenval a τ 1 = (a - Real.sqrt (a ^ 2 + 4 / τ)) / 2 := by rfl
@[simp] theorem mixedEigenval_two (a τ : ℝ) :
    mixedEigenval a τ 2 = (a + Real.sqrt (a ^ 2 + 4 / τ)) / 2 := by rfl

/-- Right eigenvectors of `mixedFluxJacobian a τ` associated with `mixedEigenval a τ`. -/
def mixedEigenvec (a τ : ℝ) : Fin 3 → (Fin 3 → ℝ) :=
  ![![0, 1, 0], ![τ * mixedEigenval a τ 1, 0, 1], ![τ * mixedEigenval a τ 2, 0, 1]]
theorem mixedEigenvec_def (a τ : ℝ) : mixedEigenvec a τ =
    ![![0, 1, 0], ![τ * mixedEigenval a τ 1, 0, 1], ![τ * mixedEigenval a τ 2, 0, 1]] := by rfl

/-- For every `a : ℝ` and `τ > 0`, `mixedEigenvec a τ k` is an eigenvector of
`mixedFluxJacobian a τ` with real eigenvalue `mixedEigenval a τ k`. -/
theorem mixedFluxJacobian_mulVec_mixedEigenvec (a : ℝ) {τ : ℝ} (hτ : 0 < τ) (k : Fin 3) :
    (mixedFluxJacobian a τ).mulVec (mixedEigenvec a τ k) =
      mixedEigenval a τ k • mixedEigenvec a τ k := by
  have hsq : Real.sqrt (a ^ 2 + 4 / τ) ^ 2 = a ^ 2 + 4 / τ := Real.sq_sqrt (by positivity)
  have h1 : a * (τ * mixedEigenval a τ 1) + 1 =
      mixedEigenval a τ 1 * (τ * mixedEigenval a τ 1) := by
    simp only [mixedEigenval_one]; generalize hr_def : Real.sqrt (a ^ 2 + 4 / τ) = r at hsq ⊢
    have hr : τ * r ^ 2 = a ^ 2 * τ + 4 := by rw [hsq]; field_simp [hτ.ne']
    field_simp [hτ.ne']; ring_nf; linarith [hr]
  have h2 : a * (τ * mixedEigenval a τ 2) + 1 =
      mixedEigenval a τ 2 * (τ * mixedEigenval a τ 2) := by
    simp only [mixedEigenval_two]; generalize hr_def : Real.sqrt (a ^ 2 + 4 / τ) = r at hsq ⊢
    have hr : τ * r ^ 2 = a ^ 2 * τ + 4 := by rw [hsq]; field_simp [hτ.ne']
    field_simp [hτ.ne']; ring_nf; linarith [hr]
  have hi1 : τ⁻¹ * (τ * mixedEigenval a τ 1) = mixedEigenval a τ 1 :=
    inv_mul_cancel_left₀ hτ.ne' _
  have hi2 : τ⁻¹ * (τ * mixedEigenval a τ 2) = mixedEigenval a τ 2 :=
    inv_mul_cancel_left₀ hτ.ne' _
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp [mixedFluxJacobian, mixedEigenvec, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      -mixedEigenval_one, -mixedEigenval_two, h1, h2, hi1, hi2]

/-- For every `a : ℝ` and `τ > 0`, `mixedEigenvec a τ` is linearly independent over `ℝ` (even when
`τ` coincides with `mixedEigenval a τ 2`), establishing global hyperbolicity. -/
theorem linearIndependent_mixedEigenvec (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    LinearIndependent ℝ (mixedEigenvec a τ) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hc0 : c 0 = 0 := by simpa [mixedEigenvec, Fin.sum_univ_three] using congrFun hc 1
  have hc12 : c 1 + c 2 = 0 := by simpa [mixedEigenvec, Fin.sum_univ_three, hc0] using congrFun hc 2
  have hc_top : c 1 * (τ * mixedEigenval a τ 1) + c 2 * (τ * mixedEigenval a τ 2) = 0 := by
    simpa [mixedEigenvec, Fin.sum_univ_three, hc0] using congrFun hc 0
  have hpos : 0 < Real.sqrt (a ^ 2 + 4 / τ) := Real.sqrt_pos.2 (by positivity)
  have hdiff : mixedEigenval a τ 2 - mixedEigenval a τ 1 = Real.sqrt (a ^ 2 + 4 / τ) := by
    simp only [mixedEigenval_one, mixedEigenval_two]; ring
  have hc2 : c 2 = -c 1 := by linarith
  have hprod : τ * (mixedEigenval a τ 2 - mixedEigenval a τ 1) * c 1 = 0 := by
    rw [hc2] at hc_top; linarith
  rw [hdiff] at hprod
  have hc1 : c 1 = 0 := (mul_eq_zero.1 hprod).resolve_left (mul_pos hτ hpos).ne'
  intro k; fin_cases k <;> simp [hc0, hc1, hc2]

/-- Characteristic polynomial factorization of `mixedFluxJacobian a τ` for `τ > 0`. -/
theorem det_mixedFluxJacobian_sub_smul (a μ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (mixedFluxJacobian a τ - μ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det =
      (τ - μ) * (μ - mixedEigenval a τ 1) * (μ - mixedEigenval a τ 2) := by
  have hsq : Real.sqrt (a ^ 2 + 4 / τ) ^ 2 = a ^ 2 + 4 / τ := Real.sq_sqrt (by positivity)
  have hquad : (μ - mixedEigenval a τ 1) * (μ - mixedEigenval a τ 2) = μ ^ 2 - a * μ - τ⁻¹ := by
    simp only [mixedEigenval_one, mixedEigenval_two]
    generalize hr_def : Real.sqrt (a ^ 2 + 4 / τ) = r at hsq ⊢
    have hr : τ * r ^ 2 = a ^ 2 * τ + 4 := by rw [hsq]; field_simp [hτ.ne']
    field_simp [hτ.ne']; ring_nf; linarith [hr]
  rw [mul_assoc, hquad, Matrix.det_fin_three]
  suffices -((a - μ) * (τ - μ) * μ) - (τ - μ) * τ⁻¹ = (τ - μ) * (μ ^ 2 - a * μ - τ⁻¹) by
    simpa [mixedFluxJacobian] using this
  ring

/-- Counterexample refuting `(1 / 2) * f'(q₀) + √((f'(q₀)) ^ 2 + 4 τ⁻¹)` (line 318 of
`arXiv:2508.04112v2`) on `burgersFlux` at `τ = 1` and `q₀ = 0` (`a = 0`): the formula evaluates to
`2`, which is not an eigenvalue of `mixedFluxJacobian 0 1` (`det = -3 ≠ 0`). -/
theorem not_eigenvalue_printed_mixed_formula :
    deriv burgersFlux 0 = 0 ∧ (1 / 2 : ℝ) * 0 + Real.sqrt (0 ^ 2 + 4 * (1 : ℝ)⁻¹) = 2 ∧
    (mixedFluxJacobian 0 1 - (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = -3 ∧
    (∀ v : Fin 3 → ℝ, v ≠ 0 → (mixedFluxJacobian 0 1).mulVec v ≠ (2 : ℝ) • v) := by
  have hsqrt4 : Real.sqrt ((0 : ℝ) ^ 2 + 4 * (1 : ℝ)⁻¹) = 2 := by
    rw [show (0 : ℝ) ^ 2 + 4 * (1 : ℝ)⁻¹ = (2 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hdet : (mixedFluxJacobian 0 1 - (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = -3 := by
    rw [det_mixedFluxJacobian_sub_smul 0 2 one_pos]
    simp only [mixedEigenval_one, mixedEigenval_two]
    rw [show Real.sqrt ((0 : ℝ) ^ 2 + 4 / 1) = 2 by
      rw [show (0 : ℝ) ^ 2 + 4 / 1 = (2 : ℝ) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨deriv_burgersFlux 0, by linarith, hdet, fun v hv heig ↦ hv ?_⟩
  exact Matrix.eq_zero_of_mulVec_eq_zero (by linarith [hdet])
    (by rw [Matrix.sub_mulVec, heig, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self])

/-! ### Section 4: Perturbed approximate state `qBar` and residual PDE relations -/

/-- Perturbed approximate relaxation state `qBar = (u, ∂_x u - τ ∂_{ttx} u, -∂_{tx} u)`. -/
def mixedApproxState (L T : ℝ) [Fact (0 < L)] (u : ℝ → AddCircle L → ℝ) (τ : ℝ) :
    Fin 3 → ℝ → AddCircle L → ℝ :=
  ![u, fun t x ↦ weakPartial L T 2 4 0 1 u t x - τ * weakPartial L T 2 4 2 1 u t x,
    fun t x ↦ -weakPartial L T 2 4 1 1 u t x]

theorem mixedApproxState_def (L T : ℝ) [Fact (0 < L)] (u : ℝ → AddCircle L → ℝ) (τ : ℝ) :
    mixedApproxState L T u τ =
      ![u, fun t x ↦ weakPartial L T 2 4 0 1 u t x - τ * weakPartial L T 2 4 2 1 u t x,
        fun t x ↦ -weakPartial L T 2 4 1 1 u t x] := by rfl
@[simp] theorem mixedApproxState_zero (L T : ℝ) [Fact (0 < L)] (u : ℝ → AddCircle L → ℝ) (τ : ℝ) :
    mixedApproxState L T u τ 0 = u := by rfl
@[simp] theorem mixedApproxState_one (L T : ℝ) [Fact (0 < L)] (u : ℝ → AddCircle L → ℝ) (τ : ℝ)
    (t : ℝ) (x : AddCircle L) : mixedApproxState L T u τ 1 t x =
      weakPartial L T 2 4 0 1 u t x - τ * weakPartial L T 2 4 2 1 u t x := by rfl
@[simp] theorem mixedApproxState_two (L T : ℝ) [Fact (0 < L)] (u : ℝ → AddCircle L → ℝ) (τ : ℝ)
    (t : ℝ) (x : AddCircle L) : mixedApproxState L T u τ 2 t x =
      -weakPartial L T 2 4 1 1 u t x := by rfl

/-- Residual `-∂_{tttx} u + ∂_{xx} u - τ ∂_{ttxx} u` in the second component of
`mixedApproxState`. -/
def mixedResidual (L T : ℝ) [Fact (0 < L)] (u : ℝ → AddCircle L → ℝ) (τ : ℝ) (t : ℝ)
    (x : AddCircle L) : ℝ :=
  -weakPartial L T 2 4 3 1 u t x + weakPartial L T 2 4 0 2 u t x -
    τ * weakPartial L T 2 4 2 2 u t x

theorem mixedResidual_def (L T : ℝ) [Fact (0 < L)] (u : ℝ → AddCircle L → ℝ) (τ : ℝ) (t : ℝ)
    (x : AddCircle L) : mixedResidual L T u τ t x = -weakPartial L T 2 4 3 1 u t x +
      weakPartial L T 2 4 0 2 u t x - τ * weakPartial L T 2 4 2 2 u t x := by rfl

/-- Bounded smooth-approximable test-field regularity of `mixedApproxState L T u τ 0 = u`. -/
theorem isBoundedSmoothApproxTestField_mixedApproxState_zero {L T : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ} (hu : MemPeriodicWkp L T 2 4 u)
    (hux_bdd : MemLp (Function.uncurry (weakPartial L T 2 4 0 1 u)) ⊤
      ((volume.restrict (Ioo 0 T)).prod volume)) (htr : HasInitialL2Trace L u u₀) (τ : ℝ) :
    IsBoundedSmoothApproxTestField L T (mixedApproxState L T u τ 0)
      (weakPartial L T 2 4 1 0 u) (weakPartial L T 2 4 0 1 u) u₀ := by
  simpa using isBoundedSmoothApproxTestField_of_weakDeriv hT
    (by simpa using hu.memLp_top_weakPartial_of_four hT (α := 0) (β := 0) (by omega))
    (hu.memLp_top_weakPartial_of_four hT (by omega)) hux_bdd
    (by simpa using hu.hasPeriodicWeakTimeDeriv_weakPartial (α := 0) (β := 0) (by omega))
    (by simpa using hu.hasPeriodicWeakSpaceDeriv_weakPartial (α := 0) (β := 0) (by omega)) htr

/-- Smooth-approximable test-field regularity of `mixedApproxState L T u τ 1`. -/
theorem isSmoothApproxTestField_mixedApproxState_one {L T : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ} (hu : MemPeriodicWkp L T 2 4 u)
    (hu₀ : MemPeriodicSpaceWkp L 2 4 u₀) (htr : HasInitialL2Trace L u u₀) (τ : ℝ) :
    IsSmoothApproxTestField L T (mixedApproxState L T u τ 1)
      (fun t x ↦ weakPartial L T 2 4 1 1 u t x - τ * weakPartial L T 2 4 3 1 u t x)
      (fun t x ↦ weakPartial L T 2 4 0 2 u t x - τ * weakPartial L T 2 4 2 2 u t x)
      (fun x ↦ spaceWeakDeriv 1 u₀ x - τ * weakPartialTrace L T 2 4 2 1 u x) :=
  isSmoothApproxTestField_of_weakDeriv hT
    ((hu.memLp_two_weakPartial le_rfl (by omega)).sub
      ((hu.memLp_two_weakPartial le_rfl (by omega)).const_mul τ))
    ((hu.memLp_two_weakPartial le_rfl (by omega)).sub
      ((hu.memLp_two_weakPartial le_rfl (by omega)).const_mul τ))
    ((hu.memLp_two_weakPartial le_rfl (by omega)).sub
      ((hu.memLp_two_weakPartial le_rfl (by omega)).const_mul τ))
    ((hu.hasPeriodicWeakTimeDeriv_weakPartial (by omega)).sub
      ((hu.hasPeriodicWeakTimeDeriv_weakPartial (by omega)).const_smul τ))
    ((hu.hasPeriodicWeakSpaceDeriv_weakPartial (by omega)).sub
      ((hu.hasPeriodicWeakSpaceDeriv_weakPartial (by omega)).const_smul τ))
    ((hu.hasInitialL2Trace_weakPartial_zero hu₀ htr hT le_rfl (by omega) (by omega)).sub
      ((hu.hasInitialL2Trace_weakPartial hT le_rfl (by omega) (by simp)).const_smul τ))

/-- Smooth-approximable test-field regularity of `mixedApproxState L T u τ 2`. -/
theorem isSmoothApproxTestField_mixedApproxState_two {L T : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {u : ℝ → AddCircle L → ℝ} (hu : MemPeriodicWkp L T 2 4 u) (τ : ℝ) :
    IsSmoothApproxTestField L T (mixedApproxState L T u τ 2)
      (fun t x ↦ -weakPartial L T 2 4 2 1 u t x) (fun t x ↦ -weakPartial L T 2 4 1 2 u t x)
      (-weakPartialTrace L T 2 4 1 1 u) :=
  isSmoothApproxTestField_of_weakDeriv hT
    (hu.memLp_two_weakPartial le_rfl (by omega)).neg
    (hu.memLp_two_weakPartial le_rfl (by omega)).neg
    (hu.memLp_two_weakPartial le_rfl (by omega)).neg
    (hu.hasPeriodicWeakTimeDeriv_weakPartial (by omega)).neg
    (hu.hasPeriodicWeakSpaceDeriv_weakPartial (by omega)).neg
    (hu.hasInitialL2Trace_weakPartial hT le_rfl (by omega) (by simp)).neg

/-- Perturbed balance-law relations satisfied by `mixedApproxState L T u τ` and `mixedResidual`:
only the second equation carries a residual `+ τ * mixedResidual`, while the first and third hold
with zero residual. -/
theorem mixedApproxState_pde_relations {L T : ℝ} [Fact (0 < L)] {f : ℝ → ℝ}
    {u₀ : AddCircle L → ℝ} {u : ℝ → AddCircle L → ℝ} (hsol : IsMixedLimitSolution L T f u₀ u)
    (τ : ℝ) :
    (∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod volume),
      weakPartial L T 2 4 1 0 u z.1 z.2 +
        deriv f (mixedApproxState L T u τ 0 z.1 z.2) * weakPartial L T 2 4 0 1 u z.1 z.2 +
        (-weakPartial L T 2 4 1 2 u z.1 z.2) = 0) ∧
    (∀ t x, (weakPartial L T 2 4 1 1 u t x - τ * weakPartial L T 2 4 3 1 u t x) +
      τ * (weakPartial L T 2 4 0 2 u t x - τ * weakPartial L T 2 4 2 2 u t x) =
      -mixedApproxState L T u τ 2 t x + τ * mixedResidual L T u τ t x) ∧
    (∀ t x, τ * (-weakPartial L T 2 4 2 1 u t x) + weakPartial L T 2 4 0 1 u t x =
      mixedApproxState L T u τ 1 t x) :=
  ⟨hsol.2.mono fun _ hz ↦ by simp only [mixedApproxState_zero]; linarith,
    fun _ _ ↦ by simp only [mixedApproxState_two, mixedResidual_def]; ring,
    fun _ _ ↦ by simp only [mixedApproxState_one]; ring⟩

/-- Componentwise `MemLinfL2` bounds for `mixedApproxState L T u τ` when `u ∈ H^4`. -/
theorem memLinfL2_mixedApproxState {L T : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {u : ℝ → AddCircle L → ℝ} (hu : MemPeriodicWkp L T 2 4 u) (τ : ℝ) (j : Fin 3) :
    MemLinfL2 T (mixedApproxState L T u τ j) := by
  fin_cases j
  · exact memLinfL2_of_hasPeriodicWeakTimeDeriv (vt := weakPartial L T 2 4 1 0 u) hT
      (by simpa using hu.memLp_two_weakPartial le_rfl (α := 0) (β := 0) (by omega))
      (hu.memLp_two_weakPartial le_rfl (by omega))
      (by simpa using hu.hasPeriodicWeakTimeDeriv_weakPartial (α := 0) (β := 0) (by omega))
  · exact memLinfL2_of_hasPeriodicWeakTimeDeriv
      (vt := fun t x ↦ weakPartial L T 2 4 1 1 u t x - τ * weakPartial L T 2 4 3 1 u t x) hT
      ((hu.memLp_two_weakPartial le_rfl (by omega)).sub
        ((hu.memLp_two_weakPartial le_rfl (by omega)).const_mul τ))
      ((hu.memLp_two_weakPartial le_rfl (by omega)).sub
        ((hu.memLp_two_weakPartial le_rfl (by omega)).const_mul τ))
      ((hu.hasPeriodicWeakTimeDeriv_weakPartial (by omega)).sub
        ((hu.hasPeriodicWeakTimeDeriv_weakPartial (by omega)).const_smul τ))
  · exact memLinfL2_of_hasPeriodicWeakTimeDeriv (vt := fun t x ↦ -weakPartial L T 2 4 2 1 u t x) hT
      (hu.memLp_two_weakPartial le_rfl (by omega)).neg
      (hu.memLp_two_weakPartial le_rfl (by omega)).neg
      (hu.hasPeriodicWeakTimeDeriv_weakPartial (by omega)).neg

/-- Counterexample on `burgersFlux` (`f(a) = a^2 / 2 ∈ C^2(ℝ)`) confirming that the typographical
right-hand side `C |q₀ - q₀|^2 = 0` (Remark 3.4, line 1307 of `arXiv:2508.04112v2`) fails on
`[-1, 1]`, whereas `C |q₀ - qBar₀|^2` holds with `C = 1 / 2`. -/
theorem not_remark_printed_zero_rhs_burgersFlux :
    (¬ ∃ C > 0, ∀ q₀ ∈ Icc (-1 : ℝ) 1, ∀ qBar₀ ∈ Icc (-1 : ℝ) 1,
      |burgersFlux q₀ - burgersFlux qBar₀ - deriv burgersFlux qBar₀ * (q₀ - qBar₀)| ≤
        C * |q₀ - q₀| ^ 2) ∧
    (∀ q₀ qBar₀ : ℝ,
      |burgersFlux q₀ - burgersFlux qBar₀ - deriv burgersFlux qBar₀ * (q₀ - qBar₀)| =
        (1 / 2 : ℝ) * |q₀ - qBar₀| ^ 2) := by
  refine ⟨?_, fun q₀ qBar₀ ↦ ?_⟩
  · rintro ⟨C, _, hC⟩
    have h10 := hC 1 ⟨by norm_num, by norm_num⟩ 0 ⟨by norm_num, by norm_num⟩
    rw [burgersFlux_taylor_sub, sub_self, abs_zero] at h10; norm_num at h10
  · rw [burgersFlux_taylor_sub, sq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) zero_le_two)]; ring

end Papers.arxiv_2508_04112
end
