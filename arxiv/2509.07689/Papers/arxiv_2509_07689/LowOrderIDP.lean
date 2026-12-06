module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paul Moujaes, Dmitri Kuzmin, and Christian Bäumer, "Realizability-preserving monolithic convex
limiting in continuous Galerkin discretizations of the M1 model of radiative transfer",
arXiv:2509.07689v1, https://arxiv.org/abs/2509.07689. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Papers.arxiv_2509_07689.Model
public import Papers.arxiv_2509_07689.FEMSpace

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Low-Order Invariant-Domain-Preserving (IDP) Discretization of the $M_1$ Model

This module formalizes Section 3 (lines 348–658) of `arXiv:2509.07689v1`, proving
that the lumped continuous Galerkin (CG) low-order scheme with graph viscosity $\lambda_{\max} = 1$
and implicit reactive terms preserves the convex realizable cone `realizableSet d` ($\mathcal{R}_1$)
under the CFL-like step-size restriction Eq. (25).

## Main declarations

- **Lax–Friedrichs numerical flux & boundary bar states**:
  `Papers.arxiv_2509_07689.m1LaxFriedrichsFlux`,
  `Papers.arxiv_2509_07689.boundaryBarState`,
  `Papers.arxiv_2509_07689.boundaryBarState_mem_realizableSet`.
- **Low-order bar states & Lemma 1 / Theorem 1**:
  `Papers.arxiv_2509_07689.lowOrderBarState`,
  `Papers.arxiv_2509_07689.auxPlusState`,
  `Papers.arxiv_2509_07689.auxMinusState`,
  `Papers.arxiv_2509_07689.lowOrderBarState_eq_midpoint_aux`,
  `Papers.arxiv_2509_07689.auxPlusState_mem_realizableSet_of_dim_le_three`,
  `Papers.arxiv_2509_07689.auxMinusState_mem_realizableSet_of_dim_le_three`,
  `Papers.arxiv_2509_07689.auxPlusState_mem_realizableSet`,
  `Papers.arxiv_2509_07689.auxMinusState_mem_realizableSet`,
  `Papers.arxiv_2509_07689.lowOrderBarState_mem_realizableSet` (Theorem 1).
- **Homogeneous, source-driven, and reactive low-order stages**:
  `Papers.arxiv_2509_07689.homoEulerStage`,
  `Papers.arxiv_2509_07689.homoEulerStage_mem_realizableSet`,
  `Papers.arxiv_2509_07689.sourceLoadState`,
  `Papers.arxiv_2509_07689.sourceLoadState_mem_closedRealizableSet`,
  `Papers.arxiv_2509_07689.sourceEulerStage`,
  `Papers.arxiv_2509_07689.sourceEulerStage_mem_realizableSet`,
  `Papers.arxiv_2509_07689.reactionScaleState`,
  `Papers.arxiv_2509_07689.reactionScaleState_mem_realizableSet` (Lemma 2),
  `Papers.arxiv_2509_07689.fullLowOrderStage`,
  `Papers.arxiv_2509_07689.fullLowOrderStage_mem_realizableSet`,
  `Papers.arxiv_2509_07689.sspRK2HeunStage_mem_realizableSet`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.07689v1`), Section 3:
- Global Lax–Friedrichs numerical flux (lines 368–372): `m1LaxFriedrichsFlux` (instantiating
  `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux`).
- Homogeneous bar-state identity Eq. (19) and Eq. (20) (lines 451–460):
  `lowOrderBarState`, `sum_strictStencil_lowOrderFlux_eq`.
- Lemma 1 (lines 476–498): `auxPlusState_mem_realizableSet_of_dim_le_three`,
  `auxMinusState_mem_realizableSet_of_dim_le_three`, `auxPlusState_mem_realizableSet`,
  `auxMinusState_mem_realizableSet`.
- Theorem 1 (lines 500–516): `lowOrderBarState_mem_realizableSet`.
- Homogeneous forward Euler stage Eq. (24) and CFL condition Eq. (25)
  (lines 536–550): `homoEulerStage`, `homoEulerStage_eq_convexComb`,
  `homoEulerStage_mem_realizableSet`.
- Boundary bar-state representation (Remark 6, lines 551–555): `boundaryBarState`,
  `boundaryBarState_mem_realizableSet`.
- Particle source discretization Eq. (26) (Section 3.2, lines 557–595):
  `sourceLoadState`, `sourceLoadState_mem_closedRealizableSet`, `sourceEulerStage`,
  `sourceEulerStage_mem_realizableSet`.
- Lemma 2 (lines 612–636) and full implicit-explicit low-order stage
  Eq. (27) (lines 603–652): `reactionScaleState`,
  `reactionScaleState_mem_realizableSet`, `fullLowOrderStage`,
  `fullLowOrderStage_mem_realizableSet`, `fullLowOrderStage_eq_sspRewrite`.

## Formalization notes

- In `main.tex` line 586 (Section 3.2), the first term on the right-hand side of the triangle
  inequality for `|\boldsymbol{\psi}_i^{(1),\mathrm{SSP,S}}|` is misprinted as
  `|\boldsymbol{\psi}_i^{(1),\mathrm{SSP,S}}|`
  instead of `|\boldsymbol{\psi}_i^{(1),\mathrm{SSP,H}}|`. `sourceEulerStage_mem_realizableSet`
  proves the mathematically intended inequality using `homoEulerStage`.
- In `main.tex` line 621, Lemma 2 is stated for `\Delta t > 0`; the proof holds for all
  `\Delta t \ge 0` (including `\Delta t = 0`).
- In `main.tex` line 459, `\bar u_{ij}` divides by `2 d_{ij}`; when `d_{ij} = 0` (which implies
  `\mathbf{c}_{ij} = 0` under `|\mathbf{c}_{ij}| \le d_{ij}`), Lean's division-by-zero convention
  yields `\bar u_{ij} = (u_i + u_j)/2 \in \mathcal{R}_1`, keeping Theorem 1 valid without
  positivity of `d_{ij}`.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2509_07689

/-! ### 1. Lax–Friedrichs Flux, Boundary Bar States, and Low-Order Bar States -/

section BarStates

variable {d : ℕ}

/-- Global Lax–Friedrichs numerical flux for the $M_1$ system in direction `n`:
`\mathcal{F}(u_L, u_R; n) = \frac{1}{2}(f(u_L) + f(u_R)) \cdot n - \frac{\lambda_{\max}}{2}(u_R -
u_L)`,
instantiating `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux`. -/
@[nolint defsWithUnderscore]
def m1LaxFriedrichsFlux (lamMax : ℝ) (uL uR : State d) (n : Vec d) : State d :=
  NumericalAnalysis.FiniteVolume.laxFriedrichsFlux (fun w ↦ m1Flux w n) lamMax uL uR

/-- Definitional unfolding of `m1LaxFriedrichsFlux`. -/
theorem m1LaxFriedrichsFlux_def (lamMax : ℝ) (uL uR : State d) (n : Vec d) :
    m1LaxFriedrichsFlux lamMax uL uR n =
      (1 / 2 : ℝ) • (m1Flux uL n + m1Flux uR n - lamMax • (uR - uL)) :=
  NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_def (fun w ↦ m1Flux w n) lamMax uL uR

/-- Consistency of `m1LaxFriedrichsFlux` on equal states: `ℱ(u, u; n) = f(u) · n`. -/
@[simp, grind =]
theorem m1LaxFriedrichsFlux_self (lamMax : ℝ) (u : State d) (n : Vec d) :
    m1LaxFriedrichsFlux lamMax u u n = m1Flux u n :=
  NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_self (fun w ↦ m1Flux w n) lamMax u

/-- Auxiliary perturbed moment state `u_+ = (u₀ + u₁ · ν, u₁ + ψ⁽²⁾(u) ν) = u + f(u) · ν`. -/
@[nolint defsWithUnderscore]
def auxPlusState (u : State d) (ν : Vec d) : State d :=
  u + m1Flux u ν

/-- Definitional unfolding of `auxPlusState`. -/
theorem auxPlusState_def (u : State d) (ν : Vec d) :
    auxPlusState u ν = u + m1Flux u ν :=
  by rfl

@[simp, grind =]
theorem auxPlusState_fst (u : State d) (ν : Vec d) :
    (auxPlusState u ν).1 = u.1 + ⟪u.2, ν⟫_ℝ := by
  rw [auxPlusState_def, Prod.fst_add, m1Flux_fst]

@[simp, grind =]
theorem auxPlusState_snd (u : State d) (ν : Vec d) :
    (auxPlusState u ν).2 = u.2 + (m1Flux u ν).2 :=
  by rfl

/-- Auxiliary perturbed moment state `u_- = (u₀ - u₁ · ν, u₁ - ψ⁽²⁾(u) ν) = u - f(u) · ν`. -/
@[nolint defsWithUnderscore]
def auxMinusState (u : State d) (ν : Vec d) : State d :=
  u - m1Flux u ν

/-- Definitional unfolding of `auxMinusState`. -/
theorem auxMinusState_def (u : State d) (ν : Vec d) :
    auxMinusState u ν = u - m1Flux u ν :=
  by rfl

@[simp, grind =]
theorem auxMinusState_fst (u : State d) (ν : Vec d) :
    (auxMinusState u ν).1 = u.1 - ⟪u.2, ν⟫_ℝ := by
  rw [auxMinusState_def, Prod.fst_sub, m1Flux_fst]

@[simp, grind =]
theorem auxMinusState_snd (u : State d) (ν : Vec d) :
    (auxMinusState u ν).2 = u.2 - (m1Flux u ν).2 :=
  by rfl

/-- Low-order bar state `\bar{u}_{ij} = \frac{u_i + u_j}{2} - \frac{(f(u_j) - f(u_i)) \cdot
c_{ij}}{2 d_{ij}}`
(Eq. (20)). -/
@[nolint defsWithUnderscore]
def lowOrderBarState (d_ij : ℝ) (c_ij : Vec d) (u_i u_j : State d) : State d :=
  (1 / 2 : ℝ) • (u_i + u_j) - (1 / (2 * d_ij)) • (m1Flux u_j c_ij - m1Flux u_i c_ij)

/-- Definitional unfolding of `lowOrderBarState`. -/
theorem lowOrderBarState_def (d_ij : ℝ) (c_ij : Vec d) (u_i u_j : State d) :
    lowOrderBarState d_ij c_ij u_i u_j =
      (1 / 2 : ℝ) • (u_i + u_j) - (1 / (2 * d_ij)) • (m1Flux u_j c_ij - m1Flux u_i c_ij) :=
  by rfl

/-- Boundary bar state `\bar{u}_{i,\partial} = \frac{u_i + \hat{u}_i}{2} - \frac{(f(\hat{u}_i) -
f(u_i)) \cdot n}{2 \lambda_{\max}}`
(Remark 6, line 552). -/
@[nolint defsWithUnderscore]
def boundaryBarState (lamMax : ℝ) (n : Vec d) (u_i u_ext : State d) : State d :=
  lowOrderBarState lamMax n u_i u_ext

/-- Definitional unfolding of `boundaryBarState`. -/
theorem boundaryBarState_def (lamMax : ℝ) (n : Vec d) (u_i u_ext : State d) :
    boundaryBarState lamMax n u_i u_ext = lowOrderBarState lamMax n u_i u_ext :=
  by rfl

/-- Pointwise boundary flux integrand `f(u_i) · n - ℱ(u_i, \hat{u}_i; n)` expressed in bar-state
form
`\lambda_{\max} (\bar{u}_{i,\partial} - u_i)` (Remark 6). -/
theorem normalFlux_sub_m1LaxFriedrichsFlux_eq_barState {lamMax : ℝ} (hlam : lamMax ≠ 0)
    (n : Vec d) (u_i u_ext : State d) :
    m1Flux u_i n - m1LaxFriedrichsFlux lamMax u_i u_ext n =
      lamMax • (boundaryBarState lamMax n u_i u_ext - u_i) := by
  rw [m1LaxFriedrichsFlux_def, boundaryBarState_def, lowOrderBarState_def]
  refine Prod.ext ?_ ?_
  · change (m1Flux u_i n).1 -
        (1 / 2 : ℝ) * ((m1Flux u_i n).1 + (m1Flux u_ext n).1 - lamMax * (u_ext.1 - u_i.1)) =
      lamMax * (((1 / 2 : ℝ) * (u_i.1 + u_ext.1) -
        (1 / (2 * lamMax)) * ((m1Flux u_ext n).1 - (m1Flux u_i n).1)) - u_i.1)
    field_simp [hlam]
    ring
  · ext k
    change (m1Flux u_i n).2.ofLp k -
        (1 / 2 : ℝ) * ((m1Flux u_i n).2.ofLp k + (m1Flux u_ext n).2.ofLp k -
          lamMax * (u_ext.2.ofLp k - u_i.2.ofLp k)) =
      lamMax * (((1 / 2 : ℝ) * (u_i.2.ofLp k + u_ext.2.ofLp k) -
        (1 / (2 * lamMax)) * ((m1Flux u_ext n).2.ofLp k - (m1Flux u_i n).2.ofLp k)) -
        u_i.2.ofLp k)
    field_simp [hlam]
    ring

/-- Splitting identity Eqs. (22)–(23): for `d_{ij} ≠ 0`,
`\bar{u}_{ij} = \frac{1}{2} \bar{u}_i + \frac{1}{2} \bar{u}_j` where
`\bar{u}_i = u_i + f_i \cdot (c_{ij} / d_{ij})` and `\bar{u}_j = u_j - f_j \cdot (c_{ij} /
d_{ij})`. -/
theorem lowOrderBarState_eq_midpoint_aux {d_ij : ℝ} (hd : d_ij ≠ 0) (c_ij : Vec d)
    (u_i u_j : State d) :
    lowOrderBarState d_ij c_ij u_i u_j =
      (1 / 2 : ℝ) • auxPlusState u_i ((1 / d_ij) • c_ij) +
        (1 / 2 : ℝ) • auxMinusState u_j ((1 / d_ij) • c_ij) := by
  rw [lowOrderBarState_def, auxPlusState_def, auxMinusState_def,
    m1Flux_smul_right, m1Flux_smul_right]
  refine Prod.ext ?_ ?_
  · change (1 / 2 : ℝ) * (u_i.1 + u_j.1) -
        (1 / (2 * d_ij)) * ((m1Flux u_j c_ij).1 - (m1Flux u_i c_ij).1) =
      (1 / 2 : ℝ) * (u_i.1 + (1 / d_ij) * (m1Flux u_i c_ij).1) +
        (1 / 2 : ℝ) * (u_j.1 - (1 / d_ij) * (m1Flux u_j c_ij).1)
    field_simp [hd]
    ring
  · ext k
    change (1 / 2 : ℝ) * (u_i.2.ofLp k + u_j.2.ofLp k) -
        (1 / (2 * d_ij)) * ((m1Flux u_j c_ij).2.ofLp k - (m1Flux u_i c_ij).2.ofLp k) =
      (1 / 2 : ℝ) * (u_i.2.ofLp k + (1 / d_ij) * (m1Flux u_i c_ij).2.ofLp k) +
        (1 / 2 : ℝ) * (u_j.2.ofLp k - (1 / d_ij) * (m1Flux u_j c_ij).2.ofLp k)
    field_simp [hd]
    ring

/-- Degenerate bar-state evaluation when `d_{ij} = 0` and `c_{ij} = 0`:
`\bar{u}_{ij} = \frac{1}{2}(u_i + u_j)`. -/
theorem lowOrderBarState_zero (u_i u_j : State d) :
    lowOrderBarState 0 (0 : Vec d) u_i u_j = (1 / 2 : ℝ) • (u_i + u_j) := by
  simp [lowOrderBarState_def]

/-- Algebraic bar-state rewrite of a single edge flux difference (Eq. (19)):
for `d_{ij} ≠ 0`, `d_{ij}(u_j - u_i) - (f_j - f_i) \cdot c_{ij} = 2 d_{ij}(\bar{u}_{ij} - u_i)`. -/
theorem edgeFluxDiff_eq_barState {d_ij : ℝ} (hd : d_ij ≠ 0) (c_ij : Vec d) (u_i u_j : State d) :
    d_ij • (u_j - u_i) - (m1Flux u_j c_ij - m1Flux u_i c_ij) =
      (2 * d_ij) • (lowOrderBarState d_ij c_ij u_i u_j - u_i) := by
  rw [lowOrderBarState_def]
  refine Prod.ext ?_ ?_
  · change d_ij * (u_j.1 - u_i.1) - ((m1Flux u_j c_ij).1 - (m1Flux u_i c_ij).1) =
      (2 * d_ij) * (((1 / 2 : ℝ) * (u_i.1 + u_j.1) -
        (1 / (2 * d_ij)) * ((m1Flux u_j c_ij).1 - (m1Flux u_i c_ij).1)) - u_i.1)
    field_simp [hd]
    ring
  · ext k
    change d_ij * (u_j.2.ofLp k - u_i.2.ofLp k) -
        ((m1Flux u_j c_ij).2.ofLp k - (m1Flux u_i c_ij).2.ofLp k) =
      (2 * d_ij) * (((1 / 2 : ℝ) * (u_i.2.ofLp k + u_j.2.ofLp k) -
        (1 / (2 * d_ij)) * ((m1Flux u_j c_ij).2.ofLp k - (m1Flux u_i c_ij).2.ofLp k)) -
        u_i.2.ofLp k)
    field_simp [hd]
    ring

/-- Stencil bar-state identity Eq. (19) (lines 452–455): when `‖c_{ij}‖ ≤ d_{ij}`
on `strictStencil φ i`, the semi-discrete homogeneous convective-diffusive operator rewrites as
`\sum_{j \in \mathcal{N}_i^*} 2 d_{ij} (\bar{u}_{ij} - u_i)`. -/
theorem sum_strictStencil_lowOrderFlux_eq {I : Type*} [Fintype I]
    {φ : I → Vec d → ℝ} {i : I} {d_op : I → I → ℝ} {c : I → I → Vec d}
    (hdc : ∀ j ∈ strictStencil φ i, ‖c i j‖ ≤ d_op i j) (u : I → State d) :
    ∑ j ∈ strictStencil φ i,
      (d_op i j • (u j - u i) - (m1Flux (u j) (c i j) - m1Flux (u i) (c i j))) =
    ∑ j ∈ strictStencil φ i,
      (2 * d_op i j) • (lowOrderBarState (d_op i j) (c i j) (u i) (u j) - u i) := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hd_nonneg : 0 ≤ d_op i j := le_trans (norm_nonneg _) (hdc j hj)
  rcases eq_or_lt_of_le hd_nonneg with hd0 | hdpos
  · have hc0 : c i j = 0 := norm_le_zero_iff.mp (hd0 ▸ hdc j hj)
    simp [← hd0, hc0, m1Flux_def]
  · exact edgeFluxDiff_eq_barState hdpos.ne' (c i j) (u i) (u j)

end BarStates

/-! ### 2. Lemma 1 and Theorem 1 -/

section RealizableBarStates

private lemma sphereMeasure_three_singleton_eq_zero (p : KineticTransport.UnitSphere 3) :
    KineticTransport.sphereMeasure 3 {p} = 0 := by
  let e₀ : Vec 3 := EuclideanSpace.single 0 1
  let e₁ : Vec 3 := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  let θ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
  let γ : ℕ → Vec 3 := fun k ↦ Real.cos (θ k) • e₀ + Real.sin (θ k) • e₁
  have hγ_norm : ∀ k, ‖γ k‖ = 1 := fun k ↦ by
    have hsq : ‖γ k‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, he₀, he₁, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
        he₀₁, mul_zero, mul_zero, mul_zero, add_zero]
      exact Real.cos_sq_add_sin_sq (θ k)
    nlinarith [norm_nonneg (γ k)]
  let pt : ℕ → KineticTransport.UnitSphere 3 :=
    fun k ↦ ⟨γ k, mem_sphere_zero_iff_norm.mpr (hγ_norm k)⟩
  have hpt_inj : Function.Injective pt := by
    intro k₁ k₂ h
    have h0 := congrArg (fun q : KineticTransport.UnitSphere 3 ↦ q.1.ofLp 0) h
    have hcos : Real.cos (θ k₁) = Real.cos (θ k₂) := by
      simpa [pt, γ, e₀, e₁, PiLp.single_apply] using h0
    have hθ_mem : ∀ k, θ k ∈ Set.Icc 0 Real.pi := fun k ↦ by
      have hpos : 0 < (k : ℝ) + 2 := by positivity
      have hle : θ k ≤ 1 / 2 :=
        (inv_le_iff_one_le_mul₀ hpos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact ⟨(inv_pos.mpr hpos).le, hle.trans (by linarith [Real.pi_gt_three])⟩
    have hθeq := Real.strictAntiOn_cos.injOn (hθ_mem k₁) (hθ_mem k₂) hcos
    exact Nat.cast_injective (by linarith [inv_injective hθeq] : (k₁ : ℝ) = (k₂ : ℝ))
  have hmeas_eq : ∀ k, KineticTransport.sphereMeasure 3 {pt k} =
      KineticTransport.sphereMeasure 3 {p} := fun k ↦ by
    obtain ⟨R, hR⟩ := MulAction.exists_smul_eq (M := Vec 3 ≃ₗᵢ[ℝ] Vec 3) p (pt k)
    have hpre : R.unitSphereEquiv ⁻¹' {pt k} = {p} := by
      ext q
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hq ↦ R.unitSphereEquiv.injective (hq.trans hR.symm), fun hq ↦ hq ▸ hR⟩
    rw [← hpre]
    exact ((KineticTransport.measurePreserving_unitSphereEquiv R).measure_preimage
      (measurableSet_singleton _).nullMeasurableSet).symm
  by_contra hne
  have hpos_m : 0 < (KineticTransport.sphereMeasure 3 {p}).toReal :=
    ENNReal.toReal_pos hne (measure_ne_top _ _)
  obtain ⟨N, hN⟩ := exists_nat_gt
    ((KineticTransport.sphereMeasure 3 Set.univ).toReal /
      (KineticTransport.sphereMeasure 3 {p}).toReal)
  have hsum_le : (N : ℝ) * (KineticTransport.sphereMeasure 3 {p}).toReal ≤
      (KineticTransport.sphereMeasure 3 Set.univ).toReal := by
    have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint
        (fun k ↦ ({pt k} : Set (KineticTransport.UnitSphere 3))) := fun a _ b _ hab ↦
      Set.disjoint_singleton.mpr (fun h ↦ hab (hpt_inj h))
    have hm : ∑ k ∈ Finset.range N, KineticTransport.sphereMeasure 3 {pt k} ≤
        KineticTransport.sphereMeasure 3 Set.univ := by
      rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
      exact measure_mono (Set.subset_univ _)
    have hm_real := ENNReal.toReal_mono (measure_ne_top _ _) hm
    rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)] at hm_real
    simpa [hmeas_eq, nsmul_eq_mul] using hm_real
  have hlt := (div_lt_iff₀ hpos_m).mp hN
  linarith

private lemma integrable_affine_sphere_mul {ψ : KineticTransport.UnitSphere 3 → ℝ}
    (hLp : MemLp ψ 2 (KineticTransport.sphereMeasure 3)) (ν3 : Vec 3) (s : ℝ) :
    Integrable (fun Ω : KineticTransport.UnitSphere 3 ↦ (1 + s * ⟪ν3, Ω.1⟫_ℝ) * ψ Ω)
      (KineticTransport.sphereMeasure 3) := by
  have hψ_int : Integrable ψ (KineticTransport.sphereMeasure 3) := hLp.integrable (by norm_num)
  have hcont : Continuous (fun Ω : KineticTransport.UnitSphere 3 ↦ 1 + s * ⟪ν3, Ω.1⟫_ℝ) :=
    continuous_const.add (continuous_const.mul (continuous_const.inner continuous_subtype_val))
  exact hψ_int.bdd_mul hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun Ω ↦ by
      calc |1 + s * ⟪ν3, Ω.1⟫_ℝ|
          ≤ |1| + |s * ⟪ν3, Ω.1⟫_ℝ| := abs_add_le _ _
        _ = 1 + |s| * |⟪ν3, Ω.1⟫_ℝ| := by rw [abs_one, abs_mul]
        _ ≤ 1 + |s| * (‖ν3‖ * ‖Ω.1‖) := by
          gcongr
          exact abs_real_inner_le_norm ν3 Ω.1
        _ = 1 + |s| * ‖ν3‖ := by
          rw [mem_sphere_zero_iff_norm.mp Ω.2, mul_one])

private lemma memLp_affine_sphere_mul {ψ : KineticTransport.UnitSphere 3 → ℝ}
    (hLp : MemLp ψ 2 (KineticTransport.sphereMeasure 3)) (ν3 : Vec 3) (s : ℝ) :
    MemLp (fun Ω : KineticTransport.UnitSphere 3 ↦ (1 + s * ⟪ν3, Ω.1⟫_ℝ) * ψ Ω)
      2 (KineticTransport.sphereMeasure 3) := by
  have hcont : Continuous (fun Ω : KineticTransport.UnitSphere 3 ↦ 1 + s * ⟪ν3, Ω.1⟫_ℝ) :=
    continuous_const.add (continuous_const.mul (continuous_const.inner continuous_subtype_val))
  set C : ℝ := 1 + |s| * ‖ν3‖
  refine (hLp.const_mul C).mono
    (hcont.aestronglyMeasurable.mul hLp.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun Ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ C)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  calc |1 + s * ⟪ν3, Ω.1⟫_ℝ|
      ≤ |1| + |s * ⟪ν3, Ω.1⟫_ℝ| := abs_add_le _ _
    _ = 1 + |s| * |⟪ν3, Ω.1⟫_ℝ| := by rw [abs_one, abs_mul]
    _ ≤ 1 + |s| * (‖ν3‖ * ‖Ω.1‖) := by
      gcongr
      exact abs_real_inner_le_norm ν3 Ω.1
    _ = C := by
      rw [mem_sphere_zero_iff_norm.mp Ω.2, mul_one]

private lemma affine_sphere_factor_nonneg {ν3 : Vec 3} (hν3 : ‖ν3‖ ≤ 1) {s : ℝ} (hs : |s| ≤ 1)
    (Ω : KineticTransport.UnitSphere 3) :
    0 ≤ 1 + s * ⟪ν3, Ω.1⟫_ℝ := by
  have h1 : |s * ⟪ν3, Ω.1⟫_ℝ| ≤ 1 := by
    calc |s * ⟪ν3, Ω.1⟫_ℝ| = |s| * |⟪ν3, Ω.1⟫_ℝ| := abs_mul _ _
      _ ≤ 1 * (‖ν3‖ * ‖Ω.1‖) :=
        mul_le_mul hs (abs_real_inner_le_norm ν3 Ω.1) (abs_nonneg _) zero_le_one
      _ ≤ 1 * (1 * 1) := by
        rw [mem_sphere_zero_iff_norm.mp Ω.2]
        gcongr
      _ = 1 := by norm_num
  linarith [(abs_le.mp h1).1]

private lemma affine_sphere_factor_zero_imp_eq {ν3 : Vec 3} (hν3 : ‖ν3‖ ≤ 1) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (Ω : KineticTransport.UnitSphere 3)
    (hzero : 1 + s * ⟪ν3, Ω.1⟫_ℝ = 0) :
    Ω.1 = (-s) • ν3 := by
  have hinner : ⟪(-s) • ν3, Ω.1⟫_ℝ = 1 := by
    rw [real_inner_smul_left]
    linarith
  have hnorm_sn : ‖(-s) • ν3‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    rcases hs with rfl | rfl <;> simpa using hν3
  have hdiff0 : ‖Ω.1 - (-s) • ν3‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp Ω.2, real_inner_comm, hinner]
    nlinarith [norm_nonneg ((-s) • ν3), hnorm_sn]
  have hdiff_eq : Ω.1 - (-s) • ν3 = 0 :=
    norm_le_zero_iff.mp (by nlinarith [norm_nonneg (Ω.1 - (-s) • ν3)])
  exact sub_eq_zero.mp hdiff_eq

private lemma pos_integral_abs_affine_sphere_mul {ψ : KineticTransport.UnitSphere 3 → ℝ}
    (hLp : MemLp ψ 2 (KineticTransport.sphereMeasure 3))
    (hpos : 0 < ∫ Ω, |ψ Ω| ∂KineticTransport.sphereMeasure 3)
    {ν3 : Vec 3} (hν3 : ‖ν3‖ ≤ 1) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    0 < ∫ Ω, |(1 + s * ⟪ν3, Ω.1⟫_ℝ) * ψ Ω| ∂KineticTransport.sphereMeasure 3 := by
  have hs_abs : |s| ≤ 1 := by rcases hs with rfl | rfl <;> norm_num
  have hint := integrable_affine_sphere_mul hLp ν3 s
  have hnonneg_int :
      0 ≤ ∫ Ω, |(1 + s * ⟪ν3, Ω.1⟫_ℝ) * ψ Ω| ∂KineticTransport.sphereMeasure 3 :=
    integral_nonneg fun _ ↦ abs_nonneg _
  refine lt_of_le_of_ne hnonneg_int fun heq0 ↦ ?_
  have hae0 : ∀ᵐ Ω ∂KineticTransport.sphereMeasure 3, |(1 + s * ⟪ν3, Ω.1⟫_ℝ) * ψ Ω| = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint.abs).mp heq0.symm
  have hψ_ae0 : ∀ᵐ Ω ∂KineticTransport.sphereMeasure 3, ψ Ω = 0 := by
    by_cases hunit : ‖(-s) • ν3‖ = 1
    · let p0 : KineticTransport.UnitSphere 3 := ⟨(-s) • ν3, by
        rw [Metric.mem_sphere, dist_zero_right]; exact hunit⟩
      have hp0_compl : ∀ᵐ Ω ∂KineticTransport.sphereMeasure 3, Ω ≠ p0 := by
        rw [ae_iff]
        simpa [not_ne_iff] using sphereMeasure_three_singleton_eq_zero p0
      filter_upwards [hae0, hp0_compl] with Ω hΩ1 hΩ2
      have hmul0 : (1 + s * ⟪ν3, Ω.1⟫_ℝ) * ψ Ω = 0 := abs_eq_zero.mp hΩ1
      rcases mul_eq_zero.mp hmul0 with hfac | hψ0
      · exact False.elim (hΩ2 (Subtype.ext (affine_sphere_factor_zero_imp_eq hν3 hs Ω hfac)))
      · exact hψ0
    · filter_upwards [hae0] with Ω hΩ1
      have hmul0 : (1 + s * ⟪ν3, Ω.1⟫_ℝ) * ψ Ω = 0 := abs_eq_zero.mp hΩ1
      rcases mul_eq_zero.mp hmul0 with hfac | hψ0
      · exfalso; apply hunit
        have hΩeq := affine_sphere_factor_zero_imp_eq hν3 hs Ω hfac
        rw [← hΩeq, mem_sphere_zero_iff_norm.mp Ω.2]
      · exact hψ0
  have hzero_int : ∫ Ω, |ψ Ω| ∂KineticTransport.sphereMeasure 3 = 0 := by
    have habs_ae0 : (fun Ω ↦ |ψ Ω|) =ᵐ[KineticTransport.sphereMeasure 3] fun _ ↦ (0 : ℝ) :=
      hψ_ae0.mono fun Ω hΩ ↦ by simp [hΩ]
    rw [integral_congr_ae habs_ae0, integral_zero]
  linarith

private lemma inner_liftVec3_eq {d : ℕ} (hd3 : d ≤ 3) (v : Vec d) (w : Vec 3) :
    ⟪liftVec3 v, w⟫_ℝ = ⟪v, projVec3 w⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  interval_cases d
  · simp [liftVec3_apply]
  · simp [liftVec3_apply, projVec3_apply, mul_comm]
  · simp [Fin.sum_univ_two, Fin.sum_univ_three, liftVec3_apply, projVec3_apply, mul_comm]
  · simp [Fin.sum_univ_three, liftVec3_apply, projVec3_apply]

private lemma norm_projVec3_le {d : ℕ} (w : Vec 3) : ‖projVec3 (d := d) w‖ ≤ ‖w‖ := by
  have hsq : ‖projVec3 (d := d) w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    by_cases hd3 : d ≤ 3
    · interval_cases d
      · simp only [Finset.univ_eq_empty, Finset.sum_empty]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      · simp [Fin.sum_univ_three, projVec3_apply]
        nlinarith [sq_nonneg (w.ofLp 1), sq_nonneg (w.ofLp 2)]
      · simp [Fin.sum_univ_two, Fin.sum_univ_three, projVec3_apply]
        nlinarith [sq_nonneg (w.ofLp 2)]
      · simp [Fin.sum_univ_three, projVec3_apply]
    · push Not at hd3
      let emb : Fin 3 ↪ Fin d := ⟨fun k ↦ ⟨k.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
      have hsub : Finset.univ.map emb ⊆ Finset.univ := Finset.subset_univ _
      have hsum_map : ∑ i ∈ Finset.univ.map emb, (projVec3 (d := d) w).ofLp i ^ 2 =
          ∑ k : Fin 3, w.ofLp k ^ 2 := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [projVec3_apply]
        change (if h : k.1 < 3 then w.ofLp ⟨k.1, h⟩ else 0) ^ 2 = w.ofLp k ^ 2
        simp [k.2]
      have hsum_compl :
          ∑ i ∈ Finset.univ \ Finset.univ.map emb, (projVec3 (d := d) w).ofLp i ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hnot_mem : i ∉ Finset.univ.map emb := (Finset.mem_sdiff.mp hi).2
        have hnot_lt : ¬ i.1 < 3 := fun hlt ↦
          hnot_mem (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [projVec3_apply, hnot_lt]
      rw [← Finset.sum_sdiff hsub, hsum_compl, zero_add, hsum_map]
  nlinarith [norm_nonneg (projVec3 (d := d) w), norm_nonneg w]

private lemma integrable_unitSphere_coord_mul {ψ : KineticTransport.UnitSphere 3 → ℝ}
    (hψ : Integrable ψ (KineticTransport.sphereMeasure 3)) (k : Fin 3) :
    Integrable (fun Ω : KineticTransport.UnitSphere 3 ↦ ψ Ω * Ω.1.ofLp k)
      (KineticTransport.sphereMeasure 3) := by
  have hcont : Continuous (fun Ω : KineticTransport.UnitSphere 3 ↦ Ω.1.ofLp k) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k).comp continuous_subtype_val
  have hbdd := hψ.bdd_mul hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun Ω ↦ by
      have hle := PiLp.norm_apply_le Ω.1 k
      rw [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp Ω.2] at hle
      exact hle)
  refine hbdd.congr (ae_of_all _ fun Ω ↦ ?_)
  dsimp only; ring

private lemma integrable_unitSphere_coord_mul_coord {ψ : KineticTransport.UnitSphere 3 → ℝ}
    (hψ : Integrable ψ (KineticTransport.sphereMeasure 3)) (k l : Fin 3) :
    Integrable (fun Ω : KineticTransport.UnitSphere 3 ↦ ψ Ω * Ω.1.ofLp k * Ω.1.ofLp l)
      (KineticTransport.sphereMeasure 3) := by
  have hcont : Continuous (fun Ω : KineticTransport.UnitSphere 3 ↦ Ω.1.ofLp l) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) l).comp continuous_subtype_val
  have hbdd := (integrable_unitSphere_coord_mul hψ k).bdd_mul hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun Ω ↦ by
      have hle := PiLp.norm_apply_le Ω.1 l
      rw [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp Ω.2] at hle
      exact hle)
  refine hbdd.congr (ae_of_all _ fun Ω ↦ ?_)
  dsimp only; ring

private lemma integrable_finsetSum_sphere {ι : Type*} (s : Finset ι)
    {f : ι → KineticTransport.UnitSphere 3 → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) (KineticTransport.sphereMeasure 3)) :
    Integrable (fun Ω ↦ ∑ i ∈ s, f i Ω) (KineticTransport.sphereMeasure 3) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hrew : (fun Ω ↦ ∑ i ∈ insert a s, f i Ω) = fun Ω ↦ f a Ω + ∑ i ∈ s, f i Ω :=
      funext fun Ω ↦ Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finsetSum_sphere {ι : Type*} (s : Finset ι)
    {f : ι → KineticTransport.UnitSphere 3 → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) (KineticTransport.sphereMeasure 3)) :
    ∫ Ω, (∑ i ∈ s, f i Ω) ∂KineticTransport.sphereMeasure 3 =
      ∑ i ∈ s, ∫ Ω, f i Ω ∂KineticTransport.sphereMeasure 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum_sphere s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma mem_realizableSet_aux_of_dim_le_three {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {u : State d} (hu : u ∈ realizableSet d) {ν : Vec d} (hν : ‖ν‖ ≤ 1)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    u + s • m1Flux u ν ∈ realizableSet d := by
  obtain ⟨ψ, hLp, hnn, hpos, hm0, hm1, hm2⟩ :=
    exists_memLp_projected_secondMoment_eq_closure hd1 hd3 hu
  let ν3 : Vec 3 := liftVec3 ν
  have hν3 : ‖ν3‖ ≤ 1 := by simpa [ν3, norm_liftVec3 hd3] using hν
  have hs_abs : |s| ≤ 1 := by rcases hs with rfl | rfl <;> norm_num
  let ψs : KineticTransport.UnitSphere 3 → ℝ := fun Ω ↦ (1 + s * ⟪ν3, Ω.1⟫_ℝ) * ψ Ω
  have hψ_int : Integrable ψ (KineticTransport.sphereMeasure 3) := hLp.integrable (by norm_num)
  have hψs_Lp : MemLp ψs 2 (KineticTransport.sphereMeasure 3) := memLp_affine_sphere_mul hLp ν3 s
  have hψs_nn : ∀ Ω, 0 ≤ ψs Ω := fun Ω ↦
    mul_nonneg (affine_sphere_factor_nonneg hν3 hs_abs Ω) (hnn Ω)
  have hψs_pos : 0 < ∫ Ω, |ψs Ω| ∂KineticTransport.sphereMeasure 3 :=
    pos_integral_abs_affine_sphere_mul hLp hpos hν3 hs
  have hm3_real : momentState ψs ∈ realizableSet 3 :=
    momentState_mem_realizableSet (d := 3) (by norm_num) hψs_Lp (ae_of_all _ hψs_nn) hψs_pos
  have hψs_int : Integrable ψs (KineticTransport.sphereMeasure 3) :=
    hψs_Lp.integrable (by norm_num)
  have h0_eq : (momentState ψs).1 = u.1 + s * ⟪u.2, ν⟫_ℝ := by
    rw [momentState_fst, KineticTransport.sphereZerothMoment_def]
    have hsplit : ψs = fun Ω ↦ ψ Ω + s * (⟪ν3, Ω.1⟫_ℝ * ψ Ω) := funext fun Ω ↦ by
      dsimp [ψs]; ring
    have hmul_int : Integrable (fun Ω : KineticTransport.UnitSphere 3 ↦ ⟪ν3, Ω.1⟫_ℝ * ψ Ω)
        (KineticTransport.sphereMeasure 3) := by
      refine ((integrable_affine_sphere_mul hLp ν3 1).sub hψ_int).congr (ae_of_all _ fun Ω ↦ ?_)
      simp only [Pi.sub_apply]; ring
    have hinner1 : ∫ Ω : KineticTransport.UnitSphere 3, ⟪ν3, Ω.1⟫_ℝ * ψ Ω
        ∂KineticTransport.sphereMeasure 3 = ⟪u.2, ν⟫_ℝ := by
      have hcomm : (fun Ω : KineticTransport.UnitSphere 3 ↦ ⟪ν3, Ω.1⟫_ℝ * ψ Ω) =
          fun Ω ↦ ψ Ω * ⟪Ω.1, ν3⟫_ℝ := funext fun Ω ↦ by rw [mul_comm, real_inner_comm]
      dsimp only [ν3]
      rw [hcomm, ← KineticTransport.inner_sphereFirstMoment hψ_int (liftVec3 ν),
        real_inner_comm, inner_liftVec3_eq hd3, hm1, real_inner_comm]
    rw [hsplit, integral_add hψ_int (hmul_int.const_mul s), integral_const_mul,
      hinner1, ← KineticTransport.sphereZerothMoment_def, hm0]
  have h1_eq : projVec3 (d := d) (momentState ψs).2 = u.2 + s • (m1Flux u ν).2 := by
    rw [momentState_snd, projVec3_sphereFirstMoment hd3 hψs_int]
    ext i
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      m1Flux_snd, Matrix.mulVec, dotProduct]
    have hsplit : (fun Ω : KineticTransport.UnitSphere 3 ↦
        ψs Ω * Ω.1.ofLp ⟨i.1, by omega⟩) =
        fun Ω ↦ ψ Ω * Ω.1.ofLp ⟨i.1, by omega⟩ +
          s * ∑ j : Fin d, ν.ofLp j *
            (ψ Ω * Ω.1.ofLp ⟨i.1, by omega⟩ * Ω.1.ofLp ⟨j.1, by omega⟩) := by
      funext Ω
      dsimp [ψs]
      have h_inner_v : ⟪ν3, Ω.1⟫_ℝ = ∑ j : Fin d, ν.ofLp j * Ω.1.ofLp ⟨j.1, by omega⟩ := by
        dsimp only [ν3]
        rw [inner_liftVec3_eq hd3]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj3 : j.1 < 3 := by omega
        simp [projVec3_apply, hj3, mul_comm]
      rw [h_inner_v, add_mul, add_mul, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hint1 := integrable_unitSphere_coord_mul hψ_int ⟨i.1, by omega⟩
    have hint2 : Integrable (fun Ω : KineticTransport.UnitSphere 3 ↦
        ∑ j : Fin d, ν.ofLp j * (ψ Ω * Ω.1.ofLp ⟨i.1, by omega⟩ * Ω.1.ofLp ⟨j.1, by omega⟩))
        (KineticTransport.sphereMeasure 3) :=
      integrable_finsetSum_sphere Finset.univ fun j _ ↦
        (integrable_unitSphere_coord_mul_coord hψ_int ⟨i.1, by omega⟩ ⟨j.1, by omega⟩).const_mul _
    rw [hsplit, integral_add hint1 (hint2.const_mul s), integral_const_mul,
      integral_finsetSum_sphere Finset.univ fun j _ ↦
        (integrable_unitSphere_coord_mul_coord hψ_int ⟨i.1, by omega⟩ ⟨j.1, by omega⟩).const_mul _]
    have hcoord1 : ∫ Ω : KineticTransport.UnitSphere 3, ψ Ω * Ω.1.ofLp ⟨i.1, by omega⟩
        ∂KineticTransport.sphereMeasure 3 = u.2.ofLp i := by
      have hproj := congrArg (fun v : Vec d ↦ v.ofLp i) hm1
      rw [projVec3_sphereFirstMoment hd3 hψ_int] at hproj
      exact hproj
    have hcoord2 : ∑ j : Fin d, ∫ Ω : KineticTransport.UnitSphere 3,
        ν.ofLp j * (ψ Ω * Ω.1.ofLp ⟨i.1, by omega⟩ * Ω.1.ofLp ⟨j.1, by omega⟩)
        ∂KineticTransport.sphereMeasure 3 =
        ∑ j : Fin d, secondMomentClosure u i j * ν.ofLp j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, mul_comm]
      have hm2_ij := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) hm2
      simp only [Matrix.of_apply] at hm2_ij
      rw [hm2_ij]
    rw [hcoord1, hcoord2]
  rw [mem_realizableSet] at hm3_real ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, m1Flux_fst]
  refine ⟨by rw [← h0_eq]; exact hm3_real.1, ?_⟩
  rw [← h1_eq, ← h0_eq]
  exact (norm_projVec3_le _).trans_lt hm3_real.2

/-- **Lemma 1 (lines 476–481) in physical dimensions `1 ≤ d ≤ 3`**:
for `u ∈ realizableSet d` and `‖ν‖ ≤ 1`, `u_+ = u + f(u) · ν ∈ realizableSet d` via the
nonnegative angular distribution `ψ_+(Ω) = (1 + ν · Ω) ψ(Ω)`. -/
theorem auxPlusState_mem_realizableSet_of_dim_le_three {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {u : State d} (hu : u ∈ realizableSet d) {ν : Vec d} (hν : ‖ν‖ ≤ 1) :
    auxPlusState u ν ∈ realizableSet d := by
  simpa [auxPlusState_def] using mem_realizableSet_aux_of_dim_le_three hd1 hd3 hu hν (Or.inl rfl)

/-- **Lemma 1 (lines 476–481) in physical dimensions `1 ≤ d ≤ 3`**:
for `u ∈ realizableSet d` and `‖ν‖ ≤ 1`, `u_- = u - f(u) · ν ∈ realizableSet d` via the
nonnegative angular distribution `ψ_-(Ω) = (1 - ν · Ω) ψ(Ω)`. -/
theorem auxMinusState_mem_realizableSet_of_dim_le_three {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {u : State d} (hu : u ∈ realizableSet d) {ν : Vec d} (hν : ‖ν‖ ≤ 1) :
    auxMinusState u ν ∈ realizableSet d := by
  simpa [auxMinusState_def, sub_eq_add_neg] using
    mem_realizableSet_aux_of_dim_le_three hd1 hd3 hu hν (Or.inr rfl)

private lemma m1Flux_dir_decomp {d : ℕ} (u : State d) (ν : Vec d) :
    let v : Vec d := u.1⁻¹ • u.2
    let χ : ℝ := eddingtonFactor ‖v‖
    (m1Flux u ν).2 =
      ((u.1 * ((1 - χ) / 2)) • ν +
        (if ‖v‖ = 0 then (0 : ℝ)
         else u.1 * ((3 * χ - 1) / 2) * (⟪v, ν⟫_ℝ / ‖v‖ ^ 2)) • v) := by
  dsimp only
  set v : Vec d := u.1⁻¹ • u.2
  set χ : ℝ := eddingtonFactor ‖v‖
  ext i
  simp only [m1Flux_snd, Matrix.mulVec, dotProduct, secondMomentClosure_apply,
    eddingtonTensor_apply, eddingtonTensorWith_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change ∑ j : Fin d,
      u.1 * (((1 - χ) / 2) * (if i = j then 1 else 0) +
        ((3 * χ - 1) / 2 / ‖v‖ ^ 2) * (v.ofLp i * v.ofLp j)) * ν.ofLp j =
    u.1 * ((1 - χ) / 2) * ν.ofLp i +
      (if ‖v‖ = 0 then (0 : ℝ)
       else u.1 * ((3 * χ - 1) / 2) * (⟪v, ν⟫_ℝ / ‖v‖ ^ 2)) * v.ofLp i
  have hinner : ⟪v, ν⟫_ℝ = ∑ j : Fin d, v.ofLp j * ν.ofLp j := by
    simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  by_cases hv : ‖v‖ = 0
  · simp only [hv, ↓reduceIte, zero_mul, add_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp only [hv, ↓reduceIte, hinner]
    have hsplit : ∑ j : Fin d,
        u.1 * (((1 - χ) / 2) * (if i = j then 1 else 0) +
          ((3 * χ - 1) / 2 / ‖v‖ ^ 2) * (v.ofLp i * v.ofLp j)) * ν.ofLp j =
        (∑ j : Fin d, u.1 * (((1 - χ) / 2) * (if i = j then 1 else 0)) * ν.ofLp j) +
        (∑ j : Fin d, u.1 * (((3 * χ - 1) / 2 / ‖v‖ ^ 2) * (v.ofLp i * v.ofLp j)) * ν.ofLp j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit]
    have hterm1 : ∑ j : Fin d, u.1 * (((1 - χ) / 2) * (if i = j then 1 else 0)) * ν.ofLp j =
        u.1 * ((1 - χ) / 2) * ν.ofLp i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hterm2 : ∑ j : Fin d,
        u.1 * (((3 * χ - 1) / 2 / ‖v‖ ^ 2) * (v.ofLp i * v.ofLp j)) * ν.ofLp j =
        u.1 * ((3 * χ - 1) / 2) * ((∑ j : Fin d, v.ofLp j * ν.ofLp j) / ‖v‖ ^ 2) * v.ofLp i := by
      have hfac : ∀ j : Fin d,
          u.1 * (((3 * χ - 1) / 2 / ‖v‖ ^ 2) * (v.ofLp i * v.ofLp j)) * ν.ofLp j =
          (u.1 * ((3 * χ - 1) / 2) * v.ofLp i / ‖v‖ ^ 2) * (v.ofLp j * ν.ofLp j) := fun j ↦ by ring
      simp_rw [hfac, ← Finset.mul_sum]
      ring
    rw [hterm1, hterm2]

private lemma norm_ortho_add_sq {d : ℕ} (a b : ℝ) {e w : Vec d}
    (he : ‖e‖ = 1) (horth : ⟪e, w⟫_ℝ = 0) :
    ‖a • e + b • w‖ ^ 2 = a ^ 2 + (b * ‖w‖) ^ 2 := by
  have h1 : ⟪a • e, b • w⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero]
  rw [norm_add_sq_real, h1, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    he, mul_one, mul_pow, sq_abs, sq_abs]
  ring

private lemma mem_realizableSet_aux_general {d : ℕ} {u : State d} (hu : u ∈ realizableSet d)
    {ν : Vec d} (hν : ‖ν‖ ≤ 1) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    u + s • m1Flux u ν ∈ realizableSet d := by
  rw [mem_realizableSet] at hu
  by_cases hu2 : u.2 = 0
  · have hm : m1Flux u ν = (0, (u.1 * (1 / 3)) • ν) := by
      refine Prod.ext (by simp [hu2]) ?_
      have hv0 : u.1⁻¹ • u.2 = 0 := by simp [hu2]
      have hdecomp := m1Flux_dir_decomp u ν
      dsimp only at hdecomp
      rw [hv0, norm_zero, eddingtonFactor_zero] at hdecomp
      simp only [↓reduceIte, smul_zero, add_zero] at hdecomp
      have h13 : (1 - (1 / 3 : ℝ)) / 2 = 1 / 3 := by norm_num
      rw [h13] at hdecomp
      exact hdecomp
    rw [mem_realizableSet]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      hm, hu2, zero_add, mul_zero, add_zero, smul_smul]
    refine ⟨hu.1, ?_⟩
    rw [norm_smul, Real.norm_eq_abs]
    have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hpos : 0 < u.1 * (1 / 3) := by linarith [hu.1]
    rw [abs_mul, hs1, one_mul, abs_of_pos hpos]
    nlinarith [hu.1, hν]
  · let r₁ : ℝ := ‖u.2‖
    have hr₁_pos : 0 < r₁ := norm_pos_iff.mpr hu2
    let e₁ : Vec d := r₁⁻¹ • u.2
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₁_pos.le), inv_mul_cancel₀ hr₁_pos.ne']
    have hu₂_eq : u.2 = r₁ • e₁ := by
      simp [e₁, smul_smul, mul_inv_cancel₀ hr₁_pos.ne']
    let α : ℝ := ⟪e₁, ν⟫_ℝ
    let w : Vec d := ν - α • e₁
    let r₂ : ℝ := ‖w‖
    have he₁_w : ⟪e₁, w⟫_ℝ = 0 := by
      simp only [w, inner_sub_right, real_inner_smul_right]
      have he₁_inner : ⟪e₁, e₁⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
      rw [he₁_inner, mul_one, sub_self]
    have hν_decomp : ν = α • e₁ + w := by simp [w]
    have hν_sq : α ^ 2 + r₂ ^ 2 = ‖ν‖ ^ 2 := by
      have hpyth := norm_ortho_add_sq α 1 he₁_norm he₁_w
      rw [one_smul, ← hν_decomp, one_mul] at hpyth
      exact hpyth.symm
    let b₀ : Vec 3 := EuclideanSpace.single 0 1
    let b₁ : Vec 3 := EuclideanSpace.single 1 1
    have hb₀_norm : ‖b₀‖ = 1 := by simp [b₀]
    have hb₁_norm : ‖b₁‖ = 1 := by simp [b₁]
    have hb₀_b₁ : ⟪b₀, b₁⟫_ℝ = 0 := by
      simp [b₀, b₁, EuclideanSpace.inner_single_left]
    let u₃ : State 3 := (u.1, r₁ • b₀)
    let ν₃ : Vec 3 := α • b₀ + r₂ • b₁
    have hu₃_norm : ‖u₃.2‖ = r₁ := by
      rw [norm_smul, Real.norm_of_nonneg hr₁_pos.le, hb₀_norm, mul_one]
    have hu₃ : u₃ ∈ realizableSet 3 := by
      rw [mem_realizableSet, hu₃_norm]
      exact ⟨hu.1, hu.2⟩
    have hν₃ : ‖ν₃‖ ≤ 1 := by
      have hsq3 : ‖ν₃‖ ^ 2 ≤ 1 ^ 2 := by
        rw [norm_ortho_add_sq α r₂ hb₀_norm hb₀_b₁, hb₁_norm, mul_one, hν_sq]
        nlinarith [norm_nonneg ν, hν]
      nlinarith [norm_nonneg ν₃]
    have h3_res := mem_realizableSet_aux_of_dim_le_three (by norm_num) (by norm_num) hu₃ hν₃ hs
    rw [mem_realizableSet] at h3_res ⊢
    let v : Vec d := u.1⁻¹ • u.2
    let v₃ : Vec 3 := u₃.1⁻¹ • u₃.2
    have hv_norm : ‖v‖ = u.1⁻¹ * r₁ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.1.le)]
    have hv₃_norm : ‖v₃‖ = u.1⁻¹ * r₁ := by
      change ‖u.1⁻¹ • u₃.2‖ = u.1⁻¹ * r₁
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.1.le), hu₃_norm]
    have hv_ne : ‖v‖ ≠ 0 := by
      rw [hv_norm]; exact mul_ne_zero (inv_ne_zero hu.1.ne') hr₁_pos.ne'
    have hv₃_ne : ‖v₃‖ ≠ 0 := by
      rw [hv₃_norm]; exact mul_ne_zero (inv_ne_zero hu.1.ne') hr₁_pos.ne'
    let χ : ℝ := eddingtonFactor (u.1⁻¹ * r₁)
    have hv_eq : v = (u.1⁻¹ * r₁) • e₁ := by
      dsimp only [v]; rw [hu₂_eq, smul_smul]
    have hv₃_eq : v₃ = (u.1⁻¹ * r₁) • b₀ := by
      change u.1⁻¹ • (r₁ • b₀) = (u.1⁻¹ * r₁) • b₀
      rw [smul_smul]
    have hinner_u : ⟪u.2, ν⟫_ℝ = r₁ * α := by
      rw [hu₂_eq, hν_decomp, real_inner_smul_left, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, he₁_norm, he₁_w]
      ring
    have hinner_u₃ : ⟪u₃.2, ν₃⟫_ℝ = r₁ * α := by
      change ⟪r₁ • b₀, α • b₀ + r₂ • b₁⟫_ℝ = r₁ * α
      rw [real_inner_smul_left, inner_add_right,
        real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hb₀_norm, hb₀_b₁]
      ring
    have hfst_eq : (u + s • m1Flux u ν).1 = (u₃ + s • m1Flux u₃ ν₃).1 := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, m1Flux_fst, hinner_u, hinner_u₃]
      rfl
    have hinner_v : ⟪v, ν⟫_ℝ = (u.1⁻¹ * r₁) * α := by
      rw [hv_eq, hν_decomp, real_inner_smul_left, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, he₁_norm, he₁_w]
      ring
    have hinner_v₃ : ⟪v₃, ν₃⟫_ℝ = (u.1⁻¹ * r₁) * α := by
      rw [hv₃_eq, real_inner_smul_left, inner_add_right,
        real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hb₀_norm, hb₀_b₁]
      ring
    let A : ℝ := r₁ + s * (u.1 * ((1 - χ) / 2) * α + u.1 * ((3 * χ - 1) / 2) * α)
    let B : ℝ := s * (u.1 * ((1 - χ) / 2))
    have hsnd_u : (u + s • m1Flux u ν).2 = A • e₁ + B • w := by
      have hd := m1Flux_dir_decomp u ν
      dsimp only at hd
      change (m1Flux u ν).2 = (u.1 * ((1 - eddingtonFactor ‖v‖) / 2)) • ν +
        (if ‖v‖ = 0 then 0 else u.1 * ((3 * eddingtonFactor ‖v‖ - 1) / 2) *
          (⟪v, ν⟫_ℝ / ‖v‖ ^ 2)) • v at hd
      simp only [hv_ne, ↓reduceIte] at hd
      rw [hv_norm, hinner_v] at hd
      have hquot : (u.1⁻¹ * r₁ * α) / (u.1⁻¹ * r₁) ^ 2 * (u.1⁻¹ * r₁) = α := by
        field_simp [hu.1.ne', hr₁_pos.ne']
      rw [Prod.snd_add, Prod.smul_snd, hd]
      conv_lhs => arg 1; rw [hu₂_eq]
      conv_lhs => arg 2; rw [hν_decomp, hv_eq, smul_add, smul_add,
        smul_smul, smul_smul, smul_smul, smul_smul]
      have hcoef : (s * (u.1 * ((3 * χ - 1) / 2) * (u.1⁻¹ * r₁ * α / (u.1⁻¹ * r₁) ^ 2))) *
          (u.1⁻¹ * r₁) = s * (u.1 * ((3 * χ - 1) / 2) * α) := by
        calc (s * (u.1 * ((3 * χ - 1) / 2) * (u.1⁻¹ * r₁ * α / (u.1⁻¹ * r₁) ^ 2))) *
              (u.1⁻¹ * r₁)
            = s * (u.1 * ((3 * χ - 1) / 2)) *
                ((u.1⁻¹ * r₁ * α) / (u.1⁻¹ * r₁) ^ 2 * (u.1⁻¹ * r₁)) := by ring
          _ = s * (u.1 * ((3 * χ - 1) / 2)) * α := by rw [hquot]
          _ = s * (u.1 * ((3 * χ - 1) / 2) * α) := by ring
      dsimp only [A, B, χ] at hcoef ⊢
      rw [hcoef, smul_add, smul_smul, smul_smul, mul_add, add_smul]
      dsimp only [e₁]
      rw [smul_smul, smul_smul, smul_smul, add_smul,
        add_right_comm ((s * (u.1 * ((1 - eddingtonFactor (u.1⁻¹ * r₁)) / 2) * α * r₁⁻¹)) • u.2),
        ← add_assoc, ← add_smul, ← add_smul, smul_smul, smul_smul, ← add_smul, ← add_smul]
      congr 1
      ring
    have hsnd_u₃ : (u₃ + s • m1Flux u₃ ν₃).2 = A • b₀ + (B * r₂) • b₁ := by
      have hd3 := m1Flux_dir_decomp u₃ ν₃
      dsimp only at hd3
      change (m1Flux u₃ ν₃).2 = (u.1 * ((1 - eddingtonFactor ‖v₃‖) / 2)) • ν₃ +
        (if ‖v₃‖ = 0 then 0 else u.1 * ((3 * eddingtonFactor ‖v₃‖ - 1) / 2) *
          (⟪v₃, ν₃⟫_ℝ / ‖v₃‖ ^ 2)) • v₃ at hd3
      simp only [hv₃_ne, ↓reduceIte] at hd3
      rw [hv₃_norm, hinner_v₃] at hd3
      have hquot : (u.1⁻¹ * r₁ * α) / (u.1⁻¹ * r₁) ^ 2 * (u.1⁻¹ * r₁) = α := by
        field_simp [hu.1.ne', hr₁_pos.ne']
      rw [Prod.snd_add, Prod.smul_snd, hd3]
      change r₁ • b₀ + s • _ = _
      dsimp only [ν₃]
      rw [hv₃_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      have hcoef : (s * (u.1 * ((3 * χ - 1) / 2) * (u.1⁻¹ * r₁ * α / (u.1⁻¹ * r₁) ^ 2))) *
          (u.1⁻¹ * r₁) = s * (u.1 * ((3 * χ - 1) / 2) * α) := by
        calc (s * (u.1 * ((3 * χ - 1) / 2) * (u.1⁻¹ * r₁ * α / (u.1⁻¹ * r₁) ^ 2))) *
              (u.1⁻¹ * r₁)
            = s * (u.1 * ((3 * χ - 1) / 2)) *
                ((u.1⁻¹ * r₁ * α) / (u.1⁻¹ * r₁) ^ 2 * (u.1⁻¹ * r₁)) := by ring
          _ = s * (u.1 * ((3 * χ - 1) / 2)) * α := by rw [hquot]
          _ = s * (u.1 * ((3 * χ - 1) / 2) * α) := by ring
      dsimp only [A, B, χ] at hcoef ⊢
      rw [hcoef, smul_add, smul_smul, smul_smul, mul_add, add_smul, add_smul, mul_assoc,
        add_right_comm _ ((s * (u.1 * ((1 - eddingtonFactor (u.1⁻¹ * r₁)) / 2) * r₂)) • b₁),
        ← add_assoc, ← add_smul, ← add_smul]
      congr 1
      · congr 1; ring
    have hnorm_eq : ‖(u + s • m1Flux u ν).2‖ = ‖(u₃ + s • m1Flux u₃ ν₃).2‖ := by
      have hsq_u : ‖(u + s • m1Flux u ν).2‖ ^ 2 = A ^ 2 + (B * r₂) ^ 2 := by
        rw [hsnd_u]
        exact norm_ortho_add_sq A B he₁_norm he₁_w
      have hsq_u₃ : ‖(u₃ + s • m1Flux u₃ ν₃).2‖ ^ 2 = A ^ 2 + (B * r₂) ^ 2 := by
        rw [hsnd_u₃, norm_ortho_add_sq A (B * r₂) hb₀_norm hb₀_b₁, hb₁_norm, mul_one]
      nlinarith [norm_nonneg (u + s • m1Flux u ν).2, norm_nonneg (u₃ + s • m1Flux u₃ ν₃).2]
    rw [hfst_eq, hnorm_eq]
    exact h3_res

/-- **Lemma 1 (lines 476–481) in arbitrary dimension `d : ℕ`**:
for `u ∈ realizableSet d` and `ν : Vec d` with `‖ν‖ ≤ 1`, `u_+ = u + f(u) · ν ∈ realizableSet d`. -/
theorem auxPlusState_mem_realizableSet {d : ℕ} {u : State d} (hu : u ∈ realizableSet d)
    {ν : Vec d} (hν : ‖ν‖ ≤ 1) :
    auxPlusState u ν ∈ realizableSet d := by
  simpa [auxPlusState_def] using mem_realizableSet_aux_general hu hν (Or.inl rfl)

/-- **Lemma 1 (lines 476–481) in arbitrary dimension `d : ℕ`**:
for `u ∈ realizableSet d` and `ν : Vec d` with `‖ν‖ ≤ 1`, `u_- = u - f(u) · ν ∈ realizableSet d`. -/
theorem auxMinusState_mem_realizableSet {d : ℕ} {u : State d} (hu : u ∈ realizableSet d)
    {ν : Vec d} (hν : ‖ν‖ ≤ 1) :
    auxMinusState u ν ∈ realizableSet d := by
  simpa [auxMinusState_def, sub_eq_add_neg] using mem_realizableSet_aux_general hu hν (Or.inr rfl)

/-- **Theorem 1 (lines 500–516)**:
the low-order bar states `\bar{u}_{ij}` (Eq. (20)) are realizable
(`\bar{u}_{ij} ∈ realizableSet d`) whenever `u_i, u_j ∈ realizableSet d` and `‖c_{ij}‖ ≤ d_{ij}`. -/
theorem lowOrderBarState_mem_realizableSet {d : ℕ} {d_ij : ℝ} {c_ij : Vec d}
    (hdc : ‖c_ij‖ ≤ d_ij) {u_i u_j : State d}
    (hui : u_i ∈ realizableSet d) (huj : u_j ∈ realizableSet d) :
    lowOrderBarState d_ij c_ij u_i u_j ∈ realizableSet d := by
  have hd_nonneg : 0 ≤ d_ij := le_trans (norm_nonneg _) hdc
  rcases eq_or_lt_of_le hd_nonneg with hd0 | hdpos
  · have hc0 : c_ij = 0 := norm_le_zero_iff.mp (hd0 ▸ hdc)
    rw [← hd0, hc0, lowOrderBarState_zero, smul_add]
    exact convex_realizableSet d hui huj (by norm_num) (by norm_num) (by norm_num)
  · rw [lowOrderBarState_eq_midpoint_aux hdpos.ne' c_ij u_i u_j]
    have hν : ‖(1 / d_ij) • c_ij‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hdpos.le), one_div,
        inv_mul_le_iff₀ hdpos, mul_one]
      exact hdc
    exact convex_realizableSet d
      (auxPlusState_mem_realizableSet hui hν)
      (auxMinusState_mem_realizableSet huj hν)
      (by norm_num) (by norm_num) (by norm_num)

/-- Boundary bar state realizability (Remark 6, lines 551–555): for `u_i, \hat{u}_i ∈
realizableSet d`,
`‖n‖ ≤ 1`, and `1 ≤ \lambda_{\max}`, `\bar{u}_{i,\partial} ∈ realizableSet d`. -/
theorem boundaryBarState_mem_realizableSet {d : ℕ} {lamMax : ℝ} (hlam : 1 ≤ lamMax)
    {n : Vec d} (hn : ‖n‖ ≤ 1) {u_i u_ext : State d}
    (hui : u_i ∈ realizableSet d) (huext : u_ext ∈ realizableSet d) :
    boundaryBarState lamMax n u_i u_ext ∈ realizableSet d :=
  lowOrderBarState_mem_realizableSet (hn.trans hlam) hui huext

end RealizableBarStates

/-! ### 3. Homogeneous, Source-Driven, and Reactive Low-Order Stages (Section 3) -/

section LowOrderStages

variable {I : Type*} {d : ℕ}

/-- Homogeneous forward Euler low-order stage Eq. (24) (line 538):
`u_i^{\mathrm{SSP,H}} = u_i + \frac{\Delta t}{m_i} \sum_{j \in \mathcal{N}_i^*} 2 d_{ij}
(\bar{u}_{ij} - u_i)`. -/
@[nolint defsWithUnderscore]
def homoEulerStage [Fintype I] (φ : I → Vec d → ℝ) (m_i dt : ℝ)
    (d_op : I → I → ℝ) (c : I → I → Vec d) (u : I → State d) (i : I) : State d :=
  u i + (dt / m_i) •
    ∑ j ∈ strictStencil φ i,
      (2 * d_op i j) • (lowOrderBarState (d_op i j) (c i j) (u i) (u j) - u i)

/-- Definitional unfolding of `homoEulerStage`. -/
theorem homoEulerStage_def [Fintype I] (φ : I → Vec d → ℝ) (m_i dt : ℝ)
    (d_op : I → I → ℝ) (c : I → I → Vec d) (u : I → State d) (i : I) :
    homoEulerStage φ m_i dt d_op c u i =
      u i + (dt / m_i) •
        ∑ j ∈ strictStencil φ i,
          (2 * d_op i j) • (lowOrderBarState (d_op i j) (c i j) (u i) (u j) - u i) :=
  by rfl

/-- Convex-combination rewrite Eq. (24) (line 539):
`u_i^{\mathrm{SSP,H}} = \left(1 - \frac{2\Delta t}{m_i}\sum_{j \in \mathcal{N}_i^*} d_{ij}\right)
u_i + \sum_{j \in \mathcal{N}_i^*} \frac{2\Delta t d_{ij}}{m_i} \bar{u}_{ij}`. -/
theorem homoEulerStage_eq_convexComb [Fintype I] (φ : I → Vec d → ℝ) (m_i dt : ℝ)
    (d_op : I → I → ℝ) (c : I → I → Vec d) (u : I → State d) (i : I) :
    homoEulerStage φ m_i dt d_op c u i =
      (1 - (2 * dt / m_i) * ∑ j ∈ strictStencil φ i, d_op i j) • u i +
        ∑ j ∈ strictStencil φ i,
          ((2 * dt * d_op i j) / m_i) • lowOrderBarState (d_op i j) (c i j) (u i) (u j) := by
  rw [homoEulerStage_def]
  have hsum :
      (dt / m_i) • ∑ j ∈ strictStencil φ i,
        (2 * d_op i j) • (lowOrderBarState (d_op i j) (c i j) (u i) (u j) - u i) =
      (∑ j ∈ strictStencil φ i,
        ((2 * dt * d_op i j) / m_i) • lowOrderBarState (d_op i j) (c i j) (u i) (u j)) -
      ((2 * dt / m_i) * ∑ j ∈ strictStencil φ i, d_op i j) • u i := by
    rw [Finset.smul_sum]
    have hterm : ∀ j ∈ strictStencil φ i,
        (dt / m_i) • ((2 * d_op i j) • (lowOrderBarState (d_op i j) (c i j) (u i) (u j) - u i)) =
          ((2 * dt * d_op i j) / m_i) • lowOrderBarState (d_op i j) (c i j) (u i) (u j) -
            ((2 * dt * d_op i j) / m_i) • u i := fun j _ ↦ by
      rw [smul_smul, smul_sub]
      congr 1 <;> ring_nf
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_smul]
    congr 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, sub_smul, one_smul]
  abel

/-- **Homogeneous Low-Order Stage IDP Property (lines 542–550)**:
under the CFL-like condition Eq. (25),
`\frac{2\Delta t}{m_i}\sum_{j \in \mathcal{N}_i^*} d_{ij} \le 1`,
if `u_j ∈ realizableSet d` for all `j ∈ stencil φ i` and `‖c_{ij}‖ ≤ d_{ij}` for all
`j ∈ strictStencil φ i`, then `homoEulerStage φ m_i dt d_op c u i ∈ realizableSet d`. -/
theorem homoEulerStage_mem_realizableSet [Fintype I] {φ : I → Vec d → ℝ} {i : I}
    {m_i dt : ℝ} (hm : 0 < m_i) (hdt : 0 ≤ dt)
    {d_op : I → I → ℝ} {c : I → I → Vec d}
    (hdc : ∀ j ∈ strictStencil φ i, ‖c i j‖ ≤ d_op i j)
    (hcfl : (2 * dt / m_i) * ∑ j ∈ strictStencil φ i, d_op i j ≤ 1)
    {u : I → State d} (hu : ∀ j ∈ stencil φ i, u j ∈ realizableSet d)
    (hi : i ∈ stencil φ i) :
    homoEulerStage φ m_i dt d_op c u i ∈ realizableSet d := by
  classical
  rw [homoEulerStage_eq_convexComb]
  let S := strictStencil φ i
  let w₀ : ℝ := 1 - (2 * dt / m_i) * ∑ j ∈ S, d_op i j
  let w : I → ℝ := fun j ↦ (2 * dt * d_op i j) / m_i
  have hw₀ : 0 ≤ w₀ := sub_nonneg.mpr hcfl
  have hw : ∀ j ∈ S, 0 ≤ w j := fun j hj ↦ by
    have hd_nn : 0 ≤ d_op i j := le_trans (norm_nonneg _) (hdc j hj)
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hdt) hd_nn) hm.le
  have hsum_w : w₀ + ∑ j ∈ S, w j = 1 := by
    simp only [w₀, w, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  have hbar_real : ∀ j ∈ S, lowOrderBarState (d_op i j) (c i j) (u i) (u j) ∈ realizableSet d :=
    fun j hj ↦ lowOrderBarState_mem_realizableSet (hdc j hj)
      (hu i hi) (hu j (strictStencil_subset_stencil φ i hj))
  have hconv := (convex_realizableSet d).sum_mem
    (t := insert i S)
    (w := fun j ↦ if j = i then w₀ else w j)
    (z := fun j ↦ if j = i then u i else lowOrderBarState (d_op i j) (c i j) (u i) (u j))
    (fun j hj ↦ by
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · simp [hw₀]
      · have hne : j ≠ i := (mem_strictStencil_iff.mp hjS).1
        simp [hne, hw j hjS])
    (by
      rw [Finset.sum_insert (notMem_strictStencil_self (φ := φ) (i := i))]
      simp only [↓reduceIte]
      have hsum_eq : ∑ j ∈ S, (if j = i then w₀ else w j) = ∑ j ∈ S, w j :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hne : j ≠ i := (mem_strictStencil_iff.mp hj).1
          simp [hne]
      rw [hsum_eq]
      exact hsum_w)
    (fun j hj ↦ by
      rcases Finset.mem_insert.mp hj with hji | hjS
      · simp [hji, hu i hi]
      · have hne : j ≠ i := (mem_strictStencil_iff.mp hjS).1
        simp [hne, hbar_real j hjS])
  rw [Finset.sum_insert (notMem_strictStencil_self (φ := φ) (i := i))] at hconv
  simp only [↓reduceIte] at hconv
  have hsum_z :
      ∑ j ∈ S, (if j = i then w₀ else w j) •
        (if j = i then u i else lowOrderBarState (d_op i j) (c i j) (u i) (u j)) =
      ∑ j ∈ S, w j • lowOrderBarState (d_op i j) (c i j) (u i) (u j) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hne : j ≠ i := (mem_strictStencil_iff.mp hj).1
      simp [hne]
  rw [hsum_z] at hconv
  exact hconv

/-- Nodal particle source load state `s_i = (s_i^{(0)}, s_i^{(1)})` (Eq. (16),
lines 564–570). -/
@[nolint defsWithUnderscore]
def sourceLoadState (D : Set (Vec d)) (φ : I → Vec d → ℝ) (q : Vec d → State d) (i : I) :
    State d :=
  (sourceLoadScalar D φ (fun x ↦ (q x).1) i, sourceLoadVec D φ (fun x ↦ (q x).2) i)

/-- Definitional unfolding of `sourceLoadState`. -/
theorem sourceLoadState_def (D : Set (Vec d)) (φ : I → Vec d → ℝ) (q : Vec d → State d) (i : I) :
    sourceLoadState D φ q i =
      (sourceLoadScalar D φ (fun x ↦ (q x).1) i, sourceLoadVec D φ (fun x ↦ (q x).2) i) :=
  by rfl

@[simp, grind =]
theorem sourceLoadState_fst (D : Set (Vec d)) (φ : I → Vec d → ℝ) (q : Vec d → State d) (i : I) :
    (sourceLoadState D φ q i).1 = sourceLoadScalar D φ (fun x ↦ (q x).1) i :=
  by rfl

@[simp, grind =]
theorem sourceLoadState_snd (D : Set (Vec d)) (φ : I → Vec d → ℝ) (q : Vec d → State d) (i : I) :
    (sourceLoadState D φ q i).2 = sourceLoadVec D φ (fun x ↦ (q x).2) i :=
  by rfl

/-- **Source Load Realizability (lines 560–570 & Remark 7)**:
if `0 ≤ φ i x` and `q x ∈ closedRealizableSet d` for all `x ∈ D` (including boundary sources
`q x ∈ frontier (realizableSet d)`), then `sourceLoadState D φ q i ∈ closedRealizableSet d`. -/
theorem sourceLoadState_mem_closedRealizableSet {D : Set (Vec d)}
    {φ : I → Vec d → ℝ} {q : Vec d → State d} {i : I}
    (hφ : ∀ x ∈ D, 0 ≤ φ i x) (hq : ∀ x ∈ D, q x ∈ closedRealizableSet d)
    (hq0 : IntegrableOn (fun x ↦ φ i x * (q x).1) D) :
    sourceLoadState D φ q i ∈ closedRealizableSet d := by
  rw [mem_closedRealizableSet, sourceLoadState_fst, sourceLoadState_snd]
  refine ⟨?_, norm_sourceLoadVec_le_sourceLoadScalar hφ
    (fun x hx ↦ (mem_closedRealizableSet.mp (hq x hx)).2) hq0⟩
  rw [sourceLoadScalar_def, ← lumpedScalarReaction_def]
  exact lumpedScalarReaction_nonneg hφ (fun x hx ↦ (mem_closedRealizableSet.mp (hq x hx)).1)

/-- Forward Euler low-order stage with particle source Eq. (26) (lines
573–578):
`u_i^{\mathrm{SSP,S}} = u_i + \frac{\Delta t}{m_i}\left(\sum_{j \in \mathcal{N}_i^*} 2
d_{ij}(\bar{u}_{ij} - u_i) + s_i\right)`. -/
@[nolint defsWithUnderscore]
def sourceEulerStage [Fintype I] (φ : I → Vec d → ℝ) (m_i dt : ℝ)
    (d_op : I → I → ℝ) (c : I → I → Vec d) (u : I → State d) (s_i : State d) (i : I) : State d :=
  u i + (dt / m_i) •
    ((∑ j ∈ strictStencil φ i,
        (2 * d_op i j) • (lowOrderBarState (d_op i j) (c i j) (u i) (u j) - u i)) + s_i)

/-- Definitional unfolding of `sourceEulerStage`. -/
theorem sourceEulerStage_def [Fintype I] (φ : I → Vec d → ℝ) (m_i dt : ℝ)
    (d_op : I → I → ℝ) (c : I → I → Vec d) (u : I → State d) (s_i : State d) (i : I) :
    sourceEulerStage φ m_i dt d_op c u s_i i =
      u i + (dt / m_i) •
        ((∑ j ∈ strictStencil φ i,
            (2 * d_op i j) • (lowOrderBarState (d_op i j) (c i j) (u i) (u j) - u i)) + s_i) :=
  by rfl

/-- Additive decomposition Eq. (26) (line 576):
`u_i^{\mathrm{SSP,S}} = u_i^{\mathrm{SSP,H}} + \frac{\Delta t}{m_i} s_i`. -/
theorem sourceEulerStage_eq_homoEulerStage_add [Fintype I] (φ : I → Vec d → ℝ) (m_i dt : ℝ)
    (d_op : I → I → ℝ) (c : I → I → Vec d) (u : I → State d) (s_i : State d) (i : I) :
    sourceEulerStage φ m_i dt d_op c u s_i i =
      homoEulerStage φ m_i dt d_op c u i + (dt / m_i) • s_i := by
  rw [sourceEulerStage_def, homoEulerStage_def, smul_add, add_assoc]

/-- **Particle-Source Low-Order Stage IDP Property (lines 579–594)**:
for `s_i ∈ closedRealizableSet d`, `0 ≤ dt`, `0 < m_i`, and CFL condition Eq. (25),
`sourceEulerStage φ m_i dt d_op c u s_i i ∈ realizableSet d`.
(Note: `main.tex` line 586 prints `|\boldsymbol{\psi}_i^{(1),\mathrm{SSP,S}}|` on the right-hand
side of the first inequality; the proof below establishes the intended bound via the homogeneous
intermediate state `homoEulerStage`.) -/
theorem sourceEulerStage_mem_realizableSet [Fintype I] {φ : I → Vec d → ℝ} {i : I}
    {m_i dt : ℝ} (hm : 0 < m_i) (hdt : 0 ≤ dt)
    {d_op : I → I → ℝ} {c : I → I → Vec d}
    (hdc : ∀ j ∈ strictStencil φ i, ‖c i j‖ ≤ d_op i j)
    (hcfl : (2 * dt / m_i) * ∑ j ∈ strictStencil φ i, d_op i j ≤ 1)
    {u : I → State d} (hu : ∀ j ∈ stencil φ i, u j ∈ realizableSet d)
    (hi : i ∈ stencil φ i) {s_i : State d} (hs : s_i ∈ closedRealizableSet d) :
    sourceEulerStage φ m_i dt d_op c u s_i i ∈ realizableSet d := by
  rw [sourceEulerStage_eq_homoEulerStage_add]
  exact add_mem_realizableSet_of_mem_closed
    (homoEulerStage_mem_realizableSet hm hdt hdc hcfl hu hi)
    (smul_mem_closedRealizableSet (div_nonneg hdt hm.le) hs)

/-- Implicit reactive scaling operator `\tilde{u}_i = \left(\frac{m_i}{m_i + \Delta t
m_i^{\sigma_a}} \psi_i^{(0)}, \frac{m_i}{m_i + \Delta t m_i^{\sigma_t}}
\boldsymbol{\psi}_i^{(1)}\right)`
(Eq. (28), lines 616–619). -/
@[nolint defsWithUnderscore]
def reactionScaleState (m_i m_σa m_σt dt : ℝ) (u : State d) : State d :=
  ((m_i / (m_i + dt * m_σa)) * u.1, (m_i / (m_i + dt * m_σt)) • u.2)

/-- Definitional unfolding of `reactionScaleState`. -/
theorem reactionScaleState_def (m_i m_σa m_σt dt : ℝ) (u : State d) :
    reactionScaleState m_i m_σa m_σt dt u =
      ((m_i / (m_i + dt * m_σa)) * u.1, (m_i / (m_i + dt * m_σt)) • u.2) :=
  by rfl

@[simp, grind =]
theorem reactionScaleState_fst (m_i m_σa m_σt dt : ℝ) (u : State d) :
    (reactionScaleState m_i m_σa m_σt dt u).1 = (m_i / (m_i + dt * m_σa)) * u.1 :=
  by rfl

@[simp, grind =]
theorem reactionScaleState_snd (m_i m_σa m_σt dt : ℝ) (u : State d) :
    (reactionScaleState m_i m_σa m_σt dt u).2 = (m_i / (m_i + dt * m_σt)) • u.2 :=
  by rfl

/-- **Lemma 2 (lines 612–636)**:
if `u_i ∈ realizableSet d`, `0 < m_i`, `0 ≤ dt`, `0 ≤ m_i^{\sigma_a}`, and
`m_i^{\sigma_a} ≤ m_i^{\sigma_t}` (which follows from `\sigma_t = \sigma_a + \sigma_s` with
`\sigma_s ≥ 0`), then `reactionScaleState m_i m_σa m_σt dt u_i ∈ realizableSet d`. -/
theorem reactionScaleState_mem_realizableSet {m_i m_σa m_σt dt : ℝ}
    (hm : 0 < m_i) (hdt : 0 ≤ dt) (hσa : 0 ≤ m_σa) (hσat : m_σa ≤ m_σt)
    {u : State d} (hu : u ∈ realizableSet d) :
    reactionScaleState m_i m_σa m_σt dt u ∈ realizableSet d := by
  rw [mem_realizableSet] at hu ⊢
  rw [reactionScaleState_fst, reactionScaleState_snd]
  have hden_a : 0 < m_i + dt * m_σa := by nlinarith
  have hden_t : 0 < m_i + dt * m_σt := by nlinarith
  have hfac_a : 0 < m_i / (m_i + dt * m_σa) := div_pos hm hden_a
  have hfac_t : 0 ≤ m_i / (m_i + dt * m_σt) := div_nonneg hm.le hden_t.le
  have hfac_le : m_i / (m_i + dt * m_σt) ≤ m_i / (m_i + dt * m_σa) :=
    div_le_div_of_nonneg_left hm.le hden_a (by nlinarith)
  refine ⟨mul_pos hfac_a hu.1, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg hfac_t]
  calc (m_i / (m_i + dt * m_σt)) * ‖u.2‖
      ≤ (m_i / (m_i + dt * m_σa)) * ‖u.2‖ :=
        mul_le_mul_of_nonneg_right hfac_le (norm_nonneg _)
    _ < (m_i / (m_i + dt * m_σa)) * u.1 :=
        mul_lt_mul_of_pos_left hu.2 hfac_a

/-- Full implicit-explicit low-order stage Eq. (27) (lines 603–608):
`u_i^{\mathrm{SSP,R}} = \frac{m_i}{m_i + \Delta t m_i^{\tilde\sigma}} u_i^{\mathrm{SSP,S}}`. -/
@[nolint defsWithUnderscore]
def fullLowOrderStage [Fintype I] (φ : I → Vec d → ℝ) (m_i m_σa m_σt dt : ℝ)
    (d_op : I → I → ℝ) (c : I → I → Vec d) (u : I → State d) (s_i : State d) (i : I) : State d :=
  reactionScaleState m_i m_σa m_σt dt (sourceEulerStage φ m_i dt d_op c u s_i i)

/-- Definitional unfolding of `fullLowOrderStage`. -/
theorem fullLowOrderStage_def [Fintype I] (φ : I → Vec d → ℝ) (m_i m_σa m_σt dt : ℝ)
    (d_op : I → I → ℝ) (c : I → I → Vec d) (u : I → State d) (s_i : State d) (i : I) :
    fullLowOrderStage φ m_i m_σa m_σt dt d_op c u s_i i =
      reactionScaleState m_i m_σa m_σt dt (sourceEulerStage φ m_i dt d_op c u s_i i) :=
  by rfl

/-- **Full Low-Order Implicit-Explicit Stage IDP Theorem (lines 638–640)**:
under the CFL condition Eq. (25), realizable nodal states `u_j ∈ realizableSet d`,
`‖c_{ij}‖ ≤ d_{ij}`, admissible source `s_i ∈ closedRealizableSet d`, and `0 ≤ m_i^{\sigma_a} ≤
m_i^{\sigma_t}`,
the full low-order stage Eq. (27) satisfies `u_i^{\mathrm{SSP,R}} ∈ realizableSet d`. -/
theorem fullLowOrderStage_mem_realizableSet [Fintype I] {φ : I → Vec d → ℝ} {i : I}
    {m_i m_σa m_σt dt : ℝ} (hm : 0 < m_i) (hdt : 0 ≤ dt)
    (hσa : 0 ≤ m_σa) (hσat : m_σa ≤ m_σt)
    {d_op : I → I → ℝ} {c : I → I → Vec d}
    (hdc : ∀ j ∈ strictStencil φ i, ‖c i j‖ ≤ d_op i j)
    (hcfl : (2 * dt / m_i) * ∑ j ∈ strictStencil φ i, d_op i j ≤ 1)
    {u : I → State d} (hu : ∀ j ∈ stencil φ i, u j ∈ realizableSet d)
    (hi : i ∈ stencil φ i) {s_i : State d} (hs : s_i ∈ closedRealizableSet d) :
    fullLowOrderStage φ m_i m_σa m_σt dt d_op c u s_i i ∈ realizableSet d :=
  reactionScaleState_mem_realizableSet hm hdt hσa hσat
    (sourceEulerStage_mem_realizableSet hm hdt hdc hcfl hu hi hs)

/-- Generic forward-Euler SSP-RK rewrite (Remark 8, lines 642–651): for `0 < dt`, each component of
`fullLowOrderStage` takes the explicit increment form `u_i + \Delta t g_i(u)`. -/
theorem fullLowOrderStage_eq_sspRewrite [Fintype I] (φ : I → Vec d → ℝ)
    {m_i m_σa m_σt dt : ℝ} (hm : 0 < m_i) (hdt : 0 < dt) (hσa : 0 ≤ m_σa) (hσt : 0 ≤ m_σt)
    (d_op : I → I → ℝ) (c : I → I → Vec d) (u : I → State d) (s_i : State d) (i : I) :
    let rhs := (∑ j ∈ strictStencil φ i,
      (2 * d_op i j) • (lowOrderBarState (d_op i j) (c i j) (u i) (u j) - u i)) + s_i
    fullLowOrderStage φ m_i m_σa m_σt dt d_op c u s_i i =
      u i + dt •
        (((1 / dt) * (m_i / (m_i + dt * m_σa) - 1) * (u i).1 +
            (1 / (m_i + dt * m_σa)) * rhs.1),
         ((1 / dt) * (m_i / (m_i + dt * m_σt) - 1)) • (u i).2 +
            (1 / (m_i + dt * m_σt)) • rhs.2) := by
  dsimp only
  have hden_a : m_i + dt * m_σa ≠ 0 := by nlinarith
  have hden_t : m_i + dt * m_σt ≠ 0 := by nlinarith
  rw [fullLowOrderStage_def, sourceEulerStage_def, reactionScaleState_def]
  refine Prod.ext ?_ ?_
  · change (m_i / (m_i + dt * m_σa)) *
        ((u i).1 + (dt / m_i) *
          ((∑ j ∈ strictStencil φ i,
              (2 * d_op i j) • (lowOrderBarState (d_op i j) (c i j) (u i) (u j) - u i)) + s_i).1) =
      (u i).1 + dt * ((1 / dt) * (m_i / (m_i + dt * m_σa) - 1) * (u i).1 +
        (1 / (m_i + dt * m_σa)) *
          ((∑ j ∈ strictStencil φ i,
              (2 * d_op i j) • (lowOrderBarState (d_op i j) (c i j) (u i) (u j) - u i)) + s_i).1)
    field_simp [hm.ne', hdt.ne', hden_a]
    ring
  · ext k
    change (m_i / (m_i + dt * m_σt)) *
        ((u i).2.ofLp k + (dt / m_i) *
          ((∑ j ∈ strictStencil φ i,
              (2 * d_op i j) • (lowOrderBarState (d_op i j) (c i j) (u i) (u j) - u i)) +
            s_i).2.ofLp k) =
      (u i).2.ofLp k + dt * (((1 / dt) * (m_i / (m_i + dt * m_σt) - 1)) * (u i).2.ofLp k +
        (1 / (m_i + dt * m_σt)) *
          ((∑ j ∈ strictStencil φ i,
              (2 * d_op i j) • (lowOrderBarState (d_op i j) (c i j) (u i) (u j) - u i)) +
            s_i).2.ofLp k)
    field_simp [hm.ne', hdt.ne', hden_t]
    ring

/-- Two-stage explicit SSP-RK2 (Heun's method, Section 5 line 844) convex-combination preservation:
if a stage operator `S` preserves `realizableSet d` on every node, then Heun's update
`u^{(1)} = S(u^n)`, `u^{n+1} = \frac{1}{2} u^n + \frac{1}{2} S(u^{(1)})` preserves
`realizableSet d`. -/
theorem sspRK2HeunStage_mem_realizableSet (S : (I → State d) → I → State d)
    (hS : ∀ w : I → State d, (∀ j, w j ∈ realizableSet d) → ∀ j, S w j ∈ realizableSet d)
    {u : I → State d} (hu : ∀ j, u j ∈ realizableSet d) (i : I) :
    (1 / 2 : ℝ) • u i + (1 / 2 : ℝ) • S (S u) i ∈ realizableSet d :=
  convex_realizableSet d (hu i) (hS (S u) (hS u hu) i) (by norm_num) (by norm_num) (by norm_num)

end LowOrderStages

end Papers.arxiv_2509_07689

end
