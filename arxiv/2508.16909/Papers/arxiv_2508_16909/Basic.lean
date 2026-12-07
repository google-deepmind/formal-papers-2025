module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shifan Kang, Bingsong Long, Hairong Yuan,
   "Hypersonic similarity law for steady compressible Euler flows past slender bodies within the
   framework of Radon measure solutions", arXiv:2508.16909, https://arxiv.org/abs/2508.16909.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2508_16909.HyperbolicStructure

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Thermodynamics, Hypersonic Limit Equivalences, Domains, and Slip Conditions

Equations of state, oncoming supersonic flow identities, fixed-$K$ hypersonic limit equivalences,
curved wedge and axisymmetric cone domains, inward unit normals, and slip boundary conditions under
standard Lean axioms.

## Main declarations

* Thermodynamics & hypersonic limit: `eulerPressure2D`, `scaledEulerPressure2D`,
  `eulerPressure3D`, `scaledEulerPressure3D`, `hsdPressure3D`, `oncomingEnthalpy`,
  `oncomingPressure`, `scaledOncomingEnthalpy`, `scaledOncomingPressure`, `prop_inv_mach_sq_eq`,
  `hypersonic_limit_iff_slenderness_zero`, `hypersonic_limit_iff_gamma_tendsto_one`,
  `hypersonic_limit_iff_enthalpy_tendsto_zero`.
* Domains, normals & slip conditions: `bSlope`, `bCurv`, `epigraphDomain`, `epigraphBoundary`,
  `epigraphClosed`, `wedgeDomain`, `wedgeBoundary`, `wedgeScaledDomain`, `wedgeScaledBoundary`,
  `coneDomainCyl`, `coneBoundaryCyl`, `coneScaledDomainCyl`, `coneScaledBoundaryCyl`,
  `epigraphNormal`, `wedgeNormal`, `wedgeScaledNormal`, `IsWedgeSlip`, `IsWedgeScaledSlip`,
  `IsWedgeHSDSlip`, `coneDomain3D`, `coneBoundary3D`, `coneScaledDomain3D`,
  `coneScaledBoundary3D`, `IsConeSlip3D`, `IsConeHSDSlip3D`.

## Source correspondence

Corresponds to `arXiv:2508.16909v2` (`Main-v6.tex`):
- Section 2.1 (`Main-v6.tex:138–353`): `\label{state eq}`, `\label{slip boundary}`,
  `\label{E p for onflow}`, `\label{state eq scaling}`, `\label{E p for onflow scaling}`,
  `\label{domain scaling}`, `\label{slip boundary scaling}`, `\label{prop 2D-Euler eq}`,
  `\label{Diff type for hl}`, `\label{state eq for hsd}`, `\label{slip condition for hsd}`.
- Section 4.1 (`Main-v6.tex:922–1068`): `\label{domaineq}`, `\label{boundaryeq}`,
  `\label{state_eq 3D}`, `\label{slipcondition 3D}`, `\label{oncoming E,p}`,
  `\label{3.9}`, `\label{domainboundaryeq}`, `\label{oncoming flow_hsd 3D}`,
  `\label{hsd state eq 3D}`, `\label{slip boundary_hsd 3D}`.

## Formalization Notes

- **Coefficient typo in `\label{Diff type for hl}` (`arXiv:2508.16909v2`, `Main-v6.tex:278`)**:
  Inverting $\bar{E}_\infty = 2 / ((\gamma - 1) K^2)$ yields $K^2 = 2 / ((\gamma - 1)
  \bar{E}_\infty)$ (`similarityParam_sq_eq_two_div_scaledOncomingEnthalpy`) rather than
  $1 / ((\gamma - 1)\bar{E}_\infty)$; both fixed-$\tau$ limit equivalences hold unchanged.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_16909

open Filter MeasureTheory Set Topology

/-! ### 1. Equations of state, oncoming flow, and hypersonic limit equivalences -/

/-- Two-dimensional polytropic Euler pressure
$p = \frac{\gamma-1}{\gamma}\rho(E - \frac{1}{2}(u^2+v^2))$. -/
def eulerPressure2D (γ ρ u v E : ℝ) : ℝ := (γ - 1) / γ * ρ * (E - (u ^ 2 + v ^ 2) / 2)
/-- Two-dimensional scaled Euler pressure. -/
def scaledEulerPressure2D (γ τ ρ u v E : ℝ) : ℝ :=
  (γ - 1) / (2 * γ) * ρ * (E - 2 * u - v ^ 2 - τ ^ 2 * u ^ 2)
/-- Three-dimensional polytropic Euler pressure. -/
def eulerPressure3D (γ ρ u v w E : ℝ) : ℝ := (γ - 1) / γ * ρ * (E - (u ^ 2 + v ^ 2 + w ^ 2) / 2)
/-- Three-dimensional scaled Euler pressure. -/
def scaledEulerPressure3D (γ τ ρ u v w E : ℝ) : ℝ :=
  (γ - 1) / (2 * γ) * ρ * (E - 2 * u - v ^ 2 - w ^ 2 - τ ^ 2 * u ^ 2)
/-- Three-dimensional HSD pressure. -/
def hsdPressure3D (γ ρ u v w E : ℝ) : ℝ :=
  (γ - 1) / (2 * γ) * ρ * (E - 2 * u - v ^ 2 - w ^ 2)
/-- Oncoming specific total enthalpy $E_\infty$. -/
def oncomingEnthalpy (γ K τ u_inf : ℝ) : ℝ :=
  (1 / 2) * u_inf ^ 2 * (1 + 2 * τ ^ 2 / ((γ - 1) * K ^ 2))
/-- Oncoming scalar pressure $p_\infty = \frac{\rho_\infty u_\infty^2 \tau^2}{\gamma K^2}$. -/
def oncomingPressure (γ K τ ρ_inf u_inf : ℝ) : ℝ := ρ_inf * u_inf ^ 2 * τ ^ 2 / (γ * K ^ 2)
/-- Scaled oncoming total enthalpy $\bar{E}_\infty = \frac{2}{(\gamma - 1) K^2}$. -/
def scaledOncomingEnthalpy (γ K : ℝ) : ℝ := 2 / ((γ - 1) * K ^ 2)
/-- Scaled oncoming scalar pressure $\bar{p}_\infty = \frac{1}{\gamma K^2}$. -/
def scaledOncomingPressure (γ K : ℝ) : ℝ := 1 / (γ * K ^ 2)

section ThermoAPI
@[simp, grind =] theorem eulerPressure2D_def (γ ρ u v E : ℝ) :
    eulerPressure2D γ ρ u v E = (γ - 1) / γ * ρ * (E - (u ^ 2 + v ^ 2) / 2) := rfl
@[simp, grind =] theorem scaledEulerPressure2D_def (γ τ ρ u v E : ℝ) :
    scaledEulerPressure2D γ τ ρ u v E =
      (γ - 1) / (2 * γ) * ρ * (E - 2 * u - v ^ 2 - τ ^ 2 * u ^ 2) := rfl
@[simp, grind =] theorem eulerPressure3D_def (γ ρ u v w E : ℝ) :
    eulerPressure3D γ ρ u v w E = (γ - 1) / γ * ρ * (E - (u ^ 2 + v ^ 2 + w ^ 2) / 2) := rfl
@[simp, grind =] theorem scaledEulerPressure3D_def (γ τ ρ u v w E : ℝ) :
    scaledEulerPressure3D γ τ ρ u v w E =
      (γ - 1) / (2 * γ) * ρ * (E - 2 * u - v ^ 2 - w ^ 2 - τ ^ 2 * u ^ 2) := rfl
@[simp, grind =] theorem hsdPressure3D_def (γ ρ u v w E : ℝ) :
    hsdPressure3D γ ρ u v w E = (γ - 1) / (2 * γ) * ρ * (E - 2 * u - v ^ 2 - w ^ 2) := rfl
@[simp, grind =] theorem oncomingEnthalpy_def (γ K τ u_inf : ℝ) :
    oncomingEnthalpy γ K τ u_inf = (1 / 2) * u_inf ^ 2 * (1 + 2 * τ ^ 2 / ((γ - 1) * K ^ 2)) := rfl
@[simp, grind =] theorem oncomingPressure_def (γ K τ ρ_inf u_inf : ℝ) :
    oncomingPressure γ K τ ρ_inf u_inf = ρ_inf * u_inf ^ 2 * τ ^ 2 / (γ * K ^ 2) := rfl
@[simp, grind =] theorem scaledOncomingEnthalpy_def (γ K : ℝ) :
    scaledOncomingEnthalpy γ K = 2 / ((γ - 1) * K ^ 2) := rfl
@[simp, grind =] theorem scaledOncomingPressure_def (γ K : ℝ) :
    scaledOncomingPressure γ K = 1 / (γ * K ^ 2) := rfl

/-- The 2D polytropic state equation evaluates the oncoming state to $p_\infty$. -/
theorem eulerPressure2D_oncoming {γ K : ℝ} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) (hK : K ≠ 0)
    (τ ρ_inf u_inf : ℝ) :
    eulerPressure2D γ ρ_inf u_inf 0 (oncomingEnthalpy γ K τ u_inf) =
      oncomingPressure γ K τ ρ_inf u_inf := by
  have hγ1' := sub_ne_zero.mpr hγ1
  simp only [eulerPressure2D_def, oncomingEnthalpy_def, oncomingPressure_def]
  field_simp [hγ0, hγ1', hK]; ring
/-- The 3D polytropic state equation evaluates the oncoming state to $p_\infty$. -/
theorem eulerPressure3D_oncoming {γ K : ℝ} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) (hK : K ≠ 0)
    (τ ρ_inf u_inf : ℝ) :
    eulerPressure3D γ ρ_inf u_inf 0 0 (oncomingEnthalpy γ K τ u_inf) =
      oncomingPressure γ K τ ρ_inf u_inf := by
  have hγ1' := sub_ne_zero.mpr hγ1
  simp only [eulerPressure3D_def, oncomingEnthalpy_def, oncomingPressure_def]
  field_simp [hγ0, hγ1', hK]; ring
/-- The 2D HSD state equation evaluates the scaled oncoming state to $\bar{p}_\infty$. -/
theorem hsdPressure2D_oncoming {γ K : ℝ} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) (hK : K ≠ 0) :
    hsdPressure2D γ 1 0 0 (scaledOncomingEnthalpy γ K) = scaledOncomingPressure γ K := by
  have hγ1' := sub_ne_zero.mpr hγ1
  simp only [hsdPressure2D_def, scaledOncomingEnthalpy_def, scaledOncomingPressure_def]
  field_simp [hγ0, hγ1', hK]; ring

/-- Non-dimensional scaling of oncoming enthalpy recovers $\bar{E}_\infty$. -/
theorem scaledOncomingEnthalpy_eq {γ K τ u_inf : ℝ} (hγ1 : γ ≠ 1) (hK : K ≠ 0)
    (hτ : τ ≠ 0) (hu : u_inf ≠ 0) :
    (2 * oncomingEnthalpy γ K τ u_inf - u_inf ^ 2) / (u_inf ^ 2 * τ ^ 2) =
      scaledOncomingEnthalpy γ K := by
  have hγ1' := sub_ne_zero.mpr hγ1
  simp only [oncomingEnthalpy_def, scaledOncomingEnthalpy_def]; field_simp [hγ1', hK, hτ, hu]; ring

/-- Non-dimensional scaling of oncoming pressure recovers $\bar{p}_\infty$. -/
theorem scaledOncomingPressure_eq {γ K M_inf τ ρ_inf u_inf : ℝ} (hγ : γ ≠ 0) (hK : K ≠ 0)
    (hMτ : M_inf * τ = K) (hτ : τ ≠ 0) (hρ : ρ_inf ≠ 0) (hu : u_inf ≠ 0) :
    oncomingPressure γ K τ ρ_inf u_inf /
        (γ * oncomingPressure γ K τ ρ_inf u_inf * M_inf ^ 2 * τ ^ 2) =
      scaledOncomingPressure γ K := by
  have hp : oncomingPressure γ K τ ρ_inf u_inf ≠ 0 := by
    rw [oncomingPressure_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hρ (pow_ne_zero 2 hu)) (pow_ne_zero 2 hτ))
      (mul_ne_zero hγ (pow_ne_zero 2 hK))
  have hK2 : M_inf ^ 2 * τ ^ 2 = K ^ 2 := by rw [← mul_pow, hMτ]
  rw [scaledOncomingPressure_def, mul_assoc (γ * oncomingPressure γ K τ ρ_inf u_inf), hK2]
  field_simp [hγ, hK, hp]

/-- Pressure scaling denominator identity $\gamma p_\infty K^2 = \rho_\infty u_\infty^2 \tau^2$. -/
theorem gamma_mul_oncomingPressure_mul_sq {γ K : ℝ} (hγ : γ ≠ 0) (hK : K ≠ 0)
    (τ ρ_inf u_inf : ℝ) :
    γ * oncomingPressure γ K τ ρ_inf u_inf * K ^ 2 = ρ_inf * u_inf ^ 2 * τ ^ 2 := by
  rw [oncomingPressure_def]; field_simp [hγ, hK]

/-- Exact transformation of the 2D polytropic state equation under the hypersonic scaling. -/
theorem scaledEulerPressure2D_eq_of_scaling {γ K τ ρ_inf u_inf ρ u v E : ℝ}
    (hγ : γ ≠ 0) (hK : K ≠ 0) (hτ : τ ≠ 0) (hρ : ρ_inf ≠ 0) (hu : u_inf ≠ 0) :
    eulerPressure2D γ ρ u v E / (γ * oncomingPressure γ K τ ρ_inf u_inf * K ^ 2) =
      scaledEulerPressure2D γ τ (ρ / ρ_inf) ((u - u_inf) / (u_inf * τ ^ 2)) (v / (u_inf * τ))
        ((2 * E - u_inf ^ 2) / (u_inf ^ 2 * τ ^ 2)) := by
  rw [gamma_mul_oncomingPressure_mul_sq hγ hK, eulerPressure2D_def, scaledEulerPressure2D_def]
  field_simp [hγ, hτ, hρ, hu]; ring

/-- Exact transformation of the 3D polytropic state equation under the hypersonic scaling. -/
theorem scaledEulerPressure3D_eq_of_scaling {γ K τ ρ_inf u_inf ρ u v w E : ℝ}
    (hγ : γ ≠ 0) (hK : K ≠ 0) (hτ : τ ≠ 0) (hρ : ρ_inf ≠ 0) (hu : u_inf ≠ 0) :
    eulerPressure3D γ ρ u v w E / (γ * oncomingPressure γ K τ ρ_inf u_inf * K ^ 2) =
      scaledEulerPressure3D γ τ (ρ / ρ_inf) ((u - u_inf) / (u_inf * τ ^ 2)) (v / (u_inf * τ))
        (w / (u_inf * τ)) ((2 * E - u_inf ^ 2) / (u_inf ^ 2 * τ ^ 2)) := by
  rw [gamma_mul_oncomingPressure_mul_sq hγ hK, eulerPressure3D_def, scaledEulerPressure3D_def]
  field_simp [hγ, hτ, hρ, hu]; ring

/-- Algebraic similarity relation $1 / M_\infty^2 = \tau^2 / K^2$ whenever $M_\infty \tau = K$. -/
theorem prop_inv_mach_sq_eq {K M_inf τ : ℝ} (hK : K ≠ 0) (hM : M_inf ≠ 0) (hMτ : M_inf * τ = K) :
    1 / M_inf ^ 2 = τ ^ 2 / K ^ 2 := by
  rw [← hMτ, mul_pow]; field_simp [hM, show τ ≠ 0 by rintro rfl; simp at hMτ; exact hK hMτ.symm]

/-- For fixed $K > 0$ with $M_\infty \tau = K$ and $M_\infty, \tau > 0$ eventually along `l`,
$M_\infty \to +\infty$ is equivalent to $\tau \to 0^+$. -/
theorem hypersonic_limit_iff_slenderness_zero_nhdsGT {ι : Type*} {l : Filter ι} {K : ℝ}
    (hK : 0 < K) {M_inf τ : ι → ℝ}
    (hrel : ∀ᶠ i in l, 0 < M_inf i ∧ 0 < τ i ∧ M_inf i * τ i = K) :
    Tendsto M_inf l atTop ↔ Tendsto τ l (𝓝[>] 0) := by
  have hτ_eq : τ =ᶠ[l] fun i ↦ K * (M_inf i)⁻¹ :=
    hrel.mono fun i ⟨hM, _, hEq⟩ ↦ by dsimp only; field_simp [hM.ne']; linarith
  have hM_eq : M_inf =ᶠ[l] fun i ↦ K * (τ i)⁻¹ :=
    hrel.mono fun i ⟨_, hτ, hEq⟩ ↦ by dsimp only; field_simp [hτ.ne']; linarith
  refine ⟨fun hM ↦ tendsto_nhdsWithin_iff.mpr ⟨?_, hrel.mono fun _ h ↦ h.2.1⟩,
    fun hτ ↦ ((tendsto_inv_nhdsGT_zero.comp hτ).const_mul_atTop hK).congr' hM_eq.symm⟩
  simpa using ((tendsto_inv_atTop_zero.comp hM).const_mul K).congr' hτ_eq.symm

/-- For fixed $K > 0$ with $M_\infty \tau = K$ and $M_\infty, \tau > 0$ eventually along `l`,
$M_\infty \to +\infty$ is equivalent to $\tau \to 0$. -/
theorem hypersonic_limit_iff_slenderness_zero {ι : Type*} {l : Filter ι} {K : ℝ} (hK : 0 < K)
    {M_inf τ : ι → ℝ} (hrel : ∀ᶠ i in l, 0 < M_inf i ∧ 0 < τ i ∧ M_inf i * τ i = K) :
    Tendsto M_inf l atTop ↔ Tendsto τ l (𝓝 0) :=
  (hypersonic_limit_iff_slenderness_zero_nhdsGT hK hrel).trans
    ⟨fun h ↦ h.mono_right nhdsWithin_le_nhds,
      fun h ↦ tendsto_nhdsWithin_iff.mpr ⟨h, hrel.mono fun _ h' ↦ h'.2.1⟩⟩

/-- Exact inversion $K^2 = 2 / ((\gamma - 1) \bar{E}_\infty)$. -/
theorem similarityParam_sq_eq_two_div_scaledOncomingEnthalpy {γ K : ℝ} (hγ1 : γ ≠ 1)
    (hK : K ≠ 0) : K ^ 2 = 2 / ((γ - 1) * scaledOncomingEnthalpy γ K) := by
  have hγ1' := sub_ne_zero.mpr hγ1; rw [scaledOncomingEnthalpy_def]; field_simp [hγ1', hK]

/-- Oncoming supersonic similarity identities
$K^2 = \frac{u_\infty^2 \tau^2}{\gamma (p_\infty / \rho_\infty)} =
\frac{u_\infty^2 \tau^2}{(\gamma - 1)(E_\infty - u_\infty^2 / 2)}$. -/
theorem oncoming_mach_similarity_identities {γ K τ ρ_inf u_inf : ℝ}
    (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) (hK : K ≠ 0) (hτ : τ ≠ 0) (hρ : ρ_inf ≠ 0) (hu : u_inf ≠ 0) :
    K ^ 2 = u_inf ^ 2 * τ ^ 2 / (γ * (oncomingPressure γ K τ ρ_inf u_inf / ρ_inf)) ∧
      K ^ 2 = u_inf ^ 2 * τ ^ 2 /
        ((γ - 1) * (oncomingEnthalpy γ K τ u_inf - u_inf ^ 2 / 2)) := by
  have hγ1' := sub_ne_zero.mpr hγ1
  simp only [oncomingPressure_def, oncomingEnthalpy_def]
  exact ⟨by field_simp [hγ0, hK, hτ, hρ, hu], by field_simp [hγ1', hK, hτ, hu]; ring⟩

/-- Concrete admissible counterexample ($\gamma = 2 > 1$, $K = 1 > 0$, $\bar{E}_\infty = 2 > 0$)
showing $K^2 = 2 / ((\gamma - 1) \bar{E}_\infty)$ rather than
$1 / ((\gamma - 1) \bar{E}_\infty)$. -/
theorem counterexample_remark_similarityParam_sq_printed :
    (1 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ 0 < scaledOncomingEnthalpy 2 1 ∧
      (1 : ℝ) ^ 2 ≠ 1 / ((2 - 1) * scaledOncomingEnthalpy 2 1) := by
  rw [scaledOncomingEnthalpy_def]; norm_num

private lemma tendsto_atTop_iff_mul_sq_atTop {ι : Type*} {l : Filter ι} {τ : ℝ} (hτ : 0 < τ)
    {M_inf : ι → ℝ} (hM_pos : ∀ᶠ i in l, 0 < M_inf i) :
    Tendsto M_inf l atTop ↔ Tendsto (fun i ↦ (M_inf i * τ) ^ 2) l atTop :=
  ⟨fun hM ↦ (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (hM.atTop_mul_const hτ), fun hM2 ↦
    (((Real.tendsto_sqrt_atTop.comp hM2).congr'
        (hM_pos.mono fun _ hM ↦ Real.sqrt_sq (mul_pos hM hτ).le)).atTop_mul_const
      (inv_pos.mpr hτ)).congr' (Eventually.of_forall fun _ ↦ by field_simp [hτ.ne'])⟩

/-- Fixed-$\tau$, fixed-$\bar{E}_\infty$ hypersonic limit equivalence: $M_\infty \to +\infty \iff
\gamma \to 1^+$. -/
theorem hypersonic_limit_iff_gamma_tendsto_one {ι : Type*} {l : Filter ι} {τ E_bar : ℝ}
    (hτ : 0 < τ) (hE : 0 < E_bar) {M_inf γ : ι → ℝ}
    (hrel : ∀ᶠ i in l, 0 < M_inf i ∧ 1 < γ i ∧
      (M_inf i * τ) ^ 2 = 2 / ((γ i - 1) * E_bar)) :
    Tendsto M_inf l atTop ↔ Tendsto γ l (𝓝[>] 1) := by
  rw [tendsto_atTop_iff_mul_sq_atTop hτ (hrel.mono fun _ h ↦ h.1)]
  have hsub := hypersonic_limit_iff_slenderness_zero_nhdsGT (K := 2 / E_bar) (div_pos two_pos hE)
    (M_inf := fun i ↦ (M_inf i * τ) ^ 2) (τ := fun i ↦ γ i - 1) <|
    hrel.mono fun i ⟨hM, hγ, hEq⟩ ↦ ⟨pow_pos (mul_pos hM hτ) 2, sub_pos.mpr hγ, by
      rw [hEq]; have : γ i - 1 ≠ 0 := (sub_pos.mpr hγ).ne'; field_simp [hE.ne', this]⟩
  refine hsub.trans ⟨fun h ↦ tendsto_nhdsWithin_iff.mpr ⟨?_, hrel.mono fun _ h' ↦ h'.2.1⟩,
    fun h ↦ tendsto_nhdsWithin_iff.mpr ⟨?_, hrel.mono fun _ h' ↦ sub_pos.mpr h'.2.1⟩⟩
  · simpa using (h.mono_right nhdsWithin_le_nhds).add_const (1 : ℝ)
  · simpa using (h.mono_right nhdsWithin_le_nhds).sub_const (1 : ℝ)

/-- Fixed-$\tau$, fixed-$\gamma$ hypersonic limit equivalence: $M_\infty \to +\infty \iff
\bar{E}_\infty \to 0^+$. -/
theorem hypersonic_limit_iff_enthalpy_tendsto_zero {ι : Type*} {l : Filter ι} {τ γ : ℝ}
    (hτ : 0 < τ) (hγ : 1 < γ) {M_inf E_bar : ι → ℝ}
    (hrel : ∀ᶠ i in l, 0 < M_inf i ∧ 0 < E_bar i ∧
      (M_inf i * τ) ^ 2 = 2 / ((γ - 1) * E_bar i)) :
    Tendsto M_inf l atTop ↔ Tendsto E_bar l (𝓝[>] 0) := by
  have hγ1 := sub_pos.mpr hγ
  rw [tendsto_atTop_iff_mul_sq_atTop hτ (hrel.mono fun _ h ↦ h.1)]
  exact hypersonic_limit_iff_slenderness_zero_nhdsGT (K := 2 / (γ - 1)) (div_pos two_pos hγ1)
    (M_inf := fun i ↦ (M_inf i * τ) ^ 2) (τ := E_bar) <|
    hrel.mono fun i ⟨hM, hE, hEq⟩ ↦
      ⟨pow_pos (mul_pos hM hτ) 2, hE, by rw [hEq]; field_simp [hγ1.ne', hE.ne']⟩
end ThermoAPI

/-! ### 2. Boundary derivatives, domains, inward unit normals, and slip conditions -/

/-- One-sided first derivative of a body profile on $[0, \infty)$. -/
def bSlope (b : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin b (Ici 0) x
/-- One-sided second derivative of a body profile on $[0, \infty)$. -/
def bCurv (b : ℝ → ℝ) (x : ℝ) : ℝ := iteratedDerivWithin 2 b (Ici 0) x

section BoundaryDerivAPI
theorem bSlope_def (b : ℝ → ℝ) (x : ℝ) : bSlope b x = derivWithin b (Ici 0) x := rfl
theorem bCurv_def (b : ℝ → ℝ) (x : ℝ) : bCurv b x = iteratedDerivWithin 2 b (Ici 0) x := rfl
/-- The one-sided derivative of `bSlope b` on $[0, \infty)$ equals `bCurv b`. -/
theorem derivWithin_bSlope (b : ℝ → ℝ) (x : ℝ) : derivWithin (bSlope b) (Ici 0) x = bCurv b x := by
  rw [bCurv_def, show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  rfl
/-- For a globally $C^1$ profile, `bSlope b x` agrees with `deriv b x` on $[0, \infty)$. -/
theorem bSlope_eq_deriv_of_contDiff {b : ℝ → ℝ} (hb : ContDiff ℝ 1 b) {x : ℝ} (hx : 0 ≤ x) :
    bSlope b x = deriv b x :=
  (hb.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici (0 : ℝ) x hx)
/-- For a globally $C^2$ profile, `bCurv b x` agrees with `iteratedDeriv 2 b x` on $[0, \infty)$. -/
theorem bCurv_eq_iteratedDeriv_of_contDiff {b : ℝ → ℝ} (hb : ContDiff ℝ 2 b) {x : ℝ}
    (hx : 0 ≤ x) : bCurv b x = iteratedDeriv 2 b x :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici (0 : ℝ)) hb.contDiffAt hx
/-- Scaling rule for `derivWithin` of `fun x ↦ c * b x` on $[0, \infty)$. -/
theorem derivWithin_const_mul_Ici {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0)) (c : ℝ) {x : ℝ}
    (hx : 0 ≤ x) : derivWithin (fun t ↦ c * b t) (Ici 0) x = c * bSlope b x :=
  derivWithin_const_mul c ((hb.differentiableOn one_ne_zero) x hx)
/-- `ContDiffOn ℝ 1 (fun x ↦ c * b x) (Ici 0)` follows from `ContDiffOn ℝ 1 b (Ici 0)`. -/
theorem contDiffOn_const_mul_Ici {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0)) (c : ℝ) :
    ContDiffOn ℝ 1 (fun x ↦ c * b x) (Ici 0) := contDiffOn_const.mul hb
end BoundaryDerivAPI

/-- Strict epigraph domain $\{(x, y) \mid x \ge 0,\; y > g(x)\}$. -/
def epigraphDomain (g : ℝ → ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ g p.1 < p.2}
/-- Graph boundary $\{(x, y) \mid x \ge 0,\; y = g(x)\}$. -/
def epigraphBoundary (g : ℝ → ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.2 = g p.1}
/-- Closed epigraph $\{(x, y) \mid x \ge 0,\; y \ge g(x)\}$. -/
def epigraphClosed (g : ℝ → ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ g p.1 ≤ p.2}
/-- Physical 2D wedge fluid domain $\Omega = \{(x, y) \mid x \ge 0,\; y > \tau b(x)\}$. -/
def wedgeDomain (τ : ℝ) (b : ℝ → ℝ) : Set (ℝ × ℝ) := epigraphDomain fun x ↦ τ * b x
/-- Physical 2D wedge boundary $\Gamma = \{(x, y) \mid x \ge 0,\; y = \tau b(x)\}$. -/
def wedgeBoundary (τ : ℝ) (b : ℝ → ℝ) : Set (ℝ × ℝ) := epigraphBoundary fun x ↦ τ * b x
/-- Scaled 2D wedge fluid domain $\Omega'$. -/
def wedgeScaledDomain (b : ℝ → ℝ) : Set (ℝ × ℝ) := epigraphDomain b
/-- Scaled 2D wedge boundary $\Gamma'$. -/
def wedgeScaledBoundary (b : ℝ → ℝ) : Set (ℝ × ℝ) := epigraphBoundary b
/-- Cylindrical axisymmetric cone fluid domain $\Omega_{as}$. -/
def coneDomainCyl (τ : ℝ) (f : ℝ → ℝ) : Set (ℝ × ℝ) := epigraphDomain fun x ↦ τ * f x
/-- Cylindrical axisymmetric cone boundary $\Gamma_{as}$. -/
def coneBoundaryCyl (τ : ℝ) (f : ℝ → ℝ) : Set (ℝ × ℝ) := epigraphBoundary fun x ↦ τ * f x
/-- Scaled cylindrical axisymmetric cone domain $\Omega'_{as}$. -/
def coneScaledDomainCyl (f : ℝ → ℝ) : Set (ℝ × ℝ) := epigraphDomain f
/-- Scaled cylindrical axisymmetric cone boundary $\Gamma'_{as}$. -/
def coneScaledBoundaryCyl (f : ℝ → ℝ) : Set (ℝ × ℝ) := epigraphBoundary f
/-- Inward unit normal vector $\mathbf{n} = (-g'(x), 1) / \sqrt{1 + g'(x)^2}$. -/
def epigraphNormal (g : ℝ → ℝ) (x : ℝ) : ℝ × ℝ :=
  (-derivWithin g (Ici 0) x / Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2),
    1 / Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2))
/-- Physical 2D wedge inward unit normal $(-\tau b'(x), 1) / \sqrt{1 + \tau^2 b'(x)^2}$. -/
def wedgeNormal (τ : ℝ) (b : ℝ → ℝ) (x : ℝ) : ℝ × ℝ :=
  (-τ * bSlope b x / Real.sqrt (1 + τ ^ 2 * bSlope b x ^ 2),
    1 / Real.sqrt (1 + τ ^ 2 * bSlope b x ^ 2))
/-- Scaled 2D wedge inward unit normal $(-b'(\bar{x}), 1) / \sqrt{1 + b'(\bar{x})^2}$. -/
def wedgeScaledNormal (b : ℝ → ℝ) (x : ℝ) : ℝ × ℝ :=
  (-bSlope b x / Real.sqrt (1 + bSlope b x ^ 2), 1 / Real.sqrt (1 + bSlope b x ^ 2))
/-- Slip boundary condition $(u, v) \cdot \mathbf{n} = 0$ on $\Gamma$. -/
def IsWedgeSlip (τ : ℝ) (b : ℝ → ℝ) (u v : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ wedgeBoundary τ b, u p * (wedgeNormal τ b p.1).1 + v p * (wedgeNormal τ b p.1).2 = 0
/-- Scaled slip boundary condition $(1 + \tau^2 \bar{u}, \bar{v}) \cdot \bar{\mathbf{n}} = 0$. -/
def IsWedgeScaledSlip (τ : ℝ) (b : ℝ → ℝ) (u v : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ wedgeScaledBoundary b,
    (1 + τ ^ 2 * u p) * (wedgeScaledNormal b p.1).1 + v p * (wedgeScaledNormal b p.1).2 = 0
/-- HSD slip boundary condition $\bar{v} = b'(\bar{x})$ on $\Gamma'$. -/
def IsWedgeHSDSlip (b : ℝ → ℝ) (v : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ wedgeScaledBoundary b, v p = bSlope b p.1
/-- Three-dimensional Cartesian axisymmetric cone fluid domain $\Omega$. -/
def coneDomain3D (τ : ℝ) (f : ℝ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ τ ^ 2 * f p.1 ^ 2 < p.2.1 ^ 2 + p.2.2 ^ 2}
/-- Three-dimensional Cartesian axisymmetric cone boundary $\Gamma$. -/
def coneBoundary3D (τ : ℝ) (f : ℝ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 = τ ^ 2 * f p.1 ^ 2}
/-- Scaled 3D Cartesian cone fluid domain $\Omega'$. -/
def coneScaledDomain3D (f : ℝ → ℝ) : Set (ℝ × ℝ × ℝ) := coneDomain3D 1 f
/-- Scaled 3D Cartesian cone boundary $\Gamma'$. -/
def coneScaledBoundary3D (f : ℝ → ℝ) : Set (ℝ × ℝ × ℝ) := coneBoundary3D 1 f
/-- 3D Cartesian slip condition $\tau u f(x) f'(x) = y v + z w$ on $\Gamma$. -/
def IsConeSlip3D (τ : ℝ) (f : ℝ → ℝ) (u v w : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ∀ x y z, (x, y, z) ∈ coneBoundary3D τ f →
    τ * u (x, y, z) * f x * bSlope f x = y * v (x, y, z) + z * w (x, y, z)
/-- 3D Cartesian HSD slip condition $f(\bar{x}) f'(\bar{x}) = \bar{v} \bar{y} + \bar{w} \bar{z}$. -/
def IsConeHSDSlip3D (f : ℝ → ℝ) (v w : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ∀ x y z, (x, y, z) ∈ coneScaledBoundary3D f →
    f x * bSlope f x = v (x, y, z) * y + w (x, y, z) * z

section DomainAPI
@[simp, grind =] theorem mem_epigraphDomain {g : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ epigraphDomain g ↔ 0 ≤ p.1 ∧ g p.1 < p.2 := Iff.rfl
@[simp, grind =] theorem mem_epigraphBoundary {g : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ epigraphBoundary g ↔ 0 ≤ p.1 ∧ p.2 = g p.1 := Iff.rfl
@[simp, grind =] theorem mem_epigraphClosed {g : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ epigraphClosed g ↔ 0 ≤ p.1 ∧ g p.1 ≤ p.2 := Iff.rfl
theorem wedgeDomain_def (τ : ℝ) (b : ℝ → ℝ) :
    wedgeDomain τ b = epigraphDomain fun x ↦ τ * b x := rfl
theorem wedgeBoundary_def (τ : ℝ) (b : ℝ → ℝ) :
    wedgeBoundary τ b = epigraphBoundary fun x ↦ τ * b x := rfl
theorem wedgeScaledDomain_def (b : ℝ → ℝ) : wedgeScaledDomain b = epigraphDomain b := rfl
theorem wedgeScaledBoundary_def (b : ℝ → ℝ) : wedgeScaledBoundary b = epigraphBoundary b := rfl
theorem coneDomainCyl_def (τ : ℝ) (f : ℝ → ℝ) :
    coneDomainCyl τ f = epigraphDomain fun x ↦ τ * f x := rfl
theorem coneBoundaryCyl_def (τ : ℝ) (f : ℝ → ℝ) :
    coneBoundaryCyl τ f = epigraphBoundary fun x ↦ τ * f x := rfl
theorem coneScaledDomainCyl_def (f : ℝ → ℝ) : coneScaledDomainCyl f = epigraphDomain f := rfl
theorem coneScaledBoundaryCyl_def (f : ℝ → ℝ) : coneScaledBoundaryCyl f = epigraphBoundary f := rfl
@[simp, grind =] theorem mem_wedgeDomain {τ : ℝ} {b : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ wedgeDomain τ b ↔ 0 ≤ p.1 ∧ τ * b p.1 < p.2 := Iff.rfl
@[simp, grind =] theorem mem_wedgeBoundary {τ : ℝ} {b : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ wedgeBoundary τ b ↔ 0 ≤ p.1 ∧ p.2 = τ * b p.1 := Iff.rfl
@[simp, grind =] theorem mem_wedgeScaledDomain {b : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ wedgeScaledDomain b ↔ 0 ≤ p.1 ∧ b p.1 < p.2 := Iff.rfl
@[simp, grind =] theorem mem_wedgeScaledBoundary {b : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ wedgeScaledBoundary b ↔ 0 ≤ p.1 ∧ p.2 = b p.1 := Iff.rfl
@[simp, grind =] theorem mem_coneDomainCyl {τ : ℝ} {f : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ coneDomainCyl τ f ↔ 0 ≤ p.1 ∧ τ * f p.1 < p.2 := Iff.rfl
@[simp, grind =] theorem mem_coneBoundaryCyl {τ : ℝ} {f : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ coneBoundaryCyl τ f ↔ 0 ≤ p.1 ∧ p.2 = τ * f p.1 := Iff.rfl
@[simp, grind =] theorem mem_coneScaledDomainCyl {f : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ coneScaledDomainCyl f ↔ 0 ≤ p.1 ∧ f p.1 < p.2 := Iff.rfl
@[simp, grind =] theorem mem_coneScaledBoundaryCyl {f : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ coneScaledBoundaryCyl f ↔ 0 ≤ p.1 ∧ p.2 = f p.1 := Iff.rfl
@[simp, grind =] theorem mem_coneDomain3D {τ : ℝ} {f : ℝ → ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ coneDomain3D τ f ↔ 0 ≤ p.1 ∧ τ ^ 2 * f p.1 ^ 2 < p.2.1 ^ 2 + p.2.2 ^ 2 := Iff.rfl
@[simp, grind =] theorem mem_coneBoundary3D {τ : ℝ} {f : ℝ → ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ coneBoundary3D τ f ↔ 0 ≤ p.1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 = τ ^ 2 * f p.1 ^ 2 := Iff.rfl
@[simp, grind =] theorem mem_coneScaledDomain3D {f : ℝ → ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ coneScaledDomain3D f ↔ 0 ≤ p.1 ∧ f p.1 ^ 2 < p.2.1 ^ 2 + p.2.2 ^ 2 := by
  simp [coneScaledDomain3D]
@[simp, grind =] theorem mem_coneScaledBoundary3D {f : ℝ → ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ coneScaledBoundary3D f ↔ 0 ≤ p.1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 = f p.1 ^ 2 := by
  simp [coneScaledBoundary3D]

/-- The strict epigraph domain and its graph boundary are disjoint. -/
theorem disjoint_epigraphDomain_epigraphBoundary (g : ℝ → ℝ) :
    Disjoint (epigraphDomain g) (epigraphBoundary g) :=
  disjoint_left.mpr fun _ h₁ h₂ ↦ ne_of_gt h₁.2 h₂.2

/-- The union of `epigraphDomain g` and `epigraphBoundary g` equals `epigraphClosed g`. -/
theorem epigraphDomain_union_epigraphBoundary (g : ℝ → ℝ) :
    epigraphDomain g ∪ epigraphBoundary g = epigraphClosed g := by
  ext p; simp only [mem_union, mem_epigraphDomain, mem_epigraphBoundary, mem_epigraphClosed]
  exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.ge⟩),
    fun ⟨h1, h2⟩ ↦ (lt_or_eq_of_le h2).imp (⟨h1, ·⟩) fun h ↦ ⟨h1, h.symm⟩⟩

/-- `epigraphClosed g` is closed whenever `g` is continuous on $[0, \infty)$. -/
theorem isClosed_epigraphClosed {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    IsClosed (epigraphClosed g) := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 - p.2) {p : ℝ × ℝ | 0 ≤ p.1} :=
    (hg.comp continuous_fst.continuousOn fun _ hp ↦ hp).sub continuous_snd.continuousOn
  rw [show epigraphClosed g = {p : ℝ × ℝ | 0 ≤ p.1} ∩ (fun p ↦ g p.1 - p.2) ⁻¹' Iic 0 by
    ext p; simp]
  exact hcont.preimage_isClosed_of_isClosed (isClosed_le continuous_const continuous_fst)
    isClosed_Iic

/-- `epigraphBoundary g` is closed whenever `g` is continuous on $[0, \infty)$. -/
theorem isClosed_epigraphBoundary {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    IsClosed (epigraphBoundary g) := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 - g p.1) {p : ℝ × ℝ | 0 ≤ p.1} :=
    continuous_snd.continuousOn.sub (hg.comp continuous_fst.continuousOn fun _ hp ↦ hp)
  rw [show epigraphBoundary g = {p : ℝ × ℝ | 0 ≤ p.1} ∩ (fun p ↦ p.2 - g p.1) ⁻¹' {0} by
    ext p; simp [sub_eq_zero]]
  exact hcont.preimage_isClosed_of_isClosed (isClosed_le continuous_const continuous_fst)
    isClosed_singleton

/-- `closure (epigraphDomain g) = epigraphClosed g` whenever `g` is continuous on $[0, \infty)$. -/
theorem closure_epigraphDomain {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    closure (epigraphDomain g) = epigraphClosed g := by
  refine subset_antisymm
    (closure_minimal (fun _ hp ↦ ⟨hp.1, hp.2.le⟩) (isClosed_epigraphClosed hg)) fun p hp ↦ ?_
  rw [Metric.mem_closure_iff]; intro ε hε
  refine ⟨(p.1, p.2 + ε / 2), ⟨hp.1, by linarith [hp.2]⟩, ?_⟩
  simp only [Prod.dist_eq, dist_self, Real.dist_eq]
  rw [show p.2 - (p.2 + ε / 2) = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
  exact max_lt hε (half_lt_self hε)

/-- `epigraphBoundary g` is measurable whenever `g` is continuous on $[0, \infty)$. -/
theorem measurableSet_epigraphBoundary {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    MeasurableSet (epigraphBoundary g) := (isClosed_epigraphBoundary hg).measurableSet

/-- `epigraphDomain g` is measurable whenever `g` is continuous on $[0, \infty)$. -/
theorem measurableSet_epigraphDomain {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    MeasurableSet (epigraphDomain g) := by
  rw [show epigraphDomain g = epigraphClosed g \ epigraphBoundary g by
    rw [← epigraphDomain_union_epigraphBoundary,
      union_sdiff_cancel_right (disjoint_epigraphDomain_epigraphBoundary g).le_bot]]
  exact (isClosed_epigraphClosed hg).measurableSet.diff (measurableSet_epigraphBoundary hg)

theorem epigraphNormal_def (g : ℝ → ℝ) (x : ℝ) :
    epigraphNormal g x =
      (-derivWithin g (Ici 0) x / Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2),
        1 / Real.sqrt (1 + derivWithin g (Ici 0) x ^ 2)) := rfl
theorem wedgeNormal_def (τ : ℝ) (b : ℝ → ℝ) (x : ℝ) :
    wedgeNormal τ b x =
      (-τ * bSlope b x / Real.sqrt (1 + τ ^ 2 * bSlope b x ^ 2),
        1 / Real.sqrt (1 + τ ^ 2 * bSlope b x ^ 2)) := rfl
theorem wedgeScaledNormal_def (b : ℝ → ℝ) (x : ℝ) :
    wedgeScaledNormal b x =
      (-bSlope b x / Real.sqrt (1 + bSlope b x ^ 2),
        1 / Real.sqrt (1 + bSlope b x ^ 2)) := rfl

private lemma unit_normal_sq (s : ℝ) :
    (-s / Real.sqrt (1 + s ^ 2)) ^ 2 + (1 / Real.sqrt (1 + s ^ 2)) ^ 2 = 1 := by
  have hpos : 0 < 1 + s ^ 2 := by positivity
  rw [div_pow, div_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']; ring

/-- `epigraphNormal g x` has unit Euclidean norm for every $x$. -/
theorem epigraphNormal_norm_sq (g : ℝ → ℝ) (x : ℝ) :
    (epigraphNormal g x).1 ^ 2 + (epigraphNormal g x).2 ^ 2 = 1 :=
  unit_normal_sq (derivWithin g (Ici 0) x)

/-- `wedgeNormal τ b x` has unit Euclidean norm for every $x$. -/
theorem wedgeNormal_norm_sq (τ : ℝ) (b : ℝ → ℝ) (x : ℝ) :
    (wedgeNormal τ b x).1 ^ 2 + (wedgeNormal τ b x).2 ^ 2 = 1 := by
  simpa [wedgeNormal_def, neg_mul, mul_pow] using unit_normal_sq (τ * bSlope b x)

/-- `wedgeScaledNormal b x` has unit Euclidean norm for every $x$. -/
theorem wedgeScaledNormal_norm_sq (b : ℝ → ℝ) (x : ℝ) :
    (wedgeScaledNormal b x).1 ^ 2 + (wedgeScaledNormal b x).2 ^ 2 = 1 :=
  unit_normal_sq (bSlope b x)

/-- `wedgeNormal τ b x` agrees with `epigraphNormal (fun t ↦ τ * b t) x` on $[0, \infty)$. -/
theorem wedgeNormal_eq_epigraphNormal {τ : ℝ} {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0)) {x : ℝ}
    (hx : 0 ≤ x) : wedgeNormal τ b x = epigraphNormal (fun t ↦ τ * b t) x := by
  rw [wedgeNormal_def, epigraphNormal_def, derivWithin_const_mul_Ici hb τ hx, mul_pow, neg_mul]

private lemma normal_dot_eq_zero_iff (a b s : ℝ) :
    a * (-s / Real.sqrt (1 + s ^ 2)) + b * (1 / Real.sqrt (1 + s ^ 2)) = 0 ↔ b = s * a := by
  have hpos : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp [hpos.ne']; ring⟩
  have h' : (a * -s + b) / Real.sqrt (1 + s ^ 2) = 0 := by field_simp [hpos.ne'] at h ⊢; linarith
  linarith [(div_eq_zero_iff.mp h').resolve_right hpos.ne']

/-- The 2D wedge slip condition simplifies to $v = \tau b'(x) u$ on $\Gamma$. -/
theorem isWedgeSlip_iff {τ : ℝ} {b : ℝ → ℝ} {u v : ℝ × ℝ → ℝ} :
    IsWedgeSlip τ b u v ↔ ∀ p ∈ wedgeBoundary τ b, v p = τ * bSlope b p.1 * u p :=
  forall₂_congr fun p _ ↦ by
    simpa [wedgeNormal_def, neg_mul, mul_pow] using
      normal_dot_eq_zero_iff (u p) (v p) (τ * bSlope b p.1)

/-- The scaled 2D wedge slip condition is $\bar{v} = (1 + \tau^2 \bar{u}) b'(\bar{x})$. -/
theorem isWedgeScaledSlip_iff {τ : ℝ} {b : ℝ → ℝ} {u v : ℝ × ℝ → ℝ} :
    IsWedgeScaledSlip τ b u v ↔
      ∀ p ∈ wedgeScaledBoundary b, v p = (1 + τ ^ 2 * u p) * bSlope b p.1 :=
  forall₂_congr fun p _ ↦ by
    rw [wedgeScaledNormal_def, normal_dot_eq_zero_iff (1 + τ ^ 2 * u p) (v p) (bSlope b p.1),
      mul_comm (bSlope b p.1)]

@[simp, grind =] theorem isWedgeHSDSlip_iff {b : ℝ → ℝ} {v : ℝ × ℝ → ℝ} :
    IsWedgeHSDSlip b v ↔ ∀ p ∈ wedgeScaledBoundary b, v p = bSlope b p.1 := Iff.rfl
@[simp, grind =] theorem isConeSlip3D_iff {τ : ℝ} {f : ℝ → ℝ} {u v w : ℝ × ℝ × ℝ → ℝ} :
    IsConeSlip3D τ f u v w ↔ ∀ x y z, (x, y, z) ∈ coneBoundary3D τ f →
      τ * u (x, y, z) * f x * bSlope f x = y * v (x, y, z) + z * w (x, y, z) := Iff.rfl
@[simp, grind =] theorem isConeHSDSlip3D_iff {f : ℝ → ℝ} {v w : ℝ × ℝ × ℝ → ℝ} :
    IsConeHSDSlip3D f v w ↔ ∀ x y z, (x, y, z) ∈ coneScaledBoundary3D f →
      f x * bSlope f x = v (x, y, z) * y + w (x, y, z) * z := Iff.rfl
end DomainAPI

end Papers.arxiv_2508_16909
end
