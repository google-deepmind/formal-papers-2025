module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Darche, Raphaël Assier, Sébastien
   Guenneau, Bruno Lombard, Marie Touboul, "Scattering of transient waves by an interface with
   time-modulated jump conditions", arXiv:2503.23129 (v2), https://arxiv.org/abs/2503.23129.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2503_23129.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Floquet Harmonics, Impedance Matching, and Static Scattering Coefficients

Floquet harmonic series ansatz, infinite and truncated tridiagonal scattering systems, sinusoidal
and general periodic reflectionless impedance matching, periodic reciprocity shift invariance, and
exact static reflection and transmission coefficients for `arXiv:2503.23129v2` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2503_23129.harmonicFreq`, `Papers.arxiv_2503_23129.totalHarmonicVel`,
  `Papers.arxiv_2503_23129.totalHarmonicStress`, `Papers.arxiv_2503_23129.psiCoeff`,
  `Papers.arxiv_2503_23129.phiCoeff`, `Papers.arxiv_2503_23129.harmonicSystemOp`,
  `Papers.arxiv_2503_23129.harmonicSystemRHS`,
  `Papers.arxiv_2503_23129.truncatedHarmonicMatrix`,
  `Papers.arxiv_2503_23129.hasComplexModulatedJumpAt_sinusoidal_iff`: Floquet scattering ansatz
  and exact equivalence with the infinite tridiagonal systems.
- `Papers.arxiv_2503_23129.harmonicSystem_eq_of_impedance_matching`,
  `Papers.arxiv_2503_23129.general_periodic_impedance_matching_no_reflection`,
  `Papers.arxiv_2503_23129.sinusoidal_impedance_matching_no_reflection`: vanishing reflected wave
  under impedance matching for general periodic and sinusoidal modulations.
- `Papers.arxiv_2503_23129.periodic_interface_arrival_shift_invariant`,
  `Papers.arxiv_2503_23129.sinusoidalInterfaceModulation_arrival_shift_invariant`: invariance of
  periodic modulations under integer-wavelength source-receiver arrival shifts.
- `Papers.arxiv_2503_23129.staticScatteringDenom`,
  `Papers.arxiv_2503_23129.staticReflectionVel`,
  `Papers.arxiv_2503_23129.staticTransmissionVel`,
  `Papers.arxiv_2503_23129.hasComplexModulatedJumpAt_staticScattering_iff`,
  `Papers.arxiv_2503_23129.homogeneous_static_harmonic_agreement`,
  `Papers.arxiv_2503_23129.static_impedance_matching_no_reflection`,
  `Papers.arxiv_2503_23129.printedStaticRT_discrepancy`: exact static scattering formulas,
  agreement with the `k = 0` harmonic limit, and counterexample for the printed Appendix A formulas.

## Source correspondence

- `crmeca-V2_clean.tex`, Section 2.4 (`Eq. (2.15)`–`Eq. (2.23)`, `Proposition 4`, `Remark 2`,
  lines 383–554), Section 4.4 (periodic reciprocity shift, line 1024), and Appendix A
  (`Eq. (A.1)`–`Eq. (A.2)`, lines 1063–1088).

## Formalization Notes

- Appendix A (`Eq. (A.1)`–`Eq. (A.2)`, lines 1074–1088): `Eq. (A.1)` writes `ω_♯² = 𝒞₀ ℳ₀ / 4`
  instead of `4 / (𝒞₀ ℳ₀)`, `Eq. (A.2)` uses prefactor `2 Z₂ = 2 ρ₀ c₁` in `T(ω)` instead of
  `2 Z₀ = 2 ρ₀ c₀` (or `2 Z₁ = 2 ρ₁ c₁` for stress), and `R(ω)` has opposite sign from
  `R_v(ω)` on the non-cross terms while differing from `R_σ(ω)` on the cross-dissipation
  imaginary sign (witnessed by `printedStaticRT_discrepancy`).
-/

public section
namespace Papers.arxiv_2503_23129
open Filter Topology MeasureTheory Set Complex

/-! ### Floquet harmonic ansatz and auxiliary sequences -/

/-- Shifted harmonic angular frequency `ω_k = ω + k Ω`. -/
def harmonicFreq (ω Ω : ℝ) (k : ℤ) : ℝ := ω + (k : ℝ) * Ω
@[simp] theorem harmonicFreq_apply (ω Ω : ℝ) (k : ℤ) : harmonicFreq ω Ω k = ω + k * Ω := by rfl
/-- Fundamental harmonic angular frequency `ω_0 = ω`. -/
theorem harmonicFreq_zero (ω Ω : ℝ) : harmonicFreq ω Ω 0 = ω := by simp [harmonicFreq]

/-- Unit-amplitude harmonic incident velocity `v^in(x, t) = exp(i ω (t - x / c))`. -/
noncomputable def incidentVel (c ω x t : ℝ) : ℂ := exp (((ω * (t - x / c) : ℝ) : ℂ) * I)
/-- Harmonic incident stress `σ^in(x, t) = -ρ c exp(i ω (t - x / c))`. -/
noncomputable def incidentStress (ρ c ω x t : ℝ) : ℂ := -((ρ * c : ℝ) : ℂ) * incidentVel c ω x t
/-- Floquet reflected velocity `v^ref(x, t) = ∑_{k ∈ ℤ} R_k exp(i ω_k (t + x / c))`. -/
noncomputable def reflectedVel (c ω Ω : ℝ) (R : ℤ → ℂ) (x t : ℝ) : ℂ :=
  ∑' k : ℤ, R k * exp (((harmonicFreq ω Ω k * (t + x / c) : ℝ) : ℂ) * I)
/-- Floquet reflected stress `σ^ref(x, t) = ρ c ∑_{k ∈ ℤ} R_k exp(i ω_k (t + x / c))`. -/
noncomputable def reflectedStress (ρ c ω Ω : ℝ) (R : ℤ → ℂ) (x t : ℝ) : ℂ :=
  ((ρ * c : ℝ) : ℂ) * reflectedVel c ω Ω R x t
/-- Floquet transmitted velocity `v^trans(x, t) = ∑_{k ∈ ℤ} T_k exp(i ω_k (t - x / c))`. -/
noncomputable def transmittedVel (c ω Ω : ℝ) (T : ℤ → ℂ) (x t : ℝ) : ℂ :=
  ∑' k : ℤ, T k * exp (((harmonicFreq ω Ω k * (t - x / c) : ℝ) : ℂ) * I)
/-- Floquet transmitted stress `σ^trans(x, t) = -ρ c ∑_{k ∈ ℤ} T_k exp(i ω_k (t - x / c))`. -/
noncomputable def transmittedStress (ρ c ω Ω : ℝ) (T : ℤ → ℂ) (x t : ℝ) : ℂ :=
  -((ρ * c : ℝ) : ℂ) * transmittedVel c ω Ω T x t
/-- Piecewise total harmonic velocity across the interface at `x₀ = 0`. -/
noncomputable def totalHarmonicVel (c ω Ω : ℝ) (R T : ℤ → ℂ) (x t : ℝ) : ℂ :=
  if x < 0 then incidentVel c ω x t + reflectedVel c ω Ω R x t else transmittedVel c ω Ω T x t
/-- Piecewise total harmonic stress across the interface at `x₀ = 0`. -/
noncomputable def totalHarmonicStress (ρ c ω Ω : ℝ) (R T : ℤ → ℂ) (x t : ℝ) : ℂ :=
  if x < 0 then incidentStress ρ c ω x t + reflectedStress ρ c ω Ω R x t
  else transmittedStress ρ c ω Ω T x t

/-- Auxiliary difference sequence `Ψ_k = T_k - R_k`. -/
def psiCoeff (R T : ℤ → ℂ) (k : ℤ) : ℂ := T k - R k
/-- Auxiliary sum sequence `Φ_k = T_k + R_k`. -/
def phiCoeff (R T : ℤ → ℂ) (k : ℤ) : ℂ := T k + R k
@[simp] theorem psiCoeff_apply (R T : ℤ → ℂ) (k : ℤ) : psiCoeff R T k = T k - R k := by rfl
@[simp] theorem phiCoeff_apply (R T : ℤ → ℂ) (k : ℤ) : phiCoeff R T k = T k + R k := by rfl
/-- Exact recovery `R_k = (1 / 2) (Φ_k - Ψ_k)` of reflection harmonics from `Φ_k` and `Ψ_k`. -/
theorem reflectionCoeff_eq_half_sub (R T : ℤ → ℂ) (k : ℤ) :
    R k = (1 / 2 : ℂ) * (phiCoeff R T k - psiCoeff R T k) := by simp only [phiCoeff, psiCoeff]; ring
/-- Exact recovery `T_k = (1 / 2) (Ψ_k + Φ_k)` of transmission harmonics from `Ψ_k` and `Φ_k`. -/
theorem transmissionCoeff_eq_half_add (R T : ℤ → ℂ) (k : ℤ) :
    T k = (1 / 2 : ℂ) * (psiCoeff R T k + phiCoeff R T k) := by simp only [phiCoeff, psiCoeff]; ring

private lemma norm_mul_cexp_I (z : ℂ) (θ : ℝ) : ‖z * exp ((θ : ℂ) * I)‖ = ‖z‖ := by
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]

private lemma cexp_sh (ω Ω : ℝ) (k : ℤ) (s : ℝ) :
    exp (((harmonicFreq ω Ω k * s : ℝ) : ℂ) * I) =
      exp ((ω : ℂ) * s * I) * exp (((k * Ω * s : ℝ) : ℂ) * I) := by
  rw [show ((harmonicFreq ω Ω k * s : ℝ) : ℂ) * I =
    (ω : ℂ) * s * I + (((k * Ω * s : ℝ) : ℂ) * I) by simp [harmonicFreq]; ring, exp_add]

private lemma sum_sh_exp {a : ℤ → ℂ} (ha : Summable (fun k : ℤ ↦ ‖a k‖)) (Ω t : ℝ) (d : ℤ) :
    Summable (fun k : ℤ ↦ a (k + d) * exp (((k * Ω * t : ℝ) : ℂ) * I)) :=
  Summable.of_norm_bounded ((Equiv.summable_iff (Equiv.addRight d)).mpr ha) fun _ ↦
    (norm_mul_cexp_I _ _).le

private lemma tendsto_c {f : ℝ → ℂ} (hf : Continuous f) (x : ℝ) {s : Set ℝ} :
    Tendsto f (𝓝[s] x) (𝓝 (f x)) := hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma ref_zero (c ω Ω : ℝ) (R : ℤ → ℂ) (t : ℝ) :
    reflectedVel c ω Ω R 0 t = exp ((ω : ℂ) * t * I) *
      ∑' k : ℤ, R k * exp (((k * Ω * t : ℝ) : ℂ) * I) := by
  rw [reflectedVel, ← tsum_mul_left]
  exact tsum_congr fun k ↦ by simp only [zero_div, add_zero, cexp_sh]; ring

private lemma tr_zero (c ω Ω : ℝ) (T : ℤ → ℂ) (t : ℝ) :
    transmittedVel c ω Ω T 0 t = exp ((ω : ℂ) * t * I) *
      ∑' k : ℤ, T k * exp (((k * Ω * t : ℝ) : ℂ) * I) := by
  rw [transmittedVel, ← tsum_mul_left]
  exact tsum_congr fun k ↦ by simp only [zero_div, sub_zero, cexp_sh]; ring

private lemma total_limits {ρ c ω Ω : ℝ} {R T : ℤ → ℂ} (hR : Summable R) (hT : Summable T)
    (t : ℝ) : HasSideLimitsAt (fun x ↦ totalHarmonicVel c ω Ω R T x t) 0 ∧
      HasSideLimitsAt (fun x ↦ totalHarmonicStress ρ c ω Ω R T x t) 0 ∧
      rightLimit (fun x ↦ totalHarmonicVel c ω Ω R T x t) 0 = transmittedVel c ω Ω T 0 t ∧
      leftLimit (fun x ↦ totalHarmonicVel c ω Ω R T x t) 0 =
        incidentVel c ω 0 t + reflectedVel c ω Ω R 0 t ∧
      rightLimit (fun x ↦ totalHarmonicStress ρ c ω Ω R T x t) 0 =
        -((ρ * c : ℝ) : ℂ) * transmittedVel c ω Ω T 0 t ∧
      leftLimit (fun x ↦ totalHarmonicStress ρ c ω Ω R T x t) 0 =
        -((ρ * c : ℝ) : ℂ) * incidentVel c ω 0 t +
          ((ρ * c : ℝ) : ℂ) * reflectedVel c ω Ω R 0 t := by
  have hfl (sgn : ℝ) {A : ℤ → ℂ} (hA : Summable A) : Continuous (fun x : ℝ ↦ ∑' k : ℤ, A k *
      exp (((harmonicFreq ω Ω k * (t + sgn * (x / c)) : ℝ) : ℂ) * I)) :=
    continuous_tsum (fun _ ↦ continuous_const.mul (continuous_exp.comp (by fun_prop)))
      (summable_norm_iff.mpr hA) fun _ _ ↦ (norm_mul_cexp_I _ _).le
  have hTr : Continuous (fun x ↦ transmittedVel c ω Ω T x t) := by
    simpa [transmittedVel, sub_eq_add_neg] using hfl (-1) hT
  have hRf : Continuous (fun x ↦ reflectedVel c ω Ω R x t) := by
    simpa [reflectedVel] using hfl 1 hR
  have hIn : Continuous (fun x ↦ incidentVel c ω x t) := by unfold incidentVel; fun_prop
  have hSr : Continuous (fun x ↦ -((ρ * c : ℝ) : ℂ) * transmittedVel c ω Ω T x t) :=
    continuous_const.mul hTr
  have hSl : Continuous (fun x ↦
      -((ρ * c : ℝ) : ℂ) * incidentVel c ω x t + ((ρ * c : ℝ) : ℂ) * reflectedVel c ω Ω R x t) :=
    (continuous_const.mul hIn).add (continuous_const.mul hRf)
  simp only [totalHarmonicVel, totalHarmonicStress, transmittedStress, incidentStress,
    reflectedStress]
  exact ⟨hasSideLimitsAt_piecewise (tendsto_c hTr 0) (tendsto_c (hIn.add hRf) 0),
    hasSideLimitsAt_piecewise (tendsto_c hSr 0) (tendsto_c hSl 0),
    rightLimit_piecewise (tendsto_c hTr 0), leftLimit_piecewise (tendsto_c (hIn.add hRf) 0),
    rightLimit_piecewise (tendsto_c hSr 0), leftLimit_piecewise (tendsto_c hSl 0)⟩

/-- Existence of one-sided spatial limits at `x₀ = 0` for `totalHarmonicVel`. -/
theorem hasSideLimitsAt_totalHarmonicVel (c ω Ω : ℝ) {R T : ℤ → ℂ} (hR : Summable R)
    (hT : Summable T) (t : ℝ) : HasSideLimitsAt (fun x ↦ totalHarmonicVel c ω Ω R T x t) 0 :=
  (total_limits (ρ := 1) hR hT t).1

/-- Existence of one-sided spatial limits at `x₀ = 0` for `totalHarmonicStress`. -/
theorem hasSideLimitsAt_totalHarmonicStress (ρ c ω Ω : ℝ) {R T : ℤ → ℂ} (hR : Summable R)
    (hT : Summable T) (t : ℝ) : HasSideLimitsAt (fun x ↦ totalHarmonicStress ρ c ω Ω R T x t) 0 :=
  (total_limits hR hT t).2.1

private lemma tsum_comb {R T : ℤ → ℂ} (hR : Summable R) (hT : Summable T) (Ω t : ℝ) (s : ℂ) :
    (∑' k : ℤ, T k * exp (((k * Ω * t : ℝ) : ℂ) * I)) +
      s * (∑' k : ℤ, R k * exp (((k * Ω * t : ℝ) : ℂ) * I)) =
    ∑' k : ℤ, (T k + s * R k) * exp (((k * Ω * t : ℝ) : ℂ) * I) := by
  have hsR := sum_sh_exp (summable_norm_iff.mpr hR) Ω t 0
  have hsT := sum_sh_exp (summable_norm_iff.mpr hT) Ω t 0
  simp only [add_zero] at hsR hsT
  rw [← hsR.tsum_mul_left, ← hsT.tsum_add (hsR.mul_left s)]; exact tsum_congr fun k ↦ by ring

/-- Velocity jump expansion at `x₀ = 0`. -/
theorem jumpAt_totalHarmonicVel (c ω Ω : ℝ) {R T : ℤ → ℂ} (hR : Summable R) (hT : Summable T)
    (t : ℝ) : jumpAt (fun x ↦ totalHarmonicVel c ω Ω R T x t) 0 =
      exp ((ω : ℂ) * t * I) *
        (-1 + ∑' k : ℤ, psiCoeff R T k * exp (((k * Ω * t : ℝ) : ℂ) * I)) := by
  have h := tsum_comb hR hT Ω t (-1)
  simp only [neg_one_mul, ← sub_eq_add_neg, ← psiCoeff_apply] at h
  obtain ⟨_, _, hr, hl, _, _⟩ := total_limits (ρ := 1) hR hT t
  rw [jumpAt_def, hr, hl, tr_zero, ref_zero, show incidentVel c ω 0 t = exp ((ω : ℂ) * t * I) by
    simp [incidentVel, ofReal_mul]]; linear_combination exp ((ω : ℂ) * t * I) * h

/-- Stress mean expansion at `x₀ = 0`. -/
theorem meanAt_totalHarmonicStress (ρ c ω Ω : ℝ) {R T : ℤ → ℂ} (hR : Summable R) (hT : Summable T)
    (t : ℝ) : meanAt (fun x ↦ totalHarmonicStress ρ c ω Ω R T x t) 0 =
      -(((ρ * c : ℝ) : ℂ) / 2) * exp ((ω : ℂ) * t * I) *
        (1 + ∑' k : ℤ, psiCoeff R T k * exp (((k * Ω * t : ℝ) : ℂ) * I)) := by
  have h := tsum_comb hR hT Ω t (-1)
  simp only [neg_one_mul, ← sub_eq_add_neg, ← psiCoeff_apply] at h
  obtain ⟨_, _, _, _, hr, hl⟩ := total_limits hR hT t
  rw [meanAt_def, hr, hl, tr_zero, ref_zero, real_smul, ofReal_inv, ofReal_ofNat,
    show incidentVel c ω 0 t = exp ((ω : ℂ) * t * I) by simp [incidentVel, ofReal_mul]]
  linear_combination -(((ρ * c : ℝ) : ℂ) / 2) * exp ((ω : ℂ) * t * I) * h

/-- Stress jump expansion at `x₀ = 0`. -/
theorem jumpAt_totalHarmonicStress (ρ c ω Ω : ℝ) {R T : ℤ → ℂ} (hR : Summable R) (hT : Summable T)
    (t : ℝ) : jumpAt (fun x ↦ totalHarmonicStress ρ c ω Ω R T x t) 0 =
      ((ρ * c : ℝ) : ℂ) * exp ((ω : ℂ) * t * I) *
        (1 - ∑' k : ℤ, phiCoeff R T k * exp (((k * Ω * t : ℝ) : ℂ) * I)) := by
  have h := tsum_comb hR hT Ω t 1; simp only [one_mul, ← phiCoeff_apply] at h
  obtain ⟨_, _, _, _, hr, hl⟩ := total_limits hR hT t
  rw [jumpAt_def, hr, hl, tr_zero, ref_zero, show incidentVel c ω 0 t = exp ((ω : ℂ) * t * I) by
    simp [incidentVel, ofReal_mul]]
  linear_combination -((ρ * c : ℝ) : ℂ) * exp ((ω : ℂ) * t * I) * h

/-- Velocity mean expansion at `x₀ = 0`. -/
theorem meanAt_totalHarmonicVel (c ω Ω : ℝ) {R T : ℤ → ℂ} (hR : Summable R) (hT : Summable T)
    (t : ℝ) : meanAt (fun x ↦ totalHarmonicVel c ω Ω R T x t) 0 =
      (1 / 2 : ℂ) * exp ((ω : ℂ) * t * I) *
        (1 + ∑' k : ℤ, phiCoeff R T k * exp (((k * Ω * t : ℝ) : ℂ) * I)) := by
  have h := tsum_comb hR hT Ω t 1; simp only [one_mul, ← phiCoeff_apply] at h
  obtain ⟨_, _, hr, hl, _, _⟩ := total_limits (ρ := 1) hR hT t
  rw [meanAt_def, hr, hl, tr_zero, ref_zero, real_smul, ofReal_inv, ofReal_ofNat,
    show incidentVel c ω 0 t = exp ((ω : ℂ) * t * I) by simp [incidentVel, ofReal_mul]]
  linear_combination (1 / 2 : ℂ) * exp ((ω : ℂ) * t * I) * h

/-! ### Reduced parameters and infinite / truncated tridiagonal systems -/

/-- Reduced dimensionless compliance parameter `ρ c 𝒞₀`. -/
def reducedCompliance (ρ c C₀ : ℝ) : ℝ := ρ * c * C₀
/-- Reduced dimensionless compliance dissipation parameter `ρ c 𝒬_{C₀}`. -/
def reducedComplianceDissip (ρ c QC₀ : ℝ) : ℝ := ρ * c * QC₀
/-- Reduced dimensionless inertia parameter `ℳ₀ / (ρ c)`. -/
noncomputable def reducedInertia (ρ c M₀ : ℝ) : ℝ := M₀ / (ρ * c)
/-- Reduced dimensionless inertia dissipation parameter `𝒬_{M₀} / (ρ c)`. -/
noncomputable def reducedInertiaDissip (ρ c QM₀ : ℝ) : ℝ := QM₀ / (ρ * c)
@[simp] theorem reducedCompliance_apply (ρ c C₀ : ℝ) :
    reducedCompliance ρ c C₀ = ρ * c * C₀ := by rfl
@[simp] theorem reducedComplianceDissip_apply (ρ c QC₀ : ℝ) :
    reducedComplianceDissip ρ c QC₀ = ρ * c * QC₀ := by rfl
@[simp] theorem reducedInertia_apply (ρ c M₀ : ℝ) : reducedInertia ρ c M₀ = M₀ / (ρ * c) := by rfl
@[simp] theorem reducedInertiaDissip_apply (ρ c QM₀ : ℝ) :
    reducedInertiaDissip ρ c QM₀ = QM₀ / (ρ * c) := by rfl

/-- Infinite tridiagonal Floquet coupling operator at harmonic index `k : ℤ`. -/
noncomputable def harmonicSystemOp (X εX QX εQX ω Ω : ℝ) (u : ℤ → ℂ) (k : ℤ) : ℂ :=
  let cOff : ℂ := (((X * εX * harmonicFreq ω Ω k : ℝ) : ℂ) - I * (QX * εQX : ℝ)) / 4
  let cDiag : ℂ := 1 + ((QX : ℝ) : ℂ) / 2 + I * (((X * harmonicFreq ω Ω k : ℝ) : ℂ) / 2)
  cOff * u (k - 1) + cDiag * u k - cOff * u (k + 1)

/-- Infinite tridiagonal right-hand side vector supported on `k ∈ {-1, 0, 1}`. -/
noncomputable def harmonicSystemRHS (X εX QX εQX ω Ω : ℝ) (k : ℤ) : ℂ :=
  if k = -1 then (((X * εX * harmonicFreq ω Ω (-1) : ℝ) : ℂ) - I * (QX * εQX : ℝ)) / 4
  else if k = 0 then 1 - ((QX : ℝ) : ℂ) / 2 - I * (((X * ω : ℝ) : ℂ) / 2)
  else if k = 1 then -(((X * εX * harmonicFreq ω Ω 1 : ℝ) : ℂ) - I * (QX * εQX : ℝ)) / 4 else 0

/-- Finite `(2N + 1) × (2N + 1)` truncated tridiagonal harmonic matrix (`-N ≤ k ≤ N`). -/
noncomputable def truncatedHarmonicMatrix (N : ℕ) (X εX QX εQX ω Ω : ℝ) :
    Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℂ :=
  Matrix.of fun i j ↦
    let ki : ℤ := (i : ℤ) - (N : ℤ); let kj : ℤ := (j : ℤ) - (N : ℤ)
    let cOff : ℂ := (((X * εX * harmonicFreq ω Ω ki : ℝ) : ℂ) - I * (QX * εQX : ℝ)) / 4
    let cDiag : ℂ := 1 + ((QX : ℝ) : ℂ) / 2 + I * (((X * harmonicFreq ω Ω ki : ℝ) : ℂ) / 2)
    if kj = ki - 1 then cOff else if kj = ki then cDiag else if kj = ki + 1 then -cOff else 0

/-- Finite `(2N + 1)` truncated right-hand side vector (`-N ≤ k ≤ N`). -/
noncomputable def truncatedHarmonicRHS (N : ℕ) (X εX QX εQX ω Ω : ℝ) : Fin (2 * N + 1) → ℂ :=
  fun i ↦ harmonicSystemRHS X εX QX εQX ω Ω ((i : ℤ) - (N : ℤ))

/-- Multiplication by `truncatedHarmonicMatrix N` agrees with `harmonicSystemOp` on sequences
supported in `[-N, N]`. -/
theorem truncatedHarmonicMatrix_mulVec_eq (N : ℕ) (X εX QX εQX ω Ω : ℝ)
    {u : ℤ → ℂ} (hsupp : ∀ k : ℤ, k < -(N : ℤ) ∨ (N : ℤ) < k → u k = 0) (i : Fin (2 * N + 1)) :
    (truncatedHarmonicMatrix N X εX QX εQX ω Ω).mulVec
        (fun j : Fin (2 * N + 1) ↦ u ((j : ℤ) - (N : ℤ))) i =
      harmonicSystemOp X εX QX εQX ω Ω u ((i : ℤ) - (N : ℤ)) := by
  classical
  set ki : ℤ := (i : ℤ) - (N : ℤ)
  set cO : ℂ := (((X * εX * harmonicFreq ω Ω ki : ℝ) : ℂ) - I * (QX * εQX : ℝ)) / 4
  set cD : ℂ := 1 + ((QX : ℝ) : ℂ) / 2 + I * (((X * harmonicFreq ω Ω ki : ℝ) : ℂ) / 2)
  have hterm (j : Fin (2 * N + 1)) :
      truncatedHarmonicMatrix N X εX QX εQX ω Ω i j * u ((j : ℤ) - (N : ℤ)) =
        (if (j : ℤ) - (N : ℤ) = ki - 1 then cO * u (ki - 1) else 0) +
        (if (j : ℤ) - (N : ℤ) = ki then cD * u ki else 0) +
        (if (j : ℤ) - (N : ℤ) = ki + 1 then -cO * u (ki + 1) else 0) := by
    rw [truncatedHarmonicMatrix, Matrix.of_apply]; generalize (j : ℤ) - (N : ℤ) = kj
    change (if kj = ki - 1 then cO else if kj = ki then cD else if kj = ki + 1 then -cO else 0) *
      u kj = _
    by_cases h1 : kj = ki - 1
    · subst h1; simp [show ki - 1 ≠ ki by omega, show ki - 1 ≠ ki + 1 by omega]
    · by_cases h2 : kj = ki
      · subst h2; simp [h1, show ki ≠ ki + 1 by omega]
      · by_cases h3 : kj = ki + 1
        · subst h3; simp [show ki + 1 ≠ ki - 1 by omega, show ki + 1 ≠ ki by omega]
        · simp [h1, h2, h3]
  have ev (m : ℤ) (v : ℂ) (hz : m < -(N : ℤ) ∨ (N : ℤ) < m → v = 0) :
      (∑ j : Fin (2 * N + 1), if (j : ℤ) - (N : ℤ) = m then v else 0) = v := by
    by_cases hm : -(N : ℤ) ≤ m ∧ m ≤ (N : ℤ)
    · let idx : Fin (2 * N + 1) := ⟨(m + (N : ℤ)).toNat, by omega⟩
      rw [Finset.sum_eq_single idx (fun j _ hj ↦ by
        simp [show (j : ℤ) - (N : ℤ) ≠ m from fun h ↦ hj (by ext; simp [idx]; omega)])
        (fun h ↦ absurd (Finset.mem_univ idx) h)]; simp [idx]; omega
    · simp [hz (by omega)]
  simp only [Matrix.mulVec, dotProduct, hterm, Finset.sum_add_distrib]
  rw [ev (ki - 1) _ fun h ↦ by simp [hsupp _ h], ev ki _ fun h ↦ by simp [hsupp _ h],
    ev (ki + 1) _ fun h ↦ by simp [hsupp _ h]]; simp only [harmonicSystemOp, ki, cO, cD]; ring

/-! ### Fourier orthogonality and equivalence with modulated jump conditions -/

private lemma fourier_zero {Ω : ℝ} (hΩ : Ω ≠ 0) {c : ℤ → ℂ} (hc : Summable (fun k : ℤ ↦ ‖c k‖))
    (h0 : ∀ t : ℝ, (∑' k : ℤ, c k * exp (((k * Ω * t : ℝ) : ℂ) * I)) = 0) : ∀ m : ℤ, c m = 0 := by
  intro m; set P : ℝ := 2 * Real.pi / Ω
  let f : ℤ → C(ℝ, ℂ) := fun k ↦
    ⟨fun t ↦ c k * exp ((((k - m : ℤ) : ℝ) * Ω * t : ℝ) * I), by fun_prop⟩
  have hq := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm (a := 0) (b := P) (f := f)
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦
      (ContinuousMap.norm_le _ (norm_nonneg (c k))).mpr fun _ ↦ (norm_mul_cexp_I _ _).le) hc)
  have hpt (t : ℝ) : (∑' k : ℤ, f k t) = 0 := by
    rw [show (∑' k : ℤ, f k t) = exp (-(((m * Ω * t : ℝ) : ℂ) * I)) *
        ∑' k : ℤ, c k * exp (((k * Ω * t : ℝ) : ℂ) * I) by
      rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_; simp only [f, ContinuousMap.coe_mk]
      rw [show (((k - m : ℤ) : ℝ) * Ω * t : ℝ) * (I : ℂ) =
        -(((m * Ω * t : ℝ) : ℂ) * I) + (((k * Ω * t : ℝ) : ℂ) * I) by push_cast; ring, exp_add]
      ring, h0 t, mul_zero]
  rw [show (∫ t in (0 : ℝ)..P, ∑' k : ℤ, f k t) = 0 by simp [hpt], tsum_eq_single m fun k hkm ↦ by
    set α : ℂ := (((k - m : ℤ) : ℝ) * Ω : ℝ) * I
    have hα : α ≠ 0 := by
      simp only [α]; push_cast; exact mul_ne_zero (mul_ne_zero
        (sub_ne_zero.mpr (by exact_mod_cast hkm)) (by exact_mod_cast hΩ)) I_ne_zero
    rw [show (fun t : ℝ ↦ f k t) = fun t : ℝ ↦ c k * exp (α * (t : ℂ)) by
        ext t; simp only [f, ContinuousMap.coe_mk, α]; congr 2; push_cast; ring,
      intervalIntegral.integral_const_mul, integral_exp_mul_complex hα,
      show α * (P : ℂ) = ((k - m : ℤ) : ℂ) * (2 * Real.pi * I) by
        simp only [α, P]; push_cast; field_simp [hΩ],
      exp_int_mul_two_pi_mul_I, ofReal_zero, mul_zero, exp_zero, sub_self, zero_div, mul_zero],
    show (∫ t in (0 : ℝ)..P, f m t) = (P : ℂ) * c m by
      rw [show (fun t : ℝ ↦ f m t) = fun _ : ℝ ↦ c m by ext t; simp [f],
        intervalIntegral.integral_const, sub_zero, real_smul]] at hq
  exact (mul_eq_zero.mp hq).resolve_left (by
    exact_mod_cast div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hΩ)

private lemma hasDerivAt_cexp_mul (α : ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ exp (α * (r : ℂ))) (α * exp (α * (s : ℂ))) s := by
  simpa [mul_comm] using ((ofRealCLM.hasDerivAt (x := s)).const_mul α).cexp

private lemma hasDerivAt_fn_mul {f g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t :=
  hf.mul hg

private lemma harmonicSystemRHS_eq_zero {X εX QX εQX ω Ω : ℝ} {k : ℤ}
    (hk : k ∉ ({-1, 0, 1} : Finset ℤ)) :
    harmonicSystemRHS X εX QX εQX ω Ω k = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  simp [harmonicSystemRHS, hk.1, hk.2.1, hk.2.2]

private lemma summable_harmonicSystemOp_sub_rhs (X εX QX εQX ω Ω : ℝ) {u : ℤ → ℂ}
    (hu : Summable (fun k : ℤ ↦ ‖u k‖))
    (huw : Summable (fun k : ℤ ↦ ‖harmonicFreq ω Ω k‖ * ‖u k‖)) :
    Summable (fun k : ℤ ↦ ‖harmonicSystemOp X εX QX εQX ω Ω u k -
      harmonicSystemRHS X εX QX εQX ω Ω k‖) := by
  let op := harmonicSystemOp X εX QX εQX ω Ω u
  let rhs := harmonicSystemRHS X εX QX εQX ω Ω
  let w := harmonicFreq ω Ω
  have hsh (d : ℤ) : Summable (fun k : ℤ ↦ ‖w k‖ * ‖u (k + d)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun k ↦ ?_) (((Equiv.summable_iff (Equiv.addRight d)).mpr huw).add
        (((Equiv.summable_iff (Equiv.addRight d)).mpr hu).mul_left ‖(d : ℝ) * Ω‖))
    calc _ ≤ (‖w (k + d)‖ + ‖(d : ℝ) * Ω‖) * ‖u (k + d)‖ := by
          gcongr; rw [show w k = w (k + d) - (d : ℝ) * Ω by simp [w]; ring]
          exact norm_sub_le _ _
      _ = _ := by simp only [Function.comp_apply, Equiv.coe_addRight, w]; ring
  have hrhs : Summable (fun k : ℤ ↦ ‖rhs k‖) :=
    summable_of_ne_finset_zero (s := {-1, 0, 1}) fun k hk ↦ by
      simp [rhs, harmonicSystemRHS_eq_zero hk]
  set C1 := ‖((X * εX : ℝ) : ℂ) / 4‖; set C2 := ‖I * (QX * εQX : ℝ) / 4‖
  set C3 := ‖(1 : ℂ) + ((QX : ℝ) : ℂ) / 2‖; set C4 := ‖I * ((X : ℝ) : ℂ) / 2‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (((((hsh (-1)).mul_left C1).add (((Equiv.summable_iff (Equiv.addRight (-1 : ℤ))).mpr
      hu).mul_left C2)).add ((hu.mul_left C3).add (huw.mul_left C4))).add
      ((((hsh 1).mul_left C1).add (((Equiv.summable_iff (Equiv.addRight (1 : ℤ))).mpr hu).mul_left
        C2)).add hrhs))
  set cO : ℂ := (((X * εX * w k : ℝ) : ℂ) - I * (QX * εQX : ℝ)) / 4
  set cD : ℂ := 1 + ((QX : ℝ) : ℂ) / 2 + I * (((X * w k : ℝ) : ℂ) / 2)
  have hO : ‖cO‖ ≤ C1 * ‖w k‖ + C2 := by
    rw [show cO = ((X * εX : ℝ) : ℂ) / 4 * (w k : ℂ) - I * (QX * εQX : ℝ) / 4 by
      simp only [cO]; push_cast; ring]; exact (norm_sub_le _ _).trans (by rw [norm_mul, norm_real])
  have hD : ‖cD‖ ≤ C3 + C4 * ‖w k‖ := by
    rw [show cD = (1 + ((QX : ℝ) : ℂ) / 2) + I * ((X : ℝ) : ℂ) / 2 * (w k : ℂ) by
      simp only [cD]; push_cast; ring]; exact (norm_add_le _ _).trans (by rw [norm_mul, norm_real])
  calc ‖op k - rhs k‖ ≤ ‖cO‖ * ‖u (k + (-1))‖ + ‖cD‖ * ‖u k‖ + ‖cO‖ * ‖u (k + 1)‖ + ‖rhs k‖ := by
        simp only [op, harmonicSystemOp, sub_eq_add_neg k 1]
        rw [← norm_mul, ← norm_mul, ← norm_mul]
        exact (norm_sub_le _ _).trans
          (by gcongr; exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _))
    _ ≤ (C1 * ‖w k‖ + C2) * ‖u (k + (-1))‖ + (C3 + C4 * ‖w k‖) * ‖u k‖ +
          (C1 * ‖w k‖ + C2) * ‖u (k + 1)‖ + ‖rhs k‖ := by gcongr
    _ = _ := by simp only [Function.comp_apply, Equiv.coe_addRight, w]; ring

private lemma tsum_harmonicSystemOp_sub_rhs (X εX QX εQX ω Ω t : ℝ) {u : ℤ → ℂ}
    (hu : Summable (fun k : ℤ ↦ ‖u k‖))
    (huw : Summable (fun k : ℤ ↦ ‖harmonicFreq ω Ω k‖ * ‖u k‖)) :
    (∑' k : ℤ, (harmonicSystemOp X εX QX εQX ω Ω u k -
        harmonicSystemRHS X εX QX εQX ω Ω k) * exp (((k * Ω * t : ℝ) : ℂ) * I)) =
      let Ep : ℂ := exp (((Ω * t : ℝ) : ℂ) * I)
      let Em : ℂ := exp (-(((Ω * t : ℝ) : ℂ) * I))
      let S_u : ℂ := ∑' k : ℤ, u k * exp (((k * Ω * t : ℝ) : ℂ) * I)
      let S_wu : ℂ := ∑' k : ℤ, ((harmonicFreq ω Ω k : ℂ) * u k) * exp (((k * Ω * t : ℝ) : ℂ) * I)
      let rhs := harmonicSystemRHS X εX QX εQX ω Ω
      ((-(I * (QX * εQX : ℝ))) / 4) * (Ep - Em) * S_u +
      ((X * εX * Ω : ℝ) : ℂ) / 4 * (Ep + Em) * S_u +
      ((X * εX : ℝ) : ℂ) / 4 * (Ep - Em) * S_wu +
      (1 + ((QX : ℝ) : ℂ) / 2) * S_u + I * ((X : ℝ) : ℂ) / 2 * S_wu -
      (rhs (-1) * Em + rhs 0 + rhs 1 * Ep) := by
  let op := harmonicSystemOp X εX QX εQX ω Ω u
  let rhs := harmonicSystemRHS X εX QX εQX ω Ω
  let e : ℤ → ℂ := fun k ↦ exp (((k * Ω * t : ℝ) : ℂ) * I)
  let wu : ℤ → ℂ := fun k ↦ (harmonicFreq ω Ω k : ℂ) * u k
  set Ep : ℂ := exp (((Ω * t : ℝ) : ℂ) * I)
  set Em : ℂ := exp (-(((Ω * t : ℝ) : ℂ) * I))
  have hwu : Summable (fun k : ℤ ↦ ‖wu k‖) := by
    convert huw using 1; ext k; simp only [wu, norm_mul, norm_real]
  have hsum : Summable (fun k : ℤ ↦ u (k - 1) * e k) := by
    simp only [sub_eq_add_neg]; exact sum_sh_exp hu Ω t (-1)
  have hsup : Summable (fun k : ℤ ↦ u (k + 1) * e k) := sum_sh_exp hu Ω t 1
  have hswm : Summable (fun k : ℤ ↦ wu (k - 1) * e k) := by
    simp only [sub_eq_add_neg]; exact sum_sh_exp hwu Ω t (-1)
  have hswp : Summable (fun k : ℤ ↦ wu (k + 1) * e k) := sum_sh_exp hwu Ω t 1
  have hsr : Summable (fun k : ℤ ↦ rhs k * e k) :=
    summable_of_ne_finset_zero (s := {-1, 0, 1}) fun k hk ↦ by
      simp [rhs, harmonicSystemRHS_eq_zero hk]
  have hsop : Summable (fun k : ℤ ↦ op k * e k) := by
    have hd : Summable (fun k : ℤ ↦ (op k - rhs k) * e k) :=
      Summable.of_norm_bounded (summable_harmonicSystemOp_sub_rhs X εX QX εQX ω Ω hu huw)
        fun _ ↦ (norm_mul_cexp_I _ _).le
    simpa [sub_mul, sub_add_cancel] using hd.add hsr
  have ht1 := (hsum.sub hsup).mul_left ((-(I * (QX * εQX : ℝ))) / 4)
  have ht2 := (hsum.add hsup).mul_left (((X * εX * Ω : ℝ) : ℂ) / 4)
  have ht3 := (hswm.sub hswp).mul_left (((X * εX : ℝ) : ℂ) / 4)
  have ht41 := (Summable.of_norm_bounded hu fun _ ↦ (norm_mul_cexp_I _ _).le :
    Summable (fun k : ℤ ↦ u k * e k)).mul_left ((1 : ℂ) + ((QX : ℝ) : ℂ) / 2)
  have ht42 := (Summable.of_norm_bounded hwu fun _ ↦ (norm_mul_cexp_I _ _).le :
    Summable (fun k : ℤ ↦ wu k * e k)).mul_left (I * ((X : ℝ) : ℂ) / 2)
  have hsh_cexp (a : ℤ → ℂ) (ha : Summable (fun k : ℤ ↦ ‖a k‖)) (d : ℤ) :
      (∑' k : ℤ, a (k + d) * e k) = exp (-(((d * Ω * t : ℝ) : ℂ) * I)) * ∑' k : ℤ, a k * e k := by
    rw [← (Summable.of_norm_bounded ha fun _ ↦ (norm_mul_cexp_I _ _).le :
        Summable (fun k : ℤ ↦ a k * e k)).tsum_mul_left,
      ← Equiv.tsum_eq (Equiv.addRight d) (fun k : ℤ ↦
        exp (-(((d * Ω * t : ℝ) : ℂ) * I)) * (a k * e k))]
    refine tsum_congr fun k ↦ ?_; simp only [Equiv.coe_addRight, e]
    rw [mul_left_comm (exp _), ← exp_add]; congr 2; push_cast; ring
  have hsh_m (a : ℤ → ℂ) (ha : Summable (fun k : ℤ ↦ ‖a k‖)) :
      (∑' k : ℤ, a (k - 1) * e k) = Ep * ∑' k : ℤ, a k * e k := by
    simp only [sub_eq_add_neg]; rw [hsh_cexp a ha (-1)]
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, ofReal_neg, neg_neg, Ep]
  have hsh_p (a : ℤ → ℂ) (ha : Summable (fun k : ℤ ↦ ‖a k‖)) :
      (∑' k : ℤ, a (k + 1) * e k) = Em * ∑' k : ℤ, a k * e k := by
    rw [hsh_cexp a ha 1]; simp only [Int.cast_one, one_mul, Em]
  have hrhs_sum : (∑' k : ℤ, rhs k * e k) = rhs (-1) * Em + rhs 0 + rhs 1 * Ep := by
    rw [tsum_eq_sum (s := ({-1, 0, 1} : Finset ℤ)) fun k hk ↦ by
      simp [rhs, harmonicSystemRHS_eq_zero hk]]
    have hm1 : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ) := by simp
    have h01 : (0 : ℤ) ∉ ({1} : Finset ℤ) := by simp
    rw [Finset.sum_insert hm1, Finset.sum_insert h01, Finset.sum_singleton]
    simp only [show e 0 = 1 by simp [e], show e 1 = Ep by simp [e, Ep],
      show e (-1) = Em by simp [e, Em], mul_one]; ring
  have hop_congr : (∑' k : ℤ, op k * e k) =
      ∑' k : ℤ, (((-(I * (QX * εQX : ℝ))) / 4) * (u (k - 1) * e k - u (k + 1) * e k) +
        ((X * εX * Ω : ℝ) : ℂ) / 4 * (u (k - 1) * e k + u (k + 1) * e k) +
        ((X * εX : ℝ) : ℂ) / 4 * (wu (k - 1) * e k - wu (k + 1) * e k) +
        ((1 + ((QX : ℝ) : ℂ) / 2) * (u k * e k) + I * ((X : ℝ) : ℂ) / 2 * (wu k * e k))) :=
    tsum_congr fun k ↦ by
      simp only [op, harmonicSystemOp, harmonicFreq_apply, wu]; push_cast; ring
  have hop_sum : (∑' k : ℤ, op k * e k) =
      ((-(I * (QX * εQX : ℝ))) / 4) * (Ep - Em) * (∑' k : ℤ, u k * e k) +
      ((X * εX * Ω : ℝ) : ℂ) / 4 * (Ep + Em) * (∑' k : ℤ, u k * e k) +
      ((X * εX : ℝ) : ℂ) / 4 * (Ep - Em) * (∑' k : ℤ, wu k * e k) +
      (1 + ((QX : ℝ) : ℂ) / 2) * (∑' k : ℤ, u k * e k) +
      I * ((X : ℝ) : ℂ) / 2 * (∑' k : ℤ, wu k * e k) := by
    rw [hop_congr, ((ht1.add ht2).add ht3).tsum_add (ht41.add ht42),
      (ht1.add ht2).tsum_add ht3, ht1.tsum_add ht2, ht41.tsum_add ht42,
      tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
      hsum.tsum_sub hsup, hsum.tsum_add hsup, hswm.tsum_sub hswp,
      hsh_m u hu, hsh_p u hu, hsh_m wu hwu, hsh_p wu hwu]; ring
  dsimp only
  have hsub : (∑' k : ℤ, (op k - rhs k) * e k) =
      (∑' k : ℤ, op k * e k) - (∑' k : ℤ, rhs k * e k) := by
    simp only [sub_mul]; exact hsop.tsum_sub hsr
  change (∑' k : ℤ, (op k - rhs k) * e k) = _
  rw [hsub, hop_sum, hrhs_sum]

private noncomputable def harmonicMeanTrace (ω Ω : ℝ) (u : ℤ → ℂ) (s : ℝ) : ℂ :=
  (1 / 2 : ℂ) * exp ((ω : ℂ) * s * I) *
    (1 + ∑' k : ℤ, u k * exp (((k * Ω * s : ℝ) : ℂ) * I))

private lemma harmonic_jump_algebra (X εX QX εQX ω Ω : ℝ) (E0 Ep Em S_u S_wu : ℂ) :
    E0 * (-1 + S_u) +
      ((((X * εX * Ω : ℝ) : ℂ) * ((Ep + Em) / 2) * ((1 / 2 : ℂ) * E0 * (1 + S_u)) +
        (((X : ℂ) * (1 + (εX : ℂ) * ((Ep - Em) * (-I / 2)))) *
          ((1 / 2 : ℂ) * ((I * (ω : ℂ)) * E0 + I * E0 * S_wu)))) +
        ((QX : ℂ) * (1 + (εQX : ℂ) * ((Ep - Em) * (-I / 2)))) *
          ((1 / 2 : ℂ) * E0 * (1 + S_u))) =
      E0 * (((-(I * (QX * εQX : ℝ))) / 4) * (Ep - Em) * S_u +
        ((X * εX * Ω : ℝ) : ℂ) / 4 * (Ep + Em) * S_u +
        ((X * εX : ℝ) : ℂ) / 4 * (Ep - Em) * S_wu +
        (1 + ((QX : ℝ) : ℂ) / 2) * S_u + I * ((X : ℝ) : ℂ) / 2 * S_wu -
        ((((X * εX * (ω + (-1 : ℝ) * Ω) : ℝ) : ℂ) - I * (QX * εQX : ℝ)) / 4 * Em +
          (1 - ((QX : ℝ) : ℂ) / 2 - I * (((X * ω : ℝ) : ℂ) / 2)) +
          -(((X * εX * (ω + (1 : ℝ) * Ω) : ℝ) : ℂ) - I * (QX * εQX : ℝ)) / 4 * Ep)) := by
  push_cast
  linear_combination (-(E0 * (X : ℂ) * (εX : ℂ) * (Ep - Em) * ((ω : ℂ) + S_wu) / 4)) * I_sq

private lemma hasDerivAt_harmonicMeanTrace (ω Ω : ℝ) {u : ℤ → ℂ}
    (hu : Summable (fun k : ℤ ↦ ‖u k‖))
    (huw : Summable (fun k : ℤ ↦ ‖harmonicFreq ω Ω k‖ * ‖u k‖)) (t : ℝ) :
    HasDerivAt (harmonicMeanTrace ω Ω u)
      ((1 / 2 : ℂ) * ((I * (ω : ℂ)) * exp ((ω : ℂ) * t * I) +
        I * exp ((ω : ℂ) * t * I) *
          ∑' k : ℤ, ((harmonicFreq ω Ω k : ℂ) * u k) * exp (((k * Ω * t : ℝ) : ℂ) * I))) t := by
  let g : ℤ → ℝ → ℂ := fun k s ↦ u k * exp (((harmonicFreq ω Ω k * s : ℝ) : ℂ) * I)
  let g' : ℤ → ℝ → ℂ := fun k s ↦
    (I * (harmonicFreq ω Ω k : ℂ)) * u k * exp (((harmonicFreq ω Ω k * s : ℝ) : ℂ) * I)
  have htd : HasDerivAt (fun r : ℝ ↦ ∑' k : ℤ, g k r) (∑' k : ℤ, g' k t) t :=
    hasDerivAt_tsum (y₀ := 0) huw (fun k r ↦ by
        have hm := (hasDerivAt_cexp_mul ((harmonicFreq ω Ω k : ℂ) * I) r).const_mul (u k)
        have hf : g k = fun z : ℝ ↦
            u k * exp (((harmonicFreq ω Ω k : ℂ) * I) * (z : ℂ)) := by
          ext z; dsimp only [g]; congr 2; push_cast; ring
        have hd : g' k r = u k * (((harmonicFreq ω Ω k : ℂ) * I) *
            exp (((harmonicFreq ω Ω k : ℂ) * I) * (r : ℂ))) := by
          dsimp only [g']
          rw [show ((harmonicFreq ω Ω k * r : ℝ) : ℂ) * I =
            ((harmonicFreq ω Ω k : ℂ) * I) * (r : ℂ) by push_cast; ring]
          ring
        rw [hf, hd]; exact hm)
      (fun k s ↦ by simp only [g', norm_mul, norm_I, one_mul, norm_real, norm_exp_ofReal_mul_I,
        mul_one, le_rfl])
      (by simpa [g] using summable_norm_iff.mp hu) t
  have hm : harmonicMeanTrace ω Ω u =
      fun s : ℝ ↦ (1 / 2 : ℂ) * (exp ((ω : ℂ) * s * I) + ∑' k : ℤ, g k s) := by
    ext s; dsimp only [harmonicMeanTrace, g]
    rw [mul_assoc (1 / 2 : ℂ), mul_add, mul_one, ← tsum_mul_left]
    congr 2; exact tsum_congr fun k ↦ by rw [cexp_sh]; ring
  have he0 : HasDerivAt (fun s : ℝ ↦ exp ((ω : ℂ) * s * I))
      ((I * ω) * exp ((ω : ℂ) * t * I)) t := by
    have hc := hasDerivAt_cexp_mul ((ω : ℂ) * I) t
    have hf : (fun s : ℝ ↦ exp ((ω : ℂ) * s * I)) =
        fun s : ℝ ↦ exp (((ω : ℂ) * I) * (s : ℂ)) := by ext s; congr 1; ring
    have hd : (I * (ω : ℂ)) * exp ((ω : ℂ) * t * I) =
        ((ω : ℂ) * I) * exp (((ω : ℂ) * I) * (t : ℂ)) := by
      rw [show ((ω : ℂ) * I) * (t : ℂ) = (ω : ℂ) * t * I by ring]; ring
    rw [hf, hd]; exact hc
  have hg'_eq : (∑' k : ℤ, g' k t) = I * exp ((ω : ℂ) * t * I) *
      ∑' k : ℤ, ((harmonicFreq ω Ω k : ℂ) * u k) * exp (((k * Ω * t : ℝ) : ℂ) * I) := by
    rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by simp only [g', cexp_sh]; ring
  rw [hm, ← hg'_eq]
  exact (he0.add htd).const_mul (1 / 2 : ℂ)

private lemma harmonic_single_jump_calc (X εX QX εQX ω Ω t : ℝ) {u : ℤ → ℂ}
    (hu : Summable (fun k : ℤ ↦ ‖u k‖))
    (huw : Summable (fun k : ℤ ↦ ‖harmonicFreq ω Ω k‖ * ‖u k‖)) :
    DifferentiableAt ℝ
      (fun s ↦ ((sinusoidalProfile X εX Ω s : ℝ) : ℂ) * harmonicMeanTrace ω Ω u s) t ∧
    exp ((ω : ℂ) * t * I) * (-1 + ∑' k : ℤ, u k * exp (((k * Ω * t : ℝ) : ℂ) * I)) +
      (deriv (fun s ↦ ((sinusoidalProfile X εX Ω s : ℝ) : ℂ) * harmonicMeanTrace ω Ω u s) t +
        ((sinusoidalProfile QX εQX Ω t : ℝ) : ℂ) * harmonicMeanTrace ω Ω u t) =
      exp ((ω : ℂ) * t * I) * ∑' k : ℤ,
        (harmonicSystemOp X εX QX εQX ω Ω u k - harmonicSystemRHS X εX QX εQX ω Ω k) *
          exp (((k * Ω * t : ℝ) : ℂ) * I) := by
  have hpr : HasDerivAt (fun s : ℝ ↦ ((sinusoidalProfile X εX Ω s : ℝ) : ℂ))
      ((X * εX * Ω : ℝ) * (Real.cos (Ω * t) : ℝ)) t := by
    have hr : HasDerivAt (fun s ↦ sinusoidalProfile X εX Ω s)
        (X * εX * Ω * Real.cos (Ω * t)) t := by
      have hs : HasDerivAt (fun s ↦ Real.sin (Ω * s)) (Real.cos (Ω * t) * Ω) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul Ω).sin
      convert ((hs.const_mul εX).const_add 1).const_mul X using 1
      · ext s; simp [sinusoidalProfile_apply]
      · ring
    rw [show ((X * εX * Ω : ℝ) : ℂ) * (Real.cos (Ω * t) : ℂ) =
      ofRealCLM (X * εX * Ω * Real.cos (Ω * t)) by simp only [ofRealCLM_apply, ofReal_mul]]
    exact (ofRealCLM.hasFDerivAt (x := sinusoidalProfile X εX Ω t)).comp_hasDerivAt t hr
  have hprod := hasDerivAt_fn_mul hpr (hasDerivAt_harmonicMeanTrace ω Ω hu huw t)
  refine ⟨hprod.differentiableAt, ?_⟩
  rw [hprod.deriv, tsum_harmonicSystemOp_sub_rhs X εX QX εQX ω Ω t hu huw]
  dsimp only
  have hsin_t : ((Real.sin (Ω * t) : ℝ) : ℂ) =
      (exp (((Ω * t : ℝ) : ℂ) * I) - exp (-(((Ω * t : ℝ) : ℂ) * I))) * (-I / 2) := by
    have hne : exp (-(((Ω * t : ℝ) : ℂ) * I)) =
        cos ((Ω * t : ℝ) : ℂ) - sin ((Ω * t : ℝ) : ℂ) * I := by
      rw [← neg_mul, exp_mul_I, cos_neg, sin_neg]; ring
    rw [ofReal_sin, exp_mul_I ((Ω * t : ℝ) : ℂ), hne]
    linear_combination sin ((Ω * t : ℝ) : ℂ) * I_sq
  have hcos_t : ((Real.cos (Ω * t) : ℝ) : ℂ) =
      (exp (((Ω * t : ℝ) : ℂ) * I) + exp (-(((Ω * t : ℝ) : ℂ) * I))) / 2 := by
    have hne : exp (-(((Ω * t : ℝ) : ℂ) * I)) =
        cos ((Ω * t : ℝ) : ℂ) - sin ((Ω * t : ℝ) : ℂ) * I := by
      rw [← neg_mul, exp_mul_I, cos_neg, sin_neg]; ring
    rw [ofReal_cos, exp_mul_I ((Ω * t : ℝ) : ℂ), hne]; ring
  have hrhs_m1 : harmonicSystemRHS X εX QX εQX ω Ω (-1) =
      (((X * εX * (ω + (-1 : ℝ) * Ω) : ℝ) : ℂ) - I * (QX * εQX : ℝ)) / 4 := by
    simp [harmonicSystemRHS, harmonicFreq_apply]
  have hrhs_0 : harmonicSystemRHS X εX QX εQX ω Ω 0 =
      1 - ((QX : ℝ) : ℂ) / 2 - I * (((X * ω : ℝ) : ℂ) / 2) := by
    simp [harmonicSystemRHS]
  have hrhs_1 : harmonicSystemRHS X εX QX εQX ω Ω 1 =
      -(((X * εX * (ω + (1 : ℝ) * Ω) : ℝ) : ℂ) - I * (QX * εQX : ℝ)) / 4 := by
    simp [harmonicSystemRHS, harmonicFreq_apply]
  have hprofX : ((sinusoidalProfile X εX Ω t : ℝ) : ℂ) =
      (X : ℂ) * (1 + (εX : ℂ) * ((exp (((Ω * t : ℝ) : ℂ) * I) -
        exp (-(((Ω * t : ℝ) : ℂ) * I))) * (-I / 2))) := by
    rw [sinusoidalProfile_apply, ofReal_mul, ofReal_add, ofReal_one, ofReal_mul, hsin_t]
  have hprofQX : ((sinusoidalProfile QX εQX Ω t : ℝ) : ℂ) =
      (QX : ℂ) * (1 + (εQX : ℂ) * ((exp (((Ω * t : ℝ) : ℂ) * I) -
        exp (-(((Ω * t : ℝ) : ℂ) * I))) * (-I / 2))) := by
    rw [sinusoidalProfile_apply, ofReal_mul, ofReal_add, ofReal_one, ofReal_mul, hsin_t]
  rw [harmonicMeanTrace, hcos_t, hprofX, hprofQX, hrhs_m1, hrhs_0, hrhs_1]
  exact harmonic_jump_algebra X εX QX εQX ω Ω
    (exp ((ω : ℂ) * t * I)) (exp (((Ω * t : ℝ) : ℂ) * I)) (exp (-(((Ω * t : ℝ) : ℂ) * I)))
    (∑' k : ℤ, u k * exp (((k * Ω * t : ℝ) : ℂ) * I))
    (∑' k : ℤ, ((harmonicFreq ω Ω k : ℂ) * u k) * exp (((k * Ω * t : ℝ) : ℂ) * I))

private lemma harmonic_single_jump_iff (X εX QX εQX ω Ω : ℝ) (hΩ : Ω ≠ 0) {u : ℤ → ℂ}
    (hu : Summable (fun k : ℤ ↦ ‖u k‖))
    (huw : Summable (fun k : ℤ ↦ ‖harmonicFreq ω Ω k‖ * ‖u k‖)) :
    (∀ t : ℝ,
      DifferentiableAt ℝ
        (fun s ↦ ((sinusoidalProfile X εX Ω s : ℝ) : ℂ) * harmonicMeanTrace ω Ω u s) t ∧
      exp ((ω : ℂ) * t * I) * (-1 + ∑' k : ℤ, u k * exp (((k * Ω * t : ℝ) : ℂ) * I)) =
        -(deriv (fun s ↦ ((sinusoidalProfile X εX Ω s : ℝ) : ℂ) * harmonicMeanTrace ω Ω u s) t +
          ((sinusoidalProfile QX εQX Ω t : ℝ) : ℂ) * harmonicMeanTrace ω Ω u t)) ↔
    ∀ k : ℤ, harmonicSystemOp X εX QX εQX ω Ω u k = harmonicSystemRHS X εX QX εQX ω Ω k := by
  have hsop_rhs := summable_harmonicSystemOp_sub_rhs X εX QX εQX ω Ω hu huw
  refine ⟨fun hf k ↦ sub_eq_zero.mp (fourier_zero hΩ hsop_rhs (fun t ↦ ?_) k),
    fun hsys t ↦ ⟨(harmonic_single_jump_calc X εX QX εQX ω Ω t hu huw).1, ?_⟩⟩
  · have h1 := (harmonic_single_jump_calc X εX QX εQX ω Ω t hu huw).2
    rw [(hf t).2] at h1
    have h2 : exp ((ω : ℂ) * t * I) * ∑' m : ℤ,
        (harmonicSystemOp X εX QX εQX ω Ω u m - harmonicSystemRHS X εX QX εQX ω Ω m) *
          exp (((m * Ω * t : ℝ) : ℂ) * I) = 0 := by
      rw [← h1, neg_add_cancel]
    exact (mul_eq_zero.mp h2).resolve_left (exp_ne_zero _)
  · have h1 := (harmonic_single_jump_calc X εX QX εQX ω Ω t hu huw).2
    simp only [hsys, sub_self, zero_mul, tsum_zero, mul_zero] at h1
    exact eq_neg_of_add_eq_zero_left h1

/-- Equivalence between `HasComplexModulatedJumpAt` for `sinusoidalInterfaceModulation` at `x₀ = 0`
and the coupled infinite tridiagonal Floquet systems for `Ψ = T - R` and `Φ = T + R`. -/
theorem hasComplexModulatedJumpAt_sinusoidal_iff {ρ c C₀ M₀ QC₀ QM₀ εC εM εQC εQM ω Ω : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hQC₀ : 0 ≤ QC₀) (hQM₀ : 0 ≤ QM₀)
    (hεC : |εC| < 1) (hεM : |εM| < 1) (hεQC : |εQC| < 1) (hεQM : |εQM| < 1) (hΩ : Ω ≠ 0)
    {R T : ℤ → ℂ} (hR : Summable R) (hT : Summable T)
    (hRw : Summable (fun k : ℤ ↦ ‖harmonicFreq ω Ω k‖ * ‖R k‖))
    (hTw : Summable (fun k : ℤ ↦ ‖harmonicFreq ω Ω k‖ * ‖T k‖)) :
    (∀ t : ℝ, HasComplexModulatedJumpAt
      (sinusoidalInterfaceModulation C₀ M₀ QC₀ QM₀ εC εM εQC εQM Ω
        hC₀ hM₀ hQC₀ hQM₀ hεC hεM hεQC hεQM)
      0 (totalHarmonicVel c ω Ω R T) (totalHarmonicStress ρ c ω Ω R T) t) ↔
    (∀ k : ℤ,
      harmonicSystemOp (reducedCompliance ρ c C₀) εC (reducedComplianceDissip ρ c QC₀) εQC
        ω Ω (psiCoeff R T) k =
      harmonicSystemRHS (reducedCompliance ρ c C₀) εC (reducedComplianceDissip ρ c QC₀) εQC
        ω Ω k) ∧
    (∀ k : ℤ,
      harmonicSystemOp (reducedInertia ρ c M₀) εM (reducedInertiaDissip ρ c QM₀) εQM
        ω Ω (phiCoeff R T) k =
      harmonicSystemRHS (reducedInertia ρ c M₀) εM (reducedInertiaDissip ρ c QM₀) εQM
        ω Ω k) := by
  have hcb (s : ℂ) : Summable (fun k : ℤ ↦ ‖T k + s * R k‖) ∧
      Summable (fun k : ℤ ↦ ‖harmonicFreq ω Ω k‖ * ‖T k + s * R k‖) :=
    ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ (norm_add_le _ _).trans
      (by rw [norm_mul]))
        ((summable_norm_iff.mpr hT).add ((summable_norm_iff.mpr hR).mul_left ‖s‖)),
     Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun _ ↦ mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by rw [norm_mul]))
        (norm_nonneg _)) (by simpa [mul_add, mul_left_comm] using hTw.add (hRw.mul_left ‖s‖))⟩
  obtain ⟨hψ, hψw⟩ : Summable (fun k : ℤ ↦ ‖psiCoeff R T k‖) ∧
      Summable (fun k : ℤ ↦ ‖harmonicFreq ω Ω k‖ * ‖psiCoeff R T k‖) := by
    simpa [psiCoeff, sub_eq_add_neg] using hcb (-1)
  obtain ⟨hφ, hφw⟩ : Summable (fun k : ℤ ↦ ‖phiCoeff R T k‖) ∧
      Summable (fun k : ℤ ↦ ‖harmonicFreq ω Ω k‖ * ‖phiCoeff R T k‖) := by
    simpa [phiCoeff] using hcb 1
  have hZ : ((ρ * c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hρ hc).ne'
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  let IM := sinusoidalInterfaceModulation C₀ M₀ QC₀ QM₀ εC εM εQC εQM Ω
    hC₀ hM₀ hQC₀ hQM₀ hεC hεM hεQC hεQM
  let Cr := reducedCompliance ρ c C₀; let QCr := reducedComplianceDissip ρ c QC₀
  let Mr := reducedInertia ρ c M₀; let QMr := reducedInertiaDissip ρ c QM₀
  let vTot := totalHarmonicVel c ω Ω R T; let σTot := totalHarmonicStress ρ c ω Ω R T
  let mψ := harmonicMeanTrace ω Ω (psiCoeff R T)
  let mφ := harmonicMeanTrace ω Ω (phiCoeff R T)
  let fψ : ℝ → ℂ := fun s ↦ ((sinusoidalProfile Cr εC Ω s : ℝ) : ℂ) * mψ s
  let fφ : ℝ → ℂ := fun s ↦ ((sinusoidalProfile Mr εM Ω s : ℝ) : ℂ) * mφ s
  have hfnσ : (fun s : ℝ ↦ ((IM.compliance s : ℝ) : ℂ) * meanAt (fun x ↦ σTot x s) 0) = -fψ := by
    ext s; rw [meanAt_totalHarmonicStress ρ c ω Ω hR hT s]
    simp only [Pi.neg_apply, IM, fψ, mψ, harmonicMeanTrace, Cr,
      sinusoidalInterfaceModulation_compliance, sinusoidalProfile_apply,
      reducedCompliance_apply]; push_cast; ring
  have hfnv : (fun s : ℝ ↦ ((IM.inertia s : ℝ) : ℂ) * meanAt (fun x ↦ vTot x s) 0) =
      fun s : ℝ ↦ ((ρ * c : ℝ) : ℂ) * fφ s := by
    ext s; rw [meanAt_totalHarmonicVel c ω Ω hR hT s]
    simp only [IM, fφ, mφ, harmonicMeanTrace, Mr, sinusoidalInterfaceModulation_inertia,
      sinusoidalProfile_apply, reducedInertia_apply]; push_cast; field_simp [hρc, hcc]
  rw [← harmonic_single_jump_iff Cr εC QCr εQC ω Ω hΩ hψ hψw,
    ← harmonic_single_jump_iff Mr εM QMr εQM ω Ω hΩ hφ hφw]
  have hpt (t : ℝ) : HasComplexModulatedJumpAt IM 0 vTot σTot t ↔
      (DifferentiableAt ℝ fψ t ∧ exp ((ω : ℂ) * t * I) *
          (-1 + ∑' k : ℤ, psiCoeff R T k * exp (((k * Ω * t : ℝ) : ℂ) * I)) =
        -(deriv fψ t + ((sinusoidalProfile QCr εQC Ω t : ℝ) : ℂ) * mψ t)) ∧
      (DifferentiableAt ℝ fφ t ∧ exp ((ω : ℂ) * t * I) *
          (-1 + ∑' k : ℤ, phiCoeff R T k * exp (((k * Ω * t : ℝ) : ℂ) * I)) =
        -(deriv fφ t + ((sinusoidalProfile QMr εQM Ω t : ℝ) : ℂ) * mφ t)) := by
    rw [hasComplexModulatedJumpAt_def, hfnσ, hfnv,
      show ((IM.complianceDissip t : ℝ) : ℂ) * meanAt (fun x ↦ σTot x t) 0 =
        -((sinusoidalProfile QCr εQC Ω t : ℝ) : ℂ) * mψ t by
        rw [meanAt_totalHarmonicStress ρ c ω Ω hR hT t]
        simp only [IM, mψ, harmonicMeanTrace, QCr, sinusoidalInterfaceModulation_complianceDissip,
          sinusoidalProfile_apply, reducedComplianceDissip_apply]; push_cast; ring,
      show ((IM.inertiaDissip t : ℝ) : ℂ) * meanAt (fun x ↦ vTot x t) 0 =
        ((ρ * c : ℝ) : ℂ) * (((sinusoidalProfile QMr εQM Ω t : ℝ) : ℂ) * mφ t) by
        rw [meanAt_totalHarmonicVel c ω Ω hR hT t]
        simp only [IM, mφ, harmonicMeanTrace, QMr, sinusoidalInterfaceModulation_inertiaDissip,
          sinusoidalProfile_apply, reducedInertiaDissip_apply]; push_cast; field_simp [hρc, hcc],
      jumpAt_totalHarmonicVel c ω Ω hR hT t, jumpAt_totalHarmonicStress ρ c ω Ω hR hT t,
      show DifferentiableAt ℝ (-fψ) t ↔ DifferentiableAt ℝ fψ t from
        ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩,
      show DifferentiableAt ℝ (fun s ↦ ((ρ * c : ℝ) : ℂ) * fφ s) t ↔ DifferentiableAt ℝ fφ t from
        ⟨fun h ↦ by convert (h.const_mul (((ρ * c : ℝ) : ℂ))⁻¹) using 1
                    ext s; push_cast; field_simp [hρc, hcc], fun h ↦ h.const_mul _⟩,
      deriv.neg, deriv_const_mul_field]
    refine ⟨fun ⟨_, _, h1, h2, h3, h4⟩ ↦ ⟨⟨h1, by linear_combination h3⟩, ⟨h2, ?_⟩⟩,
      fun ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩ ↦ ⟨hasSideLimitsAt_totalHarmonicVel c ω Ω hR hT t,
        hasSideLimitsAt_totalHarmonicStress ρ c ω Ω hR hT t, h1, h2,
        by linear_combination h3, by linear_combination ((ρ * c : ℝ) : ℂ) * (-h4)⟩⟩
    exact by linear_combination -(mul_left_cancel₀ hZ (by linear_combination h4 :
      ((ρ * c : ℝ) : ℂ) * (exp ((ω : ℂ) * t * I) *
        (1 - ∑' k : ℤ, phiCoeff R T k * exp (((k * Ω * t : ℝ) : ℂ) * I))) =
      ((ρ * c : ℝ) : ℂ) * (deriv fφ t + ((sinusoidalProfile QMr εQM Ω t : ℝ) : ℂ) * mφ t)))
  exact ⟨fun h ↦ ⟨fun t ↦ ((hpt t).mp (h t)).1, fun t ↦ ((hpt t).mp (h t)).2⟩,
    fun ⟨h1, h2⟩ t ↦ (hpt t).mpr ⟨h1 t, h2 t⟩⟩

/-! ### Impedance matching and reflectionless interfaces -/

/-- Under impedance matching `ℳ₀ = Z² 𝒞₀`, `𝒬_{M₀} = Z² 𝒬_{C₀}`, `ε_M = ε_C`, `ε_{Q_M} = ε_{Q_C}`
with `Z = ρ c`, the infinite and truncated Floquet systems for `Ψ` and `Φ` coincide. -/
theorem harmonicSystem_eq_of_impedance_matching {ρ c C₀ M₀ QC₀ QM₀ εC εM εQC εQM : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hM₀ : M₀ = (ρ * c) ^ 2 * C₀) (hQM₀ : QM₀ = (ρ * c) ^ 2 * QC₀)
    (hεM : εM = εC) (hεQM : εQM = εQC) :
    harmonicSystemOp (reducedInertia ρ c M₀) εM (reducedInertiaDissip ρ c QM₀) εQM =
      harmonicSystemOp (reducedCompliance ρ c C₀) εC (reducedComplianceDissip ρ c QC₀) εQC ∧
    harmonicSystemRHS (reducedInertia ρ c M₀) εM (reducedInertiaDissip ρ c QM₀) εQM =
      harmonicSystemRHS (reducedCompliance ρ c C₀) εC (reducedComplianceDissip ρ c QC₀) εQC ∧
    (fun N ↦ truncatedHarmonicMatrix N (reducedInertia ρ c M₀) εM
      (reducedInertiaDissip ρ c QM₀) εQM) =
      (fun N ↦ truncatedHarmonicMatrix N (reducedCompliance ρ c C₀) εC
        (reducedComplianceDissip ρ c QC₀) εQC) ∧
    (fun N ↦ truncatedHarmonicRHS N (reducedInertia ρ c M₀) εM
      (reducedInertiaDissip ρ c QM₀) εQM) =
      (fun N ↦ truncatedHarmonicRHS N (reducedCompliance ρ c C₀) εC
        (reducedComplianceDissip ρ c QC₀) εQC) := by
  have hZ : ρ * c ≠ 0 := (mul_pos hρ hc).ne'
  simp only [show reducedInertia ρ c M₀ = reducedCompliance ρ c C₀ by
      simp only [reducedInertia_apply, reducedCompliance_apply, hM₀]; field_simp [hZ],
    show reducedInertiaDissip ρ c QM₀ = reducedComplianceDissip ρ c QC₀ by
      simp only [reducedInertiaDissip_apply, reducedComplianceDissip_apply, hQM₀]; field_simp [hZ],
    hεM, hεQM, and_self]

/-- General periodic impedance matching: for any `T`-periodic modulation `IM` (with no
continuity assumption on `IM.compliance`) satisfying `ℳ(t) = Z² 𝒞(t)` and `𝒬_M(t) = Z² 𝒬_C(t)`,
every right-outgoing wave with bounded reflected trace has zero reflection at all times. -/
theorem general_periodic_impedance_matching_no_reflection (IM : InterfaceModulation) {Z T x₀ B : ℝ}
    {v σ : ℝ → ℝ → ℂ} (hZ : 0 < Z) (hT : 0 < T)
    (hper : Function.Periodic IM.compliance T)
    (hM_match : ∀ t : ℝ, IM.inertia t = Z ^ 2 * IM.compliance t)
    (hQM_match : ∀ t : ℝ, IM.inertiaDissip t = Z ^ 2 * IM.complianceDissip t)
    (hjump : ∀ t : ℝ, HasComplexModulatedJumpAt IM x₀ v σ t)
    (hright : ∀ t : ℝ, rightLimit (fun x ↦ σ x t) x₀ + (Z : ℂ) * rightLimit (fun x ↦ v x t) x₀ = 0)
    (hbound : ∀ t : ℝ, ‖(1 / (2 * (Z : ℂ))) *
      (leftLimit (fun x ↦ σ x t) x₀ + (Z : ℂ) * leftLimit (fun x ↦ v x t) x₀)‖ ≤ B) :
    ∀ t : ℝ, (1 / (2 * (Z : ℂ))) *
      (leftLimit (fun x ↦ σ x t) x₀ + (Z : ℂ) * leftLimit (fun x ↦ v x t) x₀) = 0 := by
  let r : ℝ → ℂ := fun s ↦ (1 / (2 * (Z : ℂ))) *
    (leftLimit (fun x ↦ σ x s) x₀ + (Z : ℂ) * leftLimit (fun x ↦ v x s) x₀)
  let q : ℝ → ℂ := fun s ↦ ((IM.compliance s : ℝ) : ℂ) * r s
  have hZc : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
  have hi : (Z : ℂ) * (Z : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hZc
  have hm (s : ℝ) : meanAt (fun x ↦ σ x s) x₀ + (Z : ℂ) * meanAt (fun x ↦ v x s) x₀ =
      (Z : ℂ) * r s := by
    simp only [meanAt_def, real_smul, r]; push_cast; field_simp [hZc]; linear_combination hright s
  have hqf : q = fun s : ℝ ↦ ((Z : ℂ))⁻¹ *
      (((IM.compliance s : ℝ) : ℂ) * meanAt (fun x ↦ σ x s) x₀ +
        ((Z : ℂ))⁻¹ * (((IM.inertia s : ℝ) : ℂ) * meanAt (fun x ↦ v x s) x₀)) := by
    ext s; apply mul_left_cancel₀ hZc
    have h1 : ((IM.inertia s : ℝ) : ℂ) = (Z : ℂ) ^ 2 * ((IM.compliance s : ℝ) : ℂ) := by
      rw [hM_match s]; push_cast; ring
    have hid (a b : ℂ) : (Z : ℂ) * ((Z : ℂ)⁻¹ * (a + (Z : ℂ)⁻¹ * ((Z : ℂ) ^ 2 * b))) =
        a + (Z : ℂ) * b := by
      calc _ = ((Z : ℂ) * (Z : ℂ)⁻¹) * (a + ((Z : ℂ) * (Z : ℂ)⁻¹) * ((Z : ℂ) * b)) := by ring
        _ = _ := by rw [hi]; ring
    simp only [q, h1, mul_assoc, hid]; linear_combination -((IM.compliance s : ℝ) : ℂ) * hm s
  have hqd (t : ℝ) : HasDerivAt q (-(((2 / Z + IM.complianceDissip t : ℝ) : ℂ) * r t)) t := by
    obtain ⟨_, _, hdσ, hdv, hjv, hjσ⟩ := (hasComplexModulatedJumpAt_def IM x₀ v σ t).mp (hjump t)
    convert (by rw [hqf]; exact (hdσ.hasDerivAt.add (hdv.hasDerivAt.const_mul _)).const_mul _ :
      HasDerivAt q _ t) using 1
    have hj : (Z : ℂ) * jumpAt (fun x ↦ v x t) x₀ + jumpAt (fun x ↦ σ x t) x₀ =
        -2 * (Z : ℂ) * r t := by
      simp only [jumpAt_def, r]; field_simp [hZc]; linear_combination hright t
    rw [hjv, hjσ, show ((IM.inertiaDissip t : ℝ) : ℂ) =
      (Z : ℂ) ^ 2 * ((IM.complianceDissip t : ℝ) : ℂ) by rw [hQM_match t]; push_cast; ring] at hj
    apply mul_left_cancel₀ (pow_ne_zero 2 hZc)
    rw [show ∀ a b : ℂ, (Z : ℂ) ^ 2 * ((Z : ℂ)⁻¹ * (a + (Z : ℂ)⁻¹ * b)) = (Z : ℂ) * a + b from
        fun a b ↦ by
          calc _ = ((Z : ℂ) * (Z : ℂ)⁻¹) * ((Z : ℂ) * a + ((Z : ℂ) * (Z : ℂ)⁻¹) * b) := by ring
            _ = _ := by rw [hi]; ring,
      show (Z : ℂ) ^ 2 * (-(((2 / Z + IM.complianceDissip t : ℝ) : ℂ) * r t)) =
        -2 * (Z : ℂ) * r t - (Z : ℂ) * ((IM.complianceDissip t : ℝ) : ℂ) * ((Z : ℂ) * r t) by
        push_cast; rw [div_eq_mul_inv]
        calc _ = -2 * ((Z : ℂ) * (Z : ℂ)⁻¹) * (Z : ℂ) * r t -
              (Z : ℂ) * ((IM.complianceDissip t : ℝ) : ℂ) * ((Z : ℂ) * r t) := by ring
          _ = _ := by rw [hi]; ring]
    linear_combination -hj + (Z : ℂ) * ((IM.complianceDissip t : ℝ) : ℂ) * hm t
  let ψ : ℝ → ℝ := fun s ↦ (q s).re * (q s).re + (q s).im * (q s).im
  have hns (s : ℝ) : ψ s = ‖q s‖ ^ 2 := (normSq_apply (q s)).symm.trans (normSq_eq_norm_sq (q s))
  have hψ_nonneg (s : ℝ) : 0 ≤ ψ s := by rw [hns s]; exact sq_nonneg _
  have hψd (s : ℝ) : HasDerivAt ψ
      (-2 * IM.compliance s * (2 / Z + IM.complianceDissip s) *
        ((r s).re ^ 2 + (r s).im ^ 2)) s := by
    have hre := (reCLM.hasFDerivAt (x := q s)).comp_hasDerivAt s (hqd s)
    have him := (imCLM.hasFDerivAt (x := q s)).comp_hasDerivAt s (hqd s)
    convert (hre.mul hre).add (him.mul him) using 1
    · ext u; rfl
    · dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, q]
      simp only [reCLM_apply, imCLM_apply, mul_re, mul_im, neg_re, neg_im, ofReal_re, ofReal_im]
      ring
  have hanti : Antitone ψ :=
    antitone_of_deriv_nonpos (fun s ↦ (hψd s).differentiableAt) fun s ↦ by
      rw [(hψd s).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (IM.compliance_nonneg s))
          (add_pos_of_pos_of_nonneg (div_pos two_pos hZ) (IM.complianceDissip_nonneg s)).le)
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
  by_cases hzero : ∃ t₀ : ℝ, IM.compliance t₀ = 0
  · obtain ⟨t₀, ht₀⟩ := hzero
    have hq_all_zero : q = fun _ ↦ 0 := funext fun t ↦ by
      obtain ⟨n, hn⟩ := exists_nat_gt ((t₀ - t) / T)
      have hle : t₀ - (n : ℝ) * T ≤ t := by
        have h1 : t₀ - t < (n : ℝ) * T := (div_lt_iff₀ hT).mp hn
        linarith
      have hc0 : IM.compliance (t₀ - (n : ℝ) * T) = 0 := by
        have hper_z := hper.int_mul (-n : ℤ) t₀
        simpa [sub_eq_add_neg, Int.cast_neg, Int.cast_natCast, neg_mul] using hper_z.trans ht₀
      have hψ0 : ψ (t₀ - (n : ℝ) * T) = 0 := by simp [ψ, q, hc0]
      have hψt : ψ t = 0 := le_antisymm ((hanti hle).trans_eq hψ0) (hψ_nonneg t)
      rw [hns t] at hψt
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hψt)
    intro t
    have hd0 := (hqd t).unique (by rw [hq_all_zero]; exact hasDerivAt_const t (0 : ℂ))
    exact (mul_eq_zero.mp (neg_eq_zero.mp hd0)).resolve_left (by
      exact_mod_cast (add_pos_of_pos_of_nonneg (div_pos two_pos hZ)
        (IM.complianceDissip_nonneg t)).ne')
  · have hpos : ∀ t : ℝ, 0 < IM.compliance t := fun t ↦
      lt_of_le_of_ne (IM.compliance_nonneg t) (Ne.symm (not_exists.mp hzero t))
    intro t₀; by_contra hr0
    have hq0_ne : q t₀ ≠ 0 := mul_ne_zero (by exact_mod_cast (hpos t₀).ne') hr0
    let c₀ : ℝ := ψ t₀
    have hc₀ : 0 < c₀ := by dsimp [c₀]; rw [hns t₀]; exact sq_pos_of_pos (norm_pos_iff.mpr hq0_ne)
    let M₀ : ℝ := (IM.compliance t₀ * max B 0) ^ 2
    have hψ_bdd : ∀ n : ℕ, ψ (t₀ - (n : ℝ) * T) ≤ M₀ := fun n ↦ by
      rw [hns]
      have hcn : IM.compliance (t₀ - (n : ℝ) * T) = IM.compliance t₀ := by
        simpa [sub_eq_add_neg, Int.cast_neg, Int.cast_natCast, neg_mul] using
          hper.int_mul (-n : ℤ) t₀
      have hqn : ‖q (t₀ - (n : ℝ) * T)‖ ≤ IM.compliance t₀ * max B 0 := by
        rw [show ‖q (t₀ - (n : ℝ) * T)‖ = IM.compliance (t₀ - (n : ℝ) * T) *
            ‖r (t₀ - (n : ℝ) * T)‖ by
          simp only [q, norm_mul, norm_real, Real.norm_of_nonneg (hpos _).le]]
        rw [hcn]
        exact mul_le_mul_of_nonneg_left ((hbound _).trans (le_max_left B 0)) (hpos t₀).le
      exact pow_le_pow_left₀ (norm_nonneg _) hqn 2
    let g : ℝ → ℝ := fun s ↦ -deriv ψ s
    have hg_meas : Measurable g := (measurable_deriv ψ).neg
    have hstep (n : ℕ) :
        ∫⁻ x in Ioo (0 : ℝ) T, ENNReal.ofReal (g (t₀ - ((n : ℝ) + 1) * T + x)) ≤
          ENNReal.ofReal (ψ (t₀ - ((n : ℝ) + 1) * T) - ψ (t₀ - (n : ℝ) * T)) := by
      let a := t₀ - ((n : ℝ) + 1) * T
      let b := t₀ - (n : ℝ) * T
      have hab : a ≤ b := by dsimp [a, b]; linarith
      have hjac := MeasureTheory.lintegral_deriv_eq_volume_image_of_antitoneOn
        measurableSet_Icc (fun s _ ↦ (hψd s).hasDerivWithinAt) (hanti.antitoneOn _)
        (s := Icc a b)
      have hsub_img : ψ '' Icc a b ⊆ Icc (ψ b) (ψ a) := by
        rintro y ⟨s, hs, rfl⟩; exact ⟨hanti hs.2, hanti hs.1⟩
      have hvol : MeasureTheory.volume (ψ '' Icc a b) ≤ ENNReal.ofReal (ψ a - ψ b) :=
        (MeasureTheory.measure_mono hsub_img).trans_eq Real.volume_Icc
      have hderiv_eq : ∀ s : ℝ, -((hψd s).differentiableAt |> fun _ ↦
          (-2 * IM.compliance s * (2 / Z + IM.complianceDissip s) *
            ((r s).re ^ 2 + (r s).im ^ 2))) = g s := fun s ↦ by
        simp only [g, (hψd s).deriv]
      have hIoo_le : ∫⁻ s in Ioo a b, ENNReal.ofReal (g s) ≤ ENNReal.ofReal (ψ a - ψ b) := by
        have h1 : ∫⁻ s in Ioo a b, ENNReal.ofReal (g s) ≤
            ∫⁻ s in Icc a b, ENNReal.ofReal (g s) :=
          MeasureTheory.lintegral_mono_set Ioo_subset_Icc_self
        have h2 : ∫⁻ s in Icc a b, ENNReal.ofReal (g s) =
            ∫⁻ s in Icc a b, ENNReal.ofReal
              (-(-2 * IM.compliance s * (2 / Z + IM.complianceDissip s) *
                ((r s).re ^ 2 + (r s).im ^ 2))) :=
          MeasureTheory.setLIntegral_congr_fun measurableSet_Icc fun s _ ↦ by
            simp only [g, (hψd s).deriv]
        rw [h2, hjac] at h1
        exact h1.trans hvol
      have htrans : ∫⁻ x in Ioo (0 : ℝ) T, ENNReal.ofReal (g (a + x)) =
          ∫⁻ s in Ioo a b, ENNReal.ofReal (g s) := by
        rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo,
          ← MeasureTheory.lintegral_indicator measurableSet_Ioo,
          ← MeasureTheory.lintegral_add_left_eq_self
            (Set.indicator (Ioo a b) (fun s ↦ ENNReal.ofReal (g s))) a]
        congr 1; ext x
        have hx_iff : a + x ∈ Ioo a b ↔ x ∈ Ioo (0 : ℝ) T := by
          simp only [mem_Ioo, a, b]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        by_cases hx : x ∈ Ioo (0 : ℝ) T
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hx_iff.mpr hx)]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hx_iff.mp hx)]
      exact htrans.trans_le hIoo_le
    have htsum_le :
        (∑' n : ℕ, ∫⁻ x in Ioo (0 : ℝ) T, ENNReal.ofReal (g (t₀ - ((n : ℝ) + 1) * T + x))) ≤
          ENNReal.ofReal M₀ := by
      refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
      have hsum_le :
          (∑ n ∈ Finset.range N,
              ∫⁻ x in Ioo (0 : ℝ) T, ENNReal.ofReal (g (t₀ - ((n : ℝ) + 1) * T + x))) ≤
            ∑ n ∈ Finset.range N,
              ENNReal.ofReal (ψ (t₀ - ((n : ℝ) + 1) * T) - ψ (t₀ - (n : ℝ) * T)) :=
        Finset.sum_le_sum fun n _ ↦ hstep n
      have htele :
          (∑ n ∈ Finset.range N,
              ENNReal.ofReal (ψ (t₀ - ((n : ℝ) + 1) * T) - ψ (t₀ - (n : ℝ) * T))) =
            ENNReal.ofReal (ψ (t₀ - (N : ℝ) * T) - ψ t₀) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ sub_nonneg.mpr (hanti (by linarith)))]
        congr 1
        have hsum := Finset.sum_range_sub (fun n : ℕ ↦ ψ (t₀ - (n : ℝ) * T)) N
        simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hsum
      refine hsum_le.trans (htele.trans_le (ENNReal.ofReal_le_ofReal ?_))
      linarith [hψ_bdd N, hψ_nonneg t₀]
    have hint_lt :
        (∫⁻ x in Ioo (0 : ℝ) T, ∑' n : ℕ, ENNReal.ofReal (g (t₀ - ((n : ℝ) + 1) * T + x))) < ⊤ := by
      have htsum_eq :
          (∫⁻ x in Ioo (0 : ℝ) T, ∑' n : ℕ, ENNReal.ofReal (g (t₀ - ((n : ℝ) + 1) * T + x))) =
            ∑' n : ℕ, ∫⁻ x in Ioo (0 : ℝ) T, ENNReal.ofReal (g (t₀ - ((n : ℝ) + 1) * T + x)) :=
        MeasureTheory.lintegral_tsum (β := ℕ)
          (μ := MeasureTheory.volume.restrict (Ioo (0 : ℝ) T))
          (f := fun (n : ℕ) (x : ℝ) ↦ ENNReal.ofReal (g (t₀ - ((n : ℝ) + 1) * T + x))) fun n ↦
          (hg_meas.comp (measurable_const_add _)).ennreal_ofReal.aemeasurable
      rw [htsum_eq]
      exact htsum_le.trans_lt ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Ioo (0 : ℝ) T)),
        (∑' n : ℕ, ENNReal.ofReal (g (t₀ - ((n : ℝ) + 1) * T + x))) < ⊤ :=
      MeasureTheory.ae_lt_top' (AEMeasurable.tsum fun n ↦
        (hg_meas.comp (measurable_const_add _)).ennreal_ofReal.aemeasurable) hint_lt.ne
    have hvol_ne : MeasureTheory.volume (Ioo (0 : ℝ) T) ≠ 0 := by
      rw [Real.volume_Ioo, sub_zero, ne_eq, ENNReal.ofReal_eq_zero]; linarith
    have hne : (MeasureTheory.ae (MeasureTheory.volume.restrict (Ioo (0 : ℝ) T))).NeBot :=
      MeasureTheory.ae_neBot.mpr
        (by simpa [MeasureTheory.Measure.restrict_apply_univ] using hvol_ne)
    obtain ⟨x, hx_fin, hx_mem⟩ :=
      (hae_fin.and (MeasureTheory.ae_restrict_mem measurableSet_Ioo)).exists
    have hCx : 0 < IM.compliance (t₀ + x) := hpos (t₀ + x)
    let δ : ℝ := 2 * (2 / Z) * c₀ / IM.compliance (t₀ + x)
    have hδ : 0 < δ := div_pos (mul_pos (mul_pos two_pos (div_pos two_pos hZ)) hc₀) hCx
    have hlow (n : ℕ) : ENNReal.ofReal δ ≤
        ENNReal.ofReal (g (t₀ - ((n : ℝ) + 1) * T + x)) := by
      apply ENNReal.ofReal_le_ofReal
      let tn := t₀ - ((n : ℝ) + 1) * T + x
      have ht_le : tn ≤ t₀ := by dsimp [tn]; nlinarith [hx_mem.2]
      have hψ_ge : c₀ ≤ ψ tn := hanti ht_le
      have hC_eq : IM.compliance tn = IM.compliance (t₀ + x) := by
        have hper_z := hper.int_mul (-(n + 1 : ℤ)) (t₀ + x)
        have heq : tn = t₀ + x + ((-(n + 1 : ℤ) : ℤ) : ℝ) * T := by
          dsimp [tn]; push_cast; ring
        rw [heq]; exact hper_z
      have hnorm_r : (r tn).re ^ 2 + (r tn).im ^ 2 = ‖r tn‖ ^ 2 := by
        calc (r tn).re ^ 2 + (r tn).im ^ 2
            = (r tn).re * (r tn).re + (r tn).im * (r tn).im := by ring
          _ = ‖r tn‖ ^ 2 :=
              (Complex.normSq_apply (r tn)).symm.trans (Complex.normSq_eq_norm_sq (r tn))
      have hq_norm : ψ tn = (IM.compliance (t₀ + x)) ^ 2 * ‖r tn‖ ^ 2 := by
        rw [hns tn]
        simp only [q, norm_mul, norm_real, hC_eq, Real.norm_of_nonneg hCx.le]
        ring
      have hg_eq : g tn = 2 * IM.compliance (t₀ + x) * (2 / Z + IM.complianceDissip tn) *
          ‖r tn‖ ^ 2 := by
        dsimp [g]; rw [(hψd tn).deriv, hC_eq, hnorm_r]; ring
      rw [show t₀ - ((n : ℝ) + 1) * T + x = tn from rfl, hg_eq]
      have h1 : 2 * (2 / Z) * IM.compliance (t₀ + x) * ‖r tn‖ ^ 2 ≤
          2 * IM.compliance (t₀ + x) * (2 / Z + IM.complianceDissip tn) * ‖r tn‖ ^ 2 := by
        have hdiss := IM.complianceDissip_nonneg tn
        have hnonneg : 0 ≤ IM.compliance (t₀ + x) * ‖r tn‖ ^ 2 :=
          mul_nonneg hCx.le (sq_nonneg _)
        nlinarith
      refine le_trans ?_ h1
      rw [div_le_iff₀ hCx]
      calc 2 * (2 / Z) * c₀
          ≤ 2 * (2 / Z) * ψ tn := mul_le_mul_of_nonneg_left hψ_ge (by positivity)
        _ = 2 * (2 / Z) * IM.compliance (t₀ + x) * ‖r tn‖ ^ 2 * IM.compliance (t₀ + x) := by
            rw [hq_norm]; ring
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt (a := ENNReal.ofReal δ)
      (by simpa [ENNReal.ofReal_eq_zero] using hδ) hx_fin.ne
    have hcontra : (N : ENNReal) * ENNReal.ofReal δ ≤
        ∑' n : ℕ, ENNReal.ofReal (g (t₀ - ((n : ℝ) + 1) * T + x)) := by
      have h1 : (N : ENNReal) * ENNReal.ofReal δ ≤
          ∑ n ∈ Finset.range N, ENNReal.ofReal (g (t₀ - ((n : ℝ) + 1) * T + x)) := by
        calc (N : ENNReal) * ENNReal.ofReal δ
            = ∑ _ ∈ Finset.range N, ENNReal.ofReal δ := by simp
          _ ≤ ∑ n ∈ Finset.range N, ENNReal.ofReal (g (t₀ - ((n : ℝ) + 1) * T + x)) :=
              Finset.sum_le_sum fun n _ ↦ hlow n
      exact h1.trans (sum_le_tsum (Finset.range N))
    exact not_lt_of_ge hcontra hN

/-- Sinusoidal impedance matching: in a homogeneous medium of impedance `Z = ρ c`, if
`ℳ₀ = Z² 𝒞₀`, `𝒬_{M₀} = Z² 𝒬_{C₀}`, `ε_M = ε_C`, and `ε_{Q_M} = ε_{Q_C}`, then no reflected
wave is generated at the modulated interface (`R_k = 0` for all `k ∈ ℤ`). -/
theorem sinusoidal_impedance_matching_no_reflection {ρ c C₀ M₀ QC₀ QM₀ εC εM εQC εQM ω Ω : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hQC₀ : 0 ≤ QC₀) (hQM₀ : 0 ≤ QM₀)
    (hεC : |εC| < 1) (hεM : |εM| < 1) (hεQC : |εQC| < 1) (hεQM : |εQM| < 1) (hΩ : Ω ≠ 0)
    (hM₀_match : M₀ = (ρ * c) ^ 2 * C₀) (hQM₀_match : QM₀ = (ρ * c) ^ 2 * QC₀)
    (hεM_match : εM = εC) (hεQM_match : εQM = εQC)
    {R T : ℤ → ℂ} (hR : Summable R) (hT : Summable T)
    (hjump : ∀ t : ℝ, HasComplexModulatedJumpAt
      (sinusoidalInterfaceModulation C₀ M₀ QC₀ QM₀ εC εM εQC εQM Ω
        hC₀ hM₀ hQC₀ hQM₀ hεC hεM hεQC hεQM)
      0 (totalHarmonicVel c ω Ω R T) (totalHarmonicStress ρ c ω Ω R T) t) :
    (∀ k : ℤ, R k = 0) ∧
    (∀ x t : ℝ, reflectedVel c ω Ω R x t = 0 ∧ reflectedStress ρ c ω Ω R x t = 0) := by
  let IM := sinusoidalInterfaceModulation C₀ M₀ QC₀ QM₀ εC εM εQC εQM Ω
    hC₀ hM₀ hQC₀ hQM₀ hεC hεM hεQC hεQM
  have hZ : 0 < ρ * c := mul_pos hρ hc
  have hZc : ((ρ * c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
  have htr (t : ℝ) : (1 / (2 * ((ρ * c : ℝ) : ℂ))) *
      (leftLimit (fun x ↦ totalHarmonicStress ρ c ω Ω R T x t) 0 +
        ((ρ * c : ℝ) : ℂ) * leftLimit (fun x ↦ totalHarmonicVel c ω Ω R T x t) 0) =
      reflectedVel c ω Ω R 0 t := by
    obtain ⟨_, _, _, hlv, _, hlσ⟩ := total_limits (ρ := ρ) hR hT t
    rw [hlσ, hlv]; field_simp [hZc]; ring
  have href0 := general_periodic_impedance_matching_no_reflection IM hZ
    (div_pos Real.two_pi_pos (abs_pos.mpr hΩ))
    (fun s ↦ by
      simp only [IM, sinusoidalInterfaceModulation_compliance]
      rcases lt_or_gt_of_ne hΩ with hn | hp
      · rw [abs_of_neg hn, show Ω * (s + 2 * Real.pi / -Ω) = Ω * s - 2 * Real.pi by
          field_simp [hΩ]; ring, Real.sin_sub_two_pi]
      · rw [abs_of_pos hp, show Ω * (s + 2 * Real.pi / Ω) = Ω * s + 2 * Real.pi by
          field_simp [hΩ], Real.sin_add_two_pi])
    (fun t ↦ by simp only [IM, sinusoidalInterfaceModulation_inertia,
      sinusoidalInterfaceModulation_compliance, hM₀_match, hεM_match]; ring)
    (fun t ↦ by simp only [IM, sinusoidalInterfaceModulation_inertiaDissip,
      sinusoidalInterfaceModulation_complianceDissip, hQM₀_match, hεQM_match]; ring)
    hjump (fun t ↦ by
      obtain ⟨_, _, hrv, _, hrσ, _⟩ := total_limits (ρ := ρ) hR hT t; rw [hrσ, hrv]; ring)
    fun t ↦ by
      rw [htr t, ref_zero, norm_mul, show ‖exp ((ω : ℂ) * t * I)‖ = 1 by
          simpa [ofReal_mul] using norm_exp_ofReal_mul_I (ω * t), one_mul]
      have hs_norm : Summable (fun k : ℤ ↦ ‖R k * exp (((k * Ω * t : ℝ) : ℂ) * I)‖) := by
        simpa only [norm_mul_cexp_I] using summable_norm_iff.mpr hR
      exact (norm_tsum_le_tsum_norm hs_norm).trans_eq (tsum_congr fun k ↦ norm_mul_cexp_I _ _)
  have hRk : ∀ k : ℤ, R k = 0 := fourier_zero hΩ (summable_norm_iff.mpr hR) fun t ↦ by
    have h0 : reflectedVel c ω Ω R 0 t = 0 := by rw [← htr t]; exact href0 t
    rw [ref_zero] at h0; exact (mul_eq_zero.mp h0).resolve_left (exp_ne_zero _)
  exact ⟨hRk, fun x t ↦ ⟨by simp [reflectedVel, hRk], by simp [reflectedStress, reflectedVel, hRk]⟩⟩

/-! ### Periodic arrival-time phase invariance -/

/-- Periodic reciprocity condition: if all four modulation parameters have period `1 / f_m` and
`ℓ_s - ℓ_r = p (c / f_m)` (`p ∈ ℤ`), shifting arrival time by `(ℓ_s - ℓ_r) / c` leaves the
interface modulation state invariant. -/
theorem periodic_interface_arrival_shift_invariant (IM : InterfaceModulation) {fm c ls lr : ℝ}
    {p : ℤ} (hfm : fm ≠ 0) (hc : c ≠ 0)
    (hC : Function.Periodic IM.compliance (1 / fm)) (hM : Function.Periodic IM.inertia (1 / fm))
    (hQC : Function.Periodic IM.complianceDissip (1 / fm))
    (hQM : Function.Periodic IM.inertiaDissip (1 / fm))
    (hdist : ls - lr = (p : ℝ) * (c / fm)) (t : ℝ) :
    IM.compliance (t + (ls - lr) / c) = IM.compliance t ∧
    IM.inertia (t + (ls - lr) / c) = IM.inertia t ∧
    IM.complianceDissip (t + (ls - lr) / c) = IM.complianceDissip t ∧
    IM.inertiaDissip (t + (ls - lr) / c) = IM.inertiaDissip t := by
  rw [show (ls - lr) / c = (p : ℝ) * (1 / fm) by rw [hdist]; field_simp [hc, hfm]]
  exact ⟨hC.int_mul p t, hM.int_mul p t, hQC.int_mul p t, hQM.int_mul p t⟩

/-- Sinusoidal specialization of `periodic_interface_arrival_shift_invariant` for `Ω = 2 π f_m`. -/
theorem sinusoidalInterfaceModulation_arrival_shift_invariant
    {C₀ M₀ QC₀ QM₀ εC εM εQC εQM fm c ls lr : ℝ} {p : ℤ}
    (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hQC₀ : 0 ≤ QC₀) (hQM₀ : 0 ≤ QM₀)
    (hεC : |εC| < 1) (hεM : |εM| < 1) (hεQC : |εQC| < 1) (hεQM : |εQM| < 1)
    (hfm : fm ≠ 0) (hc : c ≠ 0) (hdist : ls - lr = (p : ℝ) * (c / fm)) (t : ℝ) :
    let IM := sinusoidalInterfaceModulation C₀ M₀ QC₀ QM₀ εC εM εQC εQM (2 * Real.pi * fm)
      hC₀ hM₀ hQC₀ hQM₀ hεC hεM hεQC hεQM
    IM.compliance (t + (ls - lr) / c) = IM.compliance t ∧
    IM.inertia (t + (ls - lr) / c) = IM.inertia t ∧
    IM.complianceDissip (t + (ls - lr) / c) = IM.complianceDissip t ∧
    IM.inertiaDissip (t + (ls - lr) / c) = IM.inertiaDissip t := by
  intro IM
  have hper (X₀ ε s : ℝ) : X₀ * (1 + ε * Real.sin (2 * Real.pi * fm * (s + 1 / fm))) =
      X₀ * (1 + ε * Real.sin (2 * Real.pi * fm * s)) := by
    rw [show 2 * Real.pi * fm * (s + 1 / fm) = 2 * Real.pi * fm * s + 2 * Real.pi by
      field_simp [hfm], Real.sin_add_two_pi]
  exact periodic_interface_arrival_shift_invariant IM hfm hc
    (fun s ↦ by simp only [IM, sinusoidalInterfaceModulation_compliance]; exact hper C₀ εC s)
    (fun s ↦ by simp only [IM, sinusoidalInterfaceModulation_inertia]; exact hper M₀ εM s)
    (fun s ↦ by
      simp only [IM, sinusoidalInterfaceModulation_complianceDissip]; exact hper QC₀ εQC s)
    (fun s ↦ by simp only [IM, sinusoidalInterfaceModulation_inertiaDissip]; exact hper QM₀ εQM s)
    hdist t

/-! ### Appendix A: Exact static scattering coefficients and erratum counterexample -/

/-- Exact denominator `Δ` of the static scattering coefficients across `(ρ₀, c₀)` and `(ρ₁, c₁)`. -/
noncomputable def staticScatteringDenom (ρ₀ c₀ ρ₁ c₁ C₀ M₀ QC₀ QM₀ ω : ℝ) : ℂ :=
  let Ctilde : ℂ := ((QC₀ : ℝ) : ℂ) + I * ((ω * C₀ : ℝ) : ℂ)
  let Mtilde : ℂ := ((QM₀ : ℝ) : ℂ) + I * ((ω * M₀ : ℝ) : ℂ)
  (1 + Ctilde * ((ρ₀ * c₀ : ℝ) : ℂ) / 2) * (((ρ₁ * c₁ : ℝ) : ℂ) + Mtilde / 2) +
  (1 + Ctilde * ((ρ₁ * c₁ : ℝ) : ℂ) / 2) * (((ρ₀ * c₀ : ℝ) : ℂ) + Mtilde / 2)

/-- Unconditional nonvanishing of `staticScatteringDenom` for positive media and nonnegative
interface parameters. -/
theorem staticScatteringDenom_ne_zero {ρ₀ c₀ ρ₁ c₁ C₀ M₀ QC₀ QM₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁)
    (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hQC₀ : 0 ≤ QC₀) (hQM₀ : 0 ≤ QM₀) (ω : ℝ) :
    staticScatteringDenom ρ₀ c₀ ρ₁ c₁ C₀ M₀ QC₀ QM₀ ω ≠ 0 := by
  intro hzero; set Z₀ := ρ₀ * c₀; set Z₁ := ρ₁ * c₁
  set Ct : ℂ := ((QC₀ : ℝ) : ℂ) + I * ((ω * C₀ : ℝ) : ℂ)
  set Mt : ℂ := ((QM₀ : ℝ) : ℂ) + I * ((ω * M₀ : ℝ) : ℂ)
  set A₀ : ℂ := 1 + Ct * (Z₀ : ℂ) / 2; set A₁ : ℂ := 1 + Ct * (Z₁ : ℂ) / 2
  have hid : staticScatteringDenom ρ₀ c₀ ρ₁ c₁ C₀ M₀ QC₀ QM₀ ω * starRingEnd ℂ A₀ *
      starRingEnd ℂ A₁ = (normSq A₀ : ℂ) * (((Z₁ : ℂ) + Mt / 2) * starRingEnd ℂ A₁) +
      (normSq A₁ : ℂ) * (((Z₀ : ℂ) + Mt / 2) * starRingEnd ℂ A₀) := by
    change (A₀ * ((Z₁ : ℂ) + Mt / 2) + A₁ * ((Z₀ : ℂ) + Mt / 2)) *
      starRingEnd ℂ A₀ * starRingEnd ℂ A₁ = _
    linear_combination (((Z₁ : ℂ) + Mt / 2) * starRingEnd ℂ A₁) * mul_conj A₀ +
      (((Z₀ : ℂ) + Mt / 2) * starRingEnd ℂ A₀) * mul_conj A₁
  have hterm (Z : ℝ) (hZ : 0 < Z) :
      0 < (((Z : ℂ) + Mt / 2) * starRingEnd ℂ (1 + Ct * (Z : ℂ) / 2)).re := by
    rw [show (((Z : ℂ) + Mt / 2) * starRingEnd ℂ (1 + Ct * (Z : ℂ) / 2)).re =
      Z + QC₀ * Z ^ 2 / 2 + QM₀ / 2 + QC₀ * QM₀ * Z / 4 + ω ^ 2 * C₀ * M₀ * Z / 4 by
      simp [Ct, Mt, mul_re, add_re, conj_ofNat]; ring]; positivity
  have hA (Z : ℝ) (hZ : 0 < Z) : 0 < normSq (1 + Ct * (Z : ℂ) / 2) := normSq_pos.mpr fun h ↦ by
    have hre : (1 + Ct * (Z : ℂ) / 2).re = 0 := by rw [h]; rfl
    simp only [Ct, add_re, one_re, div_ofNat_re, mul_re, ofReal_re, ofReal_im, I_re,
      mul_zero, sub_zero] at hre; linarith [mul_nonneg hQC₀ hZ.le]
  have hpos : 0 < (staticScatteringDenom ρ₀ c₀ ρ₁ c₁ C₀ M₀ QC₀ QM₀ ω *
      starRingEnd ℂ A₀ * starRingEnd ℂ A₁).re := by
    rw [hid]; simp only [add_re, re_ofReal_mul]
    exact add_pos (mul_pos (hA Z₀ (mul_pos hρ₀ hc₀)) (hterm Z₁ (mul_pos hρ₁ hc₁)))
      (mul_pos (hA Z₁ (mul_pos hρ₁ hc₁)) (hterm Z₀ (mul_pos hρ₀ hc₀)))
  rw [hzero] at hpos; simp at hpos

/-- Exact static velocity reflection coefficient `R_v(ω)` across `(ρ₀, c₀)` and `(ρ₁, c₁)`. -/
noncomputable def staticReflectionVel (ρ₀ c₀ ρ₁ c₁ C₀ M₀ QC₀ QM₀ ω : ℝ) : ℂ :=
  let Ctilde : ℂ := ((QC₀ : ℝ) : ℂ) + I * ((ω * C₀ : ℝ) : ℂ)
  let Mtilde : ℂ := ((QM₀ : ℝ) : ℂ) + I * ((ω * M₀ : ℝ) : ℂ)
  ((1 + Ctilde * ((ρ₁ * c₁ : ℝ) : ℂ) / 2) * (((ρ₀ * c₀ : ℝ) : ℂ) - Mtilde / 2) -
    (1 - Ctilde * ((ρ₀ * c₀ : ℝ) : ℂ) / 2) * (((ρ₁ * c₁ : ℝ) : ℂ) + Mtilde / 2)) /
    staticScatteringDenom ρ₀ c₀ ρ₁ c₁ C₀ M₀ QC₀ QM₀ ω

/-- Exact static velocity transmission coefficient `T_v(ω)` across `(ρ₀, c₀)` and `(ρ₁, c₁)`. -/
noncomputable def staticTransmissionVel (ρ₀ c₀ ρ₁ c₁ C₀ M₀ QC₀ QM₀ ω : ℝ) : ℂ :=
  let Ctilde : ℂ := ((QC₀ : ℝ) : ℂ) + I * ((ω * C₀ : ℝ) : ℂ)
  let Mtilde : ℂ := ((QM₀ : ℝ) : ℂ) + I * ((ω * M₀ : ℝ) : ℂ)
  (2 * ((ρ₀ * c₀ : ℝ) : ℂ) * (1 - Ctilde * Mtilde / 4)) /
    staticScatteringDenom ρ₀ c₀ ρ₁ c₁ C₀ M₀ QC₀ QM₀ ω

/-- Exact static stress reflection coefficient `R_σ(ω) = -R_v(ω)`. -/
noncomputable def staticReflectionStress (ρ₀ c₀ ρ₁ c₁ C₀ M₀ QC₀ QM₀ ω : ℝ) : ℂ :=
  -staticReflectionVel ρ₀ c₀ ρ₁ c₁ C₀ M₀ QC₀ QM₀ ω

/-- Exact static stress transmission coefficient `T_σ(ω) = (Z₁ / Z₀) T_v(ω)`. -/
noncomputable def staticTransmissionStress (ρ₀ c₀ ρ₁ c₁ C₀ M₀ QC₀ QM₀ ω : ℝ) : ℂ :=
  let Ctilde : ℂ := ((QC₀ : ℝ) : ℂ) + I * ((ω * C₀ : ℝ) : ℂ)
  let Mtilde : ℂ := ((QM₀ : ℝ) : ℂ) + I * ((ω * M₀ : ℝ) : ℂ)
  (2 * ((ρ₁ * c₁ : ℝ) : ℂ) * (1 - Ctilde * Mtilde / 4)) /
    staticScatteringDenom ρ₀ c₀ ρ₁ c₁ C₀ M₀ QC₀ QM₀ ω

/-- Single-frequency piecewise-constant velocity field with reflection `R` and transmission `T`. -/
noncomputable def staticScatteringVel (c₀ c₁ ω : ℝ) (R T : ℂ) (x₀ x t : ℝ) : ℂ :=
  if x < x₀ then exp (((ω * (t - (x - x₀) / c₀) : ℝ) : ℂ) * I) +
      R * exp (((ω * (t + (x - x₀) / c₀) : ℝ) : ℂ) * I)
  else T * exp (((ω * (t - (x - x₀) / c₁) : ℝ) : ℂ) * I)

/-- Single-frequency piecewise-constant stress field with reflection `R` and transmission `T`. -/
noncomputable def staticScatteringStress (ρ₀ c₀ ρ₁ c₁ ω : ℝ) (R T : ℂ) (x₀ x t : ℝ) : ℂ :=
  if x < x₀ then -((ρ₀ * c₀ : ℝ) : ℂ) * exp (((ω * (t - (x - x₀) / c₀) : ℝ) : ℂ) * I) +
      ((ρ₀ * c₀ : ℝ) : ℂ) * R * exp (((ω * (t + (x - x₀) / c₀) : ℝ) : ℂ) * I)
  else -((ρ₁ * c₁ : ℝ) : ℂ) * T * exp (((ω * (t - (x - x₀) / c₁) : ℝ) : ℂ) * I)

/-- Exact characterization of static interface scattering at `(x₀, t)`. -/
theorem hasComplexModulatedJumpAt_staticScattering_iff {ρ₀ c₀ ρ₁ c₁ C₀ M₀ QC₀ QM₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁)
    (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hQC₀ : 0 ≤ QC₀) (hQM₀ : 0 ≤ QM₀)
    (ω x₀ t : ℝ) (R T : ℂ) :
    HasComplexModulatedJumpAt
      (staticInterfaceModulation C₀ M₀ QC₀ QM₀ hC₀ hM₀ hQC₀ hQM₀)
      x₀ (staticScatteringVel c₀ c₁ ω R T x₀) (staticScatteringStress ρ₀ c₀ ρ₁ c₁ ω R T x₀) t ↔
    R = staticReflectionVel ρ₀ c₀ ρ₁ c₁ C₀ M₀ QC₀ QM₀ ω ∧
    T = staticTransmissionVel ρ₀ c₀ ρ₁ c₁ C₀ M₀ QC₀ QM₀ ω := by
  let IM := staticInterfaceModulation C₀ M₀ QC₀ QM₀ hC₀ hM₀ hQC₀ hQM₀
  let E : ℝ → ℂ := fun s ↦ exp ((ω : ℂ) * s * I)
  let Z₀ : ℂ := ((ρ₀ * c₀ : ℝ) : ℂ); let Z₁ : ℂ := ((ρ₁ * c₁ : ℝ) : ℂ)
  let Ct : ℂ := ((QC₀ : ℝ) : ℂ) + I * ((ω * C₀ : ℝ) : ℂ)
  let Mt : ℂ := ((QM₀ : ℝ) : ℂ) + I * ((ω * M₀ : ℝ) : ℂ)
  let vS := staticScatteringVel c₀ c₁ ω R T x₀
  let σS := staticScatteringStress ρ₀ c₀ ρ₁ c₁ ω R T x₀
  have hΔ := staticScatteringDenom_ne_zero hρ₀ hc₀ hρ₁ hc₁ hC₀ hM₀ hQC₀ hQM₀ ω
  have hEd (s : ℝ) : HasDerivAt E ((I * ω) * E s) s := by
    convert hasDerivAt_cexp_mul ((ω : ℂ) * I) s using 1
    · ext u; dsimp only [E]; congr 1; ring
    · dsimp only [E]; rw [show ((ω : ℂ) * I) * s = (ω : ℂ) * s * I by ring]; ring
  have hcvr (s : ℝ) : Continuous fun x : ℝ ↦
      T * exp (((ω * (s - (x - x₀) / c₁) : ℝ) : ℂ) * I) := by fun_prop
  have hcvl (s : ℝ) : Continuous fun x : ℝ ↦ exp (((ω * (s - (x - x₀) / c₀) : ℝ) : ℂ) * I) +
      R * exp (((ω * (s + (x - x₀) / c₀) : ℝ) : ℂ) * I) := by fun_prop
  have hcσr (s : ℝ) : Continuous fun x : ℝ ↦
      -Z₁ * T * exp (((ω * (s - (x - x₀) / c₁) : ℝ) : ℂ) * I) := by fun_prop
  have hcσl (s : ℝ) : Continuous fun x : ℝ ↦
      -Z₀ * exp (((ω * (s - (x - x₀) / c₀) : ℝ) : ℂ) * I) +
      Z₀ * R * exp (((ω * (s + (x - x₀) / c₀) : ℝ) : ℂ) * I) := by fun_prop
  have hlv (s : ℝ) : rightLimit (fun x ↦ vS x s) x₀ = T * E s ∧
      leftLimit (fun x ↦ vS x s) x₀ = (1 + R) * E s := by
    simp only [vS, staticScatteringVel]
    exact ⟨by simpa [E] using rightLimit_piecewise (tendsto_c (hcvr s) x₀),
      by convert leftLimit_piecewise (tendsto_c (hcvl s) x₀) using 1; simp [E]; ring⟩
  have hlσ (s : ℝ) : rightLimit (fun x ↦ σS x s) x₀ = -Z₁ * T * E s ∧
      leftLimit (fun x ↦ σS x s) x₀ = Z₀ * (R - 1) * E s := by
    simp only [σS, staticScatteringStress]
    exact ⟨by simpa [Z₁, E] using rightLimit_piecewise (tendsto_c (hcσr s) x₀),
      by convert leftLimit_piecewise (tendsto_c (hcσl s) x₀) using 1; simp [Z₀, E]; ring⟩
  have hpt : HasComplexModulatedJumpAt IM x₀ vS σS t ↔
      (-1 - Ct * Z₀ / 2) * R + (1 + Ct * Z₁ / 2) * T = 1 - Ct * Z₀ / 2 ∧
      (Z₀ + Mt / 2) * R + (Z₁ + Mt / 2) * T = Z₀ - Mt / 2 := by
    rw [hasComplexModulatedJumpAt_def,
      show (fun s : ℝ ↦ ((IM.compliance s : ℝ) : ℂ) * meanAt (fun x ↦ σS x s) x₀) =
        fun s : ℝ ↦ ((C₀ : ℂ) * (1 / 2 : ℂ) * (-Z₁ * T + Z₀ * (R - 1))) * E s from funext fun s ↦ by
          simp only [IM, staticInterfaceModulation_compliance, meanAt_def, real_smul,
            (hlσ s).1, (hlσ s).2]; push_cast; ring,
      show (fun s : ℝ ↦ ((IM.inertia s : ℝ) : ℂ) * meanAt (fun x ↦ vS x s) x₀) =
        fun s : ℝ ↦ ((M₀ : ℂ) * (1 / 2 : ℂ) * (T + 1 + R)) * E s from funext fun s ↦ by
          simp only [IM, staticInterfaceModulation_inertia, meanAt_def, real_smul,
            (hlv s).1, (hlv s).2]; push_cast; ring,
      ((hEd t).const_mul _).deriv, ((hEd t).const_mul _).deriv]
    simp only [jumpAt_def, meanAt_def, real_smul, (hlv t).1, (hlv t).2, (hlσ t).1, (hlσ t).2,
      IM, staticInterfaceModulation_complianceDissip, staticInterfaceModulation_inertiaDissip]
    have hE_ne : E t ≠ 0 := exp_ne_zero _
    refine ⟨fun ⟨_, _, _, _, h1, h2⟩ ↦ ⟨mul_right_cancel₀ hE_ne ?_, mul_right_cancel₀ hE_ne ?_⟩,
      fun ⟨h1, h2⟩ ↦ ⟨hasSideLimitsAt_piecewise (tendsto_c (hcvr t) x₀) (tendsto_c (hcvl t) x₀),
        hasSideLimitsAt_piecewise (tendsto_c (hcσr t) x₀) (tendsto_c (hcσl t) x₀),
        ((hEd t).const_mul _).differentiableAt, ((hEd t).const_mul _).differentiableAt, ?_, ?_⟩⟩
    · simp only [Ct]; push_cast at h1 ⊢; linear_combination h1
    · simp only [Mt]; push_cast at h2 ⊢; linear_combination -h2
    · simp only [Ct] at h1; push_cast at h1 ⊢; linear_combination E t * h1
    · simp only [Mt] at h2; push_cast at h2 ⊢; linear_combination -(E t * h2)
  rw [hpt]; refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨hR, hT⟩ ↦ ?_⟩
  · rw [staticReflectionVel, eq_div_iff hΔ, staticScatteringDenom]
    simp only [Z₀, Z₁, Ct, Mt] at h1 h2 ⊢
    linear_combination -(Z₁ + Mt / 2) * h1 + (1 + Ct * Z₁ / 2) * h2
  · rw [staticTransmissionVel, eq_div_iff hΔ, staticScatteringDenom]
    simp only [Z₀, Z₁, Ct, Mt] at h1 h2 ⊢
    linear_combination (Z₀ + Mt / 2) * h1 + (1 + Ct * Z₀ / 2) * h2
  · subst hR hT; refine ⟨?_, ?_⟩ <;>
      · rw [staticReflectionVel, staticTransmissionVel, ← mul_div_assoc, ← mul_div_assoc,
          ← add_div, div_eq_iff hΔ, staticScatteringDenom]; simp only [Z₀, Z₁, Ct, Mt]; ring

/-- Homogeneous unmodulated agreement: when `(ρ₀, c₀) = (ρ₁, c₁) = (ρ, c)` and
`ε_C = ε_M = ε_{Q_C} = ε_{Q_M} = 0`, any solution `(R, T)` of the unmodulated Floquet systems
agrees with `(staticReflectionVel, staticTransmissionVel)` at `k = 0` and vanishes for `k ≠ 0`. -/
theorem homogeneous_static_harmonic_agreement {ρ c C₀ M₀ QC₀ QM₀ ω Ω : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hQC₀ : 0 ≤ QC₀) (hQM₀ : 0 ≤ QM₀)
    {R T : ℤ → ℂ}
    (hψ : ∀ k : ℤ,
      harmonicSystemOp (reducedCompliance ρ c C₀) 0 (reducedComplianceDissip ρ c QC₀) 0
        ω Ω (psiCoeff R T) k =
      harmonicSystemRHS (reducedCompliance ρ c C₀) 0 (reducedComplianceDissip ρ c QC₀) 0 ω Ω k)
    (hφ : ∀ k : ℤ,
      harmonicSystemOp (reducedInertia ρ c M₀) 0 (reducedInertiaDissip ρ c QM₀) 0
        ω Ω (phiCoeff R T) k =
      harmonicSystemRHS (reducedInertia ρ c M₀) 0 (reducedInertiaDissip ρ c QM₀) 0 ω Ω k) :
    R 0 = staticReflectionVel ρ c ρ c C₀ M₀ QC₀ QM₀ ω ∧
    T 0 = staticTransmissionVel ρ c ρ c C₀ M₀ QC₀ QM₀ ω ∧
    ∀ k : ℤ, k ≠ 0 → R k = 0 ∧ T k = 0 := by
  have hZ : 0 < ρ * c := mul_pos hρ hc
  have hdiag (X QX : ℝ) (hQX : 0 ≤ QX) (k : ℤ) :
      (1 + ((QX : ℝ) : ℂ) / 2 + I * (((X * harmonicFreq ω Ω k : ℝ) : ℂ) / 2)) ≠ 0 := fun h0 ↦ by
    have hre : (1 + ((QX : ℝ) : ℂ) / 2 + I * (((X * harmonicFreq ω Ω k : ℝ) : ℂ) / 2)).re = 0 := by
      rw [h0]; rfl
    simp only [add_re, one_re, div_ofNat_re, ofReal_re, mul_re, I_re, I_im, div_ofNat_im,
      ofReal_im, zero_mul, zero_div] at hre; linarith
  have hoff {X QX : ℝ} (hQX : 0 ≤ QX) {u : ℤ → ℂ}
      (hu : ∀ k : ℤ, harmonicSystemOp X 0 QX 0 ω Ω u k = harmonicSystemRHS X 0 QX 0 ω Ω k)
      {k : ℤ} (hk : k ≠ 0) : u k = 0 := by
    have h1 := hu k
    simp only [harmonicSystemOp, harmonicSystemRHS, mul_zero, zero_mul, ofReal_zero, sub_self,
      neg_zero, zero_div, zero_add, sub_zero, hk, ↓reduceIte, ite_self] at h1
    exact (mul_eq_zero.mp h1).resolve_left (hdiag X QX hQX k)
  have hψ0 := hψ 0; have hφ0 := hφ 0
  simp only [harmonicSystemOp, harmonicSystemRHS, harmonicFreq_zero, mul_zero, zero_mul,
    ofReal_zero, sub_self, zero_div, zero_add, sub_zero, Int.reduceNeg, zero_eq_neg, one_ne_zero,
    ↓reduceIte, reducedCompliance_apply, reducedComplianceDissip_apply, reducedInertia_apply,
    reducedInertiaDissip_apply] at hψ0 hφ0
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hΔ := staticScatteringDenom_ne_zero hρ hc hρ hc hC₀ hM₀ hQC₀ hQM₀ ω
  have hdψ : (1 + ((ρ * c * QC₀ : ℝ) : ℂ) / 2 + I * (((ρ * c * C₀ * ω : ℝ) : ℂ) / 2)) ≠ 0 := by
    simpa [harmonicFreq_zero] using hdiag (ρ * c * C₀) (ρ * c * QC₀) (mul_nonneg hZ.le hQC₀) 0
  have hdφ : (1 + ((QM₀ / (ρ * c) : ℝ) : ℂ) / 2 + I * (((M₀ / (ρ * c) * ω : ℝ) : ℂ) / 2)) ≠ 0 := by
    simpa [harmonicFreq_zero] using hdiag (M₀ / (ρ * c)) (QM₀ / (ρ * c)) (div_nonneg hQM₀ hZ.le) 0
  have hψv := eq_div_of_mul_eq hdψ ((mul_comm _ _).trans hψ0)
  have hφv := eq_div_of_mul_eq hdφ ((mul_comm _ _).trans hφ0)
  refine ⟨?_, ?_, fun k hk ↦ ⟨?_, ?_⟩⟩
  · rw [reflectionCoeff_eq_half_sub R T 0, hφv, hψv, staticReflectionVel, div_sub_div _ _ hdφ hdψ,
      one_div_mul_eq_div, div_div, div_eq_div_iff (mul_ne_zero (mul_ne_zero hdφ hdψ) two_ne_zero)
        hΔ, staticScatteringDenom]; push_cast; field_simp [hρc, hcc]; ring
  · rw [transmissionCoeff_eq_half_add R T 0, hψv, hφv, staticTransmissionVel,
      div_add_div _ _ hdψ hdφ, one_div_mul_eq_div, div_div,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hdψ hdφ) two_ne_zero) hΔ, staticScatteringDenom]
    push_cast; field_simp [hρc, hcc]; ring
  · rw [reflectionCoeff_eq_half_sub R T k, hoff (div_nonneg hQM₀ hZ.le) hφ hk,
      hoff (mul_nonneg hZ.le hQC₀) hψ hk]; ring
  · rw [transmissionCoeff_eq_half_add R T k, hoff (mul_nonneg hZ.le hQC₀) hψ hk,
      hoff (div_nonneg hQM₀ hZ.le) hφ hk]; ring

/-- Static impedance matching: when `Z₀ = Z₁ = Z`, `ℳ₀ = Z² 𝒞₀`, and `𝒬_{M₀} = Z² 𝒬_{C₀}`,
the static reflection coefficients vanish identically for all `ω : ℝ`. -/
theorem static_impedance_matching_no_reflection {ρ₀ c₀ ρ₁ c₁ C₀ M₀ QC₀ QM₀ : ℝ}
    (hZ : ρ₁ * c₁ = ρ₀ * c₀) (hM₀ : M₀ = (ρ₀ * c₀) ^ 2 * C₀) (hQM₀ : QM₀ = (ρ₀ * c₀) ^ 2 * QC₀)
    (ω : ℝ) : staticReflectionVel ρ₀ c₀ ρ₁ c₁ C₀ M₀ QC₀ QM₀ ω = 0 ∧
      staticReflectionStress ρ₀ c₀ ρ₁ c₁ C₀ M₀ QC₀ QM₀ ω = 0 := by
  have hR : staticReflectionVel ρ₀ c₀ ρ₁ c₁ C₀ M₀ QC₀ QM₀ ω = 0 := by
    rw [staticReflectionVel, show
      (1 + (((QC₀ : ℝ) : ℂ) + I * ((ω * C₀ : ℝ) : ℂ)) * ((ρ₁ * c₁ : ℝ) : ℂ) / 2) *
        (((ρ₀ * c₀ : ℝ) : ℂ) - (((QM₀ : ℝ) : ℂ) + I * ((ω * M₀ : ℝ) : ℂ)) / 2) -
      (1 - (((QC₀ : ℝ) : ℂ) + I * ((ω * C₀ : ℝ) : ℂ)) * ((ρ₀ * c₀ : ℝ) : ℂ) / 2) *
        (((ρ₁ * c₁ : ℝ) : ℂ) + (((QM₀ : ℝ) : ℂ) + I * ((ω * M₀ : ℝ) : ℂ)) / 2) = 0 by
      rw [hZ, hM₀, hQM₀]; push_cast; ring, zero_div]
  exact ⟨hR, by simp [staticReflectionStress, hR]⟩

/-- Literal printed static reflection rational function using `q = ω² / (𝒞₀ ℳ₀ / 4)`. -/
noncomputable def printedStaticReflection (ρ₀ c₀ ρ₁ c₁ C₀ M₀ QC₀ QM₀ ω : ℝ) : ℂ :=
  let Z₀ : ℂ := ((ρ₀ * c₀ : ℝ) : ℂ); let Z₁ : ℂ := ((ρ₁ * c₁ : ℝ) : ℂ)
  let q : ℂ := (ω : ℂ) ^ 2 / ((C₀ * M₀ / 4 : ℝ) : ℂ)
  let r : ℂ := ((QC₀ * M₀ + QM₀ * C₀ : ℝ) : ℂ) / 4
  ((Z₁ - Z₀) * (1 - q + ((QC₀ * QM₀ / 4 : ℝ) : ℂ)) - ((QC₀ : ℝ) : ℂ) * Z₀ * Z₁ + ((QM₀ : ℝ) : ℂ) -
      I * ω * (((C₀ : ℂ) * Z₀ * Z₁ - (M₀ : ℂ)) + r * (Z₁ - Z₀))) /
    ((Z₁ + Z₀) * (1 - q + ((QC₀ * QM₀ / 4 : ℝ) : ℂ)) + ((QC₀ : ℝ) : ℂ) * Z₀ * Z₁ + ((QM₀ : ℝ) : ℂ) +
      I * ω * (((C₀ : ℂ) * Z₀ * Z₁ + (M₀ : ℂ)) + r * (Z₁ + Z₀)))

/-- Literal printed static transmission rational function using prefactor `2 ρ₀ c₁` and
`q = ω² / (𝒞₀ ℳ₀ / 4)`. -/
noncomputable def printedStaticTransmission (ρ₀ c₀ ρ₁ c₁ C₀ M₀ QC₀ QM₀ ω : ℝ) : ℂ :=
  let Z₀ : ℂ := ((ρ₀ * c₀ : ℝ) : ℂ); let Z₁ : ℂ := ((ρ₁ * c₁ : ℝ) : ℂ)
  let q : ℂ := (ω : ℂ) ^ 2 / ((C₀ * M₀ / 4 : ℝ) : ℂ)
  let r : ℂ := ((QC₀ * M₀ + QM₀ * C₀ : ℝ) : ℂ) / 4
  (2 * ((ρ₀ * c₁ : ℝ) : ℂ) * (1 + q - ((QC₀ * QM₀ / 4 : ℝ) : ℂ) - I * ω * r)) /
    ((Z₁ + Z₀) * (1 - q + ((QC₀ * QM₀ / 4 : ℝ) : ℂ)) + ((QC₀ : ℝ) : ℂ) * Z₀ * Z₁ + ((QM₀ : ℝ) : ℂ) +
      I * ω * (((C₀ : ℂ) * Z₀ * Z₁ + (M₀ : ℂ)) + r * (Z₁ + Z₀)))

/-- Counterexample showing that `printedStaticReflection` and `printedStaticTransmission` disagree
with the exact static scattering coefficients and violate `HasComplexModulatedJumpAt` at `x₀ = 0,
t = 0` on `(ρ₀, c₀, ρ₁, c₁, C₀, M₀, QC₀, QM₀, ω) = (1, 1, 1, 3, 1, 4, 0, 2, 1)` (and
`printedStaticTransmission` also differs from `staticTransmissionStress` when `ρ₀ = 2 ≠ 1 = ρ₁`). -/
theorem printedStaticRT_discrepancy :
    let R_p := printedStaticReflection 1 1 1 3 1 4 0 2 1
    let T_p := printedStaticTransmission 1 1 1 3 1 4 0 2 1
    R_p ≠ staticReflectionVel 1 1 1 3 1 4 0 2 1 ∧
    R_p ≠ staticReflectionStress 1 1 1 3 1 4 0 2 1 ∧
    T_p ≠ staticTransmissionVel 1 1 1 3 1 4 0 2 1 ∧
    printedStaticTransmission 2 1 1 3 1 4 0 2 1 ≠ staticTransmissionStress 2 1 1 3 1 4 0 2 1 ∧
    ¬ HasComplexModulatedJumpAt
      (staticInterfaceModulation 1 4 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      0 (staticScatteringVel 1 3 1 R_p T_p 0) (staticScatteringStress 1 1 1 3 1 R_p T_p 0) 0 := by
  dsimp only
  have hdn {a b c d : ℂ} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d ≠ c * b) : a / b ≠ c / d :=
    fun heq ↦ h ((div_eq_div_iff hb hd).mp heq)
  have h1 : printedStaticReflection 1 1 1 3 1 4 0 2 1 ≠ staticReflectionVel 1 1 1 3 1 4 0 2 1 := by
    rw [printedStaticReflection, staticReflectionVel, staticScatteringDenom]
    exact hdn (by norm_num [Complex.ext_iff]) (by norm_num [Complex.ext_iff])
      (by norm_num [Complex.ext_iff])
  refine ⟨h1, ?_, ?_, ?_, fun hj ↦ h1 ((hasComplexModulatedJumpAt_staticScattering_iff (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 1 0 0 _ _).mp hj).1⟩
  · rw [printedStaticReflection, staticReflectionStress, staticReflectionVel, staticScatteringDenom,
      ← neg_div]
    exact hdn (by norm_num [Complex.ext_iff]) (by norm_num [Complex.ext_iff])
      (by norm_num [Complex.ext_iff])
  · rw [printedStaticTransmission, staticTransmissionVel, staticScatteringDenom]
    exact hdn (by norm_num [Complex.ext_iff]) (by norm_num [Complex.ext_iff])
      (by norm_num [Complex.ext_iff])
  · rw [printedStaticTransmission, staticTransmissionStress, staticScatteringDenom]
    exact hdn (by norm_num [Complex.ext_iff]) (by norm_num [Complex.ext_iff])
      (by norm_num [Complex.ext_iff])

end Papers.arxiv_2503_23129
