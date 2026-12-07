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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2503_23129.JumpOperators
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Media, Time-Modulated Jump Conditions, and Energies for 1D Wave Scattering

Core physical carriers, wave predicates, and mechanical energy functionals for `arXiv:2503.23129v2`
(*Scattering of transient waves by an interface with time-modulated jump conditions*).

## Main declarations

- `Papers.arxiv_2503_23129.ElasticMedium`: 1D linear elastic medium with positive density `ρ(x)`
  and Young's modulus `E(x)`, together with sound speed `c(x) = √(E(x)/ρ(x))`, impedance
  `Z(x) = ρ(x) c(x)`, homogeneous/piecewise-constant constructors, and the Plexiglass medium.
- `Papers.arxiv_2503_23129.InterfaceModulation`: time-dependent nonnegative compliance `𝒞(t)`,
  inertia `ℳ(t)`, and dissipation parameters `𝒬_C(t)`, `𝒬_M(t)`, including perfect bonding,
  static, sinusoidal, quasi-periodic, and rectangular modulations.
- `Papers.arxiv_2503_23129.IsWaveFieldOffOn`, `IsWaveFieldOff`, `IsDisplacementWaveOffOn`,
  `HasModulatedJumpAt`, `HasComplexModulatedJumpAt`: classical bulk wave equations away from `x₀`
  and time-modulated jump conditions at `x₀`.
- `Papers.arxiv_2503_23129.bulkEnergy`, `interfaceEnergy`, `totalEnergy`, `externalPower`:
  mechanical energy functionals and external body-force power, with nonnegativity lemmas.

## Source correspondence

- `crmeca-V2_clean.tex`, Section 2.1 (Eqs. (2.1), (2.5)).
- `crmeca-V2_clean.tex`, Section 2.2 (Eqs. (2.10)–(2.11)).
- `crmeca-V2_clean.tex`, Section 2.4 (Eq. (2.14)) and Section 3.3 (Eqs. (3.13)–(3.14)).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2503_23129

open Filter Topology MeasureTheory Set

/-! ### 1D linear elastic media and acoustic impedance -/

/-- One-dimensional linear elastic medium with strictly positive mass density `ρ(x)` and
Young's modulus `E(x)`. -/
@[ext]
structure ElasticMedium where
  /-- Mass density `ρ(x)`. -/
  density : ℝ → ℝ
  /-- Young's modulus `E(x)`. -/
  youngModulus : ℝ → ℝ
  /-- Strictly positive mass density at every spatial point. -/
  density_pos : ∀ x : ℝ, 0 < density x
  /-- Strictly positive Young's modulus at every spatial point. -/
  youngModulus_pos : ∀ x : ℝ, 0 < youngModulus x

/-- Local wave speed `c(x) = √(E(x) / ρ(x))`. -/
noncomputable def ElasticMedium.soundSpeed (M : ElasticMedium) (x : ℝ) : ℝ :=
  √(M.youngModulus x / M.density x)

/-- Local acoustic/elastic impedance `Z(x) = ρ(x) c(x)`. -/
noncomputable def ElasticMedium.impedance (M : ElasticMedium) (x : ℝ) : ℝ :=
  M.density x * M.soundSpeed x

theorem ElasticMedium.soundSpeed_def (M : ElasticMedium) (x : ℝ) :
    M.soundSpeed x = √(M.youngModulus x / M.density x) := by rfl

theorem ElasticMedium.impedance_def (M : ElasticMedium) (x : ℝ) :
    M.impedance x = M.density x * M.soundSpeed x := by rfl

/-- Nonvanishing of `M.density x` at every spatial point `x`. -/
theorem ElasticMedium.density_ne_zero (M : ElasticMedium) (x : ℝ) : M.density x ≠ 0 :=
  (M.density_pos x).ne'

/-- Nonvanishing of `M.youngModulus x` at every spatial point `x`. -/
theorem ElasticMedium.youngModulus_ne_zero (M : ElasticMedium) (x : ℝ) : M.youngModulus x ≠ 0 :=
  (M.youngModulus_pos x).ne'

/-- Strict positivity of the local sound speed `M.soundSpeed x > 0`. -/
theorem ElasticMedium.soundSpeed_pos (M : ElasticMedium) (x : ℝ) : 0 < M.soundSpeed x :=
  Real.sqrt_pos.mpr (div_pos (M.youngModulus_pos x) (M.density_pos x))

/-- Strict positivity of the local acoustic impedance `M.impedance x > 0`. -/
theorem ElasticMedium.impedance_pos (M : ElasticMedium) (x : ℝ) : 0 < M.impedance x :=
  mul_pos (M.density_pos x) (M.soundSpeed_pos x)

/-- Constitutive relation `E(x) = ρ(x) c(x)²` between Young's modulus, density, and sound speed. -/
theorem ElasticMedium.youngModulus_eq_density_mul_soundSpeed_sq (M : ElasticMedium) (x : ℝ) :
    M.youngModulus x = M.density x * (M.soundSpeed x) ^ 2 := by
  rw [soundSpeed, Real.sq_sqrt (div_nonneg (M.youngModulus_pos x).le (M.density_pos x).le),
    mul_div_cancel₀ _ (M.density_ne_zero x)]

/-- Equivalent impedance formula `Z(x) = √(ρ(x) E(x))`. -/
theorem ElasticMedium.impedance_eq_sqrt_density_mul_youngModulus (M : ElasticMedium) (x : ℝ) :
    M.impedance x = √(M.density x * M.youngModulus x) := by
  have hρ : 0 ≤ M.density x := (M.density_pos x).le
  have hsq : M.density x ^ 2 * (M.youngModulus x / M.density x) =
      M.density x * M.youngModulus x := by
    field_simp [M.density_ne_zero x]
  rw [impedance, soundSpeed]
  nth_rw 1 [← Real.sqrt_sq hρ]
  rw [← Real.sqrt_mul (sq_nonneg _), hsq]

/-- Spatially homogeneous elastic medium with constant density `ρ > 0` and wave speed `c > 0`. -/
def homogeneousMedium (ρ c : ℝ) (hρ : 0 < ρ) (hc : 0 < c) : ElasticMedium where
  density _ := ρ
  youngModulus _ := ρ * c ^ 2
  density_pos _ := hρ
  youngModulus_pos _ := mul_pos hρ (sq_pos_of_pos hc)

@[simp]
theorem homogeneousMedium_density (ρ c : ℝ) (hρ : 0 < ρ) (hc : 0 < c) (x : ℝ) :
    (homogeneousMedium ρ c hρ hc).density x = ρ := by
  rfl

@[simp]
theorem homogeneousMedium_youngModulus (ρ c : ℝ) (hρ : 0 < ρ) (hc : 0 < c) (x : ℝ) :
    (homogeneousMedium ρ c hρ hc).youngModulus x = ρ * c ^ 2 := by
  rfl

@[simp]
theorem homogeneousMedium_soundSpeed (ρ c : ℝ) (hρ : 0 < ρ) (hc : 0 < c) (x : ℝ) :
    (homogeneousMedium ρ c hρ hc).soundSpeed x = c := by
  rw [ElasticMedium.soundSpeed_def, homogeneousMedium_youngModulus, homogeneousMedium_density,
    mul_div_cancel_left₀ _ hρ.ne', Real.sqrt_sq hc.le]

@[simp]
theorem homogeneousMedium_impedance (ρ c : ℝ) (hρ : 0 < ρ) (hc : 0 < c) (x : ℝ) :
    (homogeneousMedium ρ c hρ hc).impedance x = ρ * c := by
  rw [ElasticMedium.impedance_def, homogeneousMedium_density, homogeneousMedium_soundSpeed]

/-- Piecewise-constant elastic medium with `(ρ₀, c₀)` on `(-∞, x₀)` and `(ρ₁, c₁)` on `[x₀, +∞)`. -/
noncomputable def piecewiseConstantMedium (x₀ ρ₀ c₀ ρ₁ c₁ : ℝ)
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁) : ElasticMedium where
  density x := if x < x₀ then ρ₀ else ρ₁
  youngModulus x := if x < x₀ then ρ₀ * c₀ ^ 2 else ρ₁ * c₁ ^ 2
  density_pos x := by split_ifs <;> assumption
  youngModulus_pos x := by
    split_ifs
    · exact mul_pos hρ₀ (sq_pos_of_pos hc₀)
    · exact mul_pos hρ₁ (sq_pos_of_pos hc₁)

@[simp]
theorem piecewiseConstantMedium_density_of_lt {x₀ ρ₀ c₀ ρ₁ c₁ x : ℝ}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁) (hx : x < x₀) :
    (piecewiseConstantMedium x₀ ρ₀ c₀ ρ₁ c₁ hρ₀ hc₀ hρ₁ hc₁).density x = ρ₀ := by
  simp [piecewiseConstantMedium, hx]

@[simp]
theorem piecewiseConstantMedium_density_of_ge {x₀ ρ₀ c₀ ρ₁ c₁ x : ℝ}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁) (hx : x₀ ≤ x) :
    (piecewiseConstantMedium x₀ ρ₀ c₀ ρ₁ c₁ hρ₀ hc₀ hρ₁ hc₁).density x = ρ₁ := by
  have hnot : ¬ x < x₀ := not_lt_of_ge hx
  simp [piecewiseConstantMedium, hnot]

@[simp]
theorem piecewiseConstantMedium_youngModulus_of_lt {x₀ ρ₀ c₀ ρ₁ c₁ x : ℝ}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁) (hx : x < x₀) :
    (piecewiseConstantMedium x₀ ρ₀ c₀ ρ₁ c₁ hρ₀ hc₀ hρ₁ hc₁).youngModulus x = ρ₀ * c₀ ^ 2 := by
  simp [piecewiseConstantMedium, hx]

@[simp]
theorem piecewiseConstantMedium_youngModulus_of_ge {x₀ ρ₀ c₀ ρ₁ c₁ x : ℝ}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁) (hx : x₀ ≤ x) :
    (piecewiseConstantMedium x₀ ρ₀ c₀ ρ₁ c₁ hρ₀ hc₀ hρ₁ hc₁).youngModulus x = ρ₁ * c₁ ^ 2 := by
  have hnot : ¬ x < x₀ := not_lt_of_ge hx
  simp [piecewiseConstantMedium, hnot]

@[simp]
theorem piecewiseConstantMedium_soundSpeed_of_lt {x₀ ρ₀ c₀ ρ₁ c₁ x : ℝ}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁) (hx : x < x₀) :
    (piecewiseConstantMedium x₀ ρ₀ c₀ ρ₁ c₁ hρ₀ hc₀ hρ₁ hc₁).soundSpeed x = c₀ := by
  rw [ElasticMedium.soundSpeed_def, piecewiseConstantMedium_youngModulus_of_lt _ _ _ _ hx,
    piecewiseConstantMedium_density_of_lt _ _ _ _ hx, mul_div_cancel_left₀ _ hρ₀.ne',
    Real.sqrt_sq hc₀.le]

@[simp]
theorem piecewiseConstantMedium_soundSpeed_of_ge {x₀ ρ₀ c₀ ρ₁ c₁ x : ℝ}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁) (hx : x₀ ≤ x) :
    (piecewiseConstantMedium x₀ ρ₀ c₀ ρ₁ c₁ hρ₀ hc₀ hρ₁ hc₁).soundSpeed x = c₁ := by
  rw [ElasticMedium.soundSpeed_def, piecewiseConstantMedium_youngModulus_of_ge _ _ _ _ hx,
    piecewiseConstantMedium_density_of_ge _ _ _ _ hx, mul_div_cancel_left₀ _ hρ₁.ne',
    Real.sqrt_sq hc₁.le]

@[simp]
theorem piecewiseConstantMedium_impedance_of_lt {x₀ ρ₀ c₀ ρ₁ c₁ x : ℝ}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁) (hx : x < x₀) :
    (piecewiseConstantMedium x₀ ρ₀ c₀ ρ₁ c₁ hρ₀ hc₀ hρ₁ hc₁).impedance x = ρ₀ * c₀ := by
  rw [ElasticMedium.impedance_def, piecewiseConstantMedium_density_of_lt _ _ _ _ hx,
    piecewiseConstantMedium_soundSpeed_of_lt _ _ _ _ hx]

@[simp]
theorem piecewiseConstantMedium_impedance_of_ge {x₀ ρ₀ c₀ ρ₁ c₁ x : ℝ}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁) (hx : x₀ ≤ x) :
    (piecewiseConstantMedium x₀ ρ₀ c₀ ρ₁ c₁ hρ₀ hc₀ hρ₁ hc₁).impedance x = ρ₁ * c₁ := by
  rw [ElasticMedium.impedance_def, piecewiseConstantMedium_density_of_ge _ _ _ _ hx,
    piecewiseConstantMedium_soundSpeed_of_ge _ _ _ _ hx]

/-- Homogeneous Plexiglass bar with constant density `ρ = 1200` kg/m³ and wave speed
`c = 2800` m/s. -/
def plexiglassMedium : ElasticMedium :=
  homogeneousMedium 1200 2800 (by norm_num) (by norm_num)

@[simp]
theorem plexiglassMedium_density (x : ℝ) : plexiglassMedium.density x = 1200 := by
  rfl

@[simp]
theorem plexiglassMedium_youngModulus (x : ℝ) :
    plexiglassMedium.youngModulus x = 1200 * 2800 ^ 2 := by
  rfl

@[simp]
theorem plexiglassMedium_soundSpeed (x : ℝ) : plexiglassMedium.soundSpeed x = 2800 :=
  homogeneousMedium_soundSpeed _ _ _ _ x

@[simp]
theorem plexiglassMedium_impedance (x : ℝ) : plexiglassMedium.impedance x = 3360000 := by
  rw [plexiglassMedium, homogeneousMedium_impedance]
  norm_num

/-! ### Time-modulated interface parameters -/

/-- Time-dependent imperfect interface parameters with nonnegative compliance `𝒞(t)`,
inertia `ℳ(t)`, compliance dissipation `𝒬_C(t)`, and inertia dissipation `𝒬_M(t)`. -/
@[ext]
structure InterfaceModulation where
  /-- Interface compliance `𝒞(t)`. -/
  compliance : ℝ → ℝ
  /-- Interface inertia `ℳ(t)`. -/
  inertia : ℝ → ℝ
  /-- Interface compliance dissipation `𝒬_C(t)`. -/
  complianceDissip : ℝ → ℝ
  /-- Interface inertia dissipation `𝒬_M(t)`. -/
  inertiaDissip : ℝ → ℝ
  /-- Nonnegative compliance `𝒞(t) ≥ 0`. -/
  compliance_nonneg : ∀ t : ℝ, 0 ≤ compliance t
  /-- Nonnegative inertia `ℳ(t) ≥ 0`. -/
  inertia_nonneg : ∀ t : ℝ, 0 ≤ inertia t
  /-- Nonnegative compliance dissipation `𝒬_C(t) ≥ 0`. -/
  complianceDissip_nonneg : ∀ t : ℝ, 0 ≤ complianceDissip t
  /-- Nonnegative inertia dissipation `𝒬_M(t) ≥ 0`. -/
  inertiaDissip_nonneg : ∀ t : ℝ, 0 ≤ inertiaDissip t

/-- Perfect bonding interface modulation (`𝒞 = ℳ = 𝒬_C = 𝒬_M = 0`). -/
def perfectBondingModulation : InterfaceModulation where
  compliance _ := 0
  inertia _ := 0
  complianceDissip _ := 0
  inertiaDissip _ := 0
  compliance_nonneg _ := le_rfl
  inertia_nonneg _ := le_rfl
  complianceDissip_nonneg _ := le_rfl
  inertiaDissip_nonneg _ := le_rfl

@[simp] theorem perfectBondingModulation_compliance (t : ℝ) :
    perfectBondingModulation.compliance t = 0 := by rfl
@[simp] theorem perfectBondingModulation_inertia (t : ℝ) :
    perfectBondingModulation.inertia t = 0 := by rfl
@[simp] theorem perfectBondingModulation_complianceDissip (t : ℝ) :
    perfectBondingModulation.complianceDissip t = 0 := by rfl
@[simp] theorem perfectBondingModulation_inertiaDissip (t : ℝ) :
    perfectBondingModulation.inertiaDissip t = 0 := by rfl

/-- Time-independent imperfect interface modulation (`𝒞₀, ℳ₀, 𝒬_{C₀}, 𝒬_{M₀}` constant). -/
def staticInterfaceModulation (C₀ M₀ QC₀ QM₀ : ℝ)
    (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hQC₀ : 0 ≤ QC₀) (hQM₀ : 0 ≤ QM₀) : InterfaceModulation where
  compliance _ := C₀
  inertia _ := M₀
  complianceDissip _ := QC₀
  inertiaDissip _ := QM₀
  compliance_nonneg _ := hC₀
  inertia_nonneg _ := hM₀
  complianceDissip_nonneg _ := hQC₀
  inertiaDissip_nonneg _ := hQM₀

@[simp] theorem staticInterfaceModulation_compliance (C₀ M₀ QC₀ QM₀ : ℝ)
    (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hQC₀ : 0 ≤ QC₀) (hQM₀ : 0 ≤ QM₀) (t : ℝ) :
    (staticInterfaceModulation C₀ M₀ QC₀ QM₀ hC₀ hM₀ hQC₀ hQM₀).compliance t = C₀ := by rfl

@[simp] theorem staticInterfaceModulation_inertia (C₀ M₀ QC₀ QM₀ : ℝ)
    (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hQC₀ : 0 ≤ QC₀) (hQM₀ : 0 ≤ QM₀) (t : ℝ) :
    (staticInterfaceModulation C₀ M₀ QC₀ QM₀ hC₀ hM₀ hQC₀ hQM₀).inertia t = M₀ := by rfl

@[simp] theorem staticInterfaceModulation_complianceDissip (C₀ M₀ QC₀ QM₀ : ℝ)
    (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hQC₀ : 0 ≤ QC₀) (hQM₀ : 0 ≤ QM₀) (t : ℝ) :
    (staticInterfaceModulation C₀ M₀ QC₀ QM₀ hC₀ hM₀ hQC₀ hQM₀).complianceDissip t = QC₀ := by rfl

@[simp] theorem staticInterfaceModulation_inertiaDissip (C₀ M₀ QC₀ QM₀ : ℝ)
    (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hQC₀ : 0 ≤ QC₀) (hQM₀ : 0 ≤ QM₀) (t : ℝ) :
    (staticInterfaceModulation C₀ M₀ QC₀ QM₀ hC₀ hM₀ hQC₀ hQM₀).inertiaDissip t = QM₀ := by rfl

/-- General affine modulation profile `X(t) = X₀ (1 + ε φ(t))`. -/
def modulatedProfile (X₀ ε : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  X₀ * (1 + ε * φ t)

@[simp]
theorem modulatedProfile_apply (X₀ ε : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    modulatedProfile X₀ ε φ t = X₀ * (1 + ε * φ t) := by
  rfl

/-- Sinusoidal modulation profile `X(t) = X₀ (1 + ε sin(Ω t))`. -/
noncomputable def sinusoidalProfile (X₀ ε Ω t : ℝ) : ℝ :=
  X₀ * (1 + ε * Real.sin (Ω * t))

@[simp]
theorem sinusoidalProfile_apply (X₀ ε Ω t : ℝ) :
    sinusoidalProfile X₀ ε Ω t = X₀ * (1 + ε * Real.sin (Ω * t)) := by
  rfl

/-- Strict positivity `0 < 1 + ε sin θ` whenever `|ε| < 1`. -/
theorem one_add_mul_sin_pos {ε : ℝ} (hε : |ε| < 1) (θ : ℝ) :
    0 < 1 + ε * Real.sin θ := by
  have h1 : |ε * Real.sin θ| ≤ |ε| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg ε) (Real.abs_sin_le_one θ)
  linarith [neg_abs_le (ε * Real.sin θ)]

/-- Nonnegativity of `sinusoidalProfile X₀ ε Ω t` for `X₀ ≥ 0` and `|ε| < 1`. -/
theorem sinusoidalProfile_nonneg {X₀ ε : ℝ} (hX₀ : 0 ≤ X₀) (hε : |ε| < 1) (Ω t : ℝ) :
    0 ≤ sinusoidalProfile X₀ ε Ω t :=
  mul_nonneg hX₀ (one_add_mul_sin_pos hε (Ω * t)).le

/-- Strict positivity of `sinusoidalProfile X₀ ε Ω t` for `X₀ > 0` and `|ε| < 1`. -/
theorem sinusoidalProfile_pos {X₀ ε : ℝ} (hX₀ : 0 < X₀) (hε : |ε| < 1) (Ω t : ℝ) :
    0 < sinusoidalProfile X₀ ε Ω t :=
  mul_pos hX₀ (one_add_mul_sin_pos hε (Ω * t))

/-- Sinusoidally modulated interface parameters with modulation depths in `(-1, 1)`. -/
noncomputable def sinusoidalInterfaceModulation (C₀ M₀ QC₀ QM₀ εC εM εQC εQM Ω : ℝ)
    (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hQC₀ : 0 ≤ QC₀) (hQM₀ : 0 ≤ QM₀)
    (hεC : |εC| < 1) (hεM : |εM| < 1) (hεQC : |εQC| < 1) (hεQM : |εQM| < 1) :
    InterfaceModulation where
  compliance := sinusoidalProfile C₀ εC Ω
  inertia := sinusoidalProfile M₀ εM Ω
  complianceDissip := sinusoidalProfile QC₀ εQC Ω
  inertiaDissip := sinusoidalProfile QM₀ εQM Ω
  compliance_nonneg := sinusoidalProfile_nonneg hC₀ hεC Ω
  inertia_nonneg := sinusoidalProfile_nonneg hM₀ hεM Ω
  complianceDissip_nonneg := sinusoidalProfile_nonneg hQC₀ hεQC Ω
  inertiaDissip_nonneg := sinusoidalProfile_nonneg hQM₀ hεQM Ω

@[simp] theorem sinusoidalInterfaceModulation_compliance
    (C₀ M₀ QC₀ QM₀ εC εM εQC εQM Ω : ℝ)
    (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hQC₀ : 0 ≤ QC₀) (hQM₀ : 0 ≤ QM₀)
    (hεC : |εC| < 1) (hεM : |εM| < 1) (hεQC : |εQC| < 1) (hεQM : |εQM| < 1) (t : ℝ) :
    (sinusoidalInterfaceModulation C₀ M₀ QC₀ QM₀ εC εM εQC εQM Ω
      hC₀ hM₀ hQC₀ hQM₀ hεC hεM hεQC hεQM).compliance t =
      C₀ * (1 + εC * Real.sin (Ω * t)) := by rfl

@[simp] theorem sinusoidalInterfaceModulation_inertia
    (C₀ M₀ QC₀ QM₀ εC εM εQC εQM Ω : ℝ)
    (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hQC₀ : 0 ≤ QC₀) (hQM₀ : 0 ≤ QM₀)
    (hεC : |εC| < 1) (hεM : |εM| < 1) (hεQC : |εQC| < 1) (hεQM : |εQM| < 1) (t : ℝ) :
    (sinusoidalInterfaceModulation C₀ M₀ QC₀ QM₀ εC εM εQC εQM Ω
      hC₀ hM₀ hQC₀ hQM₀ hεC hεM hεQC hεQM).inertia t =
      M₀ * (1 + εM * Real.sin (Ω * t)) := by rfl

@[simp] theorem sinusoidalInterfaceModulation_complianceDissip
    (C₀ M₀ QC₀ QM₀ εC εM εQC εQM Ω : ℝ)
    (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hQC₀ : 0 ≤ QC₀) (hQM₀ : 0 ≤ QM₀)
    (hεC : |εC| < 1) (hεM : |εM| < 1) (hεQC : |εQC| < 1) (hεQM : |εQM| < 1) (t : ℝ) :
    (sinusoidalInterfaceModulation C₀ M₀ QC₀ QM₀ εC εM εQC εQM Ω
      hC₀ hM₀ hQC₀ hQM₀ hεC hεM hεQC hεQM).complianceDissip t =
      QC₀ * (1 + εQC * Real.sin (Ω * t)) := by rfl

@[simp] theorem sinusoidalInterfaceModulation_inertiaDissip
    (C₀ M₀ QC₀ QM₀ εC εM εQC εQM Ω : ℝ)
    (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hQC₀ : 0 ≤ QC₀) (hQM₀ : 0 ≤ QM₀)
    (hεC : |εC| < 1) (hεM : |εM| < 1) (hεQC : |εQC| < 1) (hεQM : |εQM| < 1) (t : ℝ) :
    (sinusoidalInterfaceModulation C₀ M₀ QC₀ QM₀ εC εM εQC εQM Ω
      hC₀ hM₀ hQC₀ hQM₀ hεC hεM hεQC hεQM).inertiaDissip t =
      QM₀ * (1 + εQM * Real.sin (Ω * t)) := by rfl

/-- Quasi-periodic modulation waveform `sin(Ω t) + sin(√2 Ω t)`. -/
noncomputable def quasiPeriodicWave (Ω t : ℝ) : ℝ :=
  Real.sin (Ω * t) + Real.sin (√2 * Ω * t)

@[simp]
theorem quasiPeriodicWave_apply (Ω t : ℝ) :
    quasiPeriodicWave Ω t = Real.sin (Ω * t) + Real.sin (√2 * Ω * t) := by
  rfl

/-- Rectangular modulation waveform `(-1)^⌊((Ω t)/(2π) mod 1) - ν⌋`. -/
noncomputable def rectangularWave (Ω ν t : ℝ) : ℝ :=
  (-1 : ℝ) ^ ⌊Int.fract (Ω * t / (2 * Real.pi)) - ν⌋

@[simp]
theorem rectangularWave_apply (Ω ν t : ℝ) :
    rectangularWave Ω ν t = (-1 : ℝ) ^ ⌊Int.fract (Ω * t / (2 * Real.pi)) - ν⌋ := by
  rfl

/-! ### Governing bulk PDE and time-modulated jump conditions -/

/-- Classical velocity-stress wave equations away from the interface `x₀` for times `t ∈ Tset`:
`ρ(x) ∂_t v(x, t) = ∂_x σ(x, t) + F(x, t)` and `∂_t σ(x, t) = E(x) ∂_x v(x, t)`. -/
def IsWaveFieldOffOn (M : ElasticMedium) (x₀ : ℝ) (Tset : Set ℝ)
    (F v σ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ≠ x₀, ∀ t ∈ Tset,
    DifferentiableAt ℝ (fun s ↦ v x s) t ∧
    DifferentiableAt ℝ (fun y ↦ σ y t) x ∧
    DifferentiableAt ℝ (fun y ↦ v y t) x ∧
    DifferentiableAt ℝ (fun s ↦ σ x s) t ∧
    M.density x * deriv (fun s ↦ v x s) t = deriv (fun y ↦ σ y t) x + F x t ∧
    deriv (fun s ↦ σ x s) t = M.youngModulus x * deriv (fun y ↦ v y t) x

/-- Classical velocity-stress wave equations away from `x₀` for all `t ∈ ℝ`. -/
def IsWaveFieldOff (M : ElasticMedium) (x₀ : ℝ) (F v σ : ℝ → ℝ → ℝ) : Prop :=
  IsWaveFieldOffOn M x₀ univ F v σ

theorem isWaveFieldOffOn_def (M : ElasticMedium) (x₀ : ℝ) (Tset : Set ℝ)
    (F v σ : ℝ → ℝ → ℝ) :
    IsWaveFieldOffOn M x₀ Tset F v σ =
      ∀ x ≠ x₀, ∀ t ∈ Tset,
        DifferentiableAt ℝ (fun s ↦ v x s) t ∧
        DifferentiableAt ℝ (fun y ↦ σ y t) x ∧
        DifferentiableAt ℝ (fun y ↦ v y t) x ∧
        DifferentiableAt ℝ (fun s ↦ σ x s) t ∧
        M.density x * deriv (fun s ↦ v x s) t = deriv (fun y ↦ σ y t) x + F x t ∧
        deriv (fun s ↦ σ x s) t = M.youngModulus x * deriv (fun y ↦ v y t) x := by rfl

@[simp]
theorem isWaveFieldOff_iff (M : ElasticMedium) (x₀ : ℝ) (F v σ : ℝ → ℝ → ℝ) :
    IsWaveFieldOff M x₀ F v σ ↔ IsWaveFieldOffOn M x₀ univ F v σ := by rfl

/-- Displacement-form linear elastodynamics away from `x₀` for `t ∈ Tset`:
`v = ∂_t u`, `σ = E(x) ∂_x u`, `ρ(x) ∂_t v = ∂_x σ + F`, and mixed partial compatibility
`∂_t (∂_x u) = ∂_x (∂_t u)`. -/
def IsDisplacementWaveOffOn (M : ElasticMedium) (x₀ : ℝ) (Tset : Set ℝ)
    (F u v σ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ≠ x₀, ∀ t ∈ Tset,
    HasDerivAt (fun s ↦ u x s) (v x t) t ∧
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧
    σ x t = M.youngModulus x * deriv (fun y ↦ u y t) x ∧
    DifferentiableAt ℝ (fun s ↦ v x s) t ∧
    DifferentiableAt ℝ (fun y ↦ σ y t) x ∧
    DifferentiableAt ℝ (fun y ↦ v y t) x ∧
    HasDerivAt (fun s ↦ deriv (fun y ↦ u y s) x) (deriv (fun y ↦ v y t) x) t ∧
    M.density x * deriv (fun s ↦ v x s) t = deriv (fun y ↦ σ y t) x + F x t

theorem isDisplacementWaveOffOn_def (M : ElasticMedium) (x₀ : ℝ) (Tset : Set ℝ)
    (F u v σ : ℝ → ℝ → ℝ) :
    IsDisplacementWaveOffOn M x₀ Tset F u v σ =
      ∀ x ≠ x₀, ∀ t ∈ Tset,
        HasDerivAt (fun s ↦ u x s) (v x t) t ∧
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        σ x t = M.youngModulus x * deriv (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (fun s ↦ v x s) t ∧
        DifferentiableAt ℝ (fun y ↦ σ y t) x ∧
        DifferentiableAt ℝ (fun y ↦ v y t) x ∧
        HasDerivAt (fun s ↦ deriv (fun y ↦ u y s) x) (deriv (fun y ↦ v y t) x) t ∧
        M.density x * deriv (fun s ↦ v x s) t = deriv (fun y ↦ σ y t) x + F x t := by rfl

/-- Every classical solution of the displacement-Hooke system on an open time interval `Tset`
induces a solution of the velocity-stress wave system `IsWaveFieldOffOn`. -/
theorem IsDisplacementWaveOffOn.to_isWaveFieldOffOn {M : ElasticMedium} {x₀ : ℝ} {Tset : Set ℝ}
    (hT : IsOpen Tset) {F u v σ : ℝ → ℝ → ℝ} (h : IsDisplacementWaveOffOn M x₀ Tset F u v σ) :
    IsWaveFieldOffOn M x₀ Tset F v σ := by
  intro x hx t ht
  obtain ⟨_, _, _, hvt, hσx, hvx, hcomm, hmom⟩ := h x hx t ht
  have hσ_eq : (fun s ↦ σ x s) =ᶠ[𝓝 t] fun s ↦ M.youngModulus x * deriv (fun y ↦ u y s) x := by
    filter_upwards [hT.mem_nhds ht] with s hs
    exact (h x hx s hs).2.2.1
  have hσt : HasDerivAt (fun s ↦ σ x s) (M.youngModulus x * deriv (fun y ↦ v y t) x) t :=
    (hcomm.const_mul (M.youngModulus x)).congr_of_eventuallyEq hσ_eq
  exact ⟨hvt, hσx, hvx, hσt.differentiableAt, hmom, hσt.deriv⟩

/-- Time-modulated imperfect interface jump conditions at `x₀` and time `t`:
`⟦v(·, t)⟧_{x₀} = ∂_t(𝒞(t) ⟪σ(·, t)⟫_{x₀}) + 𝒬_C(t) ⟪σ(·, t)⟫_{x₀}` and
`⟦σ(·, t)⟧_{x₀} = ∂_t(ℳ(t) ⟪v(·, t)⟫_{x₀}) + 𝒬_M(t) ⟪v(·, t)⟫_{x₀}`. -/
def HasModulatedJumpAt (I : InterfaceModulation) (x₀ : ℝ) (v σ : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  HasSideLimitsAt (fun x ↦ v x t) x₀ ∧
  HasSideLimitsAt (fun x ↦ σ x t) x₀ ∧
  DifferentiableAt ℝ (fun s ↦ I.compliance s * meanAt (fun x ↦ σ x s) x₀) t ∧
  DifferentiableAt ℝ (fun s ↦ I.inertia s * meanAt (fun x ↦ v x s) x₀) t ∧
  jumpAt (fun x ↦ v x t) x₀ =
    deriv (fun s ↦ I.compliance s * meanAt (fun x ↦ σ x s) x₀) t +
      I.complianceDissip t * meanAt (fun x ↦ σ x t) x₀ ∧
  jumpAt (fun x ↦ σ x t) x₀ =
    deriv (fun s ↦ I.inertia s * meanAt (fun x ↦ v x s) x₀) t +
      I.inertiaDissip t * meanAt (fun x ↦ v x t) x₀

theorem hasModulatedJumpAt_def (I : InterfaceModulation) (x₀ : ℝ)
    (v σ : ℝ → ℝ → ℝ) (t : ℝ) :
    HasModulatedJumpAt I x₀ v σ t =
      (HasSideLimitsAt (fun x ↦ v x t) x₀ ∧
       HasSideLimitsAt (fun x ↦ σ x t) x₀ ∧
       DifferentiableAt ℝ (fun s ↦ I.compliance s * meanAt (fun x ↦ σ x s) x₀) t ∧
       DifferentiableAt ℝ (fun s ↦ I.inertia s * meanAt (fun x ↦ v x s) x₀) t ∧
       jumpAt (fun x ↦ v x t) x₀ =
         deriv (fun s ↦ I.compliance s * meanAt (fun x ↦ σ x s) x₀) t +
           I.complianceDissip t * meanAt (fun x ↦ σ x t) x₀ ∧
       jumpAt (fun x ↦ σ x t) x₀ =
         deriv (fun s ↦ I.inertia s * meanAt (fun x ↦ v x s) x₀) t +
           I.inertiaDissip t * meanAt (fun x ↦ v x t) x₀) := by rfl

/-- Perfect bonding (`𝒞 = ℳ = 𝒬_C = 𝒬_M = 0`) recovers zero velocity and stress jumps. -/
theorem hasModulatedJumpAt_perfectBonding_iff {x₀ : ℝ} {v σ : ℝ → ℝ → ℝ} {t : ℝ} :
    HasModulatedJumpAt perfectBondingModulation x₀ v σ t ↔
      HasSideLimitsAt (fun x ↦ v x t) x₀ ∧
      HasSideLimitsAt (fun x ↦ σ x t) x₀ ∧
      jumpAt (fun x ↦ v x t) x₀ = 0 ∧
      jumpAt (fun x ↦ σ x t) x₀ = 0 := by
  simp [HasModulatedJumpAt]

/-- Complex-valued time-modulated jump conditions at `x₀` and time `t` for complex-valued
velocity and stress fields. -/
def HasComplexModulatedJumpAt (I : InterfaceModulation) (x₀ : ℝ)
    (v σ : ℝ → ℝ → ℂ) (t : ℝ) : Prop :=
  HasSideLimitsAt (fun x ↦ v x t) x₀ ∧
  HasSideLimitsAt (fun x ↦ σ x t) x₀ ∧
  DifferentiableAt ℝ (fun s ↦ ((I.compliance s : ℝ) : ℂ) * meanAt (fun x ↦ σ x s) x₀) t ∧
  DifferentiableAt ℝ (fun s ↦ ((I.inertia s : ℝ) : ℂ) * meanAt (fun x ↦ v x s) x₀) t ∧
  jumpAt (fun x ↦ v x t) x₀ =
    deriv (fun s ↦ ((I.compliance s : ℝ) : ℂ) * meanAt (fun x ↦ σ x s) x₀) t +
      ((I.complianceDissip t : ℝ) : ℂ) * meanAt (fun x ↦ σ x t) x₀ ∧
  jumpAt (fun x ↦ σ x t) x₀ =
    deriv (fun s ↦ ((I.inertia s : ℝ) : ℂ) * meanAt (fun x ↦ v x s) x₀) t +
      ((I.inertiaDissip t : ℝ) : ℂ) * meanAt (fun x ↦ v x t) x₀

theorem hasComplexModulatedJumpAt_def (I : InterfaceModulation) (x₀ : ℝ)
    (v σ : ℝ → ℝ → ℂ) (t : ℝ) :
    HasComplexModulatedJumpAt I x₀ v σ t =
      (HasSideLimitsAt (fun x ↦ v x t) x₀ ∧
       HasSideLimitsAt (fun x ↦ σ x t) x₀ ∧
       DifferentiableAt ℝ (fun s ↦ ((I.compliance s : ℝ) : ℂ) * meanAt (fun x ↦ σ x s) x₀) t ∧
       DifferentiableAt ℝ (fun s ↦ ((I.inertia s : ℝ) : ℂ) * meanAt (fun x ↦ v x s) x₀) t ∧
       jumpAt (fun x ↦ v x t) x₀ =
         deriv (fun s ↦ ((I.compliance s : ℝ) : ℂ) * meanAt (fun x ↦ σ x s) x₀) t +
           ((I.complianceDissip t : ℝ) : ℂ) * meanAt (fun x ↦ σ x t) x₀ ∧
       jumpAt (fun x ↦ σ x t) x₀ =
         deriv (fun s ↦ ((I.inertia s : ℝ) : ℂ) * meanAt (fun x ↦ v x s) x₀) t +
           ((I.inertiaDissip t : ℝ) : ℂ) * meanAt (fun x ↦ v x t) x₀) := by rfl

/-! ### Mechanical energy functionals and external power -/

/-- Bulk mechanical energy `ℰ_b(t) = (1/2) ∫_ℝ (ρ(x) v(x,t)² + σ(x,t)² / E(x)) dx`. -/
noncomputable def bulkEnergy (M : ElasticMedium) (v σ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x : ℝ, (M.density x * (v x t) ^ 2 + (σ x t) ^ 2 / M.youngModulus x)

/-- Interface mechanical energy `ℰ_i(t) = (1/2) ℳ(t) ⟪v(·,t)⟫_{x₀}² + (1/2) 𝒞(t) ⟪σ(·,t)⟫_{x₀}²`. -/
noncomputable def interfaceEnergy (I : InterfaceModulation) (x₀ : ℝ)
    (v σ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * I.inertia t * (meanAt (fun x ↦ v x t) x₀) ^ 2 +
    (1 / 2 : ℝ) * I.compliance t * (meanAt (fun x ↦ σ x t) x₀) ^ 2

/-- Total mechanical energy `ℰ_m(t) = ℰ_b(t) + ℰ_i(t)`. -/
noncomputable def totalEnergy (M : ElasticMedium) (I : InterfaceModulation) (x₀ : ℝ)
    (v σ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  bulkEnergy M v σ t + interfaceEnergy I x₀ v σ t

/-- Power of external body forces `𝒫(t) = ∫_ℝ F(x,t) v(x,t) dx`. -/
noncomputable def externalPower (F v : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, F x t * v x t

theorem bulkEnergy_def (M : ElasticMedium) (v σ : ℝ → ℝ → ℝ) (t : ℝ) :
    bulkEnergy M v σ t =
      (1 / 2 : ℝ) * ∫ x : ℝ, (M.density x * (v x t) ^ 2 + (σ x t) ^ 2 / M.youngModulus x) := by rfl

theorem interfaceEnergy_def (I : InterfaceModulation) (x₀ : ℝ) (v σ : ℝ → ℝ → ℝ) (t : ℝ) :
    interfaceEnergy I x₀ v σ t =
      (1 / 2 : ℝ) * I.inertia t * (meanAt (fun x ↦ v x t) x₀) ^ 2 +
        (1 / 2 : ℝ) * I.compliance t * (meanAt (fun x ↦ σ x t) x₀) ^ 2 := by rfl

theorem totalEnergy_def (M : ElasticMedium) (I : InterfaceModulation) (x₀ : ℝ)
    (v σ : ℝ → ℝ → ℝ) (t : ℝ) :
    totalEnergy M I x₀ v σ t = bulkEnergy M v σ t + interfaceEnergy I x₀ v σ t := by rfl

theorem externalPower_def (F v : ℝ → ℝ → ℝ) (t : ℝ) :
    externalPower F v t = ∫ x : ℝ, F x t * v x t := by rfl

@[simp]
theorem externalPower_zero_left (v : ℝ → ℝ → ℝ) (t : ℝ) :
    externalPower (fun _ _ ↦ 0) v t = 0 := by
  simp [externalPower]

/-- Nonnegativity of the bulk mechanical energy `ℰ_b(t) ≥ 0`. -/
theorem bulkEnergy_nonneg (M : ElasticMedium) (v σ : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ bulkEnergy M v σ t := by
  rw [bulkEnergy]
  apply mul_nonneg (by norm_num)
  apply integral_nonneg
  intro x
  exact add_nonneg (mul_nonneg (M.density_pos x).le (sq_nonneg _))
    (div_nonneg (sq_nonneg _) (M.youngModulus_pos x).le)

/-- Nonnegativity of the interface mechanical energy `ℰ_i(t) ≥ 0`. -/
theorem interfaceEnergy_nonneg (I : InterfaceModulation) (x₀ : ℝ)
    (v σ : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ interfaceEnergy I x₀ v σ t := by
  rw [interfaceEnergy]
  apply add_nonneg
  · exact mul_nonneg (mul_nonneg (by norm_num) (I.inertia_nonneg t)) (sq_nonneg _)
  · exact mul_nonneg (mul_nonneg (by norm_num) (I.compliance_nonneg t)) (sq_nonneg _)

/-- Nonnegativity of the total mechanical energy `ℰ_m(t) ≥ 0`. -/
theorem totalEnergy_nonneg (M : ElasticMedium) (I : InterfaceModulation) (x₀ : ℝ)
    (v σ : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ totalEnergy M I x₀ v σ t :=
  add_nonneg (bulkEnergy_nonneg M v σ t) (interfaceEnergy_nonneg I x₀ v σ t)

end Papers.arxiv_2503_23129
