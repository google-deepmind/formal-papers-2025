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
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Papers.arxiv_2503_23129.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.OrderClosed

/-!
# Method of Characteristics, Analytical Scattered Fields, and Dissipation Envelopes

Riemann invariants, method-of-characteristics scattering representations for modulated compliance/
dissipation (`ℳ = 𝒬_M = 0`) and reciprocal modulated inertia/dissipation (`𝒞 = 𝒬_C = 0`)
interfaces, interface ODEs, exact PDE/jump/Cauchy verification, and static-extreme dissipation
envelope bounds for `arXiv:2503.23129v2` (*Scattering of transient waves by an interface with
time-modulated jump conditions*).

## Main declarations

- `Papers.arxiv_2503_23129.riemannRight`, `Papers.arxiv_2503_23129.riemannLeft`,
  `Papers.arxiv_2503_23129.hasDerivAt_riemannRight_along_char`,
  `Papers.arxiv_2503_23129.hasDerivAt_riemannLeft_along_char`: Riemann invariants `J^R`, `J^L`
  and constancy along characteristics.
- `Papers.arxiv_2503_23129.travelTimeLeft`, `Papers.arxiv_2503_23129.travelTimeRight`,
  `Papers.arxiv_2503_23129.deltaACompliance`, `Papers.arxiv_2503_23129.deltaBCompliance`,
  `Papers.arxiv_2503_23129.analyticVelCompliance`,
  `Papers.arxiv_2503_23129.analyticStressCompliance`,
  `Papers.arxiv_2503_23129.compliance_characteristic_derivation`,
  `Papers.arxiv_2503_23129.compliance_ode`, `Papers.arxiv_2503_23129.pureComplianceDissipTrace`,
  `Papers.arxiv_2503_23129.compliance_pureDissip_trace_eq`,
  `Papers.arxiv_2503_23129.analyticCompliance_isWaveField_and_jump`:
  analytical scattered fields, PDE derivation, ODE, and exact verification for `ℳ = 𝒬_M = 0`.
- `Papers.arxiv_2503_23129.deltaAInertia`, `Papers.arxiv_2503_23129.deltaBInertia`,
  `Papers.arxiv_2503_23129.analyticVelInertia`,
  `Papers.arxiv_2503_23129.analyticStressInertia`,
  `Papers.arxiv_2503_23129.inertia_characteristic_derivation`,
  `Papers.arxiv_2503_23129.inertia_ode`, `Papers.arxiv_2503_23129.pureInertiaDissipTrace`,
  `Papers.arxiv_2503_23129.inertia_pureDissip_trace_eq`,
  `Papers.arxiv_2503_23129.analyticInertia_isWaveField_and_jump`:
  reciprocal scattered fields, PDE derivation, ODE, and exact verification for `𝒞 = 𝒬_C = 0`.
- `Papers.arxiv_2503_23129.pureComplianceDissip_mem_uIcc_static_extremes`,
  `Papers.arxiv_2503_23129.pureInertiaDissip_mem_uIcc_static_extremes`:
  pointwise static-extreme envelope bounds for pure `𝒬_C` and pure `𝒬_M` dissipation.

## Source correspondence

- `crmeca-V2_clean.tex`, Section 2.3 (`Proposition 3`, lines 375–378) and Appendix B
  (Eqs. (B.1)–(B.12), lines 1100–1260).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2503_23129

open Filter Topology Set

/-! ### Riemann invariants and method of characteristics -/

/-- Right-going Riemann invariant `J^R(x, t) = (1/2) (v(x, t) - σ(x, t) / (ρ c))`. -/
noncomputable def riemannRight (ρ c : ℝ) (v σ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (v x t - σ x t / (ρ * c))

/-- Left-going Riemann invariant `J^L(x, t) = (1/2) (v(x, t) + σ(x, t) / (ρ c))`. -/
noncomputable def riemannLeft (ρ c : ℝ) (v σ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (v x t + σ x t / (ρ * c))

@[simp] theorem riemannRight_apply (ρ c : ℝ) (v σ : ℝ → ℝ → ℝ) (x t : ℝ) :
    riemannRight ρ c v σ x t = (1 / 2 : ℝ) * (v x t - σ x t / (ρ * c)) := by rfl

@[simp] theorem riemannLeft_apply (ρ c : ℝ) (v σ : ℝ → ℝ → ℝ) (x t : ℝ) :
    riemannLeft ρ c v σ x t = (1 / 2 : ℝ) * (v x t + σ x t / (ρ * c)) := by rfl

/-- Reconstruction of velocity from Riemann invariants: `v(x, t) = J^R(x, t) + J^L(x, t)`. -/
theorem vel_eq_riemannRight_add_riemannLeft (ρ c : ℝ) (v σ : ℝ → ℝ → ℝ) (x t : ℝ) :
    v x t = riemannRight ρ c v σ x t + riemannLeft ρ c v σ x t := by
  simp only [riemannRight_apply, riemannLeft_apply]; ring

/-- Reconstruction of stress from Riemann invariants:
`σ(x, t) = -ρ c J^R(x, t) + ρ c J^L(x, t)` for `ρ ≠ 0` and `c ≠ 0`. -/
theorem stress_eq_riemannLeft_sub_riemannRight {ρ c : ℝ} (hρ : ρ ≠ 0) (hc : c ≠ 0)
    (v σ : ℝ → ℝ → ℝ) (x t : ℝ) :
    σ x t = -(ρ * c) * riemannRight ρ c v σ x t + (ρ * c) * riemannLeft ρ c v σ x t := by
  simp only [riemannRight_apply, riemannLeft_apply]; field_simp [hρ, hc]; ring

private theorem hasDerivAt_pair {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (f s, g s)) (f', g') t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have heq : (ContinuousLinearMap.toSpanSingleton ℝ f').prod
      (ContinuousLinearMap.toSpanSingleton ℝ g') =
      ContinuousLinearMap.toSpanSingleton ℝ (f', g') := by ext <;> simp
  rw [← heq]; exact hf.hasFDerivAt.prodMk hg.hasFDerivAt

private theorem hasDerivAt_linear (a b t : ℝ) : HasDerivAt (fun s : ℝ ↦ a + b * s) b t := by
  have hfn : (fun s : ℝ ↦ b * s + a) = fun s : ℝ ↦ a + b * s := by ext s; ring
  simpa [hfn] using ((hasDerivAt_id t).const_mul b).add_const a

private theorem hasDerivAt_uncurry_along_line {f : ℝ → ℝ → ℝ} {x₀ slope t : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x₀ + slope * t, t)) :
    HasDerivAt (fun s ↦ f (x₀ + slope * s) s)
      (slope * deriv (fun y ↦ f y t) (x₀ + slope * t) +
        deriv (fun s ↦ f (x₀ + slope * t) s) t) t := by
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt_of_eq t
    (hasDerivAt_pair (hasDerivAt_linear x₀ slope t) (hasDerivAt_id t)) rfl
  have hfst := hf.hasFDerivAt.comp_hasDerivAt_of_eq (x₀ + slope * t)
    (hasDerivAt_pair (hasDerivAt_id _) (hasDerivAt_const _ t)) rfl
  have hsnd := hf.hasFDerivAt.comp_hasDerivAt_of_eq t
    (hasDerivAt_pair (hasDerivAt_const t _) (hasDerivAt_id t)) rfl
  have hvec : (slope, (1 : ℝ)) = slope • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hlin : fderiv ℝ (Function.uncurry f) (x₀ + slope * t, t) (slope, (1 : ℝ)) =
      slope * deriv (fun y ↦ f y t) (x₀ + slope * t) +
        deriv (fun s ↦ f (x₀ + slope * t) s) t := by
    rw [hvec, map_add, map_smul, smul_eq_mul, ← hfst.deriv, ← hsnd.deriv]; rfl
  rwa [hlin] at hcomp

private theorem const_on_Icc_of_hasDerivAt_zero {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn g (Icc a b)) (hzero : ∀ s ∈ Ioo a b, HasDerivAt g 0 s) :
    g b = g a := by
  rcases hab.eq_or_lt with rfl | hlt; · rfl
  have hconst : ∀ s ∈ Ioo a b, g s = g ((a + b) / 2) := fun s hs ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ (hzero u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hzero u hu).deriv) hs ⟨by linarith, by linarith⟩
  have : NeBot (𝓝[>] a) := nhdsGT_neBot_of_exists_gt ⟨b, hlt⟩
  have : NeBot (𝓝[<] b) := nhdsLT_neBot_of_exists_lt ⟨a, hlt⟩
  have hlim_a : Tendsto g (𝓝[>] a) (𝓝 (g a)) := (hcont a (left_mem_Icc.mpr hab)).mono_left
    ((nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT hlt)).trans (nhdsWithin_mono a Ioo_subset_Icc_self))
  have hlim_b : Tendsto g (𝓝[<] b) (𝓝 (g b)) := (hcont b (right_mem_Icc.mpr hab)).mono_left
    ((nhdsWithin_le_iff.mpr (Ioo_mem_nhdsLT hlt)).trans (nhdsWithin_mono b Ioo_subset_Icc_self))
  have hca : Tendsto g (𝓝[>] a) (𝓝 (g ((a + b) / 2))) := tendsto_const_nhds.congr' <| by
    filter_upwards [Ioo_mem_nhdsGT hlt] with s hs; exact (hconst s hs).symm
  have hcb : Tendsto g (𝓝[<] b) (𝓝 (g ((a + b) / 2))) := tendsto_const_nhds.congr' <| by
    filter_upwards [Ioo_mem_nhdsLT hlt] with s hs; exact (hconst s hs).symm
  exact (tendsto_nhds_unique hlim_b hcb).trans (tendsto_nhds_unique hlim_a hca).symm

/-- Zero time derivative of `J^R` along the right characteristic `s ↦ xInit + c s` in a
source-free constant-parameter region. -/
theorem hasDerivAt_riemannRight_along_char {M : ElasticMedium} {x₀ ρ c xInit t : ℝ}
    {Tset : Set ℝ} {v σ : ℝ → ℝ → ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (hwave : IsWaveFieldOffOn M x₀ Tset (fun _ _ ↦ 0) v σ)
    (hx : xInit + c * t ≠ x₀) (ht : t ∈ Tset)
    (hMρ : M.density (xInit + c * t) = ρ) (hME : M.youngModulus (xInit + c * t) = ρ * c ^ 2)
    (hv : DifferentiableAt ℝ (Function.uncurry v) (xInit + c * t, t))
    (hσ : DifferentiableAt ℝ (Function.uncurry σ) (xInit + c * t, t)) :
    HasDerivAt (fun s ↦ riemannRight ρ c v σ (xInit + c * s) s) 0 t := by
  obtain ⟨_, _, _, _, hmom, hhooke⟩ :=
    (isWaveFieldOffOn_def M x₀ Tset (fun _ _ ↦ 0) v σ ▸ hwave) (xInit + c * t) hx t ht
  rw [hMρ, add_zero] at hmom; rw [hME] at hhooke
  have hcomb := ((hasDerivAt_uncurry_along_line hv).sub
    ((hasDerivAt_uncurry_along_line hσ).div_const (ρ * c))).const_mul (1 / 2 : ℝ)
  have hzero : (1 / 2 : ℝ) * ((c * deriv (fun y ↦ v y t) (xInit + c * t) +
      deriv (fun s ↦ v (xInit + c * t) s) t) - (c * deriv (fun y ↦ σ y t) (xInit + c * t) +
        deriv (fun s ↦ σ (xInit + c * t) s) t) / (ρ * c)) = 0 := by
    rw [hhooke, ← hmom]; field_simp [hρ.ne', hc.ne']; ring
  rw [hzero] at hcomb; exact hcomb.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

/-- Zero time derivative of `J^L` along the left characteristic `s ↦ xInit - c s` in a
source-free constant-parameter region. -/
theorem hasDerivAt_riemannLeft_along_char {M : ElasticMedium} {x₀ ρ c xInit t : ℝ}
    {Tset : Set ℝ} {v σ : ℝ → ℝ → ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (hwave : IsWaveFieldOffOn M x₀ Tset (fun _ _ ↦ 0) v σ)
    (hx : xInit - c * t ≠ x₀) (ht : t ∈ Tset)
    (hMρ : M.density (xInit - c * t) = ρ) (hME : M.youngModulus (xInit - c * t) = ρ * c ^ 2)
    (hv : DifferentiableAt ℝ (Function.uncurry v) (xInit - c * t, t))
    (hσ : DifferentiableAt ℝ (Function.uncurry σ) (xInit - c * t, t)) :
    HasDerivAt (fun s ↦ riemannLeft ρ c v σ (xInit - c * s) s) 0 t := by
  have heq : xInit + (-c) * t = xInit - c * t := by ring
  obtain ⟨_, _, _, _, hmom, hhooke⟩ :=
    (isWaveFieldOffOn_def M x₀ Tset (fun _ _ ↦ 0) v σ ▸ hwave) (xInit - c * t) hx t ht
  rw [hMρ, add_zero] at hmom; rw [hME] at hhooke
  have hcomb := ((hasDerivAt_uncurry_along_line (f := v) (slope := -c) (x₀ := xInit)
    (by rwa [heq])).add ((hasDerivAt_uncurry_along_line (f := σ) (slope := -c) (x₀ := xInit)
    (by rwa [heq])).div_const (ρ * c))).const_mul (1 / 2 : ℝ)
  have hzero : (1 / 2 : ℝ) * ((-c * deriv (fun y ↦ v y t) (xInit + -c * t) +
      deriv (fun s ↦ v (xInit + -c * t) s) t) + (-c * deriv (fun y ↦ σ y t) (xInit + -c * t) +
        deriv (fun s ↦ σ (xInit + -c * t) s) t) / (ρ * c)) = 0 := by
    rw [heq, hhooke, ← hmom]; field_simp [hρ.ne', hc.ne']; ring
  rw [hzero] at hcomb
  exact hcomb.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    simp only [riemannLeft_apply, Pi.add_apply]; ring_nf)

/-- Constancy of `J^R` along a right characteristic segment `[a, b]` staying inside a
constant-parameter region off `x₀`. -/
theorem riemannRight_const_along_segment {M : ElasticMedium} {x₀ ρ c xInit a b : ℝ}
    {v σ : ℝ → ℝ → ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hab : a ≤ b)
    (hwave : IsWaveFieldOffOn M x₀ (Ioo a b) (fun _ _ ↦ 0) v σ)
    (hcont : ContinuousOn (fun s ↦ riemannRight ρ c v σ (xInit + c * s) s) (Icc a b))
    (hreg : ∀ s ∈ Ioo a b, xInit + c * s ≠ x₀ ∧ M.density (xInit + c * s) = ρ ∧
      M.youngModulus (xInit + c * s) = ρ * c ^ 2 ∧
      DifferentiableAt ℝ (Function.uncurry v) (xInit + c * s, s) ∧
      DifferentiableAt ℝ (Function.uncurry σ) (xInit + c * s, s)) :
    riemannRight ρ c v σ (xInit + c * b) b = riemannRight ρ c v σ (xInit + c * a) a :=
  const_on_Icc_of_hasDerivAt_zero hab hcont fun s hs ↦ by
    obtain ⟨hx, hMρ, hME, hv, hσ⟩ := hreg s hs
    exact hasDerivAt_riemannRight_along_char hρ hc hwave hx hs hMρ hME hv hσ

/-- Constancy of `J^L` along a left characteristic segment `[a, b]` staying inside a
constant-parameter region off `x₀`. -/
theorem riemannLeft_const_along_segment {M : ElasticMedium} {x₀ ρ c xInit a b : ℝ}
    {v σ : ℝ → ℝ → ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hab : a ≤ b)
    (hwave : IsWaveFieldOffOn M x₀ (Ioo a b) (fun _ _ ↦ 0) v σ)
    (hcont : ContinuousOn (fun s ↦ riemannLeft ρ c v σ (xInit - c * s) s) (Icc a b))
    (hreg : ∀ s ∈ Ioo a b, xInit - c * s ≠ x₀ ∧ M.density (xInit - c * s) = ρ ∧
      M.youngModulus (xInit - c * s) = ρ * c ^ 2 ∧
      DifferentiableAt ℝ (Function.uncurry v) (xInit - c * s, s) ∧
      DifferentiableAt ℝ (Function.uncurry σ) (xInit - c * s, s)) :
    riemannLeft ρ c v σ (xInit - c * b) b = riemannLeft ρ c v σ (xInit - c * a) a :=
  const_on_Icc_of_hasDerivAt_zero hab hcont fun s hs ↦ by
    obtain ⟨hx, hMρ, hME, hv, hσ⟩ := hreg s hs
    exact hasDerivAt_riemannLeft_along_char hρ hc hwave hx hs hMρ hME hv hσ

/-! ### Travel times, initial invariants, and piecewise characteristic helpers -/

/-- Characteristic arrival time `t_A(x, t) = t - (x₀ - x) / c₀` on `x < x₀`. -/
noncomputable def travelTimeLeft (x₀ c₀ x t : ℝ) : ℝ := t - (x₀ - x) / c₀

/-- Characteristic arrival time `t_B(x, t) = t - (x - x₀) / c₁` on `x > x₀`. -/
noncomputable def travelTimeRight (x₀ c₁ x t : ℝ) : ℝ := t - (x - x₀) / c₁

@[simp] theorem travelTimeLeft_apply (x₀ c₀ x t : ℝ) :
    travelTimeLeft x₀ c₀ x t = t - (x₀ - x) / c₀ := by rfl

@[simp] theorem travelTimeRight_apply (x₀ c₁ x t : ℝ) :
    travelTimeRight x₀ c₁ x t = t - (x - x₀) / c₁ := by rfl

/-- Initial right-going Riemann invariant `J_0^R(y, 0) = (1/2) (vInit(y) - σInit(y) / (ρ₀ c₀))`. -/
noncomputable def initRiemannRight (ρ₀ c₀ : ℝ) (vInit σInit : ℝ → ℝ) (y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (vInit y - σInit y / (ρ₀ * c₀))

/-- Initial left-going Riemann invariant `J_0^L(y, 0) = (1/2) (vInit(y) + σInit(y) / (ρ₀ c₀))`. -/
noncomputable def initRiemannLeft (ρ₀ c₀ : ℝ) (vInit σInit : ℝ → ℝ) (y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (vInit y + σInit y / (ρ₀ * c₀))

@[simp] theorem initRiemannRight_apply (ρ₀ c₀ : ℝ) (vInit σInit : ℝ → ℝ) (y : ℝ) :
    initRiemannRight ρ₀ c₀ vInit σInit y = (1 / 2 : ℝ) * (vInit y - σInit y / (ρ₀ * c₀)) := by rfl

@[simp] theorem initRiemannLeft_apply (ρ₀ c₀ : ℝ) (vInit σInit : ℝ → ℝ) (y : ℝ) :
    initRiemannLeft ρ₀ c₀ vInit σInit y = (1 / 2 : ℝ) * (vInit y + σInit y / (ρ₀ * c₀)) := by rfl

private theorem char_const_halfline {x₀ ρ₀ c₀ ρ₁ c₁ ρ c sgn xInit a b : ℝ}
    {v σ : ℝ → ℝ → ℝ} {extV extσ : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁) (hρ : 0 < ρ) (hc : 0 < c)
    (hab : a ≤ b) (hsgn : sgn = 1 ∨ sgn = -1)
    (hwave : IsWaveFieldOffOn (piecewiseConstantMedium x₀ ρ₀ c₀ ρ₁ c₁ hρ₀ hc₀ hρ₁ hc₁)
      x₀ (Ioi 0) (fun _ _ ↦ 0) v σ)
    (hdiff : ∀ x ≠ x₀, ∀ t > 0, DifferentiableAt ℝ (Function.uncurry v) (x, t) ∧
      DifferentiableAt ℝ (Function.uncurry σ) (x, t))
    (hcv : ContinuousOn extV S) (hcσ : ContinuousOn extσ S)
    (hmap : MapsTo (fun s ↦ (xInit + sgn * c * s, s)) (Icc a b) S)
    (hint : ∀ s ∈ Ioo a b, 0 < s ∧ xInit + sgn * c * s ≠ x₀ ∧
      (piecewiseConstantMedium x₀ ρ₀ c₀ ρ₁ c₁ hρ₀ hc₀ hρ₁ hc₁).density (xInit + sgn * c * s) = ρ ∧
      (piecewiseConstantMedium x₀ ρ₀ c₀ ρ₁ c₁ hρ₀ hc₀ hρ₁ hc₁).youngModulus (xInit + sgn * c * s) =
        ρ * c ^ 2 ∧
      extV (xInit + sgn * c * s, s) = v (xInit + sgn * c * s) s ∧
      extσ (xInit + sgn * c * s, s) = σ (xInit + sgn * c * s) s) :
    (1 / 2 : ℝ) * (extV (xInit + sgn * c * b, b) - sgn * extσ (xInit + sgn * c * b, b) / (ρ * c)) =
    (1 / 2 : ℝ) * (extV (xInit + sgn * c * a, a) - sgn * extσ (xInit + sgn * c * a, a) / (ρ * c))
    := by
  have hline : Continuous (fun s : ℝ ↦ (xInit + sgn * c * s, s)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_id
  refine const_on_Icc_of_hasDerivAt_zero
    (g := fun s ↦ (1 / 2 : ℝ) *
      (extV (xInit + sgn * c * s, s) - sgn * extσ (xInit + sgn * c * s, s) / (ρ * c))) hab
    (continuousOn_const.mul ((hcv.comp hline.continuousOn hmap).sub
      ((continuousOn_const.mul (hcσ.comp hline.continuousOn hmap)).div_const _))) fun s hs ↦ ?_
  obtain ⟨hs0, hne, hMρ, hME, _, _⟩ := hint s hs
  rcases hsgn with rfl | rfl
  · refine (hasDerivAt_riemannRight_along_char hρ hc hwave (by simpa using hne) hs0
      (by simpa using hMρ) (by simpa using hME) (hdiff _ (by simpa using hne) s hs0).1
      (hdiff _ (by simpa using hne) s hs0).2).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    obtain ⟨_, _, _, _, hvE, hσE⟩ := hint u hu
    simp only [one_mul] at hvE hσE
    simp only [riemannRight_apply, one_mul, hvE, hσE]
  · have hsub : ∀ u, xInit + -1 * c * u = xInit - c * u := fun u ↦ by ring
    refine (hasDerivAt_riemannLeft_along_char hρ hc hwave (by rwa [← hsub]) hs0
      (by rwa [← hsub]) (by rwa [← hsub]) (hdiff _ (by rwa [← hsub]) s hs0).1
      (hdiff _ (by rwa [← hsub]) s hs0).2).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    obtain ⟨_, _, _, _, hvE, hσE⟩ := hint u hu
    rw [hsub u] at hvE hσE
    rw [hsub u, hvE, hσE, riemannLeft_apply]; ring

private theorem ite_true_eq {α : Type*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a :=
  ite_eq_left_iff.mpr fun h ↦ absurd hp h

private theorem ite_false_eq {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hp

private theorem sideLimit_of_continuousOn {x₀ s : ℝ} {f : ℝ → ℝ → ℝ} (hs : 0 ≤ s)
    (hL : ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 < x₀ then f p.1 p.2 else
      leftLimit (fun y ↦ f y p.2) x₀) (Iic x₀ ×ˢ Ici 0)) :
    Tendsto (fun y ↦ f y s) (𝓝[<] x₀) (𝓝 (leftLimit (fun y ↦ f y s) x₀)) := by
  have hmap : Tendsto (fun y : ℝ ↦ (y, s)) (𝓝[<] x₀) (𝓝[Iic x₀ ×ˢ Ici 0] (x₀, s)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with y hy; exact ⟨hy.le, hs⟩⟩
  have ht := (hL (x₀, s) ⟨le_rfl, hs⟩).tendsto.comp hmap
  simp only [lt_irrefl, ↓reduceIte] at ht
  exact ht.congr' (by
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < x₀); exact ite_true_eq hy _ _)

private theorem rightLimit_of_continuousOn {x₀ s : ℝ} {f : ℝ → ℝ → ℝ} (hs : 0 ≤ s)
    (hR : ContinuousOn (fun p : ℝ × ℝ ↦ if x₀ < p.1 then f p.1 p.2 else
      rightLimit (fun y ↦ f y p.2) x₀) (Ici x₀ ×ˢ Ici 0)) :
    Tendsto (fun y ↦ f y s) (𝓝[>] x₀) (𝓝 (rightLimit (fun y ↦ f y s) x₀)) := by
  have hmap : Tendsto (fun y : ℝ ↦ (y, s)) (𝓝[>] x₀) (𝓝[Ici x₀ ×ˢ Ici 0] (x₀, s)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with y hy; exact ⟨hy.le, hs⟩⟩
  have ht := (hR (x₀, s) ⟨le_rfl, hs⟩).tendsto.comp hmap
  simp only [lt_irrefl, ↓reduceIte] at ht
  exact ht.congr' (by
    filter_upwards [self_mem_nhdsWithin] with y (hy : x₀ < y); exact ite_true_eq hy _ _)

private theorem piecewise_char_transport
    {x₀ ρ₀ c₀ ρ₁ c₁ : ℝ} {v σ : ℝ → ℝ → ℝ} {vInit σInit : ℝ → ℝ}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁)
    (hwave : IsWaveFieldOffOn (piecewiseConstantMedium x₀ ρ₀ c₀ ρ₁ c₁ hρ₀ hc₀ hρ₁ hc₁)
      x₀ (Ioi 0) (fun _ _ ↦ 0) v σ)
    (hdiff : ∀ x ≠ x₀, ∀ t > 0, DifferentiableAt ℝ (Function.uncurry v) (x, t) ∧
      DifferentiableAt ℝ (Function.uncurry σ) (x, t))
    (hLv : ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 < x₀ then v p.1 p.2 else
      leftLimit (fun y ↦ v y p.2) x₀) (Iic x₀ ×ˢ Ici 0))
    (hLσ : ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 < x₀ then σ p.1 p.2 else
      leftLimit (fun y ↦ σ y p.2) x₀) (Iic x₀ ×ˢ Ici 0))
    (hRv : ContinuousOn (fun p : ℝ × ℝ ↦ if x₀ < p.1 then v p.1 p.2 else
      rightLimit (fun y ↦ v y p.2) x₀) (Ici x₀ ×ˢ Ici 0))
    (hRσ : ContinuousOn (fun p : ℝ × ℝ ↦ if x₀ < p.1 then σ p.1 p.2 else
      rightLimit (fun y ↦ σ y p.2) x₀) (Ici x₀ ×ˢ Ici 0))
    (hinitL : ∀ x < x₀, v x 0 = vInit x ∧ σ x 0 = σInit x)
    (hinitR : ∀ x > x₀, v x 0 = 0 ∧ σ x 0 = 0)
    (hvC : Continuous vInit) (hσC : Continuous σInit) :
    (∀ s ≥ 0, (1 / 2 : ℝ) * (rightLimit (fun y ↦ v y s) x₀ +
      rightLimit (fun y ↦ σ y s) x₀ / (ρ₁ * c₁)) = 0) ∧
    (∀ s ≥ 0, (1 / 2 : ℝ) * (leftLimit (fun y ↦ v y s) x₀ -
      leftLimit (fun y ↦ σ y s) x₀ / (ρ₀ * c₀)) =
      initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * s)) ∧
    (∀ x < x₀, ∀ t ≥ 0, riemannRight ρ₀ c₀ v σ x t =
      initRiemannRight ρ₀ c₀ vInit σInit (x - c₀ * t)) ∧
    (∀ x < x₀, ∀ t ≥ 0, riemannLeft ρ₀ c₀ v σ x t =
      if 0 ≤ travelTimeLeft x₀ c₀ x t then
        (1 / 2 : ℝ) * (leftLimit (fun y ↦ v y (travelTimeLeft x₀ c₀ x t)) x₀ +
          leftLimit (fun y ↦ σ y (travelTimeLeft x₀ c₀ x t)) x₀ / (ρ₀ * c₀))
      else initRiemannLeft ρ₀ c₀ vInit σInit (x + c₀ * t)) ∧
    (∀ x > x₀, ∀ t ≥ 0, riemannLeft ρ₁ c₁ v σ x t = 0) ∧
    (∀ x > x₀, ∀ t ≥ 0, riemannRight ρ₁ c₁ v σ x t =
      if 0 ≤ travelTimeRight x₀ c₁ x t then
        (1 / 2 : ℝ) * (rightLimit (fun y ↦ v y (travelTimeRight x₀ c₁ x t)) x₀ -
          rightLimit (fun y ↦ σ y (travelTimeRight x₀ c₁ x t)) x₀ / (ρ₁ * c₁))
      else 0) ∧
    rightLimit (fun y ↦ v y 0) x₀ = 0 ∧ rightLimit (fun y ↦ σ y 0) x₀ = 0 := by
  have hJR0 : ∀ x < x₀, ∀ t ≥ 0,
      riemannRight ρ₀ c₀ v σ x t = initRiemannRight ρ₀ c₀ vInit σInit (x - c₀ * t) := by
    intro x hx t ht
    have h := char_const_halfline (xInit := x - c₀ * t) (sgn := 1) hρ₀ hc₀ hρ₁ hc₁ hρ₀ hc₀ ht
      (Or.inl rfl) hwave hdiff hLv hLσ
      (fun s hs ↦ ⟨show x - c₀ * t + 1 * c₀ * s ≤ x₀ by
        linarith [hx, mul_le_mul_of_nonneg_left hs.2 hc₀.le], hs.1⟩)
      fun s hs ↦ by
        have hlt : x - c₀ * t + 1 * c₀ * s < x₀ := by linarith [hx, mul_lt_mul_of_pos_left hs.2 hc₀]
        exact ⟨hs.1, hlt.ne, piecewiseConstantMedium_density_of_lt _ _ _ _ hlt,
          piecewiseConstantMedium_youngModulus_of_lt _ _ _ _ hlt,
          ite_true_eq hlt _ _, ite_true_eq hlt _ _⟩
    have hlt0 : x - c₀ * t < x₀ := by linarith [hx, mul_nonneg hc₀.le ht]
    simp only [one_mul, sub_add_cancel, mul_zero, add_zero, hx, hlt0, ↓reduceIte,
      (hinitL _ hlt0).1, (hinitL _ hlt0).2] at h; exact h
  have hJL1 : ∀ x > x₀, ∀ t ≥ 0, riemannLeft ρ₁ c₁ v σ x t = 0 := by
    intro x hx t ht
    have h := char_const_halfline (xInit := x + c₁ * t) (sgn := -1) hρ₀ hc₀ hρ₁ hc₁ hρ₁ hc₁ ht
      (Or.inr rfl) hwave hdiff hRv hRσ
      (fun s hs ↦ ⟨show x₀ ≤ x + c₁ * t + -1 * c₁ * s by
        linarith [hx, mul_le_mul_of_nonneg_left hs.2 hc₁.le], hs.1⟩)
      fun s hs ↦ by
        have hgt' : x₀ < x + c₁ * t + -1 * c₁ * s := by
          linarith [hx, mul_lt_mul_of_pos_left hs.2 hc₁]
        exact ⟨hs.1, hgt'.ne', piecewiseConstantMedium_density_of_ge _ _ _ _ hgt'.le,
          piecewiseConstantMedium_youngModulus_of_ge _ _ _ _ hgt'.le,
          ite_true_eq hgt' _ _, ite_true_eq hgt' _ _⟩
    have hgt0 : x₀ < x + c₁ * t := by linarith [hx, mul_nonneg hc₁.le ht]
    rw [show x + c₁ * t + -1 * c₁ * t = x by ring,
      show x + c₁ * t + -1 * c₁ * 0 = x + c₁ * t by ring] at h
    rw [ite_true_eq hx, ite_true_eq hx, ite_true_eq hgt0, ite_true_eq hgt0,
      (hinitR _ hgt0).1, (hinitR _ hgt0).2] at h
    rw [riemannLeft_apply]; linear_combination h
  have hJL1_tr : ∀ s ≥ 0, (1 / 2 : ℝ) * (rightLimit (fun y ↦ v y s) x₀ +
      rightLimit (fun y ↦ σ y s) x₀ / (ρ₁ * c₁)) = 0 := fun s hs ↦
    tendsto_nhds_unique (((rightLimit_of_continuousOn hs hRv).add
      ((rightLimit_of_continuousOn hs hRσ).div_const _)).const_mul (1 / 2 : ℝ))
      (tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with y hy
                                     exact (hJL1 y hy s hs).symm))
  have hJR0_tr : ∀ s ≥ 0, (1 / 2 : ℝ) * (leftLimit (fun y ↦ v y s) x₀ -
      leftLimit (fun y ↦ σ y s) x₀ / (ρ₀ * c₀)) =
      initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * s) := fun s hs ↦ by
    have hC : Continuous (fun y ↦ initRiemannRight ρ₀ c₀ vInit σInit (y - c₀ * s)) :=
      continuous_const.mul ((hvC.comp (continuous_id.sub continuous_const)).sub
        ((hσC.comp (continuous_id.sub continuous_const)).div_const _))
    exact tendsto_nhds_unique (((sideLimit_of_continuousOn hs hLv).sub
      ((sideLimit_of_continuousOn hs hLσ).div_const _)).const_mul (1 / 2 : ℝ))
      ((hC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy; exact (hJR0 y hy s hs).symm))
  have hJL0 : ∀ x < x₀, ∀ t ≥ 0, riemannLeft ρ₀ c₀ v σ x t =
      if 0 ≤ travelTimeLeft x₀ c₀ x t then
        (1 / 2 : ℝ) * (leftLimit (fun y ↦ v y (travelTimeLeft x₀ c₀ x t)) x₀ +
          leftLimit (fun y ↦ σ y (travelTimeLeft x₀ c₀ x t)) x₀ / (ρ₀ * c₀))
      else initRiemannLeft ρ₀ c₀ vInit σInit (x + c₀ * t) := by
    intro x hx t ht
    set tA := travelTimeLeft x₀ c₀ x t; set a := max 0 tA
    have ha_le : a ≤ t := max_le ht (by
      simp only [tA, travelTimeLeft_apply]; linarith [div_pos (sub_pos.mpr hx) hc₀])
    have hxc : x + c₀ * t = x₀ + c₀ * tA := by
      simp only [tA, travelTimeLeft_apply]; field_simp [hc₀.ne']; ring
    have h := char_const_halfline (xInit := x + c₀ * t) (sgn := -1) hρ₀ hc₀ hρ₁ hc₁ hρ₀ hc₀ ha_le
      (Or.inr rfl) hwave hdiff hLv hLσ
      (fun s hs ↦ ⟨show x + c₀ * t + -1 * c₀ * s ≤ x₀ by
        linarith [hxc, mul_le_mul_of_nonneg_left ((le_max_right 0 tA).trans hs.1) hc₀.le],
        le_trans (le_max_left 0 tA) hs.1⟩) fun s hs ↦ by
        have hs0 : 0 < s := lt_of_le_of_lt (le_max_left 0 tA) hs.1
        have hlt : x + c₀ * t + -1 * c₀ * s < x₀ := by
          linarith [hxc, mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_max_right 0 tA) hs.1) hc₀]
        exact ⟨hs0, hlt.ne, piecewiseConstantMedium_density_of_lt _ _ _ _ hlt,
          piecewiseConstantMedium_youngModulus_of_lt _ _ _ _ hlt,
          ite_true_eq hlt _ _, ite_true_eq hlt _ _⟩
    rw [show x + c₀ * t + -1 * c₀ * t = x by ring, ite_true_eq hx, ite_true_eq hx] at h
    rw [riemannLeft_apply]; split_ifs with h0
    · have ha : a = tA := max_eq_right h0
      have h2 : x + c₀ * t + -1 * c₀ * a = x₀ := by linarith [hxc, congrArg (c₀ * ·) ha]
      rw [h2, ite_false_eq (lt_irrefl x₀), ite_false_eq (lt_irrefl x₀), ha] at h
      linear_combination h
    · have ha : a = 0 := max_eq_left (not_le.mp h0).le
      have hlt : x + c₀ * t < x₀ := by
        linarith [hxc, mul_neg_of_pos_of_neg hc₀ (not_le.mp h0)]
      have h2 : x + c₀ * t + -1 * c₀ * a = x + c₀ * t := by rw [ha]; ring
      rw [h2, ite_true_eq hlt, ite_true_eq hlt, ha] at h; dsimp only at h
      rw [(hinitL _ hlt).1, (hinitL _ hlt).2] at h
      rw [initRiemannLeft_apply]; linear_combination h
  have hJR1 : ∀ x > x₀, ∀ t ≥ 0, riemannRight ρ₁ c₁ v σ x t =
      if 0 ≤ travelTimeRight x₀ c₁ x t then
        (1 / 2 : ℝ) * (rightLimit (fun y ↦ v y (travelTimeRight x₀ c₁ x t)) x₀ -
          rightLimit (fun y ↦ σ y (travelTimeRight x₀ c₁ x t)) x₀ / (ρ₁ * c₁))
      else 0 := by
    intro x hx t ht
    set tB := travelTimeRight x₀ c₁ x t; set a := max 0 tB
    have ha_le : a ≤ t := max_le ht (by
      simp only [tB, travelTimeRight_apply]; linarith [div_pos (sub_pos.mpr hx) hc₁])
    have hxc : x - c₁ * t = x₀ - c₁ * tB := by
      simp only [tB, travelTimeRight_apply]; field_simp [hc₁.ne']; ring
    have h := char_const_halfline (xInit := x - c₁ * t) (sgn := 1) hρ₀ hc₀ hρ₁ hc₁ hρ₁ hc₁ ha_le
      (Or.inl rfl) hwave hdiff hRv hRσ
      (fun s hs ↦ ⟨show x₀ ≤ x - c₁ * t + 1 * c₁ * s by
        linarith [hxc, mul_le_mul_of_nonneg_left ((le_max_right 0 tB).trans hs.1) hc₁.le],
        le_trans (le_max_left 0 tB) hs.1⟩) fun s hs ↦ by
        have hs0 : 0 < s := lt_of_le_of_lt (le_max_left 0 tB) hs.1
        have hgt : x₀ < x - c₁ * t + 1 * c₁ * s := by
          linarith [hxc, mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_max_right 0 tB) hs.1) hc₁]
        exact ⟨hs0, hgt.ne', piecewiseConstantMedium_density_of_ge _ _ _ _ hgt.le,
          piecewiseConstantMedium_youngModulus_of_ge _ _ _ _ hgt.le,
          ite_true_eq hgt _ _, ite_true_eq hgt _ _⟩
    rw [show x - c₁ * t + 1 * c₁ * t = x by ring, ite_true_eq hx, ite_true_eq hx] at h
    rw [riemannRight_apply]; split_ifs with h0
    · have ha : a = tB := max_eq_right h0
      have h2 : x - c₁ * t + 1 * c₁ * a = x₀ := by linarith [hxc, congrArg (c₁ * ·) ha]
      rw [h2, ite_false_eq (lt_irrefl x₀), ite_false_eq (lt_irrefl x₀), ha] at h
      linear_combination h
    · have ha : a = 0 := max_eq_left (not_le.mp h0).le
      have hgt : x₀ < x - c₁ * t := by
        linarith [hxc, mul_neg_of_pos_of_neg hc₁ (not_le.mp h0)]
      have h2 : x - c₁ * t + 1 * c₁ * a = x - c₁ * t := by rw [ha]; ring
      rw [h2, ite_true_eq hgt, ite_true_eq hgt, ha] at h; dsimp only at h
      rw [(hinitR _ hgt).1, (hinitR _ hgt).2] at h
      linear_combination h
  exact ⟨hJL1_tr, hJR0_tr, hJR0, hJL0, hJL1, hJR1,
    tendsto_nhds_unique (rightLimit_of_continuousOn le_rfl hRv) (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with y hy; exact (hinitR y hy).1.symm)),
    tendsto_nhds_unique (rightLimit_of_continuousOn le_rfl hRσ) (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with y hy; exact (hinitR y hy).2.symm))⟩

private theorem trace_zero_on_Icc_of_energy_decay {a c u : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (hu0 : u 0 = 0) (ha_nn : ∀ s, 0 ≤ a s) (hc_pos : ∀ s, 0 < c s)
    (ha_cont : ContinuousOn a (Icc 0 t₀)) (hu_cont : ContinuousOn u (Icc 0 t₀))
    (hode : ∀ s ∈ Ioo 0 t₀, HasDerivAt (fun r ↦ a r * u r) (-(c s * u s)) s) :
    ∀ s ∈ Icc 0 t₀, u s = 0 := by
  let w : ℝ → ℝ := fun r ↦ a r * u r
  have hAnti : AntitoneOn (fun r ↦ w r * w r) (Icc 0 t₀) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t₀)
      ((ha_cont.mul hu_cont).mul (ha_cont.mul hu_cont))
      (fun s hs ↦ by rw [interior_Icc] at hs
                     exact ((hode s hs).mul (hode s hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        have hd : HasDerivAt (fun r ↦ w r * w r) (-(c s * u s) * w s + w s * -(c s * u s)) s :=
          (hode s hs).mul (hode s hs)
        rw [hd.deriv]; simp only [w]
        have : 0 ≤ c s * a s * (u s * u s) :=
          mul_nonneg (mul_nonneg (hc_pos s).le (ha_nn s)) (mul_self_nonneg _)
        linarith)
  have hw0 : ∀ s ∈ Icc 0 t₀, w s = 0 := fun s hs ↦ by
    have hle : w s * w s ≤ w 0 * w 0 := hAnti (left_mem_Icc.mpr ht₀) hs hs.1
    rw [show w 0 = 0 by simp [w, hu0], mul_zero] at hle
    exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg (w s)))
  have hu_ioo : ∀ s ∈ Ioo 0 t₀, u s = 0 := fun s hs ↦ by
    have hz : HasDerivAt w 0 s := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr; exact hw0 r ⟨hr.1.le, hr.2.le⟩)
    exact (mul_eq_zero.mp (neg_eq_zero.mp ((hode s hs).unique hz))).resolve_left (hc_pos s).ne'
  intro s hs
  rcases hs.1.eq_or_lt with rfl | h0s; · exact hu0
  rcases hs.2.eq_or_lt with rfl | hst
  · have : NeBot (𝓝[<] s) := nhdsLT_neBot_of_exists_lt ⟨0, h0s⟩
    exact tendsto_nhds_unique ((hu_cont s (right_mem_Icc.mpr ht₀)).mono_left
      ((nhdsWithin_le_iff.mpr (Ioo_mem_nhdsLT h0s)).trans (nhdsWithin_mono s Ioo_subset_Icc_self)))
      (tendsto_const_nhds.congr' (by
        filter_upwards [Ioo_mem_nhdsLT h0s] with r hr; exact (hu_ioo r hr).symm))
  · exact hu_ioo s ⟨h0s, hst⟩

private theorem piecewise_dAlembert_wave_and_traces
    {x₀ ρ₀ c₀ ρ₁ c₁ : ℝ} {fR0 fL0 fR1 : ℝ → ℝ} {v σ : ℝ → ℝ → ℝ}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁)
    (hfR0 : Differentiable ℝ fR0) (hfL0 : Differentiable ℝ fL0) (hfR1 : Differentiable ℝ fR1)
    (hvL : ∀ x < x₀, ∀ t, v x t = fR0 (x - c₀ * t) + fL0 (x + c₀ * t))
    (hσL : ∀ x < x₀, ∀ t, σ x t = -(ρ₀ * c₀) * fR0 (x - c₀ * t) + (ρ₀ * c₀) * fL0 (x + c₀ * t))
    (hvR : ∀ x > x₀, ∀ t, v x t = fR1 (x - c₁ * t))
    (hσR : ∀ x > x₀, ∀ t, σ x t = -(ρ₁ * c₁) * fR1 (x - c₁ * t)) :
    IsWaveFieldOffOn (piecewiseConstantMedium x₀ ρ₀ c₀ ρ₁ c₁ hρ₀ hc₀ hρ₁ hc₁)
      x₀ (Ioi 0) (fun _ _ ↦ 0) v σ ∧
    ∀ s, Tendsto (fun x ↦ v x s) (𝓝[>] x₀) (𝓝 (fR1 (x₀ - c₁ * s))) ∧
      Tendsto (fun x ↦ v x s) (𝓝[<] x₀) (𝓝 (fR0 (x₀ - c₀ * s) + fL0 (x₀ + c₀ * s))) ∧
      Tendsto (fun x ↦ σ x s) (𝓝[>] x₀) (𝓝 (-(ρ₁ * c₁) * fR1 (x₀ - c₁ * s))) ∧
      Tendsto (fun x ↦ σ x s) (𝓝[<] x₀)
        (𝓝 (-(ρ₀ * c₀) * fR0 (x₀ - c₀ * s) + (ρ₀ * c₀) * fL0 (x₀ + c₀ * s))) := by
  have hd : ∀ (ρ c x t : ℝ) (fR fL : ℝ → ℝ), Differentiable ℝ fR → Differentiable ℝ fL →
      HasDerivAt (fun s ↦ fR (x - c * s) + fL (x + c * s))
        (-c * deriv fR (x - c * t) + c * deriv fL (x + c * t)) t ∧
      HasDerivAt (fun y ↦ fR (y - c * t) + fL (y + c * t))
        (deriv fR (x - c * t) + deriv fL (x + c * t)) x ∧
      HasDerivAt (fun y ↦ -(ρ * c) * fR (y - c * t) + (ρ * c) * fL (y + c * t))
        (-(ρ * c) * deriv fR (x - c * t) + (ρ * c) * deriv fL (x + c * t)) x ∧
      HasDerivAt (fun s ↦ -(ρ * c) * fR (x - c * s) + (ρ * c) * fL (x + c * s))
        (-(ρ * c) * (-c * deriv fR (x - c * t)) + (ρ * c) * (c * deriv fL (x + c * t))) t := by
    intro ρ c x t fR fL hR hL
    have h1 : HasDerivAt (fun y ↦ fR (y - c * t)) (deriv fR (x - c * t)) x := by
      simpa [Function.comp_def] using (hR _).hasDerivAt.comp x ((hasDerivAt_id x).sub_const _)
    have h2 : HasDerivAt (fun y ↦ fL (y + c * t)) (deriv fL (x + c * t)) x := by
      simpa [Function.comp_def] using (hL _).hasDerivAt.comp x ((hasDerivAt_id x).add_const _)
    have h3 : HasDerivAt (fun s ↦ fR (x - c * s)) (-c * deriv fR (x - c * t)) t := by
      simpa [Function.comp_def, mul_comm, sub_eq_add_neg, neg_mul] using
        (hR _).hasDerivAt.comp t (hasDerivAt_linear x (-c) t)
    have h4 : HasDerivAt (fun s ↦ fL (x + c * s)) (c * deriv fL (x + c * t)) t := by
      simpa [Function.comp_def, mul_comm] using (hL _).hasDerivAt.comp t (hasDerivAt_linear x c t)
    exact ⟨h3.add h4, h1.add h2, (h1.const_mul _).add (h2.const_mul _),
      (h3.const_mul _).add (h4.const_mul _)⟩
  constructor
  · rw [isWaveFieldOffOn_def]; intro x hx t _
    rcases lt_or_gt_of_ne hx with hxL | hxR
    · obtain ⟨hvt, hvx, hσx, hσt⟩ := hd ρ₀ c₀ x t fR0 fL0 hfR0 hfL0
      have hvt' := hvt.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ hvL x hxL s)
      have hσt' := hσt.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ hσL x hxL s)
      have hvx' := hvx.congr_of_eventuallyEq (by
        filter_upwards [gt_mem_nhds hxL] with y hy; exact hvL y hy t)
      have hσx' := hσx.congr_of_eventuallyEq (by
        filter_upwards [gt_mem_nhds hxL] with y hy; exact hσL y hy t)
      exact ⟨hvt'.differentiableAt, hσx'.differentiableAt, hvx'.differentiableAt,
        hσt'.differentiableAt,
        by rw [piecewiseConstantMedium_density_of_lt _ _ _ _ hxL, hvt'.deriv, hσx'.deriv]; ring,
        by rw [piecewiseConstantMedium_youngModulus_of_lt _ _ _ _ hxL, hσt'.deriv, hvx'.deriv]
           ring⟩
    · obtain ⟨hvt, hvx, hσx, hσt⟩ := hd ρ₁ c₁ x t fR1 (fun _ ↦ 0) hfR1 (differentiable_const 0)
      have hvt' : HasDerivAt (fun s ↦ v x s) _ t := hvt.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (hvR x hxR s).trans (add_zero _).symm)
      have hσt' : HasDerivAt (fun s ↦ σ x s) _ t := hσt.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (hσR x hxR s).trans (by ring))
      have hvx' : HasDerivAt (fun y ↦ v y t) _ x := hvx.congr_of_eventuallyEq (by
        filter_upwards [lt_mem_nhds hxR] with y hy; exact (hvR y hy t).trans (add_zero _).symm)
      have hσx' : HasDerivAt (fun y ↦ σ y t) _ x := hσx.congr_of_eventuallyEq (by
        filter_upwards [lt_mem_nhds hxR] with y hy; exact (hσR y hy t).trans (by ring))
      exact ⟨hvt'.differentiableAt, hσx'.differentiableAt, hvx'.differentiableAt,
        hσt'.differentiableAt,
        by rw [piecewiseConstantMedium_density_of_ge _ _ _ _ hxR.le, hvt'.deriv, hσx'.deriv]; ring,
        by rw [piecewiseConstantMedium_youngModulus_of_ge _ _ _ _ hxR.le, hσt'.deriv, hvx'.deriv]
           ring⟩
  · intro s
    have hR1 : Tendsto (fun x ↦ fR1 (x - c₁ * s)) (𝓝[>] x₀) (𝓝 (fR1 (x₀ - c₁ * s))) :=
      ((hfR1 _).continuousAt.comp (continuousAt_id.sub continuousAt_const)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hR0 : Tendsto (fun x ↦ fR0 (x - c₀ * s)) (𝓝[<] x₀) (𝓝 (fR0 (x₀ - c₀ * s))) :=
      ((hfR0 _).continuousAt.comp (continuousAt_id.sub continuousAt_const)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hL0 : Tendsto (fun x ↦ fL0 (x + c₀ * s)) (𝓝[<] x₀) (𝓝 (fL0 (x₀ + c₀ * s))) :=
      ((hfL0 _).continuousAt.comp (continuousAt_id.add continuousAt_const)).tendsto.mono_left
        nhdsWithin_le_nhds
    exact ⟨hR1.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx; exact (hvR x hx s).symm),
      (hR0.add hL0).congr' (by
        filter_upwards [self_mem_nhdsWithin] with x hx; exact (hvL x hx s).symm),
      (hR1.const_mul _).congr' (by
        filter_upwards [self_mem_nhdsWithin] with x hx; exact (hσR x hx s).symm),
      ((hR0.const_mul _).add (hL0.const_mul _)).congr' (by
        filter_upwards [self_mem_nhdsWithin] with x hx; exact (hσL x hx s).symm)⟩

private theorem differentiable_reflected_wave {x₀ c₀ t₀ a b cut : ℝ} {g fR fL : ℝ → ℝ}
    (hc₀ : 0 < c₀) (ht₀ : 0 < t₀) (hg : Differentiable ℝ g)
    (hfR : Differentiable ℝ fR) (hfL : Differentiable ℝ fL)
    (hg0 : ∀ s ≤ t₀, g s = 0) (hfR0 : ∀ y ≥ x₀ - c₀ * t₀, fR y = 0)
    (hfL0 : ∀ y ≥ x₀ - c₀ * t₀, fL y = 0) (hcut1 : x₀ ≤ cut) (hcut2 : cut ≤ x₀ + c₀ * t₀) :
    Differentiable ℝ (fun u ↦ if cut ≤ u then a * g ((u - x₀) / c₀) + b * fR (2 * x₀ - u)
      else fL u) := fun u ↦ by
  let F : ℝ → ℝ := fun u ↦ if cut ≤ u then a * g ((u - x₀) / c₀) + b * fR (2 * x₀ - u) else fL u
  change DifferentiableAt ℝ F u
  by_cases hu : u < x₀ - c₀ * t₀ / 2
  · exact (hfL u).congr_of_eventuallyEq (by
      filter_upwards [gt_mem_nhds (by nlinarith : u < cut)] with y hy
      simp only [F, ite_eq_right_iff.mpr (fun h ↦ (not_le_of_gt hy h).elim)])
  · by_cases hu2 : x₀ + c₀ * t₀ / 2 < u
    · refine ((((hg _).comp u ((differentiableAt_id.sub_const x₀).div_const c₀)).const_mul a).add
        (((hfR _).comp u ((differentiableAt_const (2 * x₀)).sub differentiableAt_id)).const_mul
          b)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds (by nlinarith : x₀ < u)] with y hy
      simp only [F, Pi.add_apply]; split_ifs with hcy
      · rfl
      · have hle : y ≤ x₀ + c₀ * t₀ := le_trans (not_le.mp hcy).le hcut2
        have h1 : (y - x₀) / c₀ ≤ t₀ := (div_le_iff₀ hc₀).mpr (by linarith)
        have h2 : x₀ - c₀ * t₀ ≤ 2 * x₀ - y := by linarith
        have h3 : x₀ - c₀ * t₀ ≤ y := by nlinarith
        dsimp only [Function.comp_apply, Pi.sub_apply, id]
        rw [hg0 _ h1, hfR0 _ h2, hfL0 _ h3]; ring
    · refine (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (by linarith [not_lt.mp hu, mul_pos hc₀ ht₀] : x₀ - c₀ * t₀ < u)
        (by linarith [not_lt.mp hu2, mul_pos hc₀ ht₀] : u < x₀ + c₀ * t₀)] with y hy
      simp only [F]; split_ifs with hcy
      · rw [hg0 _ ((div_le_iff₀ hc₀).mpr (by linarith [hy.2])), hfR0 _ (by linarith [hy.2])]; ring
      · exact hfL0 y hy.1.le

/-! ### Analytical scattered fields for modulated compliance and dissipation (`ℳ = 𝒬_M = 0`) -/

/-- Reflected Riemann invariant `Δ_A(x, t)` in `Ω₀` (`x < x₀`) for `ℳ = 𝒬_M = 0`. -/
noncomputable def deltaACompliance (x₀ ρ₀ c₀ ρ₁ c₁ : ℝ) (vInit σInit vPlus : ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  if 0 ≤ travelTimeLeft x₀ c₀ x t then
    -((ρ₁ * c₁) / (ρ₀ * c₀)) * vPlus (travelTimeLeft x₀ c₀ x t) +
      initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * travelTimeLeft x₀ c₀ x t)
  else initRiemannLeft ρ₀ c₀ vInit σInit (x + c₀ * t)

/-- Transmitted amplitude `Δ_B(x, t)` in `Ω₁` (`x > x₀`) for `ℳ = 𝒬_M = 0`. -/
noncomputable def deltaBCompliance (x₀ c₁ t₀ : ℝ) (vPlus : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if t₀ ≤ travelTimeRight x₀ c₁ x t then vPlus (travelTimeRight x₀ c₁ x t) else 0

/-- Analytical piecewise velocity field `v(x, t)` across `x₀` for `ℳ = 𝒬_M = 0`. -/
noncomputable def analyticVelCompliance (x₀ ρ₀ c₀ ρ₁ c₁ t₀ : ℝ)
    (vInit σInit vPlus : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if x < x₀ then
    initRiemannRight ρ₀ c₀ vInit σInit (x - c₀ * t) +
      deltaACompliance x₀ ρ₀ c₀ ρ₁ c₁ vInit σInit vPlus x t
  else deltaBCompliance x₀ c₁ t₀ vPlus x t

/-- Analytical piecewise stress field `σ(x, t)` across `x₀` for `ℳ = 𝒬_M = 0`. -/
noncomputable def analyticStressCompliance (x₀ ρ₀ c₀ ρ₁ c₁ t₀ : ℝ)
    (vInit σInit vPlus : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if x < x₀ then
    -(ρ₀ * c₀) * initRiemannRight ρ₀ c₀ vInit σInit (x - c₀ * t) +
      (ρ₀ * c₀) * deltaACompliance x₀ ρ₀ c₀ ρ₁ c₁ vInit σInit vPlus x t
  else -(ρ₁ * c₁) * deltaBCompliance x₀ c₁ t₀ vPlus x t

/-- Explicit algebraic transmitted trace `v^+(t)` for pure compliance dissipation
(`𝒞 = ℳ = 𝒬_M = 0`). -/
noncomputable def pureComplianceDissipTrace (x₀ ρ₀ c₀ ρ₁ c₁ : ℝ)
    (vInit σInit qC : ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 * initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * t)) /
    (1 + (ρ₁ * c₁) / (ρ₀ * c₀) + ρ₁ * c₁ * qC t)

@[simp] theorem pureComplianceDissipTrace_apply (x₀ ρ₀ c₀ ρ₁ c₁ : ℝ)
    (vInit σInit qC : ℝ → ℝ) (t : ℝ) :
    pureComplianceDissipTrace x₀ ρ₀ c₀ ρ₁ c₁ vInit σInit qC t =
      (2 * initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * t)) /
        (1 + (ρ₁ * c₁) / (ρ₀ * c₀) + ρ₁ * c₁ * qC t) := by rfl

/-- Derivation of the interface trace relations, initial quiescence on `[0, t₀]`, characteristic
field representation, and transmitted-velocity interface equation from the wave PDE and modulated
jump conditions when `ℳ = 𝒬_M = 0`. -/
theorem compliance_characteristic_derivation
    {x₀ ρ₀ c₀ ρ₁ c₁ t₀ : ℝ} {I : InterfaceModulation}
    {v σ : ℝ → ℝ → ℝ} {vInit σInit : ℝ → ℝ}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁) (ht₀ : 0 ≤ t₀)
    (hM : ∀ s, I.inertia s = 0) (hQM : ∀ s, I.inertiaDissip s = 0)
    (hC_cont : ContinuousOn I.compliance (Icc 0 t₀))
    (hwave : IsWaveFieldOffOn (piecewiseConstantMedium x₀ ρ₀ c₀ ρ₁ c₁ hρ₀ hc₀ hρ₁ hc₁)
      x₀ (Ioi 0) (fun _ _ ↦ 0) v σ)
    (hdiff : ∀ x ≠ x₀, ∀ t > 0, DifferentiableAt ℝ (Function.uncurry v) (x, t) ∧
      DifferentiableAt ℝ (Function.uncurry σ) (x, t))
    (hLv : ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 < x₀ then v p.1 p.2 else
      leftLimit (fun y ↦ v y p.2) x₀) (Iic x₀ ×ˢ Ici 0))
    (hLσ : ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 < x₀ then σ p.1 p.2 else
      leftLimit (fun y ↦ σ y p.2) x₀) (Iic x₀ ×ˢ Ici 0))
    (hRv : ContinuousOn (fun p : ℝ × ℝ ↦ if x₀ < p.1 then v p.1 p.2 else
      rightLimit (fun y ↦ v y p.2) x₀) (Ici x₀ ×ˢ Ici 0))
    (hRσ : ContinuousOn (fun p : ℝ × ℝ ↦ if x₀ < p.1 then σ p.1 p.2 else
      rightLimit (fun y ↦ σ y p.2) x₀) (Ici x₀ ×ˢ Ici 0))
    (hinitL : ∀ x < x₀, v x 0 = vInit x ∧ σ x 0 = σInit x)
    (hinitR : ∀ x > x₀, v x 0 = 0 ∧ σ x 0 = 0)
    (hvC : Continuous vInit) (hσC : Continuous σInit)
    (hsupp_v : ∀ x ≥ x₀ - c₀ * t₀, vInit x = 0) (hsupp_σ : ∀ x ≥ x₀ - c₀ * t₀, σInit x = 0)
    (hjump : ∀ s ≥ 0, HasModulatedJumpAt I x₀ v σ s) :
    let vPlus := fun s ↦ rightLimit (fun y ↦ v y s) x₀
    (∀ t ≥ 0, rightLimit (fun y ↦ σ y t) x₀ = -(ρ₁ * c₁) * vPlus t ∧
      leftLimit (fun y ↦ σ y t) x₀ = -(ρ₁ * c₁) * vPlus t ∧
      leftLimit (fun y ↦ v y t) x₀ = -((ρ₁ * c₁) / (ρ₀ * c₀)) * vPlus t +
        2 * initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * t)) ∧
    (∀ s ∈ Icc 0 t₀, vPlus s = 0) ∧
    (∀ x ≠ x₀, ∀ t ≥ 0,
      v x t = analyticVelCompliance x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit vPlus x t ∧
      σ x t = analyticStressCompliance x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit vPlus x t) ∧
    (∀ t > 0, DifferentiableAt ℝ I.compliance t → DifferentiableAt ℝ vPlus t →
      (1 + (ρ₁ * c₁) / (ρ₀ * c₀) +
          ρ₁ * c₁ * (deriv I.compliance t + I.complianceDissip t)) * vPlus t -
        2 * initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * t) =
        -(ρ₁ * c₁) * I.compliance t * deriv vPlus t) := by
  dsimp only; let vPlus : ℝ → ℝ := fun s ↦ rightLimit (fun y ↦ v y s) x₀
  obtain ⟨hJL1_tr, hJR0_tr, hJR0, hJL0, hJL1, hJR1, hv0, _⟩ :=
    piecewise_char_transport hρ₀ hc₀ hρ₁ hc₁ hwave hdiff hLv hLσ hRv hRσ hinitL hinitR hvC hσC
  have htr : ∀ t ≥ 0, rightLimit (fun y ↦ σ y t) x₀ = -(ρ₁ * c₁) * vPlus t ∧
      leftLimit (fun y ↦ σ y t) x₀ = -(ρ₁ * c₁) * vPlus t ∧
      leftLimit (fun y ↦ v y t) x₀ = -((ρ₁ * c₁) / (ρ₀ * c₀)) * vPlus t +
        2 * initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * t) := fun t ht ↦ by
    have hjσ := (hasModulatedJumpAt_def I x₀ v σ t ▸ hjump t ht).2.2.2.2.2
    have hz : (fun s ↦ I.inertia s * meanAt (fun x ↦ v x s) x₀) = fun _ ↦ 0 := by ext s; simp [hM s]
    rw [hz, deriv_const, hQM t, zero_mul, add_zero, jumpAt_def] at hjσ
    have h1 := hJL1_tr t ht; field_simp [mul_ne_zero hρ₁.ne' hc₁.ne'] at h1
    have hσm : leftLimit (fun y ↦ σ y t) x₀ = -(ρ₁ * c₁) * vPlus t := by linarith
    refine ⟨by linarith, hσm, ?_⟩
    have h2 := hJR0_tr t ht; rw [hσm] at h2
    field_simp [mul_ne_zero hρ₀.ne' hc₀.ne'] at h2 ⊢; linarith
  have hmean : ∀ s ≥ 0, meanAt (fun y ↦ σ y s) x₀ = -(ρ₁ * c₁) * vPlus s := fun s hs ↦ by
    rw [meanAt_real_eq, (htr s hs).1, (htr s hs).2.1]; ring
  have hvPlus_zero : ∀ s ∈ Icc 0 t₀, vPlus s = 0 := trace_zero_on_Icc_of_energy_decay ht₀ hv0
    I.compliance_nonneg
    (c := fun s ↦ (1 + (ρ₁ * c₁) / (ρ₀ * c₀) + ρ₁ * c₁ * I.complianceDissip s) / (ρ₁ * c₁))
    (fun s ↦ div_pos (by
      have := div_pos (mul_pos hρ₁ hc₁) (mul_pos hρ₀ hc₀)
      have := mul_nonneg (mul_pos hρ₁ hc₁).le (I.complianceDissip_nonneg s); linarith)
      (mul_pos hρ₁ hc₁)) hC_cont
    ((hRv.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s (hs : s ∈ Icc 0 t₀) ↦ ⟨le_rfl, hs.1⟩)).congr fun s _ ↦ by simp [vPlus])
    fun s hs ↦ by
      obtain ⟨_, _, hCdiff, _, hjv, _⟩ := hasModulatedJumpAt_def I x₀ v σ s ▸ hjump s hs.1.le
      have hhd : HasDerivAt (fun r ↦ I.compliance r * vPlus r)
          (-(1 / (ρ₁ * c₁)) * deriv (fun r ↦ I.compliance r * meanAt (fun y ↦ σ y r) x₀) s) s :=
        (hCdiff.hasDerivAt.const_mul (-(1 / (ρ₁ * c₁)))).congr_of_eventuallyEq (by
          filter_upwards [lt_mem_nhds hs.1] with r hr
          rw [hmean r hr.le]; field_simp [mul_ne_zero hρ₁.ne' hc₁.ne'])
      have hJRz : initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * s) = 0 := by
        have hge : x₀ - c₀ * t₀ ≤ x₀ - c₀ * s := by nlinarith [hs.2]
        simp [initRiemannRight_apply, hsupp_v _ hge, hsupp_σ _ hge]
      rw [jumpAt_def, (htr s hs.1.le).2.2, hJRz, hmean s hs.1.le] at hjv
      have hval : -(1 / (ρ₁ * c₁)) * deriv (fun r ↦ I.compliance r * meanAt (fun y ↦ σ y r) x₀) s =
          -((1 + ρ₁ * c₁ / (ρ₀ * c₀) + ρ₁ * c₁ * I.complianceDissip s) / (ρ₁ * c₁) * vPlus s) := by
        field_simp [mul_ne_zero hρ₁.ne' hc₁.ne', mul_ne_zero hρ₀.ne' hc₀.ne'] at hjv ⊢; linarith
      rwa [hval] at hhd
  refine ⟨htr, hvPlus_zero, fun x hx t ht ↦ ?_, fun t ht hCdiff hvdiff ↦ ?_⟩
  · rcases lt_or_gt_of_ne hx with hxL | hxR
    · have hJL : riemannLeft ρ₀ c₀ v σ x t =
          deltaACompliance x₀ ρ₀ c₀ ρ₁ c₁ vInit σInit vPlus x t := by
        rw [hJL0 x hxL t ht, deltaACompliance]; split_ifs with htA
        · rw [(htr _ htA).2.2, (htr _ htA).2.1]; field_simp [mul_ne_zero hρ₀.ne' hc₀.ne']; ring
        · rfl
      exact ⟨by rw [analyticVelCompliance, ite_eq_left_iff.mpr (fun h ↦ (h hxL).elim),
        vel_eq_riemannRight_add_riemannLeft ρ₀ c₀ v σ x t, hJR0 x hxL t ht, hJL],
        by rw [analyticStressCompliance, ite_eq_left_iff.mpr (fun h ↦ (h hxL).elim),
          stress_eq_riemannLeft_sub_riemannRight hρ₀.ne' hc₀.ne' v σ x t, hJR0 x hxL t ht, hJL]⟩
    · have hJR : riemannRight ρ₁ c₁ v σ x t = deltaBCompliance x₀ c₁ t₀ vPlus x t := by
        rw [hJR1 x hxR t ht, deltaBCompliance]; split_ifs with htB0 htB htB
        · rw [(htr _ htB0).1]; field_simp [mul_ne_zero hρ₁.ne' hc₁.ne']; ring
        · rw [(htr _ htB0).1]; change (1 / 2 : ℝ) * (vPlus _ - -(ρ₁ * c₁) * vPlus _ / _) = 0
          rw [hvPlus_zero _ ⟨htB0, (not_le.mp htB).le⟩]; ring
        · exact (htB0 (le_trans ht₀ htB)).elim
        · rfl
      have hn : ¬ x < x₀ := not_lt_of_gt hxR
      exact ⟨by rw [analyticVelCompliance, ite_eq_right_iff.mpr (fun h ↦ (hn h).elim),
        vel_eq_riemannRight_add_riemannLeft ρ₁ c₁ v σ x t, hJR, hJL1 x hxR t ht, add_zero],
        by rw [analyticStressCompliance, ite_eq_right_iff.mpr (fun h ↦ (hn h).elim),
          stress_eq_riemannLeft_sub_riemannRight hρ₁.ne' hc₁.ne' v σ x t, hJR, hJL1 x hxR t ht,
          mul_zero, add_zero]⟩
  · have hjv := (hasModulatedJumpAt_def I x₀ v σ t ▸ hjump t ht.le).2.2.2.2.1
    rw [jumpAt_def, (htr t ht.le).2.2] at hjv
    have hprod : HasDerivAt (fun s ↦ I.compliance s * meanAt (fun x ↦ σ x s) x₀)
        (deriv I.compliance t * (-(ρ₁ * c₁) * vPlus t) +
          I.compliance t * (-(ρ₁ * c₁) * deriv vPlus t)) t :=
      (hCdiff.hasDerivAt.mul (hvdiff.hasDerivAt.const_mul (-(ρ₁ * c₁)))).congr_of_eventuallyEq (by
        filter_upwards [lt_mem_nhds ht] with s hs; simp only [Pi.mul_apply, hmean s hs.le, vPlus])
    rw [hprod.deriv, hmean t ht.le] at hjv; linarith

/-- Non-autonomous ODE for the transmitted velocity trace `v^+(t)` when `𝒞(t) ≠ 0` and
`ℳ = 𝒬_M = 0`. -/
theorem compliance_ode {I : InterfaceModulation}
    {x₀ ρ₀ c₀ ρ₁ c₁ t : ℝ} {vInit σInit vPlus : ℝ → ℝ}
    (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁) (hC : I.compliance t ≠ 0)
    (heq : (1 + (ρ₁ * c₁) / (ρ₀ * c₀) +
        ρ₁ * c₁ * (deriv I.compliance t + I.complianceDissip t)) * vPlus t -
      2 * initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * t) =
      -(ρ₁ * c₁) * I.compliance t * deriv vPlus t) :
    deriv vPlus t = (1 / (ρ₁ * c₁ * I.compliance t)) *
      (2 * initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * t) -
        (1 + (ρ₁ * c₁) / (ρ₀ * c₀) +
          ρ₁ * c₁ * (deriv I.compliance t + I.complianceDissip t)) * vPlus t) := by
  have hden : ρ₁ * c₁ * I.compliance t ≠ 0 := mul_ne_zero (mul_ne_zero hρ₁.ne' hc₁.ne') hC
  rw [one_div, inv_mul_eq_div, eq_div_iff hden]; linarith

/-- When `𝒞(t) = 0` and `𝒞'(t) = 0`, the compliance interface equation reduces to the algebraic
trace `v^+(t) = 2 J_0^R(x₀ - c₀ t, 0) / (1 + Z₁/Z₀ + Z₁ 𝒬_C(t))`. -/
theorem compliance_pureDissip_trace_eq {I : InterfaceModulation}
    {x₀ ρ₀ c₀ ρ₁ c₁ t : ℝ} {vInit σInit vPlus : ℝ → ℝ}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁)
    (hC : I.compliance t = 0) (hC' : deriv I.compliance t = 0)
    (heq : (1 + (ρ₁ * c₁) / (ρ₀ * c₀) +
        ρ₁ * c₁ * (deriv I.compliance t + I.complianceDissip t)) * vPlus t -
      2 * initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * t) =
      -(ρ₁ * c₁) * I.compliance t * deriv vPlus t) :
    vPlus t = pureComplianceDissipTrace x₀ ρ₀ c₀ ρ₁ c₁ vInit σInit I.complianceDissip t := by
  rw [hC, hC', zero_add, mul_zero, zero_mul] at heq
  have hden : 0 < 1 + (ρ₁ * c₁) / (ρ₀ * c₀) + ρ₁ * c₁ * I.complianceDissip t := by
    have := div_pos (mul_pos hρ₁ hc₁) (mul_pos hρ₀ hc₀)
    have := mul_nonneg (mul_pos hρ₁ hc₁).le (I.complianceDissip_nonneg t); linarith
  rw [pureComplianceDissipTrace_apply, eq_div_iff hden.ne']; linarith

/-- Exact solution verification for `analyticVelCompliance` and `analyticStressCompliance`: solves
`IsWaveFieldOffOn` on `(0, +∞)`, `HasModulatedJumpAt` at every `t > 0`, and matches the Cauchy data
at `t = 0`. -/
theorem analyticCompliance_isWaveField_and_jump
    {x₀ ρ₀ c₀ ρ₁ c₁ t₀ : ℝ} {I : InterfaceModulation} {vInit σInit vPlus : ℝ → ℝ}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁) (ht₀ : 0 < t₀)
    (hM : ∀ s, I.inertia s = 0) (hQM : ∀ s, I.inertiaDissip s = 0)
    (hCdiff : ∀ t > 0, DifferentiableAt ℝ I.compliance t)
    (hvInit : Differentiable ℝ vInit) (hσInit : Differentiable ℝ σInit)
    (hvPlus : Differentiable ℝ vPlus)
    (hsupp_v : ∀ x ≥ x₀ - c₀ * t₀, vInit x = 0) (hsupp_σ : ∀ x ≥ x₀ - c₀ * t₀, σInit x = 0)
    (hvPlus_zero : ∀ s ≤ t₀, vPlus s = 0)
    (hode : ∀ t > 0,
      (1 + (ρ₁ * c₁) / (ρ₀ * c₀) +
          ρ₁ * c₁ * (deriv I.compliance t + I.complianceDissip t)) * vPlus t -
        2 * initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * t) =
        -(ρ₁ * c₁) * I.compliance t * deriv vPlus t) :
    let v := analyticVelCompliance x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit vPlus
    let σ := analyticStressCompliance x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit vPlus
    IsWaveFieldOffOn (piecewiseConstantMedium x₀ ρ₀ c₀ ρ₁ c₁ hρ₀ hc₀ hρ₁ hc₁)
      x₀ (Ioi 0) (fun _ _ ↦ 0) v σ ∧
    (∀ t > 0, HasModulatedJumpAt I x₀ v σ t) ∧
    (∀ x < x₀, v x 0 = vInit x ∧ σ x 0 = σInit x) ∧
    (∀ x > x₀, v x 0 = 0 ∧ σ x 0 = 0) := by
  dsimp only
  let v := analyticVelCompliance x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit vPlus
  let σ := analyticStressCompliance x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit vPlus
  have hJR_d : Differentiable ℝ (initRiemannRight ρ₀ c₀ vInit σInit) := fun y ↦
    ((hvInit y).sub ((hσInit y).div_const (ρ₀ * c₀))).const_mul (1 / 2 : ℝ)
  have hJL_d : Differentiable ℝ (initRiemannLeft ρ₀ c₀ vInit σInit) := fun y ↦
    ((hvInit y).add ((hσInit y).div_const (ρ₀ * c₀))).const_mul (1 / 2 : ℝ)
  let fL : ℝ → ℝ := fun u ↦ if x₀ ≤ u then
      -((ρ₁ * c₁) / (ρ₀ * c₀)) * vPlus ((u - x₀) / c₀) +
        (1 : ℝ) * initRiemannRight ρ₀ c₀ vInit σInit (2 * x₀ - u)
    else initRiemannLeft ρ₀ c₀ vInit σInit u
  let fR1 : ℝ → ℝ := fun u ↦ vPlus ((x₀ - u) / c₁)
  have hdA : ∀ x t, deltaACompliance x₀ ρ₀ c₀ ρ₁ c₁ vInit σInit vPlus x t = fL (x + c₀ * t) := by
    intro x t; simp only [deltaACompliance, fL, travelTimeLeft_apply, one_mul]
    have harg : t - (x₀ - x) / c₀ = (x + c₀ * t - x₀) / c₀ := by field_simp [hc₀.ne']; ring
    have hiff : 0 ≤ t - (x₀ - x) / c₀ ↔ x₀ ≤ x + c₀ * t := by
      rw [harg, le_div_iff₀ hc₀]; constructor <;> intro h <;> linarith
    split_ifs with h1 h2 h2
    · rw [harg, show x₀ - c₀ * ((x + c₀ * t - x₀) / c₀) = 2 * x₀ - (x + c₀ * t) by
        field_simp [hc₀.ne']; ring]
    · exact (h2 (hiff.mp h1)).elim
    · exact (h1 (hiff.mpr h2)).elim
    · rfl
  have hdB : ∀ x t, deltaBCompliance x₀ c₁ t₀ vPlus x t = fR1 (x - c₁ * t) := fun x t ↦ by
    simp only [deltaBCompliance, fR1, travelTimeRight_apply]
    rw [show (x₀ - (x - c₁ * t)) / c₁ = t - (x - x₀) / c₁ by field_simp [hc₁.ne']; ring]
    split_ifs with h
    · rfl
    · exact (hvPlus_zero _ (not_le.mp h).le).symm
  have hfL_d : Differentiable ℝ fL := differentiable_reflected_wave hc₀ ht₀ hvPlus hJR_d hJL_d
    hvPlus_zero (fun y hy ↦ by simp [initRiemannRight_apply, hsupp_v y hy, hsupp_σ y hy])
    (fun y hy ↦ by simp [initRiemannLeft_apply, hsupp_v y hy, hsupp_σ y hy]) le_rfl (by nlinarith)
  have hfR1_d : Differentiable ℝ fR1 := fun u ↦
    (hvPlus _).comp u (((differentiableAt_const x₀).sub differentiableAt_id).div_const c₁)
  obtain ⟨hwave, htr⟩ := piecewise_dAlembert_wave_and_traces hρ₀ hc₀ hρ₁ hc₁ hJR_d hfL_d hfR1_d
    (v := v) (σ := σ)
    (fun x hx t ↦ by change (if x < x₀ then _ else _) = _; rw [ite_true_eq hx, hdA])
    (fun x hx t ↦ by change (if x < x₀ then _ else _) = _; rw [ite_true_eq hx, hdA])
    (fun x hx t ↦ by change (if x < x₀ then _ else _) = _; rw [ite_false_eq (not_lt_of_gt hx), hdB])
    (fun x hx t ↦ by change (if x < x₀ then _ else _) = _; rw [ite_false_eq (not_lt_of_gt hx), hdB])
  have hvalR : ∀ s, fR1 (x₀ - c₁ * s) = vPlus s := fun s ↦ by
    simp only [fR1]; congr 1; field_simp [hc₁.ne']; ring
  have hvalL : ∀ s > 0, fL (x₀ + c₀ * s) = -((ρ₁ * c₁) / (ρ₀ * c₀)) * vPlus s +
      initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * s) := fun s hs ↦ by
    simp only [fL, ite_true_eq (by nlinarith : x₀ ≤ x₀ + c₀ * s), one_mul]
    rw [show (x₀ + c₀ * s - x₀) / c₀ = s by field_simp [hc₀.ne']; ring,
      show 2 * x₀ - (x₀ + c₀ * s) = x₀ - c₀ * s by ring]
  have hmean_s : ∀ s > 0, meanAt (fun x ↦ σ x s) x₀ = -(ρ₁ * c₁) * vPlus s := fun s hs ↦ by
    obtain ⟨_, _, hσr, hσl⟩ := htr s
    rw [meanAt_eq_of_tendsto hσr hσl, hvalR s, hvalL s hs, smul_eq_mul]
    field_simp [mul_ne_zero hρ₀.ne' hc₀.ne']; ring
  refine ⟨hwave, fun t ht ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨hvr, hvl, hσr, hσl⟩ := htr t
    have hCσ : HasDerivAt (fun s ↦ I.compliance s * meanAt (fun x ↦ σ x s) x₀)
        (deriv I.compliance t * (-(ρ₁ * c₁) * vPlus t) +
          I.compliance t * (-(ρ₁ * c₁) * deriv vPlus t)) t :=
      ((hCdiff t ht).hasDerivAt.mul
        ((hvPlus t).hasDerivAt.const_mul (-(ρ₁ * c₁)))).congr_of_eventuallyEq (by
          filter_upwards [lt_mem_nhds ht] with s hs; simp only [Pi.mul_apply, hmean_s s hs])
    have hMv : (fun s ↦ I.inertia s * meanAt (fun x ↦ v x s) x₀) = fun _ ↦ 0 := by
      ext s; simp [hM s]
    rw [hasModulatedJumpAt_def]
    refine ⟨hasSideLimitsAt_iff.mpr ⟨⟨_, hvr⟩, ⟨_, hvl⟩⟩,
      hasSideLimitsAt_iff.mpr ⟨⟨_, hσr⟩, ⟨_, hσl⟩⟩, hCσ.differentiableAt,
      by rw [hMv]; exact differentiableAt_const 0, ?_, ?_⟩
    · rw [jumpAt_eq_of_tendsto hvr hvl, hvalR t, hvalL t ht, hCσ.deriv, hmean_s t ht]
      linarith [hode t ht]
    · rw [jumpAt_eq_of_tendsto hσr hσl, hvalR t, hvalL t ht, hMv, deriv_const, hQM t, zero_mul,
        add_zero]; field_simp [mul_ne_zero hρ₀.ne' hc₀.ne']; ring
  · have hneg : ¬ 0 ≤ travelTimeLeft x₀ c₀ x 0 := by
      simp only [travelTimeLeft_apply, not_le]; linarith [div_pos (sub_pos.mpr hx) hc₀]
    simp only [analyticVelCompliance, analyticStressCompliance, deltaACompliance, hx, hneg,
      ↓reduceIte, mul_zero, sub_zero, add_zero, initRiemannRight_apply, initRiemannLeft_apply]
    exact ⟨by ring, by field_simp [mul_ne_zero hρ₀.ne' hc₀.ne']; ring⟩
  · have hneg : ¬ t₀ ≤ travelTimeRight x₀ c₁ x 0 := by
      simp only [travelTimeRight_apply, not_le]; linarith [div_pos (sub_pos.mpr hx) hc₁]
    simp only [analyticVelCompliance, analyticStressCompliance, deltaBCompliance,
      not_lt_of_gt hx, hneg, ↓reduceIte, mul_zero, and_self]

/-! ### Reciprocal modulated inertia and dissipation case (`𝒞 = 𝒬_C = 0`) -/

/-- Reflected Riemann invariant `Δ_A(x, t)` in `Ω₀` (`x < x₀`) for `𝒞 = 𝒬_C = 0`. -/
noncomputable def deltaAInertia (x₀ ρ₀ c₀ ρ₁ c₁ t₀ : ℝ) (vInit σInit σPlus : ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  if t₀ ≤ travelTimeLeft x₀ c₀ x t then
    -(1 / (ρ₁ * c₁)) * σPlus (travelTimeLeft x₀ c₀ x t) -
      initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * travelTimeLeft x₀ c₀ x t)
  else initRiemannLeft ρ₀ c₀ vInit σInit (x + c₀ * t)

/-- Transmitted amplitude `Δ_B(x, t)` in `Ω₁` (`x > x₀`) for `𝒞 = 𝒬_C = 0`. -/
noncomputable def deltaBInertia (x₀ ρ₁ c₁ t₀ : ℝ) (σPlus : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if t₀ ≤ travelTimeRight x₀ c₁ x t then -(σPlus (travelTimeRight x₀ c₁ x t) / (ρ₁ * c₁)) else 0

/-- Analytical piecewise velocity field `v(x, t)` across `x₀` for `𝒞 = 𝒬_C = 0`. -/
noncomputable def analyticVelInertia (x₀ ρ₀ c₀ ρ₁ c₁ t₀ : ℝ)
    (vInit σInit σPlus : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if x < x₀ then
    initRiemannRight ρ₀ c₀ vInit σInit (x - c₀ * t) +
      deltaAInertia x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit σPlus x t
  else deltaBInertia x₀ ρ₁ c₁ t₀ σPlus x t

/-- Analytical piecewise stress field `σ(x, t)` across `x₀` for `𝒞 = 𝒬_C = 0`. -/
noncomputable def analyticStressInertia (x₀ ρ₀ c₀ ρ₁ c₁ t₀ : ℝ)
    (vInit σInit σPlus : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if x < x₀ then
    -(ρ₀ * c₀) * initRiemannRight ρ₀ c₀ vInit σInit (x - c₀ * t) +
      (ρ₀ * c₀) * deltaAInertia x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit σPlus x t
  else -(ρ₁ * c₁) * deltaBInertia x₀ ρ₁ c₁ t₀ σPlus x t

/-- Explicit algebraic transmitted stress trace `σ^+(t)` for pure inertia dissipation
(`ℳ = 𝒞 = 𝒬_C = 0`). -/
noncomputable def pureInertiaDissipTrace (x₀ ρ₀ c₀ ρ₁ c₁ : ℝ)
    (vInit σInit qM : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(2 * (ρ₀ * c₀) * initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * t)) /
    (1 + (ρ₀ * c₀) / (ρ₁ * c₁) + qM t / (ρ₁ * c₁))

@[simp] theorem pureInertiaDissipTrace_apply (x₀ ρ₀ c₀ ρ₁ c₁ : ℝ)
    (vInit σInit qM : ℝ → ℝ) (t : ℝ) :
    pureInertiaDissipTrace x₀ ρ₀ c₀ ρ₁ c₁ vInit σInit qM t =
      -(2 * (ρ₀ * c₀) * initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * t)) /
        (1 + (ρ₀ * c₀) / (ρ₁ * c₁) + qM t / (ρ₁ * c₁)) := by rfl

/-- Derivation of the reciprocal trace relations, initial quiescence on `[0, t₀]`, characteristic
field representation, and transmitted-stress interface equation from the wave PDE and modulated jump
conditions when `𝒞 = 𝒬_C = 0`. -/
theorem inertia_characteristic_derivation
    {x₀ ρ₀ c₀ ρ₁ c₁ t₀ : ℝ} {I : InterfaceModulation}
    {v σ : ℝ → ℝ → ℝ} {vInit σInit : ℝ → ℝ}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁) (ht₀ : 0 ≤ t₀)
    (hC : ∀ s, I.compliance s = 0) (hQC : ∀ s, I.complianceDissip s = 0)
    (hM_cont : ContinuousOn I.inertia (Icc 0 t₀))
    (hwave : IsWaveFieldOffOn (piecewiseConstantMedium x₀ ρ₀ c₀ ρ₁ c₁ hρ₀ hc₀ hρ₁ hc₁)
      x₀ (Ioi 0) (fun _ _ ↦ 0) v σ)
    (hdiff : ∀ x ≠ x₀, ∀ t > 0, DifferentiableAt ℝ (Function.uncurry v) (x, t) ∧
      DifferentiableAt ℝ (Function.uncurry σ) (x, t))
    (hLv : ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 < x₀ then v p.1 p.2 else
      leftLimit (fun y ↦ v y p.2) x₀) (Iic x₀ ×ˢ Ici 0))
    (hLσ : ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 < x₀ then σ p.1 p.2 else
      leftLimit (fun y ↦ σ y p.2) x₀) (Iic x₀ ×ˢ Ici 0))
    (hRv : ContinuousOn (fun p : ℝ × ℝ ↦ if x₀ < p.1 then v p.1 p.2 else
      rightLimit (fun y ↦ v y p.2) x₀) (Ici x₀ ×ˢ Ici 0))
    (hRσ : ContinuousOn (fun p : ℝ × ℝ ↦ if x₀ < p.1 then σ p.1 p.2 else
      rightLimit (fun y ↦ σ y p.2) x₀) (Ici x₀ ×ˢ Ici 0))
    (hinitL : ∀ x < x₀, v x 0 = vInit x ∧ σ x 0 = σInit x)
    (hinitR : ∀ x > x₀, v x 0 = 0 ∧ σ x 0 = 0)
    (hvC : Continuous vInit) (hσC : Continuous σInit)
    (hsupp_v : ∀ x ≥ x₀ - c₀ * t₀, vInit x = 0) (hsupp_σ : ∀ x ≥ x₀ - c₀ * t₀, σInit x = 0)
    (hjump : ∀ s ≥ 0, HasModulatedJumpAt I x₀ v σ s) :
    let σPlus := fun s ↦ rightLimit (fun y ↦ σ y s) x₀
    (∀ t ≥ 0, rightLimit (fun y ↦ v y t) x₀ = -(σPlus t / (ρ₁ * c₁)) ∧
      leftLimit (fun y ↦ v y t) x₀ = -(σPlus t / (ρ₁ * c₁)) ∧
      leftLimit (fun y ↦ σ y t) x₀ = -((ρ₀ * c₀) / (ρ₁ * c₁)) * σPlus t -
        2 * (ρ₀ * c₀) * initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * t)) ∧
    (∀ s ∈ Icc 0 t₀, σPlus s = 0) ∧
    (∀ x ≠ x₀, ∀ t ≥ 0,
      v x t = analyticVelInertia x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit σPlus x t ∧
      σ x t = analyticStressInertia x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit σPlus x t) ∧
    (∀ t > 0, DifferentiableAt ℝ I.inertia t → DifferentiableAt ℝ σPlus t →
      (1 + (ρ₀ * c₀) / (ρ₁ * c₁) +
          (deriv I.inertia t + I.inertiaDissip t) / (ρ₁ * c₁)) * σPlus t +
        2 * (ρ₀ * c₀) * initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * t) =
        -(I.inertia t / (ρ₁ * c₁)) * deriv σPlus t) := by
  dsimp only; let σPlus : ℝ → ℝ := fun s ↦ rightLimit (fun y ↦ σ y s) x₀
  obtain ⟨hJL1_tr, hJR0_tr, hJR0, hJL0, hJL1, hJR1, _, hσ0⟩ :=
    piecewise_char_transport hρ₀ hc₀ hρ₁ hc₁ hwave hdiff hLv hLσ hRv hRσ hinitL hinitR hvC hσC
  have htr : ∀ t ≥ 0, rightLimit (fun y ↦ v y t) x₀ = -(σPlus t / (ρ₁ * c₁)) ∧
      leftLimit (fun y ↦ v y t) x₀ = -(σPlus t / (ρ₁ * c₁)) ∧
      leftLimit (fun y ↦ σ y t) x₀ = -((ρ₀ * c₀) / (ρ₁ * c₁)) * σPlus t -
        2 * (ρ₀ * c₀) * initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * t) := fun t ht ↦ by
    have hjv := (hasModulatedJumpAt_def I x₀ v σ t ▸ hjump t ht).2.2.2.2.1
    have hz : (fun s ↦ I.compliance s * meanAt (fun x ↦ σ x s) x₀) = fun _ ↦ 0 := by
      ext s; simp [hC s]
    rw [hz, deriv_const, hQC t, zero_mul, add_zero, jumpAt_def] at hjv
    have hvm : leftLimit (fun y ↦ v y t) x₀ = -(σPlus t / (ρ₁ * c₁)) := by linarith [hJL1_tr t ht]
    refine ⟨by linarith [hJL1_tr t ht], hvm, ?_⟩
    have h2 := hJR0_tr t ht; rw [hvm] at h2
    field_simp [mul_ne_zero hρ₀.ne' hc₀.ne', mul_ne_zero hρ₁.ne' hc₁.ne'] at h2 ⊢; linarith
  have hmean : ∀ s ≥ 0, meanAt (fun y ↦ v y s) x₀ = -(σPlus s / (ρ₁ * c₁)) := fun s hs ↦ by
    rw [meanAt_real_eq, (htr s hs).1, (htr s hs).2.1]; ring
  have hσPlus_zero : ∀ s ∈ Icc 0 t₀, σPlus s = 0 := trace_zero_on_Icc_of_energy_decay ht₀ hσ0
    I.inertia_nonneg (c := fun s ↦ ρ₁ * c₁ + ρ₀ * c₀ + I.inertiaDissip s)
    (fun s ↦ by
      have := mul_pos hρ₁ hc₁; have := mul_pos hρ₀ hc₀; linarith [I.inertiaDissip_nonneg s])
    hM_cont ((hRσ.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s (hs : s ∈ Icc 0 t₀) ↦ ⟨le_rfl, hs.1⟩)).congr fun s _ ↦ by simp [σPlus])
    fun s hs ↦ by
      obtain ⟨_, _, _, hMdiff, _, hjσ⟩ := hasModulatedJumpAt_def I x₀ v σ s ▸ hjump s hs.1.le
      have hhd : HasDerivAt (fun r ↦ I.inertia r * σPlus r)
          (-(ρ₁ * c₁) * deriv (fun r ↦ I.inertia r * meanAt (fun y ↦ v y r) x₀) s) s :=
        (hMdiff.hasDerivAt.const_mul (-(ρ₁ * c₁))).congr_of_eventuallyEq (by
          filter_upwards [lt_mem_nhds hs.1] with r hr
          rw [hmean r hr.le]; field_simp [mul_ne_zero hρ₁.ne' hc₁.ne'])
      have hJRz : initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * s) = 0 := by
        have hge : x₀ - c₀ * t₀ ≤ x₀ - c₀ * s := by nlinarith [hs.2]
        simp [initRiemannRight_apply, hsupp_v _ hge, hsupp_σ _ hge]
      rw [jumpAt_def, (htr s hs.1.le).2.2, hJRz, hmean s hs.1.le] at hjσ
      have hval : -(ρ₁ * c₁) * deriv (fun r ↦ I.inertia r * meanAt (fun y ↦ v y r) x₀) s =
          -((ρ₁ * c₁ + ρ₀ * c₀ + I.inertiaDissip s) * σPlus s) := by
        field_simp [mul_ne_zero hρ₁.ne' hc₁.ne'] at hjσ ⊢; linarith
      rwa [hval] at hhd
  refine ⟨htr, hσPlus_zero, fun x hx t ht ↦ ?_, fun t ht hMdiff hσdiff ↦ ?_⟩
  · rcases lt_or_gt_of_ne hx with hxL | hxR
    · have hJL : riemannLeft ρ₀ c₀ v σ x t =
          deltaAInertia x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit σPlus x t := by
        rw [hJL0 x hxL t ht, deltaAInertia]; split_ifs with htA0 htA htA
        · rw [(htr _ htA0).2.1, (htr _ htA0).2.2]
          field_simp [mul_ne_zero hρ₀.ne' hc₀.ne', mul_ne_zero hρ₁.ne' hc₁.ne']; ring
        · have hge1 : x₀ - c₀ * t₀ ≤ x₀ - c₀ * travelTimeLeft x₀ c₀ x t := by
            nlinarith [not_le.mp htA]
          have hge2 : x₀ - c₀ * t₀ ≤ x + c₀ * t := by
            have h1 : x + c₀ * t = x₀ + c₀ * travelTimeLeft x₀ c₀ x t := by
              simp only [travelTimeLeft_apply]; field_simp [hc₀.ne']; ring
            nlinarith
          rw [(htr _ htA0).2.1, (htr _ htA0).2.2, hσPlus_zero _ ⟨htA0, (not_le.mp htA).le⟩,
            initRiemannRight_apply, initRiemannLeft_apply, hsupp_v _ hge1, hsupp_σ _ hge1,
            hsupp_v _ hge2, hsupp_σ _ hge2]; ring
        · exact (htA0 (le_trans ht₀ htA)).elim
        · rfl
      exact ⟨by rw [analyticVelInertia, ite_eq_left_iff.mpr (fun h ↦ (h hxL).elim),
        vel_eq_riemannRight_add_riemannLeft ρ₀ c₀ v σ x t, hJR0 x hxL t ht, hJL],
        by rw [analyticStressInertia, ite_eq_left_iff.mpr (fun h ↦ (h hxL).elim),
          stress_eq_riemannLeft_sub_riemannRight hρ₀.ne' hc₀.ne' v σ x t, hJR0 x hxL t ht, hJL]⟩
    · have hJR : riemannRight ρ₁ c₁ v σ x t = deltaBInertia x₀ ρ₁ c₁ t₀ σPlus x t := by
        rw [hJR1 x hxR t ht, deltaBInertia]; split_ifs with htB0 htB htB
        · rw [(htr _ htB0).1]; ring
        · rw [(htr _ htB0).1]; change (1 / 2 : ℝ) * (-(σPlus _ / _) - σPlus _ / _) = 0
          rw [hσPlus_zero _ ⟨htB0, (not_le.mp htB).le⟩]; ring
        · exact (htB0 (le_trans ht₀ htB)).elim
        · rfl
      have hn : ¬ x < x₀ := not_lt_of_gt hxR
      exact ⟨by rw [analyticVelInertia, ite_eq_right_iff.mpr (fun h ↦ (hn h).elim),
        vel_eq_riemannRight_add_riemannLeft ρ₁ c₁ v σ x t, hJR, hJL1 x hxR t ht, add_zero],
        by rw [analyticStressInertia, ite_eq_right_iff.mpr (fun h ↦ (hn h).elim),
          stress_eq_riemannLeft_sub_riemannRight hρ₁.ne' hc₁.ne' v σ x t, hJR, hJL1 x hxR t ht,
          mul_zero, add_zero]⟩
  · have hjσ := (hasModulatedJumpAt_def I x₀ v σ t ▸ hjump t ht.le).2.2.2.2.2
    rw [jumpAt_def, (htr t ht.le).2.2] at hjσ
    have hprod : HasDerivAt (fun s ↦ I.inertia s * meanAt (fun x ↦ v x s) x₀)
        (deriv I.inertia t * (-(σPlus t / (ρ₁ * c₁))) +
          I.inertia t * (-(deriv σPlus t / (ρ₁ * c₁)))) t :=
      (hMdiff.hasDerivAt.mul ((hσdiff.hasDerivAt.div_const (ρ₁ * c₁)).neg)).congr_of_eventuallyEq
        (by filter_upwards [lt_mem_nhds ht] with s hs
            simp only [Pi.mul_apply, Pi.neg_apply, hmean s hs.le, σPlus])
    rw [hprod.deriv, hmean t ht.le] at hjσ
    field_simp [mul_ne_zero hρ₁.ne' hc₁.ne'] at hjσ ⊢; linarith

/-- Non-autonomous ODE for the transmitted stress trace `σ^+(t)` when `ℳ(t) ≠ 0` and
`𝒞 = 𝒬_C = 0`. -/
theorem inertia_ode {I : InterfaceModulation}
    {x₀ ρ₀ c₀ ρ₁ c₁ t : ℝ} {vInit σInit σPlus : ℝ → ℝ}
    (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁) (hM : I.inertia t ≠ 0)
    (heq : (1 + (ρ₀ * c₀) / (ρ₁ * c₁) +
        (deriv I.inertia t + I.inertiaDissip t) / (ρ₁ * c₁)) * σPlus t +
      2 * (ρ₀ * c₀) * initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * t) =
      -(I.inertia t / (ρ₁ * c₁)) * deriv σPlus t) :
    deriv σPlus t = -((ρ₁ * c₁) / I.inertia t) *
      (2 * (ρ₀ * c₀) * initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * t) +
        (1 + (ρ₀ * c₀) / (ρ₁ * c₁) +
          (deriv I.inertia t + I.inertiaDissip t) / (ρ₁ * c₁)) * σPlus t) := by
  field_simp [mul_ne_zero hρ₁.ne' hc₁.ne', hM] at heq ⊢; linarith

/-- When `ℳ(t) = 0` and `ℳ'(t) = 0`, the reciprocal interface equation reduces to
`σ^+(t) = -2 ρ₀ c₀ J_0^R(x₀ - c₀ t, 0) / (1 + Z₀/Z₁ + 𝒬_M(t)/Z₁)`. -/
theorem inertia_pureDissip_trace_eq {I : InterfaceModulation}
    {x₀ ρ₀ c₀ ρ₁ c₁ t : ℝ} {vInit σInit σPlus : ℝ → ℝ}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁)
    (hM : I.inertia t = 0) (hM' : deriv I.inertia t = 0)
    (heq : (1 + (ρ₀ * c₀) / (ρ₁ * c₁) +
        (deriv I.inertia t + I.inertiaDissip t) / (ρ₁ * c₁)) * σPlus t +
      2 * (ρ₀ * c₀) * initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * t) =
      -(I.inertia t / (ρ₁ * c₁)) * deriv σPlus t) :
    σPlus t = pureInertiaDissipTrace x₀ ρ₀ c₀ ρ₁ c₁ vInit σInit I.inertiaDissip t := by
  rw [hM, hM', zero_add, zero_div, neg_zero, zero_mul] at heq
  have hden : 0 < 1 + (ρ₀ * c₀) / (ρ₁ * c₁) + I.inertiaDissip t / (ρ₁ * c₁) := by
    have := div_pos (mul_pos hρ₀ hc₀) (mul_pos hρ₁ hc₁)
    have := div_nonneg (I.inertiaDissip_nonneg t) (mul_pos hρ₁ hc₁).le; linarith
  rw [pureInertiaDissipTrace_apply, eq_div_iff hden.ne']; linarith

/-- Exact solution verification for `analyticVelInertia` and `analyticStressInertia`: solves
`IsWaveFieldOffOn` on `(0, +∞)`, `HasModulatedJumpAt` at every `t > 0`, and matches the Cauchy data
at `t = 0`. -/
theorem analyticInertia_isWaveField_and_jump
    {x₀ ρ₀ c₀ ρ₁ c₁ t₀ : ℝ} {I : InterfaceModulation} {vInit σInit σPlus : ℝ → ℝ}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁) (ht₀ : 0 < t₀)
    (hC : ∀ s, I.compliance s = 0) (hQC : ∀ s, I.complianceDissip s = 0)
    (hMdiff : ∀ t > 0, DifferentiableAt ℝ I.inertia t)
    (hvInit : Differentiable ℝ vInit) (hσInit : Differentiable ℝ σInit)
    (hσPlus : Differentiable ℝ σPlus)
    (hsupp_v : ∀ x ≥ x₀ - c₀ * t₀, vInit x = 0) (hsupp_σ : ∀ x ≥ x₀ - c₀ * t₀, σInit x = 0)
    (hσPlus_zero : ∀ s ≤ t₀, σPlus s = 0)
    (hode : ∀ t > 0,
      (1 + (ρ₀ * c₀) / (ρ₁ * c₁) +
          (deriv I.inertia t + I.inertiaDissip t) / (ρ₁ * c₁)) * σPlus t +
        2 * (ρ₀ * c₀) * initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * t) =
        -(I.inertia t / (ρ₁ * c₁)) * deriv σPlus t) :
    let v := analyticVelInertia x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit σPlus
    let σ := analyticStressInertia x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit σPlus
    IsWaveFieldOffOn (piecewiseConstantMedium x₀ ρ₀ c₀ ρ₁ c₁ hρ₀ hc₀ hρ₁ hc₁)
      x₀ (Ioi 0) (fun _ _ ↦ 0) v σ ∧
    (∀ t > 0, HasModulatedJumpAt I x₀ v σ t) ∧
    (∀ x < x₀, v x 0 = vInit x ∧ σ x 0 = σInit x) ∧
    (∀ x > x₀, v x 0 = 0 ∧ σ x 0 = 0) := by
  dsimp only
  let v := analyticVelInertia x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit σPlus
  let σ := analyticStressInertia x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit σPlus
  have hJR_d : Differentiable ℝ (initRiemannRight ρ₀ c₀ vInit σInit) := fun y ↦
    ((hvInit y).sub ((hσInit y).div_const (ρ₀ * c₀))).const_mul (1 / 2 : ℝ)
  have hJL_d : Differentiable ℝ (initRiemannLeft ρ₀ c₀ vInit σInit) := fun y ↦
    ((hvInit y).add ((hσInit y).div_const (ρ₀ * c₀))).const_mul (1 / 2 : ℝ)
  have hJR_z : ∀ y ≥ x₀ - c₀ * t₀, initRiemannRight ρ₀ c₀ vInit σInit y = 0 := fun y hy ↦ by
    simp [initRiemannRight_apply, hsupp_v y hy, hsupp_σ y hy]
  have hJL_z : ∀ y ≥ x₀ - c₀ * t₀, initRiemannLeft ρ₀ c₀ vInit σInit y = 0 := fun y hy ↦ by
    simp [initRiemannLeft_apply, hsupp_v y hy, hsupp_σ y hy]
  let fL : ℝ → ℝ := fun u ↦ if x₀ + c₀ * t₀ ≤ u then
      -(1 / (ρ₁ * c₁)) * σPlus ((u - x₀) / c₀) +
        (-1 : ℝ) * initRiemannRight ρ₀ c₀ vInit σInit (2 * x₀ - u)
    else initRiemannLeft ρ₀ c₀ vInit σInit u
  let fR1 : ℝ → ℝ := fun u ↦ -(σPlus ((x₀ - u) / c₁) / (ρ₁ * c₁))
  have hdA : ∀ x t, deltaAInertia x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit σPlus x t = fL (x + c₀ * t) := by
    intro x t; simp only [deltaAInertia, fL, travelTimeLeft_apply, neg_one_mul, ← sub_eq_add_neg]
    have harg : t - (x₀ - x) / c₀ = (x + c₀ * t - x₀) / c₀ := by field_simp [hc₀.ne']; ring
    have hiff : t₀ ≤ t - (x₀ - x) / c₀ ↔ x₀ + c₀ * t₀ ≤ x + c₀ * t := by
      rw [harg, le_div_iff₀ hc₀]; constructor <;> intro h <;> linarith
    split_ifs with h1 h2 h2
    · rw [harg, show x₀ - c₀ * ((x + c₀ * t - x₀) / c₀) = 2 * x₀ - (x + c₀ * t) by
        field_simp [hc₀.ne']; ring]
    · exact (h2 (hiff.mp h1)).elim
    · exact (h1 (hiff.mpr h2)).elim
    · rfl
  have hdB : ∀ x t, deltaBInertia x₀ ρ₁ c₁ t₀ σPlus x t = fR1 (x - c₁ * t) := fun x t ↦ by
    simp only [deltaBInertia, fR1, travelTimeRight_apply]
    rw [show (x₀ - (x - c₁ * t)) / c₁ = t - (x - x₀) / c₁ by field_simp [hc₁.ne']; ring]
    split_ifs with h
    · rfl
    · rw [hσPlus_zero _ (not_le.mp h).le, zero_div, neg_zero]
  have hfL_d : Differentiable ℝ fL := differentiable_reflected_wave hc₀ ht₀ hσPlus hJR_d hJL_d
    hσPlus_zero hJR_z hJL_z (by nlinarith) le_rfl
  have hfR1_d : Differentiable ℝ fR1 := fun u ↦
    (((hσPlus _).comp u (((differentiableAt_const x₀).sub differentiableAt_id).div_const
      c₁)).div_const (ρ₁ * c₁)).neg
  obtain ⟨hwave, htr⟩ := piecewise_dAlembert_wave_and_traces hρ₀ hc₀ hρ₁ hc₁ hJR_d hfL_d hfR1_d
    (v := v) (σ := σ)
    (fun x hx t ↦ by change (if x < x₀ then _ else _) = _; rw [ite_true_eq hx, hdA])
    (fun x hx t ↦ by change (if x < x₀ then _ else _) = _; rw [ite_true_eq hx, hdA])
    (fun x hx t ↦ by change (if x < x₀ then _ else _) = _; rw [ite_false_eq (not_lt_of_gt hx), hdB])
    (fun x hx t ↦ by change (if x < x₀ then _ else _) = _; rw [ite_false_eq (not_lt_of_gt hx), hdB])
  have hvalR : ∀ s, fR1 (x₀ - c₁ * s) = -(σPlus s / (ρ₁ * c₁)) := fun s ↦ by
    simp only [fR1]; rw [show (x₀ - (x₀ - c₁ * s)) / c₁ = s by field_simp [hc₁.ne']; ring]
  have hvalL : ∀ s > 0, fL (x₀ + c₀ * s) = -(1 / (ρ₁ * c₁)) * σPlus s -
      initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * s) := fun s hs ↦ by
    simp only [fL]; split_ifs with hge
    · rw [show (x₀ + c₀ * s - x₀) / c₀ = s by field_simp [hc₀.ne']; ring,
        show 2 * x₀ - (x₀ + c₀ * s) = x₀ - c₀ * s by ring]; ring
    · rw [hσPlus_zero s (by nlinarith [not_le.mp hge]), hJR_z _ (by nlinarith [not_le.mp hge]),
        hJL_z _ (by nlinarith [not_le.mp hge])]; ring
  have hmean_s : ∀ s > 0, meanAt (fun x ↦ v x s) x₀ = -(σPlus s / (ρ₁ * c₁)) := fun s hs ↦ by
    obtain ⟨hvr, hvl, _, _⟩ := htr s
    rw [meanAt_eq_of_tendsto hvr hvl, hvalR s, hvalL s hs, smul_eq_mul]; ring
  refine ⟨hwave, fun t ht ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨hvr, hvl, hσr, hσl⟩ := htr t
    have hMv : HasDerivAt (fun s ↦ I.inertia s * meanAt (fun x ↦ v x s) x₀)
        (deriv I.inertia t * (-(σPlus t / (ρ₁ * c₁))) +
          I.inertia t * (-(deriv σPlus t / (ρ₁ * c₁)))) t :=
      ((hMdiff t ht).hasDerivAt.mul
        (((hσPlus t).hasDerivAt.div_const (ρ₁ * c₁)).neg)).congr_of_eventuallyEq (by
          filter_upwards [lt_mem_nhds ht] with s hs
          simp only [Pi.mul_apply, Pi.neg_apply, hmean_s s hs])
    have hCσ : (fun s ↦ I.compliance s * meanAt (fun x ↦ σ x s) x₀) = fun _ ↦ 0 := by
      ext s; simp [hC s]
    rw [hasModulatedJumpAt_def]
    refine ⟨hasSideLimitsAt_iff.mpr ⟨⟨_, hvr⟩, ⟨_, hvl⟩⟩,
      hasSideLimitsAt_iff.mpr ⟨⟨_, hσr⟩, ⟨_, hσl⟩⟩,
      by rw [hCσ]; exact differentiableAt_const 0, hMv.differentiableAt, ?_, ?_⟩
    · rw [jumpAt_eq_of_tendsto hvr hvl, hvalR t, hvalL t ht, hCσ, deriv_const, hQC t, zero_mul,
        add_zero]; ring
    · rw [jumpAt_eq_of_tendsto hσr hσl, hvalR t, hvalL t ht, hMv.deriv, hmean_s t ht]
      have ho := hode t ht; field_simp [mul_ne_zero hρ₁.ne' hc₁.ne'] at ho ⊢; linarith
  · have hneg : ¬ t₀ ≤ travelTimeLeft x₀ c₀ x 0 := by
      simp only [travelTimeLeft_apply, not_le]; linarith [div_pos (sub_pos.mpr hx) hc₀]
    simp only [analyticVelInertia, analyticStressInertia, deltaAInertia, hx, hneg, ↓reduceIte,
      mul_zero, sub_zero, add_zero, initRiemannRight_apply, initRiemannLeft_apply]
    exact ⟨by ring, by field_simp [mul_ne_zero hρ₀.ne' hc₀.ne']; ring⟩
  · have hneg : ¬ t₀ ≤ travelTimeRight x₀ c₁ x 0 := by
      simp only [travelTimeRight_apply, not_le]; linarith [div_pos (sub_pos.mpr hx) hc₁]
    simp only [analyticVelInertia, analyticStressInertia, deltaBInertia, not_lt_of_gt hx, hneg,
      ↓reduceIte, mul_zero, and_self]

/-! ### Static-extreme dissipation envelope theorems -/

private theorem mem_uIcc_of_div_between {num dLo dMid dHi : ℝ}
    (hdLo : 0 < dLo) (h1 : dLo ≤ dMid) (h2 : dMid ≤ dHi) :
    num / dMid ∈ Set.uIcc (num / dLo) (num / dHi) := by
  have hdMid : 0 < dMid := lt_of_lt_of_le hdLo h1
  rcases le_or_gt 0 num with hnum | hnum
  · exact Set.mem_uIcc_of_ge
      (div_le_div_of_nonneg_left hnum hdMid h2) (div_le_div_of_nonneg_left hnum hdLo h1)
  · have ha := div_le_div_of_nonneg_left (by linarith : 0 ≤ -num) hdMid h2
    have hb := div_le_div_of_nonneg_left (by linarith : 0 ≤ -num) hdLo h1
    simp only [neg_div] at ha hb; exact Set.mem_uIcc_of_le (by linarith) (by linarith)

private theorem mem_uIcc_affine_map {a b yLo yMid yHi : ℝ} (h : yMid ∈ Set.uIcc yLo yHi) :
    a * yMid + b ∈ Set.uIcc (a * yLo + b) (a * yHi + b) := by
  rcases le_or_gt yLo yHi with hle | hgt
  · rw [Set.uIcc_of_le hle] at h
    rcases le_or_gt 0 a with ha | ha
    · exact Set.mem_uIcc_of_le (by nlinarith [h.1]) (by nlinarith [h.2])
    · exact Set.mem_uIcc_of_ge (by nlinarith [h.2]) (by nlinarith [h.1])
  · rw [Set.uIcc_of_ge hgt.le] at h
    rcases le_or_gt 0 a with ha | ha
    · exact Set.mem_uIcc_of_ge (by nlinarith [h.1]) (by nlinarith [h.2])
    · exact Set.mem_uIcc_of_le (by nlinarith [h.2]) (by nlinarith [h.1])

/-- Static-extreme envelope bound for pure compliance dissipation (`𝒞 = ℳ = 𝒬_M = 0`):
if `0 ≤ Qmin ≤ 𝒬_C(s) ≤ Qmax` for all `s`, then the transmitted trace `v^+(t)` and both
scattered fields `v(x, t)` and `σ(x, t)` lie pointwise inside the unordered interval determined
by the static extreme dissipation values `Qmin` and `Qmax`. -/
theorem pureComplianceDissip_mem_uIcc_static_extremes
    {x₀ ρ₀ c₀ ρ₁ c₁ t₀ Qmin Qmax : ℝ} {qC vInit σInit : ℝ → ℝ}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁)
    (hQmin : 0 ≤ Qmin) (hlo : ∀ s, Qmin ≤ qC s) (hhi : ∀ s, qC s ≤ Qmax) :
    let vP := pureComplianceDissipTrace x₀ ρ₀ c₀ ρ₁ c₁ vInit σInit qC
    let vPMin := pureComplianceDissipTrace x₀ ρ₀ c₀ ρ₁ c₁ vInit σInit (fun _ ↦ Qmin)
    let vPMax := pureComplianceDissipTrace x₀ ρ₀ c₀ ρ₁ c₁ vInit σInit (fun _ ↦ Qmax)
    (∀ t, vP t ∈ Set.uIcc (vPMin t) (vPMax t)) ∧
    ∀ x ≠ x₀, ∀ t ≥ 0,
      analyticVelCompliance x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit vP x t ∈
        Set.uIcc (analyticVelCompliance x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit vPMin x t)
          (analyticVelCompliance x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit vPMax x t) ∧
      analyticStressCompliance x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit vP x t ∈
        Set.uIcc (analyticStressCompliance x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit vPMin x t)
          (analyticStressCompliance x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit vPMax x t) := by
  dsimp only
  set vP := pureComplianceDissipTrace x₀ ρ₀ c₀ ρ₁ c₁ vInit σInit qC
  set vPMin := pureComplianceDissipTrace x₀ ρ₀ c₀ ρ₁ c₁ vInit σInit (fun _ ↦ Qmin)
  set vPMax := pureComplianceDissipTrace x₀ ρ₀ c₀ ρ₁ c₁ vInit σInit (fun _ ↦ Qmax)
  have htrace : ∀ s, vP s ∈ Set.uIcc (vPMin s) (vPMax s) := fun s ↦ by
    simp only [vP, vPMin, vPMax, pureComplianceDissipTrace_apply]
    have hZ₁ : 0 < ρ₁ * c₁ := mul_pos hρ₁ hc₁
    have hdLo : 0 < 1 + (ρ₁ * c₁) / (ρ₀ * c₀) + ρ₁ * c₁ * Qmin := by
      have := div_pos hZ₁ (mul_pos hρ₀ hc₀); have := mul_nonneg hZ₁.le hQmin; linarith
    exact mem_uIcc_of_div_between hdLo
      (by linarith [mul_le_mul_of_nonneg_left (hlo s) hZ₁.le])
      (by linarith [mul_le_mul_of_nonneg_left (hhi s) hZ₁.le])
  refine ⟨htrace, fun x _ t _ ↦ ?_⟩
  simp only [analyticVelCompliance, analyticStressCompliance, deltaACompliance, deltaBCompliance]
  split_ifs with hx htA htB
  · set j0 := initRiemannRight ρ₀ c₀ vInit σInit (x - c₀ * t)
    set jA := initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * travelTimeLeft x₀ c₀ x t)
    have hEqV : ∀ y : ℝ, j0 + (-((ρ₁ * c₁) / (ρ₀ * c₀)) * y + jA) =
        -((ρ₁ * c₁) / (ρ₀ * c₀)) * y + (j0 + jA) := fun y ↦ by ring
    have hEqS : ∀ y : ℝ, -(ρ₀ * c₀) * j0 + ρ₀ * c₀ * (-((ρ₁ * c₁) / (ρ₀ * c₀)) * y + jA) =
        -(ρ₁ * c₁) * y + (-(ρ₀ * c₀) * j0 + (ρ₀ * c₀) * jA) := fun y ↦ by
      field_simp [mul_ne_zero hρ₀.ne' hc₀.ne']; ring
    rw [hEqV, hEqV, hEqV, hEqS, hEqS, hEqS]
    exact ⟨mem_uIcc_affine_map (htrace _), mem_uIcc_affine_map (htrace _)⟩
  · exact ⟨Set.left_mem_uIcc, Set.left_mem_uIcc⟩
  · have h2 := mem_uIcc_affine_map (a := -(ρ₁ * c₁)) (b := 0) (htrace (travelTimeRight x₀ c₁ x t))
    simp only [add_zero] at h2; exact ⟨htrace _, h2⟩
  · exact ⟨Set.left_mem_uIcc, Set.left_mem_uIcc⟩

/-- Static-extreme envelope bound for pure inertia dissipation (`𝒞 = ℳ = 𝒬_C = 0`):
if `0 ≤ Qmin ≤ 𝒬_M(s) ≤ Qmax` for all `s`, then the transmitted stress trace `σ^+(t)` and both
scattered fields `v(x, t)` and `σ(x, t)` lie pointwise inside the unordered interval determined
by the static extreme dissipation values `Qmin` and `Qmax`. -/
theorem pureInertiaDissip_mem_uIcc_static_extremes
    {x₀ ρ₀ c₀ ρ₁ c₁ t₀ Qmin Qmax : ℝ} {qM vInit σInit : ℝ → ℝ}
    (hρ₀ : 0 < ρ₀) (hc₀ : 0 < c₀) (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁)
    (hQmin : 0 ≤ Qmin) (hlo : ∀ s, Qmin ≤ qM s) (hhi : ∀ s, qM s ≤ Qmax) :
    let σP := pureInertiaDissipTrace x₀ ρ₀ c₀ ρ₁ c₁ vInit σInit qM
    let σPMin := pureInertiaDissipTrace x₀ ρ₀ c₀ ρ₁ c₁ vInit σInit (fun _ ↦ Qmin)
    let σPMax := pureInertiaDissipTrace x₀ ρ₀ c₀ ρ₁ c₁ vInit σInit (fun _ ↦ Qmax)
    (∀ t, σP t ∈ Set.uIcc (σPMin t) (σPMax t)) ∧
    ∀ x ≠ x₀, ∀ t ≥ 0,
      analyticVelInertia x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit σP x t ∈
        Set.uIcc (analyticVelInertia x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit σPMin x t)
          (analyticVelInertia x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit σPMax x t) ∧
      analyticStressInertia x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit σP x t ∈
        Set.uIcc (analyticStressInertia x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit σPMin x t)
          (analyticStressInertia x₀ ρ₀ c₀ ρ₁ c₁ t₀ vInit σInit σPMax x t) := by
  dsimp only
  set σP := pureInertiaDissipTrace x₀ ρ₀ c₀ ρ₁ c₁ vInit σInit qM
  set σPMin := pureInertiaDissipTrace x₀ ρ₀ c₀ ρ₁ c₁ vInit σInit (fun _ ↦ Qmin)
  set σPMax := pureInertiaDissipTrace x₀ ρ₀ c₀ ρ₁ c₁ vInit σInit (fun _ ↦ Qmax)
  have htrace : ∀ s, σP s ∈ Set.uIcc (σPMin s) (σPMax s) := fun s ↦ by
    simp only [σP, σPMin, σPMax, pureInertiaDissipTrace_apply]
    have hZ₁ : 0 < ρ₁ * c₁ := mul_pos hρ₁ hc₁
    have hdLo : 0 < 1 + (ρ₀ * c₀) / (ρ₁ * c₁) + Qmin / (ρ₁ * c₁) := by
      have := div_pos (mul_pos hρ₀ hc₀) hZ₁; have := div_nonneg hQmin hZ₁.le; linarith
    exact mem_uIcc_of_div_between hdLo
      (by linarith [div_le_div_of_nonneg_right (hlo s) hZ₁.le])
      (by linarith [div_le_div_of_nonneg_right (hhi s) hZ₁.le])
  refine ⟨htrace, fun x _ t _ ↦ ?_⟩
  simp only [analyticVelInertia, analyticStressInertia, deltaAInertia, deltaBInertia]
  split_ifs with hx htA htB
  · set j0 := initRiemannRight ρ₀ c₀ vInit σInit (x - c₀ * t)
    set jA := initRiemannRight ρ₀ c₀ vInit σInit (x₀ - c₀ * travelTimeLeft x₀ c₀ x t)
    have hEqV : ∀ y : ℝ, j0 + (-(1 / (ρ₁ * c₁)) * y - jA) =
        -(1 / (ρ₁ * c₁)) * y + (j0 - jA) := fun y ↦ by ring
    have hEqS : ∀ y : ℝ, -(ρ₀ * c₀) * j0 + ρ₀ * c₀ * (-(1 / (ρ₁ * c₁)) * y - jA) =
        -((ρ₀ * c₀) / (ρ₁ * c₁)) * y + (-(ρ₀ * c₀) * j0 - (ρ₀ * c₀) * jA) := fun y ↦ by ring
    rw [hEqV, hEqV, hEqV, hEqS, hEqS, hEqS]
    exact ⟨mem_uIcc_affine_map (htrace _), mem_uIcc_affine_map (htrace _)⟩
  · exact ⟨Set.left_mem_uIcc, Set.left_mem_uIcc⟩
  · have h1 := mem_uIcc_affine_map (a := -(1 / (ρ₁ * c₁))) (b := 0)
      (htrace (travelTimeRight x₀ c₁ x t))
    have hEqV : ∀ y : ℝ, -(1 / (ρ₁ * c₁)) * y + 0 = -(y / (ρ₁ * c₁)) := fun y ↦ by ring
    have hEqS : ∀ y : ℝ, -(ρ₁ * c₁) * -(y / (ρ₁ * c₁)) = y := fun y ↦ by
      field_simp [mul_ne_zero hρ₁.ne' hc₁.ne']
    rw [hEqV, hEqV, hEqV] at h1
    exact ⟨h1, by rw [hEqS, hEqS, hEqS]; exact htrace _⟩
  · exact ⟨Set.left_mem_uIcc, Set.left_mem_uIcc⟩

end Papers.arxiv_2503_23129
