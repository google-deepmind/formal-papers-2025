module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Yang, Fabrice Deluzet, "Multiscale
   numerical methods for isothermal fluid models of confined plasmas", arXiv:2502.19436 (v1),
   https://arxiv.org/abs/2502.19436v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Bi-Fluid Isothermal Electrostatic Plasma Model, Scaling Regimes, and Mobility Matrices

Formalizes Section 2, Section 3.1 mobility algebra, Appendix A, and Appendix B of Chang Yang and
Fabrice Deluzet, *Multiscale numerical methods for isothermal fluid models of confined plasmas*
(`arXiv:2502.19436v1`), under standard Lean axioms.

## Main declarations
- **Sec. 2.1**: `Species`, `chargeSign`, `particleCharge`, `isothermalPressure`,
  `dimensionlessPressure`, `euclCross`, `spatialDiv`, `momentumFluxDiv`,
  `DimensionalPoissonEq`, `ContinuityEq`, `DimensionalMomentumEq`.
- **Sec. 2.1 & App. A**: `debyeLength`, `cyclotronFreq`, `soundSpeed`, `rescaledDebyeLength`,
  `energyRatioEta`, `machNumber`, `collisionNumber`, `collisionNumberPrinted`, `cyclotronNumber`,
  `DimensionlessPoissonEq`, `DimensionlessMomentumEq`, `poisson_rescaling_coeff`,
  `dimensionalPoissonEq_iff_dimensionlessPoissonEq`, `continuityEq_rescaled_iff`,
  `momentum_inertia_rescaling_coeff`, `momentum_lorentz_rescaling_coeff`,
  `momentum_collision_rescaling_coeff`, `dimensionalMomentumEq_iff_dimensionlessMomentumEq`,
  `collisionNumberPrinted_rescaling_ne`, `collisionNumberPrinted_hitPsi_ne`.
- **Sec. 2.2**: `epsMach`, `epsCyclotron`, `electronPerpDrift`,
  `electronPerpDrift_eq_of_drift_balance`, `drift_balance_of_electronPerpDrift`,
  `electronPerpDrift_of_dimensionlessMomentumEq`, `dotProduct_electronPerpDrift_right`,
  `tendsto_electronPerpDrift_zero`, `boltzmann_parallel_iff`, `boltzmannDensity`,
  `hasDerivAt_boltzmannDensity`, `dimensionlessPoissonEq_zero_iff`.
- **Sec. 3.1 & App. B**: `alignedB`, `magCrossMatrix`, `magCrossMatrix_mulVec`,
  `magCrossMatrix_eq_neg_crossProductMatrix`, `electronMobilityMatrix`, `perpMobilityMatrix`,
  `lorentzMatrix_mul_electronMobilityMatrix`, `electronMobilityMatrix_mul_lorentzMatrix`,
  `isUnit_electronMobilityMatrix`, `electron_momentum_step_iff`, `parallelComp`, `perpComp`,
  `perpComp_electronMobilityMatrix_mulVec`, `collisionalDragFactor`, `collisionalMobilityMatrix`,
  `collisionalMobilityMatrix_electron_zero`,
  `collisionalLorentzMatrix_mul_collisionalMobilityMatrix`,
  `collisionalMobilityMatrix_mul_collisionalLorentzMatrix`, `collisional_momentum_step_iff`,
  `collisional_parallel_momentum_step`, `collisionalDragFactor_inv_bounds`.

## Source correspondence
`paper-arxiv.tex` (`arXiv:2502.19436v1`): Section 2 (lines 131–244: Eqs. (2.1a)–(2.1c), Table 1,
Eqs. (2.3a)–(2.3e), and Eqs. (2.4a)–(2.4b)), Section 3.1 (lines 249–325: Eqs. (3.1a)–(3.1c),
Eqs. (3.2a)–(3.2b), and Eqs. (3.4a)–(3.4d)), Appendix A (lines 1056–1119: Table 2), and
Appendix B (lines 1120–1178: collisional continuity and momentum systems).

## Formalization Notes
- Table 1 (`paper-arxiv.tex:194`, `arXiv:2502.19436v1`) prints
  `\kappa_\alpha = \bar\nu_\alpha / \bar t`, whereas rescaling Eqs. (2.1a)–(2.1c)
  (`paper-arxiv.tex:137–146`) to Eqs. (2.3b) and (2.3d) (`paper-arxiv.tex:210, 218`) requires
  `\kappa_\alpha = \bar\nu_\alpha \bar t` (`momentum_collision_rescaling_coeff`,
  `dimensionalMomentumEq_iff_dimensionlessMomentumEq`, `collisionNumberPrinted_rescaling_ne`,
  `collisionNumberPrinted_hitPsi_ne`).
- Following Table 2 (`paper-arxiv.tex:1092`, `\bar T = \bar T_\alpha`),
  `dimensionalMomentumEq_iff_dimensionlessMomentumEq` uses the shared temperature scale `TeBar`
  so both species share `\eta = (e \bar\phi)/(k_B \bar T_e)` from Table 1
  (`paper-arxiv.tex:190`).
-/

public section

namespace Papers.arxiv_2502_19436
open Matrix Filter
open scoped Topology Laplacian
/-! ### 1. Species and Continuous Isothermal Electrostatic Fluid Operators -/

/-- Charged fluid species in the bi-fluid plasma model: ions (`ion`) and electrons (`electron`). -/
inductive Species : Type | ion | electron deriving DecidableEq, Repr
/-- Finite enumeration of the two plasma species. -/
instance instFintypeSpecies : Fintype Species where
  elems := {.ion, .electron}
  complete α := by cases α <;> simp

/-- Dimensionless charge sign `q̄_α ∈ {+1, -1}` associated with species `α`. -/
def chargeSign : Species → ℝ | .ion => 1 | .electron => -1
@[simp, grind =] theorem chargeSign_ion : chargeSign .ion = 1 := by rfl
@[simp, grind =] theorem chargeSign_electron : chargeSign .electron = -1 := by rfl
@[simp, grind =] theorem chargeSign_sq (α : Species) : chargeSign α ^ 2 = 1 := by
  cases α <;> norm_num
@[simp] theorem chargeSign_ne_zero (α : Species) : chargeSign α ≠ 0 := by cases α <;> norm_num

/-- Signed particle charge `q_α = ±e` for elementary charge `eCharge` and species `α`. -/
def particleCharge (eCharge : ℝ) (α : Species) : ℝ := chargeSign α * eCharge
theorem particleCharge_def (eCharge : ℝ) (α : Species) :
    particleCharge eCharge α = chargeSign α * eCharge := by rfl
@[simp] theorem particleCharge_ion (eCharge : ℝ) : particleCharge eCharge .ion = eCharge := by
  simp [particleCharge]
@[simp] theorem particleCharge_electron (eCharge : ℝ) :
    particleCharge eCharge .electron = -eCharge := by simp [particleCharge]

/-- Dimensional isothermal pressure `P_α = n_α k_B T_α`. -/
def isothermalPressure (kB T n : ℝ) : ℝ := n * kB * T
theorem isothermalPressure_def (kB T n : ℝ) : isothermalPressure kB T n = n * kB * T := by rfl
@[simp] theorem isothermalPressure_zero (kB T : ℝ) : isothermalPressure kB T 0 = 0 := by
  simp [isothermalPressure]
/-- Dimensionless isothermal pressure `P_α = n_α T_α`. -/
def dimensionlessPressure (T n : ℝ) : ℝ := n * T
theorem dimensionlessPressure_def (T n : ℝ) : dimensionlessPressure T n = n * T := by rfl
@[simp] theorem dimensionlessPressure_zero (T : ℝ) : dimensionlessPressure T 0 = 0 := by
  simp [dimensionlessPressure]
/-- Three-dimensional cross product on `EuclideanSpace ℝ (Fin 3)`. -/
def euclCross (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)
@[simp] theorem euclCross_ofLp (u v : EuclideanSpace ℝ (Fin 3)) :
    (euclCross u v).ofLp = u.ofLp ⨯₃ v.ofLp := by rfl

/-- Spatial divergence `∇ · F` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def spatialDiv (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, lineDeriv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1)
/-- Spatial divergence `∇ · (n u ⊗ u)` of the convective momentum-flux tensor. -/
noncomputable def momentumFluxDiv (n : EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ spatialDiv (fun y ↦ (n y * u y i) • u y) x

/-- Pointwise dimensional Poisson equation `-Δφ(x) = (e / ε_0) (n_i(x) - n_e(x))`. -/
def DimensionalPoissonEq (eCharge ε0 : ℝ) (φ ni ne : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : Prop :=
  -Laplacian.laplacian φ x = (eCharge / ε0) * (ni x - ne x)
/-- Pointwise species continuity equation `∂_t n(t, x) + ∇ · (n u)(t, x) = S(t, x)`. -/
def ContinuityEq (n : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (S : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Prop :=
  deriv (fun s ↦ n s x) t + spatialDiv (fun y ↦ n t y • u t y) x = S t x
/-- Pointwise dimensional momentum conservation equation for species `α`. -/
def DimensionalMomentumEq (α : Species) (eCharge kB m T ν : ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u E B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Prop :=
  m • (deriv (fun s ↦ n s x • u s x) t + momentumFluxDiv (n t) (u t) x) +
      gradient (fun y ↦ isothermalPressure kB T (n t y)) x =
    (particleCharge eCharge α * n t x) • (E t x + euclCross (u t x) (B t x)) -
      (m * ν * n t x) • u t x

/-! ### 2. Characteristic Scales, Dimensionless System, and Rescaling Identities -/

/-- Electron Debye length `λ_D = √((ε_0 k_B T̄_e) / (e^2 n̄))`. -/
noncomputable def debyeLength (ε0 kB TeBar eCharge nBar : ℝ) : ℝ :=
  Real.sqrt ((ε0 * kB * TeBar) / (eCharge ^ 2 * nBar))
/-- Species cyclotron frequency `ω_{c,α} = (e B̄) / m_α`. -/
noncomputable def cyclotronFreq (eCharge BBar m : ℝ) : ℝ := (eCharge * BBar) / m
/-- Species isothermal sound speed `C_{s,α} = √((k_B T̄_α) / m_α)`. -/
noncomputable def soundSpeed (kB TBar m : ℝ) : ℝ := Real.sqrt ((kB * TBar) / m)
/-- Rescaled dimensionless Debye length `λ = λ_D / x̄`. -/
noncomputable def rescaledDebyeLength (lamD xBar : ℝ) : ℝ := lamD / xBar
/-- Electric-to-electron-thermal energy ratio `η = (e φ̄) / (k_B T̄_e)`. -/
noncomputable def energyRatioEta (eCharge φBar kB TeBar : ℝ) : ℝ := (eCharge * φBar) / (kB * TeBar)
/-- Species Mach number `M_α = ū / C_{s,α}`. -/
noncomputable def machNumber (uBar Cs : ℝ) : ℝ := uBar / Cs
/-- Physically consistent dimensionless collision number `κ_α = ν̄_α t̄`. -/
noncomputable def collisionNumber (νBar tBar : ℝ) : ℝ := νBar * tBar
/-- Quotient `ν̄_α / t̄` printed for `κ_α` in the characteristic-parameter table. -/
noncomputable def collisionNumberPrinted (νBar tBar : ℝ) : ℝ := νBar / tBar
/-- Dimensionless cyclotron rotation number `Ω_α = ω_{c,α} t̄`. -/
noncomputable def cyclotronNumber (ωc tBar : ℝ) : ℝ := ωc * tBar

/-- Pointwise dimensionless Poisson equation `-(λ^2 η) Δφ(x) = n_i(x) - n_e(x)`. -/
def DimensionlessPoissonEq (lam η : ℝ) (φ ni ne : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : Prop :=
  -(lam ^ 2 * η) * Laplacian.laplacian φ x = ni x - ne x
/-- Pointwise dimensionless momentum equation for species `α`. -/
def DimensionlessMomentumEq (α : Species) (M T η Ω κ : ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u E B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Prop :=
  (M ^ 2) • (deriv (fun s ↦ n s x • u s x) t + momentumFluxDiv (n t) (u t) x) +
      gradient (fun y ↦ dimensionlessPressure T (n t y)) x =
    (chargeSign α * η * n t x) • E t x +
      (chargeSign α * M ^ 2 * Ω * n t x) • euclCross (u t x) (B t x) -
      (M ^ 2 * κ * n t x) • u t x

/-- Nondimensionalizing `-Δφ = (e / ε_0)(n_i - n_e)` by `x̄`, `φ̄`, `n̄` gives `1 / (λ^2 η)`. -/
theorem poisson_rescaling_coeff {ε0 kB TeBar eCharge nBar xBar φBar : ℝ}
    (hε0 : 0 < ε0) (hkB : 0 < kB) (hTe : 0 < TeBar) (he : 0 < eCharge)
    (hn : 0 < nBar) (hx : 0 < xBar) (hφ : 0 < φBar) :
    (xBar ^ 2 / φBar) * (eCharge / ε0) * nBar =
      1 / (rescaledDebyeLength (debyeLength ε0 kB TeBar eCharge nBar) xBar ^ 2 *
        energyRatioEta eCharge φBar kB TeBar) := by
  have hrad : 0 ≤ (ε0 * kB * TeBar) / (eCharge ^ 2 * nBar) := by positivity
  simp only [rescaledDebyeLength, debyeLength, energyRatioEta, div_pow, Real.sq_sqrt hrad]
  field_simp

private lemma laplacian_const_mul_comp_smul {c s : ℝ} (hc : c ≠ 0)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Laplacian.laplacian (fun y ↦ c * f (s • y)) x = c * s ^ 2 * Laplacian.laplacian f (s • x) := by
  let l : ℝ ≃L[ℝ] ℝ := Units.mk0 c hc • ContinuousLinearEquiv.refl ℝ ℝ
  have hl : (fun y ↦ c * f (s • y)) = l ∘ fun y ↦ f (s • y) := by
    ext y; simp [l, ContinuousLinearEquiv.smul_apply]
  rw [hl, InnerProductSpace.laplacian_CLE_comp_left, Function.comp_apply,
    TauCeti.laplacian_comp_smul_right]; simp [l, ContinuousLinearEquiv.smul_apply]; ring

private lemma lineDeriv_const_mul_comp_smul (c s : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    lineDeriv ℝ (fun y ↦ c * f (s • y)) x v = c * s * lineDeriv ℝ f (s • x) v := by
  simp only [lineDeriv]
  let g : ℝ → ℝ := fun r ↦ f (s • x + r • v)
  have hfun : (fun t : ℝ ↦ c * f (s • (x + t • v))) = c • fun t : ℝ ↦ g (s * t) := by
    ext t; simp [g, smul_add, smul_smul]
  rw [hfun, deriv_const_smul_field, deriv_comp_mul_left (f := g)]; simp [g, mul_assoc]

private lemma spatialDiv_const_smul_comp_smul (c s : ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv (fun y ↦ c • F (s • y)) x = (c * s) * spatialDiv F (s • x) := by
  rw [spatialDiv, spatialDiv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    lineDeriv_const_mul_comp_smul c s (fun y ↦ (F y).ofLp i) x (EuclideanSpace.single i 1)

private lemma gradient_const_mul_comp_smul (c s : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun y ↦ c * f (s • y)) x = (c * s) • gradient f (s • x) := by
  have hf : (fun y ↦ c * f (s • y)) = c • fun y ↦ f (s • y) := rfl
  rw [gradient, gradient, hf, fderiv_const_smul_field, Pi.smul_apply,
    fderiv_comp_smul, map_smul, map_smul, smul_smul]

/-- Pointwise equivalence between `DimensionalPoissonEq` and `DimensionlessPoissonEq` under the
characteristic length, potential, and density rescalings `x̄`, `φ̄`, `n̄`. -/
theorem dimensionalPoissonEq_iff_dimensionlessPoissonEq {ε0 kB TeBar eCharge nBar xBar φBar : ℝ}
    (hε0 : 0 < ε0) (hkB : 0 < kB) (hTe : 0 < TeBar) (he : 0 < eCharge)
    (hn : 0 < nBar) (hx : 0 < xBar) (hφ : 0 < φBar)
    (φ ni ne : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    DimensionalPoissonEq eCharge ε0 (fun y ↦ φBar * φ (xBar⁻¹ • y))
        (fun y ↦ nBar * ni (xBar⁻¹ • y)) (fun y ↦ nBar * ne (xBar⁻¹ • y)) x ↔
      DimensionlessPoissonEq (rescaledDebyeLength (debyeLength ε0 kB TeBar eCharge nBar) xBar)
        (energyRatioEta eCharge φBar kB TeBar) φ ni ne (xBar⁻¹ • x) := by
  rw [DimensionalPoissonEq, DimensionlessPoissonEq, laplacian_const_mul_comp_smul hφ.ne']
  have hcoeff := poisson_rescaling_coeff hε0 hkB hTe he hn hx hφ
  set L := rescaledDebyeLength (debyeLength ε0 kB TeBar eCharge nBar) xBar ^ 2 *
    energyRatioEta eCharge φBar kB TeBar
  have hL : 0 < L := mul_pos (sq_pos_of_pos (div_pos (Real.sqrt_pos.mpr (by positivity)) hx))
    (by unfold energyRatioEta; positivity)
  have hrel : eCharge / ε0 * nBar = φBar * xBar⁻¹ ^ 2 / L := by
    field_simp at hcoeff ⊢; linarith
  rw [show nBar * ni (xBar⁻¹ • x) - nBar * ne (xBar⁻¹ • x) =
      nBar * (ni (xBar⁻¹ • x) - ne (xBar⁻¹ • x)) by ring, ← mul_assoc, hrel]
  constructor <;> intro h
  · field_simp at h; simp only [one_div] at h; linarith
  · rw [← h]; field_simp

/-- Pointwise equivalence between dimensional and dimensionless `ContinuityEq` under characteristic
scales `x̄`, `t̄`, `n̄`, `ū = x̄ / t̄`, and `S̄ = n̄ / t̄`. -/
theorem continuityEq_rescaled_iff {nBar xBar tBar : ℝ} (hn : 0 < nBar) (hx : 0 < xBar)
    (ht : 0 < tBar) (n S : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ContinuityEq (fun s y ↦ nBar * n (tBar⁻¹ * s) (xBar⁻¹ • y))
        (fun s y ↦ (xBar / tBar) • u (tBar⁻¹ * s) (xBar⁻¹ • y))
        (fun s y ↦ (nBar / tBar) * S (tBar⁻¹ * s) (xBar⁻¹ • y)) t x ↔
      ContinuityEq n u S (tBar⁻¹ * t) (xBar⁻¹ • x) := by
  simp only [ContinuityEq]
  have hd : deriv (fun s ↦ nBar * n (tBar⁻¹ * s) (xBar⁻¹ • x)) t =
      (nBar / tBar) * deriv (fun s ↦ n s (xBar⁻¹ • x)) (tBar⁻¹ * t) := by
    let g : ℝ → ℝ := fun r ↦ n r (xBar⁻¹ • x)
    change deriv (nBar • fun s ↦ g (tBar⁻¹ * s)) t = (nBar / tBar) * deriv g (tBar⁻¹ * t)
    rw [deriv_const_smul_field, deriv_comp_mul_left (f := g)]; simp [div_eq_mul_inv, mul_assoc]
  have hdiv : spatialDiv (fun y ↦ (nBar * n (tBar⁻¹ * t) (xBar⁻¹ • y)) •
        (xBar / tBar) • u (tBar⁻¹ * t) (xBar⁻¹ • y)) x =
      (nBar / tBar) * spatialDiv (fun y ↦ n (tBar⁻¹ * t) y • u (tBar⁻¹ * t) y) (xBar⁻¹ • x) := by
    have hfun : (fun y ↦ (nBar * n (tBar⁻¹ * t) (xBar⁻¹ • y)) •
        (xBar / tBar) • u (tBar⁻¹ * t) (xBar⁻¹ • y)) =
        fun y ↦ (nBar * (xBar / tBar)) •
          (n (tBar⁻¹ * t) (xBar⁻¹ • y) • u (tBar⁻¹ * t) (xBar⁻¹ • y)) := by
      ext y i; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [hfun, spatialDiv_const_smul_comp_smul (nBar * (xBar / tBar)) xBar⁻¹
      (fun y ↦ n (tBar⁻¹ * t) y • u (tBar⁻¹ * t) y) x,
      show nBar * (xBar / tBar) * xBar⁻¹ = nBar / tBar by field_simp]
  rw [hd, hdiv, ← mul_add]
  exact mul_right_inj' (div_pos hn ht).ne'

/-- Dividing the inertial force scale `m ((x̄ / t̄) / t̄)` by `k_B T̄ / x̄` gives `M^2`. -/
theorem momentum_inertia_rescaling_coeff {m kB TBar xBar tBar : ℝ}
    (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < TBar) (hx : 0 < xBar) (ht : 0 < tBar) :
    (m * ((xBar / tBar) / tBar)) / (kB * TBar / xBar) =
      machNumber (xBar / tBar) (soundSpeed kB TBar m) ^ 2 := by
  have hrad : 0 ≤ (kB * TBar) / m := by positivity
  simp only [machNumber, soundSpeed, div_pow, Real.sq_sqrt hrad]; field_simp
/-- Dividing the magnetic Lorentz force scale `e (x̄ / t̄) B̄` by `k_B T̄ / x̄` gives `M^2 Ω`. -/
theorem momentum_lorentz_rescaling_coeff {eCharge BBar m kB TBar xBar tBar : ℝ}
    (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < TBar) (hx : 0 < xBar) (ht : 0 < tBar) :
    (eCharge * (xBar / tBar) * BBar) / (kB * TBar / xBar) =
      machNumber (xBar / tBar) (soundSpeed kB TBar m) ^ 2 *
        cyclotronNumber (cyclotronFreq eCharge BBar m) tBar := by
  have hrad : 0 ≤ (kB * TBar) / m := by positivity
  simp only [machNumber, soundSpeed, cyclotronNumber, cyclotronFreq, div_pow, Real.sq_sqrt hrad]
  field_simp
/-- Dividing the collisional drag scale `m ν̄ (x̄ / t̄)` by `k_B T̄ / x̄` gives `M^2 κ`. -/
theorem momentum_collision_rescaling_coeff {m νBar kB TBar xBar tBar : ℝ}
    (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < TBar) (hx : 0 < xBar) (ht : 0 < tBar) :
    (m * νBar * (xBar / tBar)) / (kB * TBar / xBar) =
      machNumber (xBar / tBar) (soundSpeed kB TBar m) ^ 2 * collisionNumber νBar tBar := by
  have hrad : 0 ≤ (kB * TBar) / m := by positivity
  simp only [machNumber, soundSpeed, collisionNumber, div_pow, Real.sq_sqrt hrad]; field_simp

/-- Pointwise equivalence between `DimensionalMomentumEq` and `DimensionlessMomentumEq` under
characteristic scales `x̄, t̄, n̄, φ̄, B̄, T̄_e, ν̄` when `T̄_α = T̄_e` and `κ_α = ν̄_α t̄`. -/
theorem dimensionalMomentumEq_iff_dimensionlessMomentumEq (α : Species)
    {eCharge kB m T TeBar νBar nBar xBar tBar φBar BBar : ℝ}
    (hm : 0 < m) (hkB : 0 < kB) (hTe : 0 < TeBar) (hn : 0 < nBar)
    (hx : 0 < xBar) (ht : 0 < tBar)
    (n : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (u E B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    DimensionalMomentumEq α eCharge kB m (TeBar * T) νBar
        (fun s y ↦ nBar * n (tBar⁻¹ * s) (xBar⁻¹ • y))
        (fun s y ↦ (xBar / tBar) • u (tBar⁻¹ * s) (xBar⁻¹ • y))
        (fun s y ↦ (φBar / xBar) • E (tBar⁻¹ * s) (xBar⁻¹ • y))
        (fun s y ↦ BBar • B (tBar⁻¹ * s) (xBar⁻¹ • y)) t x ↔
      DimensionlessMomentumEq α (machNumber (xBar / tBar) (soundSpeed kB TeBar m)) T
        (energyRatioEta eCharge φBar kB TeBar)
        (cyclotronNumber (cyclotronFreq eCharge BBar m) tBar) (collisionNumber νBar tBar)
        n u E B (tBar⁻¹ * t) (xBar⁻¹ • x) := by
  set F0 := nBar * kB * TeBar / xBar
  have hF0 : 0 < F0 := by positivity
  have hd : deriv (fun s ↦ (nBar * n (tBar⁻¹ * s) (xBar⁻¹ • x)) •
        (xBar / tBar) • u (tBar⁻¹ * s) (xBar⁻¹ • x)) t =
      (nBar * (xBar / tBar) * tBar⁻¹) •
        deriv (fun s ↦ n s (xBar⁻¹ • x) • u s (xBar⁻¹ • x)) (tBar⁻¹ * t) := by
    let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun r ↦ n r (xBar⁻¹ • x) • u r (xBar⁻¹ • x)
    have hf : (fun s ↦ (nBar * n (tBar⁻¹ * s) (xBar⁻¹ • x)) •
        (xBar / tBar) • u (tBar⁻¹ * s) (xBar⁻¹ • x)) =
        (nBar * (xBar / tBar)) • fun s ↦ g (tBar⁻¹ * s) := by
      ext s i; simp only [g, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hf, deriv_const_smul_field, deriv_comp_mul_left (f := g), smul_smul]
  have hmflux : momentumFluxDiv (fun y ↦ nBar * n (tBar⁻¹ * t) (xBar⁻¹ • y))
        (fun y ↦ (xBar / tBar) • u (tBar⁻¹ * t) (xBar⁻¹ • y)) x =
      (nBar * (xBar / tBar) ^ 2 * xBar⁻¹) •
        momentumFluxDiv (n (tBar⁻¹ * t)) (u (tBar⁻¹ * t)) (xBar⁻¹ • x) := by
    ext i; simp only [momentumFluxDiv, PiLp.smul_apply, smul_eq_mul]
    have hfun : (fun y ↦ (nBar * n (tBar⁻¹ * t) (xBar⁻¹ • y) *
          ((xBar / tBar) * (u (tBar⁻¹ * t) (xBar⁻¹ • y)).ofLp i)) •
          (xBar / tBar) • u (tBar⁻¹ * t) (xBar⁻¹ • y)) =
        fun y ↦ (nBar * (xBar / tBar) ^ 2) •
          ((n (tBar⁻¹ * t) (xBar⁻¹ • y) * (u (tBar⁻¹ * t) (xBar⁻¹ • y)).ofLp i) •
            u (tBar⁻¹ * t) (xBar⁻¹ • y)) := by
      ext y j; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [hfun]
    exact spatialDiv_const_smul_comp_smul (nBar * (xBar / tBar) ^ 2) xBar⁻¹
      (fun y ↦ (n (tBar⁻¹ * t) y * (u (tBar⁻¹ * t) y).ofLp i) • u (tBar⁻¹ * t) y) x
  have hgrad : gradient (fun y ↦ isothermalPressure kB (TeBar * T)
        (nBar * n (tBar⁻¹ * t) (xBar⁻¹ • y))) x =
      F0 • gradient (fun y ↦ dimensionlessPressure T (n (tBar⁻¹ * t) y)) (xBar⁻¹ • x) := by
    have hp : (fun y ↦ isothermalPressure kB (TeBar * T) (nBar * n (tBar⁻¹ * t) (xBar⁻¹ • y))) =
        fun y ↦ (nBar * kB * TeBar) *
          dimensionlessPressure T (n (tBar⁻¹ * t) (xBar⁻¹ • y)) := by
      ext y; simp [isothermalPressure, dimensionlessPressure]; ring
    rw [hp]
    exact gradient_const_mul_comp_smul (nBar * kB * TeBar) xBar⁻¹
      (fun y ↦ dimensionlessPressure T (n (tBar⁻¹ * t) y)) x
  have hcross : euclCross ((xBar / tBar) • u (tBar⁻¹ * t) (xBar⁻¹ • x))
        (BBar • B (tBar⁻¹ * t) (xBar⁻¹ • x)) =
      ((xBar / tBar) * BBar) • euclCross (u (tBar⁻¹ * t) (xBar⁻¹ • x))
        (B (tBar⁻¹ * t) (xBar⁻¹ • x)) := by
    ext i; simp only [euclCross_ofLp, PiLp.smul_apply, smul_eq_mul, cross_apply]
    fin_cases i <;> dsimp <;> ring
  have hM := momentum_inertia_rescaling_coeff hm hkB hTe hx ht
  have hΩ := momentum_lorentz_rescaling_coeff (eCharge := eCharge) (BBar := BBar) hm hkB hTe hx ht
  have hκ := momentum_collision_rescaling_coeff (νBar := νBar) hm hkB hTe hx ht
  rw [DimensionalMomentumEq, DimensionlessMomentumEq, hd, hmflux, hgrad, hcross]
  constructor <;> intro h <;> ext i
  · have hi := congrFun (congrArg WithLp.ofLp h) i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      particleCharge, energyRatioEta] at hi ⊢
    rw [mul_assoc (chargeSign α) (_ ^ 2), ← hΩ, ← hκ, ← hM]
    have hF0_ne : F0 ≠ 0 := hF0.ne'
    dsimp [F0] at hi hF0_ne ⊢; field_simp at hi ⊢; linarith
  · have hi := congrFun (congrArg WithLp.ofLp h) i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      particleCharge, energyRatioEta] at hi ⊢
    rw [mul_assoc (chargeSign α) (_ ^ 2), ← hΩ, ← hκ, ← hM] at hi
    have hF0_ne : F0 ≠ 0 := hF0.ne'
    dsimp [F0] at hi hF0_ne ⊢; field_simp at hi ⊢; linarith

/-- For positive scales with `t̄ ≠ 1` and `ν̄ > 0`, `collisionNumberPrinted` disagrees with the
nondimensionalized collisional drag coefficient. -/
theorem collisionNumberPrinted_rescaling_ne {m νBar kB TBar xBar tBar : ℝ}
    (hm : 0 < m) (hν : 0 < νBar) (hkB : 0 < kB) (hT : 0 < TBar)
    (hx : 0 < xBar) (ht : 0 < tBar) (ht1 : tBar ≠ 1) :
    (m * νBar * (xBar / tBar)) / (kB * TBar / xBar) ≠
      machNumber (xBar / tBar) (soundSpeed kB TBar m) ^ 2 * collisionNumberPrinted νBar tBar := by
  rw [momentum_collision_rescaling_coeff hm hkB hT hx ht]; intro hEq
  have hM : 0 < machNumber (xBar / tBar) (soundSpeed kB TBar m) ^ 2 :=
    sq_pos_of_pos (div_pos (div_pos hx ht) (Real.sqrt_pos.mpr (by positivity)))
  have hκ : collisionNumber νBar tBar = collisionNumberPrinted νBar tBar :=
    mul_left_cancel₀ (ne_of_gt hM) hEq
  simp only [collisionNumber, collisionNumberPrinted] at hκ
  have hmul : νBar * tBar * tBar = νBar := by rw [hκ]; exact div_mul_cancel₀ νBar (ne_of_gt ht)
  rcases mul_eq_zero.mp (show (tBar - 1) * (tBar + 1) = 0 by nlinarith) with h1 | h2
  · exact ht1 (sub_eq_zero.mp h1)
  · linarith

/-- HIT-PSI specialization (`x̄ = 1`, `t̄ = 10^{-3}`, `T̄ = 10^4`) of
`collisionNumberPrinted_rescaling_ne`. -/
theorem collisionNumberPrinted_hitPsi_ne {m νBar kB : ℝ}
    (hm : 0 < m) (hν : 0 < νBar) (hkB : 0 < kB) :
    (m * νBar * ((1 : ℝ) / (1e-3 : ℝ))) / (kB * (1e4 : ℝ) / (1 : ℝ)) ≠
      machNumber ((1 : ℝ) / (1e-3 : ℝ)) (soundSpeed kB (1e4 : ℝ) m) ^ 2 *
        collisionNumberPrinted νBar (1e-3 : ℝ) :=
  collisionNumberPrinted_rescaling_ne hm hν hkB (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-! ### 3. Scaling Parameters and Asymptotic Equilibria -/

/-- Low-Mach asymptotic parameter `ε_{M,α} = M_α^2`. -/
def epsMach (M : ℝ) : ℝ := M ^ 2
/-- Strong-magnetization asymptotic parameter `ε_{Ω,α} = Ω_α⁻¹`. -/
noncomputable def epsCyclotron (Ω : ℝ) : ℝ := Ω⁻¹
/-- Leading-order perpendicular electron velocity combining the diamagnetic and `E × B` drifts. -/
noncomputable def electronPerpDrift (εΩe εMe ne η : ℝ) (gradPe E B : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (εΩe / εMe) • ((1 / (ne * dotProduct B B)) • (gradPe ⨯₃ B) + (η / dotProduct B B) • (E ⨯₃ B))

private lemma dotProduct_self_ne_zero_of_ne_zero {B : Fin 3 → ℝ} (hB : B ≠ 0) :
    dotProduct B B ≠ 0 := by
  intro hdot; rw [vec3_dotProduct] at hdot
  have := mul_self_nonneg (B 0); have := mul_self_nonneg (B 1); have := mul_self_nonneg (B 2)
  have h0 : B 0 = 0 := mul_self_eq_zero.mp (by linarith)
  have h1 : B 1 = 0 := mul_self_eq_zero.mp (by linarith)
  have h2 : B 2 = 0 := mul_self_eq_zero.mp (by linarith)
  exact hB (by ext i; fin_cases i <;> [exact h0; exact h1; exact h2])

/-- Any `uPerp` orthogonal to `B ≠ 0` satisfying `∇P_e + η n_e E + (ε_{M,e} / ε_{Ω,e}) n_e
(uPerp × B) = 0` equals `electronPerpDrift`. -/
theorem electronPerpDrift_eq_of_drift_balance {εΩe εMe ne η : ℝ} {uPerp gradPe E B : Fin 3 → ℝ}
    (hεM : εMe ≠ 0) (hεΩ : εΩe ≠ 0) (hne : ne ≠ 0) (hB : B ≠ 0) (huB : dotProduct uPerp B = 0)
    (hbal : gradPe + (η * ne) • E + ((εMe / εΩe) * ne) • (uPerp ⨯₃ B) = 0) :
    uPerp = electronPerpDrift εΩe εMe ne η gradPe E B := by
  have hBB : dotProduct B B ≠ 0 := dotProduct_self_ne_zero_of_ne_zero hB
  have hcross : (gradPe + (η * ne) • E + ((εMe / εΩe) * ne) • (uPerp ⨯₃ B)) ⨯₃ B = 0 := by
    rw [hbal, LinearMap.map_zero₂]
  simp only [LinearMap.map_add₂, LinearMap.map_smul₂, cross_cross_eq_smul_sub_smul, huB,
    zero_smul, zero_sub, smul_neg] at hcross
  ext i; have hi := congr_fun hcross i
  simp only [electronPerpDrift, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply,
    smul_eq_mul] at hi ⊢
  field_simp at hi ⊢; linarith

/-- Under collisionless (`κ = 0`) inertialess (`∂_t(n_e u_e) + ∇ · (n_e u_e ⊗ u_e) = 0`)
`DimensionlessMomentumEq .electron`, any perpendicular `u_e` equals `electronPerpDrift`. -/
theorem electronPerpDrift_of_dimensionlessMomentumEq {M Te η Ω : ℝ}
    {ne : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {ue E B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hM : M ≠ 0) (hΩ : Ω ≠ 0) (hne : ne t x ≠ 0) (hB : (B t x).ofLp ≠ 0)
    (huB : dotProduct (ue t x).ofLp (B t x).ofLp = 0)
    (hinert : deriv (fun s ↦ ne s x • ue s x) t + momentumFluxDiv (ne t) (ue t) x = 0)
    (hmom : DimensionlessMomentumEq .electron M Te η Ω 0 ne ue E B t x) :
    (ue t x).ofLp = electronPerpDrift (epsCyclotron Ω) (epsMach M) (ne t x) η
      (gradient (fun y ↦ dimensionlessPressure Te (ne t y)) x).ofLp
      (E t x).ofLp (B t x).ofLp := by
  refine electronPerpDrift_eq_of_drift_balance (pow_ne_zero 2 hM) (inv_ne_zero hΩ) hne hB huB ?_
  ext i; have hi := congrFun (congrArg WithLp.ofLp hmom) i
  rw [hinert, smul_zero, zero_add] at hi
  simp only [chargeSign_electron, epsMach, epsCyclotron, div_inv_eq_mul, euclCross_ofLp,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul] at hi ⊢
  linarith

/-- Converse of `electronPerpDrift_eq_of_drift_balance` when `gradPe` and `E` are orthogonal to
`B ≠ 0`. -/
theorem drift_balance_of_electronPerpDrift {εΩe εMe ne η : ℝ} {gradPe E B : Fin 3 → ℝ}
    (hεM : εMe ≠ 0) (hεΩ : εΩe ≠ 0) (hne : ne ≠ 0) (hB : B ≠ 0)
    (hPB : dotProduct gradPe B = 0) (hEB : dotProduct E B = 0) :
    gradPe + (η * ne) • E +
      ((εMe / εΩe) * ne) • (electronPerpDrift εΩe εMe ne η gradPe E B ⨯₃ B) = 0 := by
  have hBB : dotProduct B B ≠ 0 := dotProduct_self_ne_zero_of_ne_zero hB
  simp only [electronPerpDrift, LinearMap.map_smul₂, LinearMap.map_add₂,
    cross_cross_eq_smul_sub_smul, hPB, hEB, zero_smul, zero_sub, smul_neg]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]
  field_simp; ring

/-- The electron drift velocity `electronPerpDrift` is orthogonal to `B`. -/
@[simp] theorem dotProduct_electronPerpDrift_right (εΩe εMe ne η : ℝ) (gradPe E B : Fin 3 → ℝ) :
    dotProduct (electronPerpDrift εΩe εMe ne η gradPe E B) B = 0 := by
  simp only [electronPerpDrift, smul_dotProduct, add_dotProduct]
  rw [dotProduct_comm (gradPe ⨯₃ B) B, dot_cross_self, dotProduct_comm (E ⨯₃ B) B, dot_cross_self]
  simp

/-- Strong-magnetization confinement limit: `electronPerpDrift → 0` as `ε_{Ω,e} → 0`. -/
theorem tendsto_electronPerpDrift_zero (εMe ne η : ℝ) (gradPe E B : Fin 3 → ℝ) :
    Tendsto (fun εΩe ↦ electronPerpDrift εΩe εMe ne η gradPe E B) (nhds 0) (nhds 0) := by
  let v : Fin 3 → ℝ :=
    (1 / (ne * dotProduct B B)) • (gradPe ⨯₃ B) + (η / dotProduct B B) • (E ⨯₃ B)
  have h0 : (0 : Fin 3 → ℝ) = ((0 : ℝ) / εMe) • v := by simp
  rw [h0]; exact (tendsto_id.div_const εMe).smul_const v

/-- Equivalence between `(1 / n_e) ∂_y n_e = (η / T_e) ∂_y φ` and `T_e ∂_y n_e - η n_e ∂_y φ = 0`
when `n_e ≠ 0` and `T_e ≠ 0`. -/
theorem boltzmann_parallel_iff {ne Te η dy_ne dy_φ : ℝ} (hne : ne ≠ 0) (hTe : Te ≠ 0) :
    (1 / ne) * dy_ne = (η / Te) * dy_φ ↔ Te * dy_ne - η * ne * dy_φ = 0 := by
  field_simp; constructor <;> intro h <;> linarith

/-- Parallel Boltzmann electron density profile `n_e(y) = n_0 exp((η / T_e) (φ(y) - φ(0)))`. -/
noncomputable def boltzmannDensity (n0 η Te : ℝ) (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  n0 * Real.exp ((η / Te) * (φ y - φ 0))
@[simp] theorem boltzmannDensity_zero (n0 η Te : ℝ) (φ : ℝ → ℝ) :
    boltzmannDensity n0 η Te φ 0 = n0 := by simp [boltzmannDensity]
theorem boltzmannDensity_pos {n0 : ℝ} (hn0 : 0 < n0) (η Te : ℝ) (φ : ℝ → ℝ) (y : ℝ) :
    0 < boltzmannDensity n0 η Te φ y := mul_pos hn0 (Real.exp_pos _)

/-- Exact derivative and parallel Boltzmann equilibrium satisfied by `boltzmannDensity` when
`n_0 > 0`, `T_e ≠ 0`, and `φ` is differentiable at `y`. -/
theorem hasDerivAt_boltzmannDensity {n0 η Te y : ℝ} {φ : ℝ → ℝ}
    (hn0 : 0 < n0) (hTe : Te ≠ 0) (hφ : DifferentiableAt ℝ φ y) :
    HasDerivAt (boltzmannDensity n0 η Te φ)
        (boltzmannDensity n0 η Te φ y * ((η / Te) * deriv φ y)) y ∧
      (1 / boltzmannDensity n0 η Te φ y) * deriv (boltzmannDensity n0 η Te φ) y =
        (η / Te) * deriv φ y ∧
      Te * deriv (boltzmannDensity n0 η Te φ) y -
        η * boltzmannDensity n0 η Te φ y * deriv φ y = 0 := by
  have hderiv : HasDerivAt (boltzmannDensity n0 η Te φ)
      (boltzmannDensity n0 η Te φ y * ((η / Te) * deriv φ y)) y := by
    have hinner : HasDerivAt (fun s ↦ (η / Te) * (φ s - φ 0)) ((η / Te) * deriv φ y) y :=
      (hφ.hasDerivAt.sub_const (φ 0)).const_mul (η / Te)
    unfold boltzmannDensity; convert hinner.exp.const_mul n0 using 1; ring
  have hne_ne : boltzmannDensity n0 η Te φ y ≠ 0 := ne_of_gt (boltzmannDensity_pos hn0 η Te φ y)
  have hlog : (1 / boltzmannDensity n0 η Te φ y) * deriv (boltzmannDensity n0 η Te φ) y =
      (η / Te) * deriv φ y := by rw [hderiv.deriv]; field_simp
  exact ⟨hderiv, hlog, (boltzmann_parallel_iff hne_ne hTe).mp hlog⟩

/-- Quasi-neutral limit of the dimensionless Poisson equation at `λ = 0`. -/
@[simp] theorem dimensionlessPoissonEq_zero_iff (η : ℝ)
    (φ ni ne : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    DimensionlessPoissonEq 0 η φ ni ne x ↔ ne x = ni x := by
  simp only [DimensionlessPoissonEq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, neg_zero]; constructor <;> intro h <;> linarith

/-! ### 4. Magnetic Cross Matrix and 3D/2D Electron Mobility Matrices -/

/-- Aligned unit magnetic field vector `B = (0, 1, 0)^T` along the `y`-axis. -/
def alignedB : Fin 3 → ℝ := ![0, 1, 0]
@[simp] theorem alignedB_zero : alignedB 0 = 0 := by rfl
@[simp] theorem alignedB_one : alignedB 1 = 1 := by rfl
@[simp] theorem alignedB_two : alignedB 2 = 0 := by rfl

/-- Radial (`x`, index `0`) component of `electronPerpDrift` along `alignedB`. -/
theorem electronPerpDrift_alignedB_zero (εΩe εMe ne η : ℝ) (gradPe E : Fin 3 → ℝ) :
    electronPerpDrift εΩe εMe ne η gradPe E alignedB 0 =
      -((εΩe / εMe) * (gradPe 2 / ne + η * E 2)) := by
  simp [electronPerpDrift, alignedB, cross_apply]; ring

/-- Parallel (`y`, index `1`) component of `electronPerpDrift` along `alignedB`. -/
theorem electronPerpDrift_alignedB_one (εΩe εMe ne η : ℝ) (gradPe E : Fin 3 → ℝ) :
    electronPerpDrift εΩe εMe ne η gradPe E alignedB 1 = 0 := by
  simp [electronPerpDrift, alignedB, cross_apply]

/-- Poloidal (`z`, index `2`) component of `electronPerpDrift` along `alignedB`. -/
theorem electronPerpDrift_alignedB_two (εΩe εMe ne η : ℝ) (gradPe E : Fin 3 → ℝ) :
    electronPerpDrift εΩe εMe ne η gradPe E alignedB 2 =
      (εΩe / εMe) * (gradPe 0 / ne + η * E 0) := by
  rw [electronPerpDrift, Pi.smul_apply, smul_eq_mul]; congr 1
  simp [alignedB, cross_apply]; ring

/-- Skew-symmetric `3 × 3` matrix `M_B` representing `v ↦ v × alignedB`. -/
def magCrossMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 2 then -1 else if i = 2 ∧ j = 0 then 1 else 0
/-- Multiplying any vector `v ∈ ℝ^3` by `magCrossMatrix` computes `v × alignedB`. -/
@[simp] theorem magCrossMatrix_mulVec (v : Fin 3 → ℝ) : magCrossMatrix *ᵥ v = v ⨯₃ alignedB := by
  ext i
  fin_cases i <;> simp [magCrossMatrix, Matrix.mulVec, vec3_dotProduct, cross_apply, alignedB]
/-- Relationship between `magCrossMatrix` and `TauCeti.crossProductMatrix ℝ alignedB`. -/
theorem magCrossMatrix_eq_neg_crossProductMatrix :
    magCrossMatrix = -TauCeti.crossProductMatrix ℝ alignedB := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
  simp [TauCeti.crossProductMatrix_mulVec, cross_anticomm]
@[simp] theorem transpose_magCrossMatrix : magCrossMatrixᵀ = -magCrossMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [magCrossMatrix]

private lemma mulVec_eq_iff_of_mul_eq_one {L A : Matrix (Fin 3) (Fin 3) ℝ}
    (hLA : L * A = 1) (x y : Fin 3 → ℝ) : L *ᵥ x = y ↔ x = A *ᵥ y :=
  ⟨fun h ↦ by rw [← h, mulVec_mulVec, mul_eq_one_comm.mp hLA, one_mulVec],
   fun h ↦ by rw [h, mulVec_mulVec, hLA, one_mulVec]⟩

/-- Three-dimensional collisionless electron mobility matrix `A_e = (I + (Δt / ε_{Ω,e}) M_B)⁻¹`. -/
noncomputable def electronMobilityMatrix (dt εΩe : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let denom := εΩe ^ 2 + dt ^ 2
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then εΩe ^ 2 / denom
    else if i = 0 ∧ j = 2 then (dt * εΩe) / denom
    else if i = 2 ∧ j = 0 then -(dt * εΩe) / denom else if i = 1 ∧ j = 1 then 1 else 0
/-- Two-dimensional perpendicular electron mobility block `A_e^⊥` on the `(x, z)` plane. -/
noncomputable def perpMobilityMatrix (dt εΩe : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let denom := εΩe ^ 2 + dt ^ 2
  Matrix.of fun i j ↦
    if i = j then εΩe ^ 2 / denom
    else if i = 0 ∧ j = 1 then (dt * εΩe) / denom else -(dt * εΩe) / denom

/-- Right-inverse identity `(I + (Δt / ε_{Ω,e}) M_B) A_e = I` for `ε_{Ω,e} ≠ 0`. -/
theorem lorentzMatrix_mul_electronMobilityMatrix {dt εΩe : ℝ} (hε : εΩe ≠ 0) :
    (1 + (dt / εΩe) • magCrossMatrix) * electronMobilityMatrix dt εΩe = 1 := by
  have hden : εΩe ^ 2 + dt ^ 2 ≠ 0 := by
    have := sq_pos_of_ne_zero hε; have := sq_nonneg dt; linarith
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, magCrossMatrix, electronMobilityMatrix, Matrix.of_apply, and_self, or_true,
      true_or, false_and, and_false, or_self, ↓reduceIte] <;>
    field_simp <;> ring
/-- Left-inverse identity `A_e (I + (Δt / ε_{Ω,e}) M_B) = I` for `ε_{Ω,e} ≠ 0`. -/
theorem electronMobilityMatrix_mul_lorentzMatrix {dt εΩe : ℝ} (hε : εΩe ≠ 0) :
    electronMobilityMatrix dt εΩe * (1 + (dt / εΩe) • magCrossMatrix) = 1 :=
  mul_eq_one_comm.mp (lorentzMatrix_mul_electronMobilityMatrix hε)
/-- For `ε_{Ω,e} ≠ 0`, `electronMobilityMatrix dt εΩe` is invertible (`IsUnit`). -/
theorem isUnit_electronMobilityMatrix {dt εΩe : ℝ} (hε : εΩe ≠ 0) :
    IsUnit (electronMobilityMatrix dt εΩe) :=
  isUnit_iff_exists.mpr ⟨_, electronMobilityMatrix_mul_lorentzMatrix hε,
    lorentzMatrix_mul_electronMobilityMatrix hε⟩

/-- Equivalence between `q_next + (Δt / ε_{Ω,e}) (q_next × B) = rhs` and `q_next = A_e rhs`
when `ε_{Ω,e} ≠ 0`. -/
theorem electron_momentum_step_iff {dt εΩe : ℝ} (hε : εΩe ≠ 0) (q_next rhs : Fin 3 → ℝ) :
    q_next + (dt / εΩe) • (q_next ⨯₃ alignedB) = rhs ↔
      q_next = electronMobilityMatrix dt εΩe *ᵥ rhs := by
  rw [show q_next + (dt / εΩe) • (q_next ⨯₃ alignedB) =
      (1 + (dt / εΩe) • magCrossMatrix) *ᵥ q_next by
    rw [add_mulVec, one_mulVec, smul_mulVec, magCrossMatrix_mulVec]]
  exact mulVec_eq_iff_of_mul_eq_one (lorentzMatrix_mul_electronMobilityMatrix hε) q_next rhs

/-- Parallel (`y`, index `1`) component of a 3D vector relative to `alignedB`. -/
def parallelComp (v : Fin 3 → ℝ) : ℝ := v 1
@[simp] theorem parallelComp_apply (v : Fin 3 → ℝ) : parallelComp v = v 1 := by rfl
/-- Perpendicular (`(x, z)`, indices `(0, 2)`) 2D projection of a 3D vector. -/
def perpComp (v : Fin 3 → ℝ) : Fin 2 → ℝ := ![v 0, v 2]
@[simp] theorem perpComp_zero (v : Fin 3 → ℝ) : perpComp v 0 = v 0 := by rfl
@[simp] theorem perpComp_one (v : Fin 3 → ℝ) : perpComp v 1 = v 2 := by rfl

/-- `electronMobilityMatrix` acts as the identity along `y = 1`. -/
@[simp] theorem electronMobilityMatrix_mulVec_one (dt εΩe : ℝ) (rhs : Fin 3 → ℝ) :
    (electronMobilityMatrix dt εΩe *ᵥ rhs) 1 = rhs 1 := by
  simp [electronMobilityMatrix, Matrix.mulVec, vec3_dotProduct]
/-- Parallel projection of `A_e rhs` equals `parallelComp rhs`. -/
theorem parallelComp_electronMobilityMatrix_mulVec (dt εΩe : ℝ) (rhs : Fin 3 → ℝ) :
    parallelComp (electronMobilityMatrix dt εΩe *ᵥ rhs) = parallelComp rhs :=
  electronMobilityMatrix_mulVec_one dt εΩe rhs
/-- Perpendicular `(x, z)` projection of `A_e rhs` equals `A_e^⊥ (perpComp rhs)`. -/
theorem perpComp_electronMobilityMatrix_mulVec (dt εΩe : ℝ) (rhs : Fin 3 → ℝ) :
    perpComp (electronMobilityMatrix dt εΩe *ᵥ rhs) =
      perpMobilityMatrix dt εΩe *ᵥ perpComp rhs := by
  ext i; fin_cases i <;> simp [perpComp, electronMobilityMatrix, perpMobilityMatrix, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three]

/-- First (`x`, index `0`) component of `perpMobilityMatrix dt εΩe *ᵥ v`. -/
theorem perpMobilityMatrix_mulVec_zero (dt εΩe : ℝ) (v : Fin 2 → ℝ) :
    (perpMobilityMatrix dt εΩe *ᵥ v) 0 =
      (εΩe ^ 2 * v 0 + dt * εΩe * v 1) / (εΩe ^ 2 + dt ^ 2) := by
  simp only [perpMobilityMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Fin.reduceEq, Matrix.of_apply, and_self, ↓reduceIte]
  ring

/-- Second (`z`, index `1`) component of `perpMobilityMatrix dt εΩe *ᵥ v`. -/
theorem perpMobilityMatrix_mulVec_one (dt εΩe : ℝ) (v : Fin 2 → ℝ) :
    (perpMobilityMatrix dt εΩe *ᵥ v) 1 =
      (-(dt * εΩe) * v 0 + εΩe ^ 2 * v 1) / (εΩe ^ 2 + dt ^ 2) := by
  simp only [perpMobilityMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Fin.reduceEq, Matrix.of_apply, false_and, ↓reduceIte]
  ring

/-- Quadratic form `v ⬝ᵥ (A_e v)` of the 3D electron mobility matrix. -/
theorem dotProduct_electronMobilityMatrix_mulVec (dt εΩe : ℝ) (v : Fin 3 → ℝ) :
    dotProduct v (electronMobilityMatrix dt εΩe *ᵥ v) =
      (εΩe ^ 2 / (εΩe ^ 2 + dt ^ 2)) * (v 0 ^ 2 + v 2 ^ 2) + v 1 ^ 2 := by
  simp only [vec3_dotProduct, electronMobilityMatrix, Matrix.mulVec, Matrix.of_apply, Fin.isValue,
    Fin.reduceEq, and_self, or_true, true_or, false_and, and_false, or_self, ↓reduceIte]; ring
/-- Quadratic form `w ⬝ᵥ (A_e^⊥ w)` of the 2D perpendicular mobility matrix. -/
theorem dotProduct_perpMobilityMatrix_mulVec (dt εΩe : ℝ) (w : Fin 2 → ℝ) :
    dotProduct w (perpMobilityMatrix dt εΩe *ᵥ w) =
      (εΩe ^ 2 / (εΩe ^ 2 + dt ^ 2)) * (w 0 ^ 2 + w 1 ^ 2) := by
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, perpMobilityMatrix,
    Matrix.mulVec, Matrix.of_apply, and_self, and_false, ↓reduceIte]; ring

/-! ### 5. Appendix B: Neutral-Collision Drag Factor and Collisional Mobility Matrices -/

/-- Implicit neutral-collision drag factor `h_α = 1 + Δt ν_α`. -/
def collisionalDragFactor (dt ν : ℝ) : ℝ := 1 + dt * ν
theorem collisionalDragFactor_def (dt ν : ℝ) : collisionalDragFactor dt ν = 1 + dt * ν := by rfl
@[simp] theorem collisionalDragFactor_zero_right (dt : ℝ) : collisionalDragFactor dt 0 = 1 := by
  simp [collisionalDragFactor]
theorem collisionalDragFactor_pos_of_nonneg {dt ν : ℝ} (hdt : 0 ≤ dt) (hν : 0 ≤ ν) :
    0 < collisionalDragFactor dt ν := by simp only [collisionalDragFactor]; positivity

/-- Three-dimensional collisional mobility matrix `A_α` for species `α ∈ {ion, electron}`. -/
noncomputable def collisionalMobilityMatrix
    (α : Species) (dt εΩ ν : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let h := collisionalDragFactor dt ν
  let denom := h ^ 2 * εΩ ^ 2 + dt ^ 2
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then (h * εΩ ^ 2) / denom
    else if i = 0 ∧ j = 2 then -(chargeSign α * dt * εΩ) / denom
    else if i = 2 ∧ j = 0 then (chargeSign α * dt * εΩ) / denom
    else if i = 1 ∧ j = 1 then 1 / h else 0
/-- At `ν = 0`, `collisionalMobilityMatrix .electron` equals `electronMobilityMatrix`. -/
@[simp] theorem collisionalMobilityMatrix_electron_zero (dt εΩe : ℝ) :
    collisionalMobilityMatrix .electron dt εΩe 0 = electronMobilityMatrix dt εΩe := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [collisionalMobilityMatrix, electronMobilityMatrix]

/-- Right-inverse identity `(h_α I - (q̄_α Δt / ε_Ω) M_B) A_α = I` when `ε_Ω ≠ 0` and `h_α ≠ 0`. -/
theorem collisionalLorentzMatrix_mul_collisionalMobilityMatrix
    (α : Species) {dt εΩ ν : ℝ} (hε : εΩ ≠ 0) (hh : collisionalDragFactor dt ν ≠ 0) :
    (collisionalDragFactor dt ν • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
        (chargeSign α * dt / εΩ) • magCrossMatrix) *
      collisionalMobilityMatrix α dt εΩ ν = 1 := by
  have hden : collisionalDragFactor dt ν ^ 2 * εΩ ^ 2 + dt ^ 2 ≠ 0 := by
    have := mul_pos (sq_pos_of_ne_zero hh) (sq_pos_of_ne_zero hε)
    have := sq_nonneg dt; linarith
  cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, magCrossMatrix, collisionalMobilityMatrix, chargeSign_ion, chargeSign_electron,
      Matrix.of_apply, and_self, or_true, true_or, false_and, and_false, or_self, ↓reduceIte] <;>
    field_simp <;> ring
/-- Left-inverse identity `A_α (h_α I - (q̄_α Δt / ε_Ω) M_B) = I` when `ε_Ω ≠ 0` and `h_α ≠ 0`. -/
theorem collisionalMobilityMatrix_mul_collisionalLorentzMatrix
    (α : Species) {dt εΩ ν : ℝ} (hε : εΩ ≠ 0) (hh : collisionalDragFactor dt ν ≠ 0) :
    collisionalMobilityMatrix α dt εΩ ν *
      (collisionalDragFactor dt ν • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
        (chargeSign α * dt / εΩ) • magCrossMatrix) = 1 :=
  mul_eq_one_comm.mp (collisionalLorentzMatrix_mul_collisionalMobilityMatrix α hε hh)
/-- Invertibility (`IsUnit`) of `collisionalMobilityMatrix α dt εΩ ν` for `εΩ ≠ 0` and `h_α ≠ 0`. -/
theorem isUnit_collisionalMobilityMatrix
    (α : Species) {dt εΩ ν : ℝ} (hε : εΩ ≠ 0) (hh : collisionalDragFactor dt ν ≠ 0) :
    IsUnit (collisionalMobilityMatrix α dt εΩ ν) :=
  isUnit_iff_exists.mpr ⟨_, collisionalMobilityMatrix_mul_collisionalLorentzMatrix α hε hh,
    collisionalLorentzMatrix_mul_collisionalMobilityMatrix α hε hh⟩

/-- Equivalence between `q_next = rhs + (q̄_α Δt / ε_Ω) (q_next × B) - Δt ν q_next` and
`q_next = A_α rhs` for `ε_Ω ≠ 0` and `h_α ≠ 0`. -/
theorem collisional_momentum_step_iff (α : Species) {dt εΩ ν : ℝ}
    (hε : εΩ ≠ 0) (hh : collisionalDragFactor dt ν ≠ 0) (q_next rhs : Fin 3 → ℝ) :
    q_next = rhs + (chargeSign α * dt / εΩ) • (q_next ⨯₃ alignedB) - (dt * ν) • q_next ↔
      q_next = collisionalMobilityMatrix α dt εΩ ν *ᵥ rhs := by
  let L : Matrix (Fin 3) (Fin 3) ℝ :=
    collisionalDragFactor dt ν • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      (chargeSign α * dt / εΩ) • magCrossMatrix
  have hstep :
      (q_next = rhs + (chargeSign α * dt / εΩ) • (q_next ⨯₃ alignedB) - (dt * ν) • q_next) ↔
        L *ᵥ q_next = rhs := by
    rw [show L *ᵥ q_next =
        (1 + dt * ν) • q_next - (chargeSign α * dt / εΩ) • (q_next ⨯₃ alignedB) by
      simp [L, collisionalDragFactor, sub_mulVec, smul_mulVec]]
    constructor <;> intro h <;> ext i <;> have hi := congr_fun h i <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢ <;> linarith
  exact hstep.trans (mulVec_eq_iff_of_mul_eq_one
    (collisionalLorentzMatrix_mul_collisionalMobilityMatrix α hε hh) q_next rhs)

/-- Explicit force predictor entering the semi-discrete mobility update `q_α^{k+1} = A_α rhs`. -/
noncomputable def momentumStepRhs
    (α : Species) (dt εM η nCur : ℝ) (qTilde gradP E : Fin 3 → ℝ) : Fin 3 → ℝ :=
  qTilde - (dt / εM) • gradP + (chargeSign α * (dt / εM) * η * nCur) • E
/-- Parallel (`y = 1`) component of `A_α (momentumStepRhs ...)` when `(∇P_α)_y = T_α ∂_y n_α`. -/
theorem collisional_parallel_momentum_step (α : Species) (dt εΩ ν εM T η nCur dy_n : ℝ)
    (qTilde gradP E : Fin 3 → ℝ) (hP : gradP 1 = T * dy_n) :
    (collisionalMobilityMatrix α dt εΩ ν *ᵥ
        momentumStepRhs α dt εM η nCur qTilde gradP E) 1 =
      (1 / (1 + ν * dt)) * qTilde 1 -
        (dt / (εM * (1 + ν * dt))) * (T * dy_n - chargeSign α * η * nCur * E 1) := by
  simp only [collisionalMobilityMatrix, Matrix.mulVec, vec3_dotProduct, Matrix.of_apply,
    Fin.isValue, Fin.reduceEq, false_and, and_false, or_self, and_self, ↓reduceIte, zero_mul,
    zero_add, add_zero, collisionalDragFactor, momentumStepRhs, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, hP, div_eq_mul_inv, mul_inv]; ring
/-- For `dt > 0` and `ν > 0`, `1 / (1 + dt * ν)` lies strictly in `(0, 1)`. -/
theorem collisionalDragFactor_inv_bounds {dt ν : ℝ} (hdt : 0 < dt) (hν : 0 < ν) :
    0 < 1 / collisionalDragFactor dt ν ∧ 1 / collisionalDragFactor dt ν < 1 := by
  have hgt : 1 < collisionalDragFactor dt ν := by simp only [collisionalDragFactor]; nlinarith
  exact ⟨by positivity, (div_lt_one (by linarith)).mpr hgt⟩

attribute [nolint defsWithUnderscore]
  instDecidableEqSpecies instReprSpecies instReprSpecies.repr instFintypeSpecies
  chargeSign particleCharge isothermalPressure dimensionlessPressure euclCross spatialDiv
  momentumFluxDiv DimensionalPoissonEq ContinuityEq DimensionalMomentumEq debyeLength
  cyclotronFreq soundSpeed rescaledDebyeLength energyRatioEta machNumber collisionNumber
  collisionNumberPrinted cyclotronNumber DimensionlessPoissonEq DimensionlessMomentumEq
  epsMach epsCyclotron electronPerpDrift boltzmannDensity alignedB magCrossMatrix
  electronMobilityMatrix perpMobilityMatrix momentumStepRhs parallelComp perpComp
  collisionalDragFactor collisionalMobilityMatrix

end Papers.arxiv_2502_19436
