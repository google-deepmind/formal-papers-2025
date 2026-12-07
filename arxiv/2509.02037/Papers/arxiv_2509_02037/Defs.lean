module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeon Cho, Byung-Hoon Hwang, Myeong-Su
   Lee, Seok-Bae Yun, "Relativistic BGK model for reactive gas mixtures", arXiv:2509.02037 (v1),
   https://arxiv.org/abs/2509.02037, DOI: https://doi.org/10.3934/krm.2026018. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Core Definitions for the Relativistic Reactive BGK Model

This module defines the fundamental Lorentzian, kinetic, macroscopic, and thermodynamic
quantities for the relativistic Marle-type BGK relaxation model of a four-species reactive
gas mixture (`arXiv:2509.02037v1`, Sections 2–3).

## Main declarations

* `Mom3`, `FourVec`, `lorentzInner`, `energy`, `fourMom`: 3D momentum space
  `EuclideanSpace ℝ (Fin 3)`, 4-vectors `ℝ × Mom3`, signature `(+,-,-,-)` Lorentz pairing via
  `-TauCeti.lorentzForm`, and on-shell particle 4-momentum `(√((c * m)² + ‖p‖²), p)`.
* `partialParticleFourFlow`, `particleFourFlow`, `partialEnergyMomentumTensor`,
  `energyMomentumTensor`, `eckartNumberDensity`, `eckartFourVelocity`, `entropyFourFlow`:
  macroscopic relativistic moments and Eckart frame decomposition.
* `juttnerCoeff`, `juttner`, `bgkRelaxation`, `MassActionLaw`, `ConservationConstraints`:
  the reactive Jüttner attractor, Marle-type BGK relaxation operator, mass-action law, and
  pair/energy-momentum conservation constraints.
* `mIntegral`, `mTildeIntegral`, `mRatio`, `xiFun`, `sigmaFun`, `zInvariant`,
  `feasibleDomain`, `feasibleBetaDomain`, `feasibleMuDomain`, `muRelLHS`, `phiFun`:
  transcendental moment functions and feasible parameter domains.

## Source correspondence

* `relativistic_BGK_model_gas_mixtures_07_04_2024.tex`
  (`sec-preli`, `sec-model`, `\eqref{juttner}`, `\eqref{eq2-2}`, `\eqref{eq2-1}`,
  `\eqref{notations}`, `\eqref{mu_rel}`, `\eqref{mu_rel2}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped InnerProductSpace

namespace Papers.arxiv_2509_02037

/-! ### Phase space, Lorentz pairing, and on-shell 4-momentum -/

/-- Three-dimensional particle momentum space `ℝ³`, modeled on `EuclideanSpace ℝ (Fin 3)`. -/
abbrev Mom3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Minkowski four-vector space `ℝ × Mom3` with time coordinate first and spatial vector
second. -/
abbrev FourVec : Type := ℝ × Mom3

/-- Signature `(+,-,-,-)` Lorentz inner product `a^μ b_μ = a⁰ b⁰ - ⟪a, b⟫`, defined as the
negative of `TauCeti.lorentzForm`. -/
def lorentzInner (a b : FourVec) : ℝ :=
  -TauCeti.lorentzForm a b

/-- Unfolding formula for `lorentzInner`. -/
theorem lorentzInner_def (a b : FourVec) :
    lorentzInner a b = -TauCeti.lorentzForm a b := by rfl

/-- Evaluation of the signature `(+,-,-,-)` Lorentz inner product in coordinates. -/
@[simp, grind =]
theorem lorentzInner_apply (a b : FourVec) :
    lorentzInner a b = a.1 * b.1 - ⟪a.2, b.2⟫_ℝ := by
  rw [lorentzInner_def, TauCeti.lorentzForm_apply]
  ring

/-- `lorentzInner` is symmetric. -/
theorem lorentzInner_comm (a b : FourVec) : lorentzInner a b = lorentzInner b a := by
  simp only [lorentzInner_apply, real_inner_comm, mul_comm]

/-- Self-pairing under `lorentzInner` equals `TauCeti.minkowskiNormSq`. -/
theorem lorentzInner_self (a : FourVec) : lorentzInner a a = TauCeti.minkowskiNormSq a := by
  rw [lorentzInner_def, TauCeti.lorentzForm_self, neg_neg]

/-- Left additivity of `lorentzInner`. -/
theorem lorentzInner_add_left (a b c : FourVec) :
    lorentzInner (a + b) c = lorentzInner a c + lorentzInner b c := by
  simp only [lorentzInner_apply, Prod.fst_add, Prod.snd_add, inner_add_left]
  ring

/-- Right additivity of `lorentzInner`. -/
theorem lorentzInner_add_right (a b c : FourVec) :
    lorentzInner a (b + c) = lorentzInner a b + lorentzInner a c := by
  simp only [lorentzInner_apply, Prod.fst_add, Prod.snd_add, inner_add_right]
  ring

/-- Left scalar linearity of `lorentzInner`. -/
theorem lorentzInner_smul_left (r : ℝ) (a b : FourVec) :
    lorentzInner (r • a) b = r * lorentzInner a b := by
  simp only [lorentzInner_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left]
  ring

/-- Right scalar linearity of `lorentzInner`. -/
theorem lorentzInner_smul_right (r : ℝ) (a b : FourVec) :
    lorentzInner a (r • b) = r * lorentzInner a b := by
  simp only [lorentzInner_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_right]
  ring

/-- Zero on the left of `lorentzInner`. -/
theorem lorentzInner_zero_left (b : FourVec) : lorentzInner 0 b = 0 := by
  simp only [lorentzInner_apply, Prod.fst_zero, Prod.snd_zero, zero_mul, inner_zero_left,
    sub_zero]

/-- Zero on the right of `lorentzInner`. -/
theorem lorentzInner_zero_right (a : FourVec) : lorentzInner a 0 = 0 := by
  simp only [lorentzInner_apply, Prod.fst_zero, Prod.snd_zero, mul_zero, inner_zero_right,
    sub_zero]

/-- Relativistic particle energy divided by `c`, namely `p⁰ = √((c m)² + ‖p‖²)`. -/
def energy (c m : ℝ) (p : Mom3) : ℝ :=
  √((c * m) ^ 2 + ‖p‖ ^ 2)

/-- Coordinate formula for `energy`. -/
theorem energy_def (c m : ℝ) (p : Mom3) :
    energy c m p = √((c * m) ^ 2 + ‖p‖ ^ 2) := by rfl

/-- Square of `energy`. -/
@[simp]
theorem energy_sq (c m : ℝ) (p : Mom3) :
    energy c m p ^ 2 = (c * m) ^ 2 + ‖p‖ ^ 2 := by
  rw [energy_def]
  exact Real.sq_sqrt (by positivity)

/-- `energy` is always nonnegative. -/
theorem energy_nonneg (c m : ℝ) (p : Mom3) : 0 ≤ energy c m p := by
  rw [energy_def]
  exact Real.sqrt_nonneg _

/-- `energy` is strictly positive whenever `0 < c` and `0 < m`. -/
theorem energy_pos {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (p : Mom3) :
    0 < energy c m p := by
  rw [energy_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Spatial norm is strictly dominated by `energy` when `0 < c` and `0 < m`. -/
theorem norm_lt_energy {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (p : Mom3) :
    ‖p‖ < energy c m p := by
  rw [energy_def]
  conv_lhs => rw [← Real.sqrt_sq (norm_nonneg p)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _)
    (lt_add_of_pos_left (‖p‖ ^ 2) (sq_pos_of_pos (mul_pos hc hm)))

/-- Lower bound `c * m ≤ energy c m p` for nonnegative `c, m`. -/
theorem mul_le_energy {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (p : Mom3) :
    c * m ≤ energy c m p := by
  rw [energy_def]
  exact (Real.sqrt_sq (mul_nonneg hc hm)).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

/-- Continuity of `p ↦ energy c m p`. -/
@[fun_prop]
theorem continuous_energy (c m : ℝ) : Continuous (energy c m) := by
  rw [show energy c m = fun p ↦ √((c * m) ^ 2 + ‖p‖ ^ 2) from funext (energy_def c m)]
  exact Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))

/-- Measurability of `p ↦ energy c m p`. -/
@[fun_prop]
theorem measurable_energy (c m : ℝ) : Measurable (energy c m) :=
  (continuous_energy c m).measurable

/-- Contravariant on-shell particle four-momentum `p^μ = (energy c m p, p)`. -/
def fourMom (c m : ℝ) (p : Mom3) : FourVec :=
  (energy c m p, p)

/-- Unfolding formula for `fourMom`. -/
theorem fourMom_def (c m : ℝ) (p : Mom3) :
    fourMom c m p = (energy c m p, p) := by rfl

/-- Time coordinate of `fourMom`. -/
@[simp]
theorem fourMom_fst (c m : ℝ) (p : Mom3) : (fourMom c m p).1 = energy c m p := by rfl

/-- Spatial coordinate of `fourMom`. -/
@[simp]
theorem fourMom_snd (c m : ℝ) (p : Mom3) : (fourMom c m p).2 = p := by rfl

/-- On-shell Minkowski norm squared `(fourMom c m p)^μ (fourMom c m p)_μ = (c m)²`. -/
@[simp]
theorem minkowskiNormSq_fourMom (c m : ℝ) (p : Mom3) :
    TauCeti.minkowskiNormSq (fourMom c m p) = (c * m) ^ 2 := by
  rw [TauCeti.minkowskiNormSq_def, fourMom_fst, fourMom_snd, energy_sq]
  ring

/-- Every on-shell 4-momentum with `0 < c` and `0 < m` lies in `TauCeti.futureCone Mom3`. -/
theorem fourMom_mem_futureCone {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (p : Mom3) :
    fourMom c m p ∈ TauCeti.futureCone Mom3 := by
  rw [TauCeti.mem_futureCone, fourMom_fst, fourMom_snd]
  exact norm_lt_energy hc hm p

/-- Coordinate extractor `μ ↦ v^μ` on `FourVec` (`0` is time, `1..3` are spatial). -/
def fourVecCoord (v : FourVec) : Fin 4 → ℝ
  | 0 => v.1
  | 1 => v.2 0
  | 2 => v.2 1
  | 3 => v.2 2

/-- Value of `fourVecCoord` on `0`. -/
@[simp]
theorem fourVecCoord_zero (v : FourVec) : fourVecCoord v 0 = v.1 := by rfl

/-- Value of `fourVecCoord` on `Fin.succ j`. -/
@[simp]
theorem fourVecCoord_succ (v : FourVec) (j : Fin 3) :
    fourVecCoord v j.succ = v.2 j := by
  fin_cases j <;> rfl

/-- Extensionality of `FourVec` via `fourVecCoord`. -/
theorem fourVec_eq_iff_coord {u v : FourVec} :
    u = v ↔ ∀ μ : Fin 4, fourVecCoord u μ = fourVecCoord v μ := by
  constructor
  · rintro rfl _; rfl
  · intro h
    refine Prod.ext (h 0) ?_
    ext j
    simpa using h j.succ

/-- `fourVecCoord` is linear in `v`. -/
@[simp]
theorem fourVecCoord_add (u v : FourVec) (μ : Fin 4) :
    fourVecCoord (u + v) μ = fourVecCoord u μ + fourVecCoord v μ := by
  fin_cases μ <;> rfl

/-- `fourVecCoord` commutes with scalar multiplication. -/
@[simp]
theorem fourVecCoord_smul (r : ℝ) (v : FourVec) (μ : Fin 4) :
    fourVecCoord (r • v) μ = r * fourVecCoord v μ := by
  fin_cases μ <;> rfl

/-- `fourVecCoord` on `0` equals `0`. -/
@[simp]
theorem fourVecCoord_zero_vec (μ : Fin 4) : fourVecCoord (0 : FourVec) μ = 0 := by
  fin_cases μ <;> rfl

/-- `fourVecCoord` is a continuous linear map `FourVec →L[ℝ] ℝ` at each coordinate `μ`. -/
def fourVecCoordCLM (μ : Fin 4) : FourVec →L[ℝ] ℝ :=
  match μ with
  | 0 => ContinuousLinearMap.fst ℝ ℝ Mom3
  | 1 => (EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ Mom3)
  | 2 => (EuclideanSpace.proj 1).comp (ContinuousLinearMap.snd ℝ ℝ Mom3)
  | 3 => (EuclideanSpace.proj 2).comp (ContinuousLinearMap.snd ℝ ℝ Mom3)

/-- Evaluation of `fourVecCoordCLM`. -/
@[simp]
theorem fourVecCoordCLM_apply (μ : Fin 4) (v : FourVec) :
    fourVecCoordCLM μ v = fourVecCoord v μ := by
  fin_cases μ <;> rfl

/-- Coordinate expansion of `lorentzInner`. -/
theorem lorentzInner_eq_coord (a b : FourVec) :
    lorentzInner a b = a.1 * b.1 - ∑ j : Fin 3, a.2 j * b.2 j := by
  rw [lorentzInner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-! ### Reaction parameters and macroscopic quantities (Section 2) -/

/-- Mass defect `Δm = m₀ + m₁ - m₂ - m₃` for the reversible reaction `G₁ + G₂ ↔ G₃ + G₄`. -/
def massDefect (m : Fin 4 → ℝ) : ℝ :=
  m 0 + m 1 - m 2 - m 3

/-- Unfolding formula for `massDefect`. -/
theorem massDefect_def (m : Fin 4 → ℝ) :
    massDefect m = m 0 + m 1 - m 2 - m 3 := by rfl

/-- Collision frequency prefactor `ν_i = c m_i / τ_i`. -/
def nu (c : ℝ) (m τ : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  c * m i / τ i

/-- Unfolding formula for `nu`. -/
theorem nu_def (c : ℝ) (m τ : Fin 4 → ℝ) (i : Fin 4) :
    nu c m τ i = c * m i / τ i := by rfl

/-- Positivity of `nu c m τ i` under `0 < c`, `0 < m i`, `0 < τ i`. -/
theorem nu_pos {c : ℝ} {m τ : Fin 4 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i)
    (hτ : ∀ i, 0 < τ i) (i : Fin 4) : 0 < nu c m τ i := by
  rw [nu_def]
  exact div_pos (mul_pos hc (hm i)) (hτ i)

/-- Partial particle four-flow `N_i^μ = c ∫_{ℝ³} p_i^μ f_i dp_i / p_i⁰`. -/
def partialParticleFourFlow (c m : ℝ) (f : Mom3 → ℝ) : FourVec :=
  c • ∫ p : Mom3, (f p / energy c m p) • fourMom c m p

/-- Unfolding formula for `partialParticleFourFlow`. -/
theorem partialParticleFourFlow_def (c m : ℝ) (f : Mom3 → ℝ) :
    partialParticleFourFlow c m f =
      c • ∫ p : Mom3, (f p / energy c m p) • fourMom c m p := by rfl

/-- Total particle four-flow of the mixture `N^μ = ∑_{i=0}^3 N_i^μ`. -/
def particleFourFlow (c : ℝ) (m : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) : FourVec :=
  ∑ i : Fin 4, partialParticleFourFlow c (m i) (f i)

/-- Unfolding formula for `particleFourFlow`. -/
theorem particleFourFlow_def (c : ℝ) (m : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) :
    particleFourFlow c m f = ∑ i : Fin 4, partialParticleFourFlow c (m i) (f i) := by rfl

/-- Partial energy-momentum tensor `T_i^{μν} = c ∫_{ℝ³} p_i^μ p_i^ν f_i dp_i / p_i⁰`. -/
def partialEnergyMomentumTensor (c m : ℝ) (f : Mom3 → ℝ) (μ ν : Fin 4) : ℝ :=
  c * ∫ p : Mom3,
    fourVecCoord (fourMom c m p) μ * fourVecCoord (fourMom c m p) ν * (f p / energy c m p)

/-- Unfolding formula for `partialEnergyMomentumTensor`. -/
theorem partialEnergyMomentumTensor_def (c m : ℝ) (f : Mom3 → ℝ) (μ ν : Fin 4) :
    partialEnergyMomentumTensor c m f μ ν =
      c * ∫ p : Mom3,
        fourVecCoord (fourMom c m p) μ * fourVecCoord (fourMom c m p) ν *
          (f p / energy c m p) := by rfl

/-- Total energy-momentum tensor of the mixture `T^{μν} = ∑_{i=0}^3 T_i^{μν}`. -/
def energyMomentumTensor (c : ℝ) (m : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) (μ ν : Fin 4) : ℝ :=
  ∑ i : Fin 4, partialEnergyMomentumTensor c (m i) (f i) μ ν

/-- Unfolding formula for `energyMomentumTensor`. -/
theorem energyMomentumTensor_def (c : ℝ) (m : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ)
    (μ ν : Fin 4) :
    energyMomentumTensor c m f μ ν =
      ∑ i : Fin 4, partialEnergyMomentumTensor c (m i) (f i) μ ν := by rfl

/-- Eckart macroscopic number density `n_i = √(minkowskiNormSq N_i) / c`. -/
def eckartNumberDensity (c m : ℝ) (f : Mom3 → ℝ) : ℝ :=
  √(TauCeti.minkowskiNormSq (partialParticleFourFlow c m f)) / c

/-- Unfolding formula for `eckartNumberDensity`. -/
theorem eckartNumberDensity_def (c m : ℝ) (f : Mom3 → ℝ) :
    eckartNumberDensity c m f =
      √(TauCeti.minkowskiNormSq (partialParticleFourFlow c m f)) / c := by rfl

/-- Eckart four-velocity `U_i^μ = N_i^μ / n_i`. -/
def eckartFourVelocity (c m : ℝ) (f : Mom3 → ℝ) : FourVec :=
  (eckartNumberDensity c m f)⁻¹ • partialParticleFourFlow c m f

/-- Unfolding formula for `eckartFourVelocity`. -/
theorem eckartFourVelocity_def (c m : ℝ) (f : Mom3 → ℝ) :
    eckartFourVelocity c m f =
      (eckartNumberDensity c m f)⁻¹ • partialParticleFourFlow c m f := by rfl

/-- Relates `eckartFourVelocity` to `c • TauCeti.hyperboloidNormalize N_i`. -/
theorem eckartFourVelocity_eq_hyperboloidNormalize (c m : ℝ) (f : Mom3 → ℝ) :
    eckartFourVelocity c m f =
      c • TauCeti.hyperboloidNormalize (partialParticleFourFlow c m f) := by
  rw [eckartFourVelocity_def, eckartNumberDensity_def, TauCeti.hyperboloidNormalize_def,
    smul_smul, inv_div, div_eq_mul_inv]

/-- Entropy four-flow `S^μ = -k c ∑_i ∫_{ℝ³} p_i^μ f_i ln(f_i h³ / g_{s_i}) dp_i / p_i⁰`. -/
def entropyFourFlow (c h k : ℝ) (g m : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) : FourVec :=
  (-k * c) • ∑ i : Fin 4,
    ∫ p : Mom3, (f i p * Real.log (f i p * h ^ 3 / g i) / energy c (m i) p) •
      fourMom c (m i) p

/-- Unfolding formula for `entropyFourFlow`. -/
theorem entropyFourFlow_def (c h k : ℝ) (g m : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) :
    entropyFourFlow c h k g m f =
      (-k * c) • ∑ i : Fin 4,
        ∫ p : Mom3, (f i p * Real.log (f i p * h ^ 3 / g i) / energy c (m i) p) •
          fourMom c (m i) p := by rfl

/-! ### Relaxation operator, Jüttner attractor, and constraints (Section 3) -/

/-- Fugacity-like prefactor `A_i(β̃, μ̃_i) = (g_{s_i} / h³) exp(β̃ μ̃_i)`. -/
def juttnerCoeff (h g μ β : ℝ) : ℝ :=
  (g / h ^ 3) * Real.exp (β * μ)

/-- Unfolding formula for `juttnerCoeff`. -/
@[simp]
theorem juttnerCoeff_apply (h g μ β : ℝ) :
    juttnerCoeff h g μ β = (g / h ^ 3) * Real.exp (β * μ) := by rfl

/-- Positivity of `juttnerCoeff` when `0 < h` and `0 < g`. -/
theorem juttnerCoeff_pos {h g : ℝ} (hh : 0 < h) (hg : 0 < g) (μ β : ℝ) :
    0 < juttnerCoeff h g μ β := by
  rw [juttnerCoeff_apply]
  exact mul_pos (div_pos hg (pow_pos hh 3)) (Real.exp_pos _)

/-- Relativistic Jüttner distribution
`J_i(μ̃_i, Ũ, β̃; p) = (g_{s_i} / h³) exp(β̃ μ̃_i - β̃ Ũ^μ p_{iμ})`. -/
def juttner (c h g m μ : ℝ) (U : FourVec) (β : ℝ) (p : Mom3) : ℝ :=
  (g / h ^ 3) * Real.exp (β * μ - β * lorentzInner U (fourMom c m p))

/-- Unfolding formula for `juttner`. -/
theorem juttner_def (c h g m μ : ℝ) (U : FourVec) (β : ℝ) (p : Mom3) :
    juttner c h g m μ U β p =
      (g / h ^ 3) * Real.exp (β * μ - β * lorentzInner U (fourMom c m p)) := by rfl

/-- Factorization of `juttner` in terms of `juttnerCoeff`. -/
theorem juttner_eq_coeff_mul_exp (c h g m μ : ℝ) (U : FourVec) (β : ℝ) (p : Mom3) :
    juttner c h g m μ U β p =
      juttnerCoeff h g μ β * Real.exp (-β * lorentzInner U (fourMom c m p)) := by
  rw [juttner_def, juttnerCoeff_apply, mul_assoc, ← Real.exp_add, sub_eq_add_neg, neg_mul]

/-- Positivity of `juttner` when `0 < h` and `0 < g`. -/
theorem juttner_pos {c h g : ℝ} (hh : 0 < h) (hg : 0 < g) (m μ : ℝ) (U : FourVec)
    (β : ℝ) (p : Mom3) : 0 < juttner c h g m μ U β p := by
  rw [juttner_def]
  exact mul_pos (div_pos hg (pow_pos hh 3)) (Real.exp_pos _)

/-- Continuity of `p ↦ juttner c h g m μ U β p`. -/
@[fun_prop]
theorem continuous_juttner (c h g m μ : ℝ) (U : FourVec) (β : ℝ) :
    Continuous (juttner c h g m μ U β) := by
  rw [show juttner c h g m μ U β =
      fun p ↦ (g / h ^ 3) * Real.exp (β * μ - β * lorentzInner U (fourMom c m p)) from
    funext (juttner_def c h g m μ U β)]
  refine continuous_const.mul (Real.continuous_exp.comp (continuous_const.sub ?_))
  refine continuous_const.mul ?_
  have hL : Continuous (fun p : Mom3 ↦ lorentzInner U (fourMom c m p)) := by
    simp_rw [lorentzInner_apply, fourMom_fst, fourMom_snd]
    exact (continuous_const.mul (continuous_energy c m)).sub (continuous_const.inner continuous_id)
  exact hL

/-- Marle-type reactive BGK relaxation operator
`C̃_i(p) = (c m_i / (τ_i p_i⁰)) (J_i(p) - f_i(p))`. -/
def bgkRelaxation (c h : ℝ) (m τ g : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ)
    (μ : Fin 4 → ℝ) (U : FourVec) (β : ℝ) (i : Fin 4) (p : Mom3) : ℝ :=
  nu c m τ i / energy c (m i) p * (juttner c h (g i) (m i) (μ i) U β p - f i p)

/-- Unfolding formula for `bgkRelaxation`. -/
theorem bgkRelaxation_def (c h : ℝ) (m τ g : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ)
    (μ : Fin 4 → ℝ) (U : FourVec) (β : ℝ) (i : Fin 4) (p : Mom3) :
    bgkRelaxation c h m τ g f μ U β i p =
      nu c m τ i / energy c (m i) p *
        (juttner c h (g i) (m i) (μ i) U β p - f i p) := by rfl

/-- Mass-action law `μ̃₀ + μ̃₁ = μ̃₂ + μ̃₃`. -/
def MassActionLaw (μ : Fin 4 → ℝ) : Prop :=
  μ 0 + μ 1 = μ 2 + μ 3

/-- Characterization of `MassActionLaw`. -/
@[simp, grind =]
theorem massActionLaw_iff (μ : Fin 4 → ℝ) :
    MassActionLaw μ ↔ μ 0 + μ 1 = μ 2 + μ 3 := Iff.rfl

/-- Pairwise species-number and total 4-momentum conservation constraints for the BGK
relaxation operator. -/
def ConservationConstraints (c h : ℝ) (m τ g : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ)
    (μ : Fin 4 → ℝ) (U : FourVec) (β : ℝ) : Prop :=
  (∫ p : Mom3, bgkRelaxation c h m τ g f μ U β 0 p) +
      (∫ p : Mom3, bgkRelaxation c h m τ g f μ U β 2 p) = 0 ∧
    (∫ p : Mom3, bgkRelaxation c h m τ g f μ U β 0 p) +
      (∫ p : Mom3, bgkRelaxation c h m τ g f μ U β 3 p) = 0 ∧
    (∫ p : Mom3, bgkRelaxation c h m τ g f μ U β 1 p) +
      (∫ p : Mom3, bgkRelaxation c h m τ g f μ U β 3 p) = 0 ∧
    (∑ i : Fin 4, ∫ p : Mom3, bgkRelaxation c h m τ g f μ U β i p • fourMom c (m i) p) = 0

/-- Characterization of `ConservationConstraints`. -/
@[simp]
theorem conservationConstraints_iff (c h : ℝ) (m τ g : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ)
    (μ : Fin 4 → ℝ) (U : FourVec) (β : ℝ) :
    ConservationConstraints c h m τ g f μ U β ↔
      (∫ p : Mom3, bgkRelaxation c h m τ g f μ U β 0 p) +
          (∫ p : Mom3, bgkRelaxation c h m τ g f μ U β 2 p) = 0 ∧
        (∫ p : Mom3, bgkRelaxation c h m τ g f μ U β 0 p) +
          (∫ p : Mom3, bgkRelaxation c h m τ g f μ U β 3 p) = 0 ∧
        (∫ p : Mom3, bgkRelaxation c h m τ g f μ U β 1 p) +
          (∫ p : Mom3, bgkRelaxation c h m τ g f μ U β 3 p) = 0 ∧
        (∑ i : Fin 4,
          ∫ p : Mom3, bgkRelaxation c h m τ g f μ U β i p • fourMom c (m i) p) = 0 :=
  Iff.rfl

/-- Componentwise reformulation of total 4-momentum conservation in `ConservationConstraints`. -/
theorem sum_integral_smul_fourMom_eq_zero_iff
    (w : Fin 4 → Mom3 → ℝ) (m : Fin 4 → ℝ) (c : ℝ)
    (hw : ∀ i, Integrable (fun p : Mom3 ↦ w i p • fourMom c (m i) p)) :
    (∑ i : Fin 4, ∫ p : Mom3, w i p • fourMom c (m i) p) = 0 ↔
      ∀ μ : Fin 4, (∑ i : Fin 4, ∫ p : Mom3, fourVecCoord (fourMom c (m i) p) μ * w i p) = 0 := by
  rw [fourVec_eq_iff_coord]
  refine forall_congr' fun μ ↦ ?_
  have hclm : ∀ i,
      fourVecCoord (∫ p : Mom3, w i p • fourMom c (m i) p) μ =
        ∫ p : Mom3, fourVecCoord (fourMom c (m i) p) μ * w i p := by
    intro i
    rw [← fourVecCoordCLM_apply]
    rw [← ContinuousLinearMap.integral_comp_comm _ (hw i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [fourVecCoordCLM_apply, fourVecCoord_smul, mul_comm]
  have hsum : fourVecCoord (∑ i : Fin 4, ∫ p : Mom3, w i p • fourMom c (m i) p) μ =
      ∑ i : Fin 4, fourVecCoord (∫ p : Mom3, w i p • fourMom c (m i) p) μ := by
    simp only [← fourVecCoordCLM_apply, map_sum]
  rw [hsum, fourVecCoord_zero_vec]
  simp_rw [hclm]

/-! ### Moment integrals and transcendental auxiliary functions -/

/-- Rest-frame moment integral `M_i(β̃) = ∫_{ℝ³} exp(-c β̃ p_i⁰) dp_i`. -/
def mIntegral (c m β : ℝ) : ℝ :=
  ∫ p : Mom3, Real.exp (-c * β * energy c m p)

/-- Unfolding formula for `mIntegral`. -/
theorem mIntegral_def (c m β : ℝ) :
    mIntegral c m β = ∫ p : Mom3, Real.exp (-c * β * energy c m p) := by rfl

/-- Rest-frame Lorentz-invariant moment integral
`M̃_i(β̃) = ∫_{ℝ³} exp(-c β̃ p_i⁰) / p_i⁰ dp_i`. -/
def mTildeIntegral (c m β : ℝ) : ℝ :=
  ∫ p : Mom3, Real.exp (-c * β * energy c m p) / energy c m p

/-- Unfolding formula for `mTildeIntegral`. -/
theorem mTildeIntegral_def (c m β : ℝ) :
    mTildeIntegral c m β = ∫ p : Mom3, Real.exp (-c * β * energy c m p) / energy c m p := by rfl

/-- Moment ratio `M_i(β̃) / M̃_i(β̃)`. -/
def mRatio (c m β : ℝ) : ℝ :=
  mIntegral c m β / mTildeIntegral c m β

/-- Unfolding formula for `mRatio`. -/
@[simp]
theorem mRatio_apply (c m β : ℝ) :
    mRatio c m β = mIntegral c m β / mTildeIntegral c m β := by rfl

/-- Auxiliary function
`ξ(β̃) = M₀/M̃₀ + M₁/M̃₁ - M₂/M̃₂ - M₃/M̃₃`. -/
def xiFun (c : ℝ) (m : Fin 4 → ℝ) (β : ℝ) : ℝ :=
  mRatio c (m 0) β + mRatio c (m 1) β - mRatio c (m 2) β - mRatio c (m 3) β

/-- Unfolding formula for `xiFun`. -/
theorem xiFun_def (c : ℝ) (m : Fin 4 → ℝ) (β : ℝ) :
    xiFun c m β =
      mRatio c (m 0) β + mRatio c (m 1) β - mRatio c (m 2) β - mRatio c (m 3) β := by rfl

/-- Lorentz-invariant zeroth moment `∫_{ℝ³} f_i(p) / p_i⁰ dp_i`. -/
def reducedDensity (c : ℝ) (m : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) (i : Fin 4) : ℝ :=
  ∫ p : Mom3, f i p / energy c (m i) p

/-- Unfolding formula for `reducedDensity`. -/
theorem reducedDensity_def (c : ℝ) (m : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) (i : Fin 4) :
    reducedDensity c m f i = ∫ p : Mom3, f i p / energy c (m i) p := by rfl

/-- Auxiliary sum `Σ(β̃) = ∑_{i=0}^3 (M_i(β̃) / M̃_i(β̃)) ν_i ∫_{ℝ³} f_i / p_i⁰ dp_i`. -/
def sigmaFun (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) (β : ℝ) : ℝ :=
  ∑ i : Fin 4, mRatio c (m i) β * nu c m τ i * (∫ p : Mom3, f i p / energy c (m i) p)

/-- Unfolding formula for `sigmaFun`. -/
theorem sigmaFun_def (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) (β : ℝ) :
    sigmaFun c m τ f β =
      ∑ i : Fin 4, mRatio c (m i) β * nu c m τ i * (∫ p : Mom3, f i p / energy c (m i) p) := by
  rfl

/-- Lorentz-invariant norm `Z = (1/c) √(minkowskiNormSq (∑_i ν_i N_i))`. -/
def zInvariant (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) : ℝ :=
  √(TauCeti.minkowskiNormSq (∑ i : Fin 4, nu c m τ i • partialParticleFourFlow c (m i) (f i))) /
    c

/-- Unfolding formula for `zInvariant`. -/
theorem zInvariant_def (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) :
    zInvariant c m τ f =
      √(TauCeti.minkowskiNormSq
        (∑ i : Fin 4, nu c m τ i • partialParticleFourFlow c (m i) (f i))) / c := by rfl

/-- Feasible parameter set `D ⊂ ℝ × (0, ∞)` for `(μ̃₀, β̃)` guaranteeing positive arguments
for `μ̃₁, μ̃₂, μ̃₃`. -/
def feasibleDomain (c h : ℝ) (m τ g : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) : Set (ℝ × ℝ) :=
  { x : ℝ × ℝ |
    0 < x.2 ∧
      -(nu c m τ 1 / nu c m τ 0) * (∫ p : Mom3, f 1 p / energy c (m 1) p) <
        mTildeIntegral c (m 0) x.2 * juttnerCoeff h (g 0) x.1 x.2 -
          (∫ p : Mom3, f 0 p / energy c (m 0) p) ∧
      mTildeIntegral c (m 0) x.2 * juttnerCoeff h (g 0) x.1 x.2 -
          (∫ p : Mom3, f 0 p / energy c (m 0) p) <
        min ((nu c m τ 2 / nu c m τ 0) * (∫ p : Mom3, f 2 p / energy c (m 2) p))
            ((nu c m τ 3 / nu c m τ 0) * (∫ p : Mom3, f 3 p / energy c (m 3) p)) }

/-- Membership characterization for `feasibleDomain`. -/
@[simp, grind =]
theorem mem_feasibleDomain (c h : ℝ) (m τ g : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ)
    (x : ℝ × ℝ) :
    x ∈ feasibleDomain c h m τ g f ↔
      0 < x.2 ∧
        -(nu c m τ 1 / nu c m τ 0) * (∫ p : Mom3, f 1 p / energy c (m 1) p) <
          mTildeIntegral c (m 0) x.2 * juttnerCoeff h (g 0) x.1 x.2 -
            (∫ p : Mom3, f 0 p / energy c (m 0) p) ∧
        mTildeIntegral c (m 0) x.2 * juttnerCoeff h (g 0) x.1 x.2 -
            (∫ p : Mom3, f 0 p / energy c (m 0) p) <
          min ((nu c m τ 2 / nu c m τ 0) * (∫ p : Mom3, f 2 p / energy c (m 2) p))
              ((nu c m τ 3 / nu c m τ 0) * (∫ p : Mom3, f 3 p / energy c (m 3) p)) :=
  Iff.rfl

/-- Reduced feasible domain `D_β ⊂ (0, ∞)` for `β̃` on `{β | 0 < β ∧ ξ(β) ≠ 0}`. -/
def feasibleBetaDomain (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) : Set ℝ :=
  { β : ℝ |
    0 < β ∧ xiFun c m β ≠ 0 ∧
      max (-(nu c m τ 0 * (∫ p : Mom3, f 0 p / energy c (m 0) p)))
          (-(nu c m τ 1 * (∫ p : Mom3, f 1 p / energy c (m 1) p))) <
        (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β ∧
      (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β <
        min (nu c m τ 2 * (∫ p : Mom3, f 2 p / energy c (m 2) p))
            (nu c m τ 3 * (∫ p : Mom3, f 3 p / energy c (m 3) p)) }

/-- Membership characterization for `feasibleBetaDomain`. -/
@[simp, grind =]
theorem mem_feasibleBetaDomain (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) (β : ℝ) :
    β ∈ feasibleBetaDomain c m τ f ↔
      0 < β ∧ xiFun c m β ≠ 0 ∧
        max (-(nu c m τ 0 * (∫ p : Mom3, f 0 p / energy c (m 0) p)))
            (-(nu c m τ 1 * (∫ p : Mom3, f 1 p / energy c (m 1) p))) <
          (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β ∧
        (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β <
          min (nu c m τ 2 * (∫ p : Mom3, f 2 p / energy c (m 2) p))
              (nu c m τ 3 * (∫ p : Mom3, f 3 p / energy c (m 3) p)) :=
  Iff.rfl

/-- Reduced feasible chemical-potential domain `D_μ = {μ̃₀ | (μ̃₀, β#) ∈ D}`. -/
def feasibleMuDomain (c h : ℝ) (m τ g : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ)
    (betaSharp : ℝ) : Set ℝ :=
  { μ0 : ℝ | (μ0, betaSharp) ∈ feasibleDomain c h m τ g f }

/-- Membership characterization for `feasibleMuDomain`. -/
@[simp, grind =]
theorem mem_feasibleMuDomain (c h : ℝ) (m τ g : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ)
    (betaSharp μ0 : ℝ) :
    μ0 ∈ feasibleMuDomain c h m τ g f betaSharp ↔
      (μ0, betaSharp) ∈ feasibleDomain c h m τ g f :=
  Iff.rfl

/-- Left-hand side of the reduced mass-action equation in `(μ̃₀, β̃)`. -/
def muRelLHS (c h : ℝ) (m τ g : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) (μ0 β : ℝ) : ℝ :=
  (mTildeIntegral c (m 2) β * mTildeIntegral c (m 3) β /
      (mTildeIntegral c (m 0) β * mTildeIntegral c (m 1) β)) *
    ((mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) μ0 β *
        ((∫ p : Mom3, f 1 p / energy c (m 1) p) +
          (nu c m τ 0 / nu c m τ 1) *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) μ0 β -
              (∫ p : Mom3, f 0 p / energy c (m 0) p)))) /
      (((∫ p : Mom3, f 2 p / energy c (m 2) p) -
          (nu c m τ 0 / nu c m τ 2) *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) μ0 β -
              (∫ p : Mom3, f 0 p / energy c (m 0) p))) *
        ((∫ p : Mom3, f 3 p / energy c (m 3) p) -
          (nu c m τ 0 / nu c m τ 3) *
            (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) μ0 β -
              (∫ p : Mom3, f 0 p / energy c (m 0) p)))))

/-- Unfolding formula for `muRelLHS`. -/
theorem muRelLHS_def (c h : ℝ) (m τ g : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) (μ0 β : ℝ) :
    muRelLHS c h m τ g f μ0 β =
      (mTildeIntegral c (m 2) β * mTildeIntegral c (m 3) β /
          (mTildeIntegral c (m 0) β * mTildeIntegral c (m 1) β)) *
        ((mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) μ0 β *
            ((∫ p : Mom3, f 1 p / energy c (m 1) p) +
              (nu c m τ 0 / nu c m τ 1) *
                (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) μ0 β -
                  (∫ p : Mom3, f 0 p / energy c (m 0) p)))) /
          (((∫ p : Mom3, f 2 p / energy c (m 2) p) -
              (nu c m τ 0 / nu c m τ 2) *
                (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) μ0 β -
                  (∫ p : Mom3, f 0 p / energy c (m 0) p))) *
            ((∫ p : Mom3, f 3 p / energy c (m 3) p) -
              (nu c m τ 0 / nu c m τ 3) *
                (mTildeIntegral c (m 0) β * juttnerCoeff h (g 0) μ0 β -
                  (∫ p : Mom3, f 0 p / energy c (m 0) p))))) := by rfl

/-- Reduced mass-action function `Φ(β̃)` on `D_β`. -/
def phiFun (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) (β : ℝ) : ℝ :=
  (mTildeIntegral c (m 2) β * mTildeIntegral c (m 3) β /
      (mTildeIntegral c (m 0) β * mTildeIntegral c (m 1) β)) *
    ((((∫ p : Mom3, f 0 p / energy c (m 0) p) +
          (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ 0 * xiFun c m β)) *
        ((∫ p : Mom3, f 1 p / energy c (m 1) p) +
          (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ 1 * xiFun c m β))) /
      (((∫ p : Mom3, f 2 p / energy c (m 2) p) -
          (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ 2 * xiFun c m β)) *
        ((∫ p : Mom3, f 3 p / energy c (m 3) p) -
          (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ 3 * xiFun c m β))))

/-- Unfolding formula for `phiFun`. -/
theorem phiFun_def (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) (β : ℝ) :
    phiFun c m τ f β =
      (mTildeIntegral c (m 2) β * mTildeIntegral c (m 3) β /
          (mTildeIntegral c (m 0) β * mTildeIntegral c (m 1) β)) *
        ((((∫ p : Mom3, f 0 p / energy c (m 0) p) +
              (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ 0 * xiFun c m β)) *
            ((∫ p : Mom3, f 1 p / energy c (m 1) p) +
              (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ 1 * xiFun c m β))) /
          (((∫ p : Mom3, f 2 p / energy c (m 2) p) -
              (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ 2 * xiFun c m β)) *
            ((∫ p : Mom3, f 3 p / energy c (m 3) p) -
              (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ 3 * xiFun c m β)))) := by
  rfl

end Papers.arxiv_2509_02037
