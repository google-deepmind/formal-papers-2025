module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Giacomo Dimarco, Federica
   Ferrarese, Lorenzo Pareschi, "Robust feedback control of collisional plasma dynamics in
   presence of uncertainties", arXiv:2505.19992 (v2), https://arxiv.org/abs/2505.19992. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19992.CellControlComparison
public import Papers.arxiv_2505_19992.ParticleTransport
public import Papers.arxiv_2505_19992.StochasticCollocation

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Section 4 Benchmark Initial Data, Boundary Diagnostics, and Multi-Regime Witnesses

Formalization of the benchmark plasma configurations, boundary thermal energy diagnostics
(`\eqref{eq:energy}`–`\eqref{eq:mass_boundary}`), and concrete multi-regime non-vacuity witnesses
for Section 4 (`\label{sec:num_esp}`) and Appendix A (`\label{app:old_control}`) of Albi,
Dimarco, Ferrarese, and Pareschi (`arXiv:2505.19992v2`):

1. **2D Sod shock tube initial data (`\eqref{eq:sod_2D_initial_distr}`–`\eqref{eq:T0_10}`)**:
   piecewise density/temperature Maxwellian initialization and exact macroscopic moment recovery.
2. **Kelvin–Helmholtz instability initial data
   (`\eqref{eq:kelvin_initial_density}`–`\eqref{eq:temp_sigma_kelvin}`)**:
   `sech`-modulated density with sheared bi-Maxwellian velocity streams and uncertain temperature.
3. **Boundary thermal energy and temperature diagnostics
   (`\eqref{eq:energy}`–`\eqref{eq:mass_boundary}`)**:
   boundary density `\rho_b^n`, boundary mean velocity `U_b^n`, centered boundary momentum
   cancellation, thermal energy `\mathcal{E}_b^n`, boundary temperature
   `T_b^n = \rho_b^n \mathcal{E}_b^n`, and existence of a worst-case boundary-temperature
   maximizing collocation node (`\eqref{eq:R_max}`).
4. **Joint multi-regime non-vacuity witnesses**:
   explicit verification under the Section 4 parameters (`M = 50`, `h = 0.05`,
   `α_x = 5`, `β_x = 2`, `α_v = 15`, `β_v = 12`, `γ = 2.5e-3`), smooth quadratic electrostatic
   Poisson potential (`\eqref{eq:Poisson}`), and `2`-point Gauss–Legendre collocation /
   worst-case Dirac measures across all three KKT regimes (`-M`, `(-M, M)`, `+M`), strict
   sub-optimality of cell-constant controls relative to `particleFeedbackControl`, and the
   `O(h^2)` Filbet–Jin vs explicit transport gap.

## Main declarations

* `Papers.«arxiv-2505.19992».sodInitialDensity`,
  `Papers.«arxiv-2505.19992».sodInitialTemp`,
  `Papers.«arxiv-2505.19992».sodInitialTempScaled`,
  `Papers.«arxiv-2505.19992».sodInitialDist`,
  `Papers.«arxiv-2505.19992».sodInitialDist_moments`
* `Papers.«arxiv-2505.19992».kelvinInitialDensity`,
  `Papers.«arxiv-2505.19992».kelvinInitialTemp`,
  `Papers.«arxiv-2505.19992».kelvinInitialDist`,
  `Papers.«arxiv-2505.19992».kelvinInitialDist_moments`
* `Papers.«arxiv-2505.19992».boundaryDensity`,
  `Papers.«arxiv-2505.19992».boundaryMeanVel`,
  `Papers.«arxiv-2505.19992».boundaryEnergy`,
  `Papers.«arxiv-2505.19992».boundaryTemp`,
  `Papers.«arxiv-2505.19992».boundary_centered_momentum_eq_zero`,
  `Papers.«arxiv-2505.19992».exists_worstCase_boundaryTemp_node`
* `Papers.«arxiv-2505.19992».gl2Measure`,
  `Papers.«arxiv-2505.19992».witness_poisson_potential`,
  `Papers.«arxiv-2505.19992».witness_particleControl_three_regimes`,
  `Papers.«arxiv-2505.19992».witness_cell_vs_particle_strict_gap`,
  `Papers.«arxiv-2505.19992».witness_cellControl_three_regimes_worstCase`,
  `Papers.«arxiv-2505.19992».witness_sod_kelvin_and_filbet_dynamics`

## Source correspondence

* `ADFP.tex` (`arXiv:2505.19992v2`):
  `\eqref{eq:Poisson}`, `\label{sec:num_esp}`
  (`\eqref{eq:sod_2D_initial_distr}`–`\eqref{eq:temp_sigma_kelvin}`), and
  `\label{app:old_control}` comparison parameters.
-/

public section

namespace Papers.arxiv_2505_19992

open MeasureTheory Set
open scoped BigOperators ENNReal Polynomial

local notation "Ed2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. 2D Sod shock tube initial data -/

section SodShockData

/-- Initial Sod shock tube density `ρ₀(x)`: `1` on `y ∈ [0.5, 1]` and `0.125` outside. -/
noncomputable def sodInitialDensity (x : Ed2) : ℝ :=
  if 0.5 ≤ x 1 ∧ x 1 ≤ 1 then 1 else 0.125

/-- Initial Sod shock tube uncertain temperature `T₀(x, z)`: `1 + 0.25 * z` on `y ∈ [0.5, 1]`
and `0.1 + 0.25 * z` outside. -/
noncomputable def sodInitialTemp (x : Ed2) (z : ℝ) : ℝ :=
  (if 0.5 ≤ x 1 ∧ x 1 ≤ 1 then 1 else 0.1) + 0.25 * z

/-- Rescaled deterministic Sod temperature profile taking `cHi` on `y ∈ [0.5, 1]` and `cLo`
outside. -/
noncomputable def sodInitialTempScaled (cLo cHi : ℝ) (x : Ed2) : ℝ :=
  if 0.5 ≤ x 1 ∧ x 1 ≤ 1 then cHi else cLo

/-- Initial 2D Sod shock tube Maxwellian distribution `f₀(x, v, z)`. -/
noncomputable def sodInitialDist (x v : Ed2) (z : ℝ) : ℝ :=
  localMaxwellian (sodInitialDensity x) 0 (sodInitialTemp x z) v

lemma sodInitialDensity_pos (x : Ed2) : 0 < sodInitialDensity x := by
  unfold sodInitialDensity
  split_ifs <;> norm_num

lemma sodInitialTemp_pos (x : Ed2) {z : ℝ} (hz : 0 ≤ z) : 0 < sodInitialTemp x z := by
  unfold sodInitialTemp
  split_ifs <;> linarith

/-- Macroscopic moments `(ρ, U, T)` of `sodInitialDist x · z` match `(ρ₀(x), 0, T₀(x, z))` for
every `z ≥ 0`. -/
theorem sodInitialDist_moments (x : Ed2) {z : ℝ} (hz : 0 ≤ z) :
    chargeDensity (fun v ↦ sodInitialDist x v z) = sodInitialDensity x ∧
      meanVelocity (fun v ↦ sodInitialDist x v z) = 0 ∧
      temperature (fun v ↦ sodInitialDist x v z) = sodInitialTemp x z :=
  moments_localMaxwellian (sodInitialDensity_pos x).ne' 0 (sodInitialTemp_pos x hz)

end SodShockData

/-! ### 2. Kelvin–Helmholtz instability initial data -/

section KelvinHelmholtzData

/-- Initial Kelvin–Helmholtz spatial density
`ρ₀(x) = (1.5 / (2 * π)) * (cosh (y / 0.9))⁻¹ *`
`  (1 + eps0 * cos (3 * k0 * x + eps1 * sin (k0 * x)))`. -/
noncomputable def kelvinInitialDensity (k0 eps0 eps1 : ℝ) (x : Ed2) : ℝ :=
  (1.5 / (2 * Real.pi)) * (Real.cosh (x 1 / 0.9))⁻¹ *
    (1 + eps0 * Real.cos (3 * k0 * x 0 + eps1 * Real.sin (k0 * x 0)))

/-- Initial Kelvin–Helmholtz uncertain temperature `T₀(z) = 0.15 + 0.25 * z`. -/
def kelvinInitialTemp (z : ℝ) : ℝ :=
  0.15 + 0.25 * z

/-- Initial Kelvin–Helmholtz sheared Maxwellian distribution `f₀(x, v, z)`, with mean velocity
`(-ux, 0)` for `y ≥ 0` and `(ux, 0)` for `y < 0`. -/
noncomputable def kelvinInitialDist (k0 eps0 eps1 ux : ℝ) (x v : Ed2) (z : ℝ) : ℝ :=
  let U : Ed2 := WithLp.toLp 2 ![if 0 ≤ x 1 then -ux else ux, 0]
  localMaxwellian (kelvinInitialDensity k0 eps0 eps1 x) U (kelvinInitialTemp z) v

lemma kelvinInitialTemp_pos {z : ℝ} (hz : 0 ≤ z) : 0 < kelvinInitialTemp z := by
  unfold kelvinInitialTemp; linarith

lemma kelvinInitialDensity_pos (k0 eps1 : ℝ) {eps0 : ℝ} (heps : |eps0| < 1) (x : Ed2) :
    0 < kelvinInitialDensity k0 eps0 eps1 x := by
  unfold kelvinInitialDensity
  have hpi : 0 < 1.5 / (2 * Real.pi) := by positivity
  have hcosh : 0 < (Real.cosh (x 1 / 0.9))⁻¹ := inv_pos.mpr (Real.cosh_pos _)
  have hcos : |eps0 * Real.cos (3 * k0 * x 0 + eps1 * Real.sin (k0 * x 0))| < 1 := by
    rw [abs_mul]
    calc |eps0| * |Real.cos (3 * k0 * x 0 + eps1 * Real.sin (k0 * x 0))|
        ≤ |eps0| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |eps0| := mul_one _
      _ < 1 := heps
  have hfac : 0 < 1 + eps0 * Real.cos (3 * k0 * x 0 + eps1 * Real.sin (k0 * x 0)) := by
    linarith [(abs_lt.mp hcos).1]
  exact mul_pos (mul_pos hpi hcosh) hfac

/-- Macroscopic moments of `kelvinInitialDist` match `kelvinInitialDensity`, sheared stream
velocity `±(ux, 0)`, and `kelvinInitialTemp z` whenever `|eps0| < 1` and `0 ≤ z`. -/
theorem kelvinInitialDist_moments (k0 eps1 ux : ℝ) {eps0 : ℝ} (heps : |eps0| < 1)
    (x : Ed2) {z : ℝ} (hz : 0 ≤ z) :
    chargeDensity (fun v ↦ kelvinInitialDist k0 eps0 eps1 ux x v z) =
        kelvinInitialDensity k0 eps0 eps1 x ∧
      meanVelocity (fun v ↦ kelvinInitialDist k0 eps0 eps1 ux x v z) =
        WithLp.toLp 2 ![if 0 ≤ x 1 then -ux else ux, 0] ∧
      temperature (fun v ↦ kelvinInitialDist k0 eps0 eps1 ux x v z) = kelvinInitialTemp z :=
  moments_localMaxwellian (kelvinInitialDensity_pos k0 eps1 heps x).ne'
    (WithLp.toLp 2 ![if 0 ≤ x 1 then -ux else ux, 0]) (kelvinInitialTemp_pos hz)

end KelvinHelmholtzData

/-! ### 3. Boundary diagnostics -/

section BoundaryDiagnostics

/-- Boundary mass fraction `(N * N_b)⁻¹ * ∑ m, if inBdy m then 1 else 0`. -/
noncomputable def boundaryDensity {N : ℕ} (Nb : ℕ) (inBdy : Fin N → Bool) : ℝ :=
  ((N * Nb : ℕ) : ℝ)⁻¹ * ∑ m : Fin N, if inBdy m then 1 else 0

/-- Boundary mean velocity `(N * N_b * ρ_b)⁻¹ • ∑ m, if inBdy m then v m else 0`. -/
noncomputable def boundaryMeanVel {N : ℕ} (Nb : ℕ) (v : Fin N → Ed2) (inBdy : Fin N → Bool) :
    Ed2 :=
  (((N * Nb : ℕ) : ℝ) * boundaryDensity Nb inBdy)⁻¹ •
    ∑ m : Fin N, if inBdy m then v m else 0

/-- Boundary thermal energy `(2 * N * N_b)⁻¹ * ∑ m, if inBdy m then ‖v m - U_b‖^2 else 0`. -/
noncomputable def boundaryEnergy {N : ℕ} (Nb : ℕ) (v : Fin N → Ed2) (inBdy : Fin N → Bool) : ℝ :=
  (2 * ((N * Nb : ℕ) : ℝ))⁻¹ *
    ∑ m : Fin N, if inBdy m then ‖v m - boundaryMeanVel Nb v inBdy‖ ^ 2 else 0

/-- Boundary temperature diagnostic `T_b = ρ_b * E_b`. -/
noncomputable def boundaryTemp {N : ℕ} (Nb : ℕ) (v : Fin N → Ed2) (inBdy : Fin N → Bool) : ℝ :=
  boundaryDensity Nb inBdy * boundaryEnergy Nb v inBdy

lemma boundaryDensity_nonneg {N : ℕ} (Nb : ℕ) (inBdy : Fin N → Bool) :
    0 ≤ boundaryDensity Nb inBdy := by
  unfold boundaryDensity
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun m _ ↦ ?_)
  split_ifs <;> norm_num

lemma boundaryEnergy_nonneg {N : ℕ} (Nb : ℕ) (v : Fin N → Ed2) (inBdy : Fin N → Bool) :
    0 ≤ boundaryEnergy Nb v inBdy := by
  unfold boundaryEnergy
  refine mul_nonneg (inv_nonneg.mpr (mul_nonneg zero_le_two (Nat.cast_nonneg _)))
    (Finset.sum_nonneg fun m _ ↦ ?_)
  split_ifs <;> [exact sq_nonneg _; exact le_rfl]

lemma boundaryTemp_nonneg {N : ℕ} (Nb : ℕ) (v : Fin N → Ed2) (inBdy : Fin N → Bool) :
    0 ≤ boundaryTemp Nb v inBdy :=
  mul_nonneg (boundaryDensity_nonneg Nb inBdy) (boundaryEnergy_nonneg Nb v inBdy)

lemma boundaryDensity_le_inv {N Nb : ℕ} (hN : 0 < N) (hNb : 0 < Nb) (inBdy : Fin N → Bool) :
    boundaryDensity Nb inBdy ≤ (Nb : ℝ)⁻¹ := by
  unfold boundaryDensity
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNb_pos : (0 : ℝ) < Nb := Nat.cast_pos.mpr hNb
  have hsum : (∑ m : Fin N, if inBdy m then (1 : ℝ) else 0) ≤ N := by
    calc (∑ m : Fin N, if inBdy m then (1 : ℝ) else 0)
        ≤ ∑ _m : Fin N, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ by split_ifs <;> norm_num
      _ = N := by simp
  calc ((N * Nb : ℕ) : ℝ)⁻¹ * ∑ m : Fin N, (if inBdy m then (1 : ℝ) else 0)
      ≤ ((N * Nb : ℕ) : ℝ)⁻¹ * N :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (Nb : ℝ)⁻¹ := by push_cast; field_simp [hN_pos.ne', hNb_pos.ne']

/-- Centered momentum cancellation for boundary particles whenever `0 < N`, `0 < Nb`, and
`boundaryDensity Nb inBdy ≠ 0`. -/
theorem boundary_centered_momentum_eq_zero {N Nb : ℕ} (hN : 0 < N) (hNb : 0 < Nb)
    (v : Fin N → Ed2) {inBdy : Fin N → Bool} (hρ : boundaryDensity Nb inBdy ≠ 0) :
    ∑ m : Fin N, (if inBdy m then v m - boundaryMeanVel Nb v inBdy else 0) = 0 := by
  have hNNb_ne : ((N * Nb : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hN.ne' hNb.ne')
  have hprod_ne : ((N * Nb : ℕ) : ℝ) * boundaryDensity Nb inBdy ≠ 0 :=
    mul_ne_zero hNNb_ne hρ
  have hcount : ∑ m : Fin N, (if inBdy m then (1 : ℝ) else 0) =
      ((N * Nb : ℕ) : ℝ) * boundaryDensity Nb inBdy := by
    unfold boundaryDensity
    rw [← mul_assoc, mul_inv_cancel₀ hNNb_ne, one_mul]
  have heq : (fun m : Fin N ↦ if inBdy m then v m - boundaryMeanVel Nb v inBdy else 0) =
      fun m : Fin N ↦ (if inBdy m then v m else 0) -
        (if inBdy m then (1 : ℝ) else 0) • boundaryMeanVel Nb v inBdy := by
    funext m
    split_ifs <;> simp
  simp_rw [heq, Finset.sum_sub_distrib, ← Finset.sum_smul, hcount]
  unfold boundaryMeanVel
  rw [smul_inv_smul₀ hprod_ne, sub_self]

/-- Existence of a worst-case boundary-temperature maximizing collocation node: for `0 < Nz`
collocation nodes `zNodes : Fin Nz → Ωz`, there exists `k₀ : Fin Nz` such that
`worstCaseOperator (zNodes k₀)` dominates `boundaryTemp` across all collocation nodes. -/
theorem exists_worstCase_boundaryTemp_node {Ωz : Type*} [MeasurableSpace Ωz]
    [MeasurableSingletonClass Ωz] {Nz N : ℕ} (hNz : 0 < Nz) (Nb : ℕ)
    (v : Ωz → Fin N → Ed2) (inBdy : Ωz → Fin N → Bool) (zNodes : Fin Nz → Ωz) :
    ∃ k₀ : Fin Nz, ∀ k : Fin Nz,
      boundaryTemp Nb (v (zNodes k)) (inBdy (zNodes k)) ≤
        worstCaseOperator (zNodes k₀) (fun z ↦ boundaryTemp Nb (v z) (inBdy z)) := by
  have hne : (Finset.univ : Finset (Fin Nz)).Nonempty :=
    ⟨⟨0, hNz⟩, Finset.mem_univ _⟩
  obtain ⟨k₀, _, hk₀⟩ :=
    Finset.exists_max_image Finset.univ
      (fun k : Fin Nz ↦ boundaryTemp Nb (v (zNodes k)) (inBdy (zNodes k))) hne
  refine ⟨k₀, fun k ↦ ?_⟩
  rw [worstCaseOperator_eq_eval]
  exact hk₀ k (Finset.mem_univ k)

end BoundaryDiagnostics

/-! ### 4. Joint multi-regime non-vacuity witnesses -/

section JointNonVacuityWitnesses

/-- Two-point Gauss–Legendre collocation probability measure on `[0, 1]`. -/
noncomputable def gl2Measure : Measure ℝ :=
  scMeasure (Quadrature.gaussLegendreUnitRule 1).weights
    (Quadrature.gaussLegendreUnitRule 1).nodes

lemma gl2Measure_def :
    gl2Measure = scMeasure (Quadrature.gaussLegendreUnitRule 1).weights
      (Quadrature.gaussLegendreUnitRule 1).nodes := by rfl

private lemma gl2Measure_isProb : IsProbabilityMeasure gl2Measure := by
  refine isProbabilityMeasure_scMeasure ?_ ?_ (Quadrature.gaussLegendreUnitRule 1).nodes
  · intro k; exact (Quadrature.isPositive_gaussLegendreUnitRule 1 k).le
  · exact (Quadrature.isExactOfDegree_gaussLegendreUnitRule 1).sum_weights

private lemma gl2_memLp (φ : ℝ → ℝ) : MemLp φ 2 gl2Measure := by
  rw [gl2Measure_def]
  exact memLp_scMeasure _ _ 2 φ

private lemma gl2_stat_const (c : ℝ) : statOperator gl2Measure (fun _ ↦ c) = c := by
  have : IsProbabilityMeasure gl2Measure := gl2Measure_isProb
  exact statOperator_const gl2Measure c

private lemma gl2_stat_linear (a b : ℝ) : statOperator gl2Measure (fun z ↦ a + b * z) =
    a + b * (1 / 2) := by
  have hpos : ∀ k, 0 ≤ (Quadrature.gaussLegendreUnitRule 1).weights k :=
    fun k ↦ (Quadrature.isPositive_gaussLegendreUnitRule 1 k).le
  rw [gl2Measure_def, ← scExpectation_eq_statOperator hpos]
  have hcongr : (fun k ↦ a + b * (Quadrature.gaussLegendreUnitRule 1).nodes k) =
      fun k ↦ (Polynomial.C a + Polynomial.C b * Polynomial.X).eval
        ((Quadrature.gaussLegendreUnitRule 1).nodes k) := by
    funext k; simp
  have hex := gaussLegendreCollocationExpectation_eq_scExpectation 1
    (fun t ↦ (Polynomial.C a + Polynomial.C b * Polynomial.X).eval t)
  rw [hcongr, ← hex]
  have hdeg : (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 2 * 1 + 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le b Polynomial.X).trans
      (Polynomial.natDegree_X_le.trans (by norm_num))
  rw [gaussLegendreCollocation_exact_poly 1 hdeg]
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ a) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have hint_lin : IntervalIntegrable (fun t : ℝ ↦ b * t) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ b * t).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint_const hint_lin,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  have hid : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by simp
  rw [hid]
  ring

/-- **Smooth 2D electrostatic Poisson potential witness**: the quadratic potential
`φ(x) = -((x 0)^2 + (x 1)^2) / 4`, linear field `E(x) = (1 / 2) • x`, and constant density
`ρ(x) = 2` satisfy `IsPoissonPotential φ E ρ` and Gauss's divergence law
`div E = ρ - 1 = 1` at every `x : Ed2`. -/
theorem witness_poisson_potential :
    let φ : Ed2 → ℝ := fun x ↦ -((x 0) ^ 2 + (x 1) ^ 2) / 4
    let E : Ed2 → Ed2 := fun x ↦ (1 / 2 : ℝ) • x
    let ρ : Ed2 → ℝ := fun _ ↦ 2
    IsPoissonPotential φ E ρ ∧
      ∀ x : Ed2, ∑ i : Fin 2, inner ℝ (fderiv ℝ E x (EuclideanSpace.single i 1))
        (EuclideanSpace.single i 1) = 1 := by
  let L₀ : Ed2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let L₁ : Ed2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  let φ : Ed2 → ℝ := fun x ↦ -((x 0) ^ 2 + (x 1) ^ 2) / 4
  let E : Ed2 → Ed2 := fun x ↦ (1 / 2 : ℝ) • x
  let ρ : Ed2 → ℝ := fun _ ↦ 2
  have hL₀ : ∀ y : Ed2, L₀ y = y 0 := fun y ↦ by simp [L₀]
  have hL₁ : ∀ y : Ed2, L₁ y = y 1 := fun y ↦ by simp [L₁]
  have hφ_eq : φ = fun x ↦ (-1 / 4 : ℝ) * ((L₀ x) ^ 2 + (L₁ x) ^ 2) := by
    funext x
    simp only [φ, hL₀, hL₁]
    ring
  have hfd_φ : ∀ x : Ed2,
      HasFDerivAt φ ((-1 / 4 : ℝ) • ((2 • L₀ x ^ (2 - 1)) • L₀ +
        (2 • L₁ x ^ (2 - 1)) • L₁)) x := by
    intro x
    rw [hφ_eq]
    exact ((L₀.hasFDerivAt.pow 2).add (L₁.hasFDerivAt.pow 2)).const_mul (-1 / 4 : ℝ)
  have hfd_eval : ∀ x w : Ed2, fderiv ℝ φ x w = -((1 / 2 : ℝ) * (x 0 * w 0 + x 1 * w 1)) := by
    intro x w
    rw [(hfd_φ x).fderiv]
    simp only [smul_apply, add_apply, hL₀, hL₁, nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have hpart0 : (fun y : Ed2 ↦ fderiv ℝ φ y (EuclideanSpace.single 0 1)) =
      fun y ↦ (-1 / 2 : ℝ) * L₀ y := by
    funext y
    rw [hfd_eval, hL₀]
    simp
    ring
  have hpart1 : (fun y : Ed2 ↦ fderiv ℝ φ y (EuclideanSpace.single 1 1)) =
      fun y ↦ (-1 / 2 : ℝ) * L₁ y := by
    funext y
    rw [hfd_eval, hL₁]
    simp
    ring
  have hP : IsPoissonPotential φ E ρ := by
    rw [isPoissonPotential_def]
    refine ⟨fun x ↦ (hfd_φ x).differentiableAt, ?_, ?_, ?_⟩
    · intro x i
      fin_cases i
      · simp only [Fin.zero_eta, hpart0]; exact L₀.differentiableAt.const_mul (-1 / 2 : ℝ)
      · simp only [Fin.mk_one, hpart1]; exact L₁.differentiableAt.const_mul (-1 / 2 : ℝ)
    · intro x w
      rw [hfd_eval, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [E, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      ring
    · intro x
      rw [Fin.sum_univ_two]
      have hd0 : fderiv ℝ (fun y : Ed2 ↦ fderiv ℝ φ y (EuclideanSpace.single 0 1)) x
          (EuclideanSpace.single 0 1) = -1 / 2 := by
        rw [hpart0, ((L₀.hasFDerivAt).const_mul (-1 / 2 : ℝ)).fderiv]
        simp [L₀]
      have hd1 : fderiv ℝ (fun y : Ed2 ↦ fderiv ℝ φ y (EuclideanSpace.single 1 1)) x
          (EuclideanSpace.single 1 1) = -1 / 2 := by
        rw [hpart1, ((L₁.hasFDerivAt).const_mul (-1 / 2 : ℝ)).fderiv]
        simp [L₁]
      rw [hd0, hd1]
      simp [ρ]
      norm_num
  refine ⟨hP, fun x ↦ ?_⟩
  have hE_diff : DifferentiableAt ℝ E x := by
    change DifferentiableAt ℝ (fun y : Ed2 ↦ (1 / 2 : ℝ) • y) x
    fun_prop
  have hdiv := poisson_divergence_eq hP hE_diff
  change ∑ i : Fin 2, inner ℝ (fderiv ℝ E x (EuclideanSpace.single i 1))
      (EuclideanSpace.single i 1) = 1
  rw [hdiv]
  simp only [ρ]
  norm_num

/-- **Multi-regime KKT and global-optimality witness for `particleFeedbackControl`**:
with parameters `M = 50`, `h = 0.05`, `αx = 5`, `βx = 2`, `αv = 15`, `βv = 12`, `γ = 2.5e-3`,
`yHat = 0.75`, and `2`-point Gauss–Legendre collocation measure `gl2Measure`,
`particleFeedbackControl` satisfies `IsParticleControlKKT` and global box minimization across all
three regimes: lower saturation (`-50`), strict interior (`Ioo (-50) 50`), and upper saturation
(`+50`). -/
theorem witness_particleControl_three_regimes :
    let vx : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1 / 10
    let Ey : Fin 2 → ℝ → ℝ := fun _ _ ↦ 0
    let yHat : ℝ → ℝ := fun _ ↦ 0.75
    let yBar : ℝ → ℝ := fun _ ↦ 3 / 4
    let vyBar : ℝ → ℝ := fun _ ↦ 0
    let yLo : Fin 2 → ℝ → ℝ := fun _ _ ↦ 3 / 4
    let vyLo : Fin 2 → ℝ → ℝ := fun _ _ ↦ -1
    let yInt : Fin 2 → ℝ → ℝ := fun _ z ↦ 1 / 2 + z
    let vyInt : Fin 2 → ℝ → ℝ := fun _ _ ↦ 0
    let yHi : Fin 2 → ℝ → ℝ := fun _ _ ↦ 3 / 4
    let vyHi : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
    let BLo := particleFeedbackControl gl2Measure 50 (by norm_num) (2.5e-3) 5 2 15 12
      0.05 yLo vx vyLo Ey yHat yBar vyBar
    let BInt := particleFeedbackControl gl2Measure 50 (by norm_num) (2.5e-3) 5 2 15 12
      0.05 yInt vx vyInt Ey yHat yBar vyBar
    let BHi := particleFeedbackControl gl2Measure 50 (by norm_num) (2.5e-3) 5 2 15 12
      0.05 yHi vx vyHi Ey yHat yBar vyBar
    IsProbabilityMeasure gl2Measure ∧
      IsMinOn (scaledDiscreteCostFunctional gl2Measure 5 2 15 12 (2.5e-3) 0.05
        yInt vx vyInt Ey yHat yBar vyBar) {w : Fin 2 → ℝ | ∀ m, w m ∈ Icc (-50 : ℝ) 50} BInt ∧
      (BLo 0 = -50 ∧
        IsParticleControlKKT gl2Measure 50 (2.5e-3) 5 2 15 12 0.05 yLo vx vyLo Ey yHat yBar vyBar
          BLo) ∧
      (BInt 0 = 7000 / 647 ∧ BInt 0 ∈ Ioo (-50 : ℝ) 50 ∧
        IsParticleControlKKT gl2Measure 50 (2.5e-3) 5 2 15 12 0.05 yInt vx vyInt Ey yHat yBar vyBar
          BInt) ∧
      (BHi 0 = 50 ∧
        IsParticleControlKKT gl2Measure 50 (2.5e-3) 5 2 15 12 0.05 yHi vx vyHi Ey yHat yBar vyBar
          BHi) := by
  have : IsProbabilityMeasure gl2Measure := gl2Measure_isProb
  refine ⟨gl2Measure_isProb, ?_, ?_, ?_, ?_⟩
  · exact (isMinOn_scaledDiscreteCostFunctional_iff gl2Measure (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun m ↦ gl2_memLp _) (fun m ↦ gl2_memLp _) (fun m ↦ gl2_memLp _) (fun m ↦ gl2_memLp _)
      (gl2_memLp _) (gl2_memLp _) (gl2_memLp _)
      (fun m ↦ particleFeedbackControl_mem_Icc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m)).mpr rfl
  · have hBLo : particleFeedbackControl gl2Measure 50 (by norm_num) (2.5e-3) 5 2 15 12
        0.05 (fun (_ : Fin 2) (_ : ℝ) ↦ (3 / 4 : ℝ)) (fun _ _ ↦ 1 / 10) (fun _ _ ↦ -1)
        (fun _ _ ↦ 0) (fun _ ↦ 0.75) (fun _ ↦ 3 / 4) (fun _ ↦ 0) 0 = -50 := by
      rw [particleFeedbackControl_def, particleDenominator_def]
      have hnum : statOperator gl2Measure (fun z ↦
          particleRx 5 2 0.75 (3 / 4) 0.05 (3 / 4) (1 / 10) (-1) 0 +
            particleRv 15 12 0 0.05 (1 / 10) (-1) 0) = -2.735 := by
        have hconst : (fun _ : ℝ ↦
            particleRx 5 2 0.75 (3 / 4) 0.05 (3 / 4) (1 / 10) (-1) 0 +
              particleRv 15 12 0 0.05 (1 / 10) (-1) 0) = fun _ ↦ (-2.735 : ℝ) := by
          funext _; simp [particleRx_def, particleRv_def]; norm_num
        rw [hconst, gl2_stat_const]
      have hden : 2.5e-3 + statOperator gl2Measure (fun z ↦
          particleSx 5 2 0.05 (1 / 10) + particleSv 15 12 0.05 (1 / 10)) = 647 / 40000 := by
        have hconst : (fun _ : ℝ ↦ particleSx 5 2 0.05 (1 / 10) +
            particleSv 15 12 0.05 (1 / 10)) = fun _ ↦ (547 / 40000 : ℝ) := by
          funext _; simp [particleSx_def, particleSv_def]; norm_num
        rw [hconst, gl2_stat_const]; norm_num
      rw [hnum, hden, Set.projIcc_of_le_left (by norm_num) (by norm_num)]
    refine ⟨hBLo, ?_⟩
    exact (isParticleControlKKT_iff gl2Measure (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _).mpr rfl
  · have hBInt : particleFeedbackControl gl2Measure 50 (by norm_num) (2.5e-3) 5 2 15 12
        0.05 (fun (_ : Fin 2) (z : ℝ) ↦ 1 / 2 + z) (fun _ _ ↦ 1 / 10) (fun _ _ ↦ 0)
        (fun _ _ ↦ 0) (fun _ ↦ 0.75) (fun _ ↦ 3 / 4) (fun _ ↦ 0) 0 = 7000 / 647 := by
      rw [particleFeedbackControl_def, particleDenominator_def]
      have hnum : statOperator gl2Measure (fun z ↦
          particleRx 5 2 0.75 (3 / 4) 0.05 (1 / 2 + z) (1 / 10) 0 0 +
            particleRv 15 12 0 0.05 (1 / 10) 0 0) = 7 / 40 := by
        have hlin : (fun z : ℝ ↦
            particleRx 5 2 0.75 (3 / 4) 0.05 (1 / 2 + z) (1 / 10) 0 0 +
              particleRv 15 12 0 0.05 (1 / 10) 0 0) = fun z ↦ (-7 / 40 : ℝ) + (7 / 10) * z := by
          funext z; simp [particleRx_def, particleRv_def]; ring
        rw [hlin, gl2_stat_linear]; norm_num
      have hden : 2.5e-3 + statOperator gl2Measure (fun z ↦
          particleSx 5 2 0.05 (1 / 10) + particleSv 15 12 0.05 (1 / 10)) = 647 / 40000 := by
        have hconst : (fun _ : ℝ ↦ particleSx 5 2 0.05 (1 / 10) +
            particleSv 15 12 0.05 (1 / 10)) = fun _ ↦ (547 / 40000 : ℝ) := by
          funext _; simp [particleSx_def, particleSv_def]; norm_num
        rw [hconst, gl2_stat_const]; norm_num
      rw [hnum, hden, Set.projIcc_of_mem (by norm_num) (by constructor <;> norm_num)]
      norm_num
    refine ⟨hBInt, ?_, ?_⟩
    · rw [hBInt]; constructor <;> norm_num
    · exact (isParticleControlKKT_iff gl2Measure (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _).mpr rfl
  · have hBHi : particleFeedbackControl gl2Measure 50 (by norm_num) (2.5e-3) 5 2 15 12
        0.05 (fun (_ : Fin 2) (_ : ℝ) ↦ (3 / 4 : ℝ)) (fun _ _ ↦ 1 / 10) (fun _ _ ↦ 1)
        (fun _ _ ↦ 0) (fun _ ↦ 0.75) (fun _ ↦ 3 / 4) (fun _ ↦ 0) 0 = 50 := by
      rw [particleFeedbackControl_def, particleDenominator_def]
      have hnum : statOperator gl2Measure (fun z ↦
          particleRx 5 2 0.75 (3 / 4) 0.05 (3 / 4) (1 / 10) 1 0 +
            particleRv 15 12 0 0.05 (1 / 10) 1 0) = 2.735 := by
        have hconst : (fun _ : ℝ ↦
            particleRx 5 2 0.75 (3 / 4) 0.05 (3 / 4) (1 / 10) 1 0 +
              particleRv 15 12 0 0.05 (1 / 10) 1 0) = fun _ ↦ (2.735 : ℝ) := by
          funext _; simp [particleRx_def, particleRv_def]; norm_num
        rw [hconst, gl2_stat_const]
      have hden : 2.5e-3 + statOperator gl2Measure (fun z ↦
          particleSx 5 2 0.05 (1 / 10) + particleSv 15 12 0.05 (1 / 10)) = 647 / 40000 := by
        have hconst : (fun _ : ℝ ↦ particleSx 5 2 0.05 (1 / 10) +
            particleSv 15 12 0.05 (1 / 10)) = fun _ ↦ (547 / 40000 : ℝ) := by
          funext _; simp [particleSx_def, particleSv_def]; norm_num
        rw [hconst, gl2_stat_const]; norm_num
      rw [hnum, hden, Set.projIcc_of_right_le (by norm_num) (by norm_num)]
    refine ⟨hBHi, ?_⟩
    exact (isParticleControlKKT_iff gl2Measure (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ _).mpr rfl

/-- **Strict cell-wise vs particle-wise gap witness on a two-particle cell**: under benchmark
parameters (`M = 50`, `h = 0.05`, `αx = 5`, `βx = 2`, `αv = 15`, `βv = 12`, `γ = 2.5e-3`,
`yHat = 0.75`) and `2`-point Gauss–Legendre collocation with uncertain initial positions
`1/2 + z` and `1 - z` and distinct velocities `1/10`, `3/10`:
1. The particle feedback controls differ strictly (`B* 0 = 7000 / 647` vs `B* 1 = -21000 / 5023`);
2. Cell-wise control has a strictly smaller quadratic denominator
   (`cellSx + cellSv < cellAvg (S_x + S_v)`);
3. Both `cellFeedbackControl` and `cellInterpolatedControl` are strictly suboptimal relative to
   pointwise `particleFeedbackControl`. -/
theorem witness_cell_vs_particle_strict_gap :
    let yOld : Fin 2 → ℝ → ℝ := fun m z ↦ if m = 0 then 1 / 2 + z else 1 - z
    let vx : Fin 2 → ℝ → ℝ := fun m _ ↦ if m = 0 then 1 / 10 else 3 / 10
    let vy : Fin 2 → ℝ → ℝ := fun _ _ ↦ 0
    let Ey : Fin 2 → ℝ → ℝ := fun _ _ ↦ 0
    let yHat : ℝ → ℝ := fun _ ↦ 0.75
    let yBar : ℝ → ℝ := fun z ↦ cellAvg (fun m ↦ yOld m z)
    let vyBar : ℝ → ℝ := fun _ ↦ 0
    let BStar := particleFeedbackControl gl2Measure 50 (by norm_num) (2.5e-3) 5 2 15 12
      0.05 yOld vx vy Ey yHat yBar vyBar
    let BCell := cellFeedbackControl gl2Measure 50 (by norm_num) (2.5e-3) 5 2 15 12 0.75
      0 0.05 yOld vx vy Ey
    let BInterp := cellInterpolatedControl (fun _ : Fin 2 ↦ (0 : Fin 1)) (fun _ ↦ 1 / 2) BStar 0
    BStar 0 = 7000 / 647 ∧ BStar 1 = -21000 / 5023 ∧ BStar 0 ≠ BStar 1 ∧
      (cellSx 5 2 0.05 (fun m ↦ vx m 0) + cellSv 15 12 0.05 (fun m ↦ vx m 0) <
        cellAvg (fun m ↦ particleSx 5 2 0.05 (vx m 0) + particleSv 15 12 0.05 (vx m 0))) ∧
      scaledDiscreteCostFunctional gl2Measure 5 2 15 12 (2.5e-3) 0.05 yOld vx vy Ey yHat yBar
        vyBar BStar <
        scaledDiscreteCostFunctional gl2Measure 5 2 15 12 (2.5e-3) 0.05 yOld vx vy Ey yHat yBar
          vyBar (fun _ ↦ BCell) ∧
      scaledDiscreteCostFunctional gl2Measure 5 2 15 12 (2.5e-3) 0.05 yOld vx vy Ey yHat yBar
        vyBar BStar <
        scaledDiscreteCostFunctional gl2Measure 5 2 15 12 (2.5e-3) 0.05 yOld vx vy Ey yHat yBar
          vyBar (fun _ ↦ BInterp) := by
  have : IsProbabilityMeasure gl2Measure := gl2Measure_isProb
  let yOld : Fin 2 → ℝ → ℝ := fun m z ↦ if m = 0 then 1 / 2 + z else 1 - z
  let vx : Fin 2 → ℝ → ℝ := fun m _ ↦ if m = 0 then 1 / 10 else 3 / 10
  let vy : Fin 2 → ℝ → ℝ := fun _ _ ↦ 0
  let Ey : Fin 2 → ℝ → ℝ := fun _ _ ↦ 0
  let yHat : ℝ → ℝ := fun _ ↦ 0.75
  let yBar : ℝ → ℝ := fun z ↦ cellAvg (fun m ↦ yOld m z)
  let vyBar : ℝ → ℝ := fun _ ↦ 0
  have hyBar : yBar = fun _ ↦ 3 / 4 := by
    funext z
    simp [yBar, yOld, cellAvg_def]
    ring
  let BStar := particleFeedbackControl gl2Measure 50 (by norm_num) (2.5e-3) 5 2 15 12
    0.05 yOld vx vy Ey yHat yBar vyBar
  have hB0 : BStar 0 = 7000 / 647 := by
    rw [show BStar 0 = particleFeedbackControl gl2Measure 50 (by norm_num) (2.5e-3) 5 2 15 12
      0.05 yOld vx vy Ey yHat yBar vyBar 0 from rfl,
      particleFeedbackControl_def, particleDenominator_def, hyBar]
    have hnum : statOperator gl2Measure (fun z ↦
        particleRx 5 2 (yHat z) (3 / 4) 0.05 (yOld 0 z) (vx 0 z) (vy 0 z) (Ey 0 z) +
          particleRv 15 12 (vyBar z) 0.05 (vx 0 z) (vy 0 z) (Ey 0 z)) = 7 / 40 := by
      have hlin : (fun z ↦ particleRx 5 2 (yHat z) (3 / 4) 0.05 (yOld 0 z) (vx 0 z) (vy 0 z)
          (Ey 0 z) + particleRv 15 12 (vyBar z) 0.05 (vx 0 z) (vy 0 z) (Ey 0 z)) =
          fun z ↦ (-7 / 40 : ℝ) + (7 / 10) * z := by
        funext z; simp [yOld, vx, vy, Ey, yHat, vyBar, particleRx_def, particleRv_def]; ring
      rw [hlin, gl2_stat_linear]; norm_num
    have hden : 2.5e-3 + statOperator gl2Measure (fun z ↦
        particleSx 5 2 0.05 (vx 0 z) + particleSv 15 12 0.05 (vx 0 z)) = 647 / 40000 := by
      have hc : (fun z ↦ particleSx 5 2 0.05 (vx 0 z) + particleSv 15 12 0.05 (vx 0 z)) =
          fun _ ↦ (547 / 40000 : ℝ) := by
        funext z; simp [vx, particleSx_def, particleSv_def]; norm_num
      rw [hc, gl2_stat_const]; norm_num
    rw [hnum, hden, Set.projIcc_of_mem (by norm_num) (by constructor <;> norm_num)]
    norm_num
  have hB1 : BStar 1 = -21000 / 5023 := by
    rw [show BStar 1 = particleFeedbackControl gl2Measure 50 (by norm_num) (2.5e-3) 5 2 15 12
      0.05 yOld vx vy Ey yHat yBar vyBar 1 from rfl,
      particleFeedbackControl_def, particleDenominator_def, hyBar]
    have hnum : statOperator gl2Measure (fun z ↦
        particleRx 5 2 (yHat z) (3 / 4) 0.05 (yOld 1 z) (vx 1 z) (vy 1 z) (Ey 1 z) +
          particleRv 15 12 (vyBar z) 0.05 (vx 1 z) (vy 1 z) (Ey 1 z)) = -21 / 40 := by
      have hlin : (fun z ↦ particleRx 5 2 (yHat z) (3 / 4) 0.05 (yOld 1 z) (vx 1 z) (vy 1 z)
          (Ey 1 z) + particleRv 15 12 (vyBar z) 0.05 (vx 1 z) (vy 1 z) (Ey 1 z)) =
          fun z ↦ (21 / 40 : ℝ) + (-21 / 10) * z := by
        funext z; simp [yOld, vx, vy, Ey, yHat, vyBar, particleRx_def, particleRv_def]; ring
      rw [hlin, gl2_stat_linear]; norm_num
    have hden : 2.5e-3 + statOperator gl2Measure (fun z ↦
        particleSx 5 2 0.05 (vx 1 z) + particleSv 15 12 0.05 (vx 1 z)) = 5023 / 40000 := by
      have hc : (fun z ↦ particleSx 5 2 0.05 (vx 1 z) + particleSv 15 12 0.05 (vx 1 z)) =
          fun _ ↦ (4923 / 40000 : ℝ) := by
        funext z; simp [vx, particleSx_def, particleSv_def]; norm_num
      rw [hc, gl2_stat_const]; norm_num
    rw [hnum, hden, Set.projIcc_of_mem (by norm_num) (by constructor <;> norm_num)]
    norm_num
  have hne : BStar 0 ≠ BStar 1 := by rw [hB0, hB1]; norm_num
  have hsub_cell := cellConstControl_suboptimal_strict gl2Measure (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun m ↦ gl2_memLp _) (fun m ↦ gl2_memLp _) (fun m ↦ gl2_memLp _) (fun m ↦ gl2_memLp _)
    (gl2_memLp _) (gl2_memLp _) (gl2_memLp _) ⟨0, 1, hne⟩
    (cellFeedbackControl_mem_Icc gl2Measure 50 (by norm_num) (2.5e-3)
      5 2 15 12 0.75 0 0.05 yOld vx vy Ey)
  have hB_adm : ∀ m : Fin 2, BStar m ∈ Icc (-50 : ℝ) 50 :=
    fun m ↦ particleFeedbackControl_mem_Icc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m
  have hsub_interp := cellConstControl_suboptimal_strict gl2Measure (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun m ↦ gl2_memLp _) (fun m ↦ gl2_memLp _) (fun m ↦ gl2_memLp _) (fun m ↦ gl2_memLp _)
    (gl2_memLp _) (gl2_memLp _) (gl2_memLp _) ⟨0, 1, hne⟩
    (cellInterpolatedControl_mem_Icc (fun _ : Fin 2 ↦ (0 : Fin 1))
      (ω := fun _ ↦ 1 / 2) (by norm_num) (fun _ ↦ by norm_num) hB_adm 0)
  have hden_lt := cellSx_add_Sv_lt_particle_avg_of_ne (Nk := 2) (by norm_num) 2 12 (h := 0.05)
    (αx := 5) (αv := 15) (by norm_num) (vx := fun m ↦ vx m 0) ⟨0, 1, by simp [vx]; norm_num⟩
  exact ⟨hB0, hB1, hne, hden_lt, hsub_cell, hsub_interp⟩

/-- **Multi-regime witness for `cellFeedbackControl` under worst-case Dirac measure**:
under `Measure.dirac (1 : ℝ)` and benchmark parameters, verifies `IsCellControlKKT`,
`isMinOn_scaledCellCostFunctional_iff`, and lower/interior/upper box saturation. -/
theorem witness_cellControl_three_regimes_worstCase :
    let μ : Measure ℝ := Measure.dirac 1
    let yOld : Fin 1 → ℝ → ℝ := fun _ _ ↦ 3 / 4
    let vx : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1 / 10
    let Ey : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
    let BLo := cellFeedbackControl μ 50 (by norm_num) (2.5e-3) 5 2 15 12 0.75 0 0.05
      yOld vx (fun _ _ ↦ -1) Ey
    let BInt := cellFeedbackControl μ 50 (by norm_num) (2.5e-3) 5 2 15 12 0.75 0 0.05
      (fun _ z ↦ 3 / 4 + z / 4) vx (fun _ _ ↦ 0) Ey
    let BHi := cellFeedbackControl μ 50 (by norm_num) (2.5e-3) 5 2 15 12 0.75 0 0.05
      yOld vx (fun _ _ ↦ 1) Ey
    BLo = -50 ∧
      IsCellControlKKT μ 50 (2.5e-3) 5 2 15 12 0.75 0 0.05 yOld vx (fun _ _ ↦ -1) Ey BLo ∧
      BInt = 5000 / 647 ∧ BInt ∈ Ioo (-50 : ℝ) 50 ∧
      IsMinOn (scaledCellCostFunctional μ 5 2 15 12 0.75 0 (2.5e-3) 0.05
        (fun _ z ↦ 3 / 4 + z / 4) vx (fun _ _ ↦ 0) Ey) (Icc (-50 : ℝ) 50) BInt ∧
      BHi = 50 ∧
      IsCellControlKKT μ 50 (2.5e-3) 5 2 15 12 0.75 0 0.05 yOld vx (fun _ _ ↦ 1) Ey BHi := by
  let μ : Measure ℝ := Measure.dirac 1
  have hBLo : cellFeedbackControl μ 50 (by norm_num) (2.5e-3) 5 2 15 12 0.75 0 0.05
      (fun (_ : Fin 1) (_ : ℝ) ↦ (3 / 4 : ℝ)) (fun _ _ ↦ 1 / 10)
      (fun _ _ ↦ -1) (fun _ _ ↦ 0) = -50 := by
    rw [cellFeedbackControl_def, cellDenominator_def]
    have hle : statOperator μ (fun _ ↦
        cellRx 5 2 0.75 0.05 (fun _ : Fin 1 ↦ 3 / 4) (fun _ ↦ 1 / 10)
            (fun _ ↦ -1) (fun _ ↦ 0) +
          cellRv 15 12 0 0.05 (fun _ : Fin 1 ↦ 1 / 10) (fun _ ↦ -1) (fun _ ↦ 0)) /
        (2.5e-3 + statOperator μ (fun _ ↦
          cellSx 5 2 0.05 (fun _ : Fin 1 ↦ 1 / 10) +
            cellSv 15 12 0.05 (fun _ : Fin 1 ↦ 1 / 10))) ≤ -50 := by
      simp [μ, statOperator_def, cellRx_def, cellRv_def, cellSx_def, cellSv_def]
      norm_num
    rw [Set.projIcc_of_le_left (by norm_num) hle]
  have hBInt : cellFeedbackControl μ 50 (by norm_num) (2.5e-3) 5 2 15 12 0.75 0 0.05
      (fun (_ : Fin 1) (z : ℝ) ↦ 3 / 4 + z / 4) (fun _ _ ↦ 1 / 10)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) = 5000 / 647 := by
    rw [cellFeedbackControl_def, cellDenominator_def]
    have heq : statOperator μ (fun z ↦
        cellRx 5 2 0.75 0.05 (fun _ : Fin 1 ↦ 3 / 4 + z / 4) (fun _ ↦ 1 / 10)
            (fun _ ↦ 0) (fun _ ↦ 0) +
          cellRv 15 12 0 0.05 (fun _ : Fin 1 ↦ 1 / 10) (fun _ ↦ 0) (fun _ ↦ 0)) /
        (2.5e-3 + statOperator μ (fun z ↦
          cellSx 5 2 0.05 (fun _ : Fin 1 ↦ 1 / 10) +
             cellSv 15 12 0.05 (fun _ : Fin 1 ↦ 1 / 10))) = 5000 / 647 := by
      simp [μ, statOperator_def, cellRx_def, cellRv_def, cellSx_def, cellSv_def]
      norm_num
    rw [heq, Set.projIcc_of_mem (by norm_num) (by constructor <;> norm_num)]
  have hBHi : cellFeedbackControl μ 50 (by norm_num) (2.5e-3) 5 2 15 12 0.75 0 0.05
      (fun (_ : Fin 1) (_ : ℝ) ↦ (3 / 4 : ℝ)) (fun _ _ ↦ 1 / 10)
      (fun _ _ ↦ 1) (fun _ _ ↦ 0) = 50 := by
    rw [cellFeedbackControl_def, cellDenominator_def]
    have hge : 50 ≤ statOperator μ (fun _ ↦
        cellRx 5 2 0.75 0.05 (fun _ : Fin 1 ↦ 3 / 4) (fun _ ↦ 1 / 10)
            (fun _ ↦ 1) (fun _ ↦ 0) +
          cellRv 15 12 0 0.05 (fun _ : Fin 1 ↦ 1 / 10) (fun _ ↦ 1) (fun _ ↦ 0)) /
        (2.5e-3 + statOperator μ (fun _ ↦
          cellSx 5 2 0.05 (fun _ : Fin 1 ↦ 1 / 10) +
            cellSv 15 12 0.05 (fun _ : Fin 1 ↦ 1 / 10))) := by
      simp [μ, statOperator_def, cellRx_def, cellRv_def, cellSx_def, cellSv_def]
      norm_num
    rw [Set.projIcc_of_right_le (by norm_num) hge]
  refine ⟨hBLo, ?_, hBInt, ?_, ?_, hBHi, ?_⟩
  · exact (isCellControlKKT_iff μ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _).mpr rfl
  · rw [hBInt]; constructor <;> norm_num
  · exact (isMinOn_scaledCellCostFunctional_iff μ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ memLp_dirac (by simp)) (fun _ ↦ memLp_dirac (by simp))
      (fun _ ↦ memLp_dirac (by simp)) (fun _ ↦ memLp_dirac (by simp))
      (cellFeedbackControl_mem_Icc μ 50 (by norm_num) _ _ _ _ _ _ _ _ _ _ _ _)).mpr rfl
  · exact (isCellControlKKT_iff μ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _).mpr rfl

/-- **Sod, Kelvin–Helmholtz, and Filbet–Jin transport witness**: confirms exact moments on both
benchmark initial distributions (`z = 0` Sod and `z = 1/2` Kelvin–Helmholtz), strict positive
density, zero-field kinetic-energy contraction, and strict `O(h^2)` Filbet discrepancy. -/
theorem witness_sod_kelvin_and_filbet_dynamics :
    let xSod : Ed2 := WithLp.toLp 2 ![0.75, 0.75]
    let xKH : Ed2 := WithLp.toLp 2 ![1, -1]
    let v0 : Ed2 := WithLp.toLp 2 ![1, 0]
    let h : ℝ := 0.05
    let B : ℝ := 1.5
    chargeDensity (fun v ↦ sodInitialDist xSod v 0) = 1 ∧
      temperature (fun v ↦ sodInitialDist xSod v 0) = 1 ∧
      0 < kelvinInitialDensity 0.15 0.1 0.001 xKH ∧
      meanVelocity (fun v ↦ kelvinInitialDist 0.15 0.1 0.001 1 xKH v (1 / 2)) =
        WithLp.toLp 2 ![1, 0] ∧
      temperature (fun v ↦ kelvinInitialDist 0.15 0.1 0.001 1 xKH v (1 / 2)) = 0.275 ∧
      IsFilbetStep h B 0 v0 0 (filbetPos h B 0 v0 0) (filbetVel h B 0 v0) ∧
      ‖filbetVel h B 0 v0‖ < ‖v0‖ ∧
      0 < ‖filbetVel h B 0 v0 - (v0 + h • (orthogonalCrossB v0 B + 0))‖ ∧
      ‖filbetVel h B 0 v0 - (v0 + h • (orthogonalCrossB v0 B + 0))‖ ≤
        h ^ 2 * |B| * ‖orthogonalCrossB v0 B + 0‖ := by
  let xSod : Ed2 := WithLp.toLp 2 ![0.75, 0.75]
  let xKH : Ed2 := WithLp.toLp 2 ![1, -1]
  let v0 : Ed2 := WithLp.toLp 2 ![1, 0]
  let h : ℝ := 0.05
  let B : ℝ := 1.5
  have hsod := sodInitialDist_moments xSod (z := 0) le_rfl
  have hsod_rho : sodInitialDensity xSod = 1 := by
    simp [sodInitialDensity, xSod]; norm_num
  have hsod_T : sodInitialTemp xSod 0 = 1 := by
    simp [sodInitialTemp, xSod]; norm_num
  have hkh_pos := kelvinInitialDensity_pos 0.15 0.001 (eps0 := 0.1) (by norm_num) xKH
  have hkh := kelvinInitialDist_moments 0.15 0.001 1 (eps0 := 0.1) (by norm_num) xKH
    (z := 1 / 2) (by norm_num)
  have hkh_U : (WithLp.toLp 2 ![if 0 ≤ xKH 1 then -(1 : ℝ) else 1, 0] : Ed2) =
      WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i <;> simp [xKH]
  have hkh_T : kelvinInitialTemp (1 / 2) = 0.275 := by
    simp [kelvinInitialTemp]; norm_num
  have hstep : IsFilbetStep h B 0 v0 0 (filbetPos h B 0 v0 0) (filbetVel h B 0 v0) :=
    (isFilbetStep_iff h B 0 v0 0 (filbetPos h B 0 v0 0) (filbetVel h B 0 v0)).mpr ⟨rfl, rfl⟩
  have hnorm_sq : ‖filbetVel h B 0 v0‖ ^ 2 < ‖v0‖ ^ 2 := by
    have hdiff_pos : 0 < ‖filbetVel h B 0 v0 - (v0 + h • 0)‖ ^ 2 := by
      have hc0 : (filbetVel h B 0 v0 - (v0 + h • 0)) 0 ≠ 0 := by
        simp [v0, filbetVel_zero_comp, h, B]; norm_num
      have hsq_sum := EuclideanSpace.norm_sq_eq (filbetVel h B 0 v0 - (v0 + h • 0))
      rw [Fin.sum_univ_two] at hsq_sum
      have h0 : 0 < ‖(filbetVel h B 0 v0 - (v0 + h • 0)) 0‖ ^ 2 :=
        sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hc0)
      linarith [sq_nonneg ‖(filbetVel h B 0 v0 - (v0 + h • 0)) 1‖]
    have hid := filbetVel_norm_sq_add_diff h B 0 v0
    simp only [smul_zero, add_zero] at hdiff_pos hid
    linarith
  have hnorm_lt : ‖filbetVel h B 0 v0‖ < ‖v0‖ :=
    by nlinarith [norm_nonneg (filbetVel h B 0 v0), norm_nonneg v0]
  have hgap_pos : 0 < ‖filbetVel h B 0 v0 - (v0 + h • (orthogonalCrossB v0 B + 0))‖ := by
    rw [norm_pos_iff]
    intro heq
    have hc := congrArg (fun u : Ed2 ↦ u 0) heq
    simp [v0, h, B] at hc
    norm_num at hc
  refine ⟨hsod_rho ▸ hsod.1, hsod_T ▸ hsod.2.2, hkh_pos, hkh_U ▸ hkh.2.1, hkh_T ▸ hkh.2.2,
    hstep, hnorm_lt, hgap_pos, filbetVel_sub_explicit_norm_le h B 0 v0⟩

end JointNonVacuityWitnesses

end Papers.arxiv_2505_19992
