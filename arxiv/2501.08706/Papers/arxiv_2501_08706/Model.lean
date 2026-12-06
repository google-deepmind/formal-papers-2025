module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Bayon, P. Fortuny Ayuso, P. J.
   Garcia-Nieto, J. M. Grau, M. M. Ruiz, "Optimal control of counter-terrorism tactics",
   arXiv:2501.08706, https://arxiv.org/abs/2501.08706, DOI:
   https://doi.org/10.1016/j.amc.2018.11.022. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.ArrowSufficiency

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Counter-Terrorism Fire-and-Water Optimal Control Model

Formalization of Section 2 (equations `(Dynamic)`, `(Inflow)`, `(O1)`, `(O2)`, `(O3)`, `(OCP)`),
Section 3 equations `(Funct)`--`(bounds)`, Section 5.1 base-case parameter table and Bernoulli
normalization, and Section 6.2 quadratic cost extension of
Bayón--Fortuny Ayuso--García-Nieto--Grau--Ruiz, *"Optimal Control of Counter-Terrorism Tactics"*
(`arXiv:2501.08706`).

## Main declarations

- `Papers.arxiv_2501_08706.CounterTerrorParams`,
  `Papers.arxiv_2501_08706.CounterTerrorParams.Admissible`,
  `Papers.arxiv_2501_08706.CounterTerrorParams.StrictAdmissible`,
  `Papers.arxiv_2501_08706.baseCase`, `Papers.arxiv_2501_08706.table2Params`:
  parameter record, admissibility predicates, Table 1 base-case instance, and Table 2 family.
- `Papers.arxiv_2501_08706.controlSet`, `Papers.arxiv_2501_08706.inflow`,
  `Papers.arxiv_2501_08706.naturalOutflow`, `Papers.arxiv_2501_08706.waterOutflow`,
  `Papers.arxiv_2501_08706.fireOutflow`, `Papers.arxiv_2501_08706.flow`,
  `Papers.arxiv_2501_08706.vecFlow`: admissible nonnegative controls, inflow/outflow terms, and
  scalar/vector state dynamics.
- `Papers.arxiv_2501_08706.linearCurrentCost`, `Papers.arxiv_2501_08706.linearCost`,
  `Papers.arxiv_2501_08706.linearHamiltonian`, `Papers.arxiv_2501_08706.quadCurrentCost`,
  `Papers.arxiv_2501_08706.quadCost`, `Papers.arxiv_2501_08706.quadHamiltonian`:
  discounted linear and quadratic objective integrands, Hamiltonians, partial derivatives, and
  improper-integral convergence for bounded trajectories.
- `Papers.arxiv_2501_08706.uncontrolledSol`,
  `Papers.arxiv_2501_08706.hasDerivAt_uncontrolledSol`,
  `Papers.arxiv_2501_08706.tendsto_uncontrolledSol`,
  `Papers.arxiv_2501_08706.waterOutflow_eq_fireOutflow_iff`,
  `Papers.arxiv_2501_08706.calibration_ratio_discrepancy_baseCase`:
  uncontrolled Bernoulli solution, asymptotic normalization `k = μ`, and equal-control calibration
  discrepancy at Table 1 values.

## Source correspondence

- `20181002-terror-pfa-LUIS.tex` (compiled Section 2, equations
  `(Dynamic)`--`(OCP)`; Section 3 equations `(Funct)`--`(bounds)`; Section 5.1 Table 1 and
  equations `(503)`, `(508)`, `(518)`--`(519)`; Section 6.2 quadratic functional).

## Formalization Notes

- Section 5.1 (L517--520) writes `\beta \ln(1+u)x^\theta = \gamma \ln(1+v)x \to \gamma/\beta =
  x^{1-\theta} = 1` at `x \simeq 1/10`; exact algebra for equal positive controls yields
  `\gamma/\beta = x^{\theta - 1}`, and at Table 1 values (`x = 1/10`, `\gamma = 0.1`, `\beta =
  0.01`, `\theta = 0.1`) all equalities fail (`calibration_ratio_discrepancy_baseCase`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2501_08706

open Dynamics

/-! ### Parameters, admissibility, and Table 1 / Table 2 instantiations -/

/-- Model parameters for the Caulkins--Bayón et al. fire-and-water counter-terrorism optimal
control problem: constant recruitment `τ`, fire-induced recruitment sensitivity `ρ`, normalization
factor `k`, state recruitment exponent `α`, natural outflow rate `μ`, water efficiency `β` and
exponent `θ`, fire efficiency `γ`, state cost weight `c`, and discount rate `r`. -/
@[ext]
structure CounterTerrorParams where
  /-- Constant baseline recruitment rate `τ ≥ 0`. -/
  τ : ℝ
  /-- Contribution of fire operations to recruitment `ρ ≥ 0`. -/
  ρ : ℝ
  /-- Recruitment normalization factor `k > 0`. -/
  k : ℝ
  /-- State exponent in endogenous recruitment `0 ≤ α ≤ 1`. -/
  α : ℝ
  /-- Natural per-capita terrorist outflow rate `μ > 0`. -/
  μ : ℝ
  /-- Efficiency of water operations `β > 0`. -/
  β : ℝ
  /-- Diminishing-returns exponent of water operations `θ ≤ 1`. -/
  θ : ℝ
  /-- Efficiency of fire operations `γ > 0`. -/
  γ : ℝ
  /-- Cost per unit of terrorists `c > 0`. -/
  c : ℝ
  /-- Positive continuous discount rate `r > 0`. -/
  r : ℝ

namespace CounterTerrorParams

/-- Standing mathematical admissibility conditions on `CounterTerrorParams` from Section 2 and
Section 3.2: `τ, ρ ≥ 0`, `0 ≤ α ≤ 1`, `θ ≤ 1`, and strictly positive `k, μ, β, γ, c, r`. -/
@[expose] def Admissible (p : CounterTerrorParams) : Prop :=
  0 ≤ p.τ ∧ 0 ≤ p.ρ ∧ 0 < p.k ∧ 0 ≤ p.α ∧ p.α ≤ 1 ∧ 0 < p.μ ∧ 0 < p.β ∧ p.θ ≤ 1 ∧
    0 < p.γ ∧ 0 < p.c ∧ 0 < p.r

lemma admissible_def (p : CounterTerrorParams) :
    p.Admissible = (0 ≤ p.τ ∧ 0 ≤ p.ρ ∧ 0 < p.k ∧ 0 ≤ p.α ∧ p.α ≤ 1 ∧ 0 < p.μ ∧
      0 < p.β ∧ p.θ ≤ 1 ∧ 0 < p.γ ∧ 0 < p.c ∧ 0 < p.r) :=
  rfl

@[simp, grind =]
lemma admissible_iff (p : CounterTerrorParams) :
    p.Admissible ↔ 0 ≤ p.τ ∧ 0 ≤ p.ρ ∧ 0 < p.k ∧ 0 ≤ p.α ∧ p.α ≤ 1 ∧ 0 < p.μ ∧
      0 < p.β ∧ p.θ ≤ 1 ∧ 0 < p.γ ∧ 0 < p.c ∧ 0 < p.r :=
  Iff.rfl

/-- Strict standing conditions from Sections 2 and 5.1, adding `0 < ρ`, `α < 1`, `0 ≤ θ`, and
`β < γ` (fire more powerful than water at unit stock). -/
@[expose] def StrictAdmissible (p : CounterTerrorParams) : Prop :=
  p.Admissible ∧ 0 < p.ρ ∧ p.α < 1 ∧ 0 ≤ p.θ ∧ p.β < p.γ

lemma strictAdmissible_def (p : CounterTerrorParams) :
    p.StrictAdmissible = (p.Admissible ∧ 0 < p.ρ ∧ p.α < 1 ∧ 0 ≤ p.θ ∧ p.β < p.γ) :=
  rfl

@[simp, grind =]
lemma strictAdmissible_iff (p : CounterTerrorParams) :
    p.StrictAdmissible ↔ p.Admissible ∧ 0 < p.ρ ∧ p.α < 1 ∧ 0 ≤ p.θ ∧ p.β < p.γ :=
  Iff.rfl

lemma StrictAdmissible.admissible {p : CounterTerrorParams} (hp : p.StrictAdmissible) :
    p.Admissible :=
  hp.1

end CounterTerrorParams

/-- Base-case parameter tuple from Table 1 (Section 5.1). -/
@[expose] noncomputable def baseCase : CounterTerrorParams where
  τ := 1 / 100000
  ρ := 1
  k := 1 / 20
  α := 3 / 4
  μ := 1 / 20
  β := 1 / 100
  θ := 1 / 10
  γ := 1 / 10
  c := 1
  r := 1 / 20

noncomputable instance : Inhabited CounterTerrorParams := ⟨baseCase⟩

/-- Verification that Table 1 `baseCase` satisfies `CounterTerrorParams.StrictAdmissible`. -/
theorem baseCase_strictAdmissible : baseCase.StrictAdmissible := by
  simp only [CounterTerrorParams.strictAdmissible_iff, CounterTerrorParams.admissible_iff,
    baseCase]
  norm_num

/-- Parametric family from Section 5.4 Table 2, varying fire efficiency `γ` and water efficiency
`β` while fixing all remaining parameters to `baseCase`. -/
@[expose] noncomputable def table2Params (γ β : ℝ) : CounterTerrorParams :=
  { baseCase with γ := γ, β := β }

lemma table2Params_def (γ β : ℝ) :
    table2Params γ β = { baseCase with γ := γ, β := β } :=
  rfl

@[simp, grind =]
lemma table2Params_apply (γ β : ℝ) :
    table2Params γ β = { baseCase with γ := γ, β := β } :=
  rfl

/-- Every parameter pair `(γ, β)` with `0 < β < γ` yields a `StrictAdmissible` instance of
`table2Params γ β`. -/
theorem table2Params_strictAdmissible {γ β : ℝ} (hβ : 0 < β) (hβγ : β < γ) :
    (table2Params γ β).StrictAdmissible := by
  have hγ : 0 < γ := hβ.trans hβγ
  simp only [CounterTerrorParams.strictAdmissible_iff, CounterTerrorParams.admissible_iff,
    table2Params, baseCase]
  refine ⟨?_, by norm_num, by norm_num, by norm_num, hβγ⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hβ,
    by norm_num, hγ, by norm_num, by norm_num⟩

/-! ### Controls, inflows, outflows, dynamics, costs, and Hamiltonians -/

/-- Admissible control constraint set `controlSet = [0, ∞) × [0, ∞)` for `(u, v)`. -/
@[expose] def controlSet : Set (ℝ × ℝ) := Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)

lemma controlSet_def : controlSet = Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) :=
  rfl

@[simp, grind =]
lemma mem_controlSet_iff {uv : ℝ × ℝ} : uv ∈ controlSet ↔ 0 ≤ uv.1 ∧ 0 ≤ uv.2 :=
  Iff.rfl

/-- Convexity of the nonnegative control quadrant `controlSet`. -/
lemma convex_controlSet : Convex ℝ controlSet :=
  (convex_Ici (0 : ℝ)).prod (convex_Ici (0 : ℝ))

/-- Closedness of the nonnegative control quadrant `controlSet`. -/
lemma isClosed_controlSet : IsClosed controlSet :=
  isClosed_Ici.prod isClosed_Ici

/-- State- and fire-dependent recruitment inflow `I(v, x) = (1 + ρ v) k x^α`. -/
@[expose] noncomputable def inflow (p : CounterTerrorParams) (v x : ℝ) : ℝ :=
  (1 + p.ρ * v) * p.k * x ^ p.α

lemma inflow_def (p : CounterTerrorParams) :
    inflow p = fun v x ↦ (1 + p.ρ * v) * p.k * x ^ p.α :=
  rfl

@[simp, grind =]
lemma inflow_apply (p : CounterTerrorParams) (v x : ℝ) :
    inflow p v x = (1 + p.ρ * v) * p.k * x ^ p.α :=
  rfl

/-- Natural non-control outflow `O₁(x) = μ x`. -/
@[expose] def naturalOutflow (p : CounterTerrorParams) (x : ℝ) : ℝ :=
  p.μ * x

lemma naturalOutflow_def (p : CounterTerrorParams) :
    naturalOutflow p = fun x ↦ p.μ * x :=
  rfl

@[simp, grind =]
lemma naturalOutflow_apply (p : CounterTerrorParams) (x : ℝ) :
    naturalOutflow p x = p.μ * x :=
  rfl

/-- Water-tactics outflow `O₂(u, x) = β ln(1 + u) x^θ`. -/
@[expose] noncomputable def waterOutflow (p : CounterTerrorParams) (u x : ℝ) : ℝ :=
  p.β * Real.log (1 + u) * x ^ p.θ

lemma waterOutflow_def (p : CounterTerrorParams) :
    waterOutflow p = fun u x ↦ p.β * Real.log (1 + u) * x ^ p.θ :=
  rfl

@[simp, grind =]
lemma waterOutflow_apply (p : CounterTerrorParams) (u x : ℝ) :
    waterOutflow p u x = p.β * Real.log (1 + u) * x ^ p.θ :=
  rfl

/-- Fire-tactics outflow `O₃(v, x) = γ ln(1 + v) x`. -/
@[expose] noncomputable def fireOutflow (p : CounterTerrorParams) (v x : ℝ) : ℝ :=
  p.γ * Real.log (1 + v) * x

lemma fireOutflow_def (p : CounterTerrorParams) :
    fireOutflow p = fun v x ↦ p.γ * Real.log (1 + v) * x :=
  rfl

@[simp, grind =]
lemma fireOutflow_apply (p : CounterTerrorParams) (v x : ℝ) :
    fireOutflow p v x = p.γ * Real.log (1 + v) * x :=
  rfl

/-- Right-hand side of the terrorist stock ODE:
`flow p x u v = τ + (1 + ρ v) k x^α - μ x - β ln(1 + u) x^θ - γ ln(1 + v) x`. -/
@[expose] noncomputable def flow (p : CounterTerrorParams) (x u v : ℝ) : ℝ :=
  p.τ + inflow p v x - naturalOutflow p x - waterOutflow p u x - fireOutflow p v x

lemma flow_def (p : CounterTerrorParams) :
    flow p = fun x u v ↦
      p.τ + inflow p v x - naturalOutflow p x - waterOutflow p u x - fireOutflow p v x :=
  rfl

@[simp, grind =]
lemma flow_apply (p : CounterTerrorParams) (x u v : ℝ) :
    flow p x u v =
      p.τ + (1 + p.ρ * v) * p.k * x ^ p.α - p.μ * x -
        p.β * Real.log (1 + u) * x ^ p.θ - p.γ * Real.log (1 + v) * x :=
  rfl

/-- At `v = 0`, `flow p x u 0` reduces cleanly to the one-control (water-only) dynamics. -/
lemma flow_zero_right (p : CounterTerrorParams) (x u : ℝ) :
    flow p x u 0 = p.τ + p.k * x ^ p.α - p.μ * x - p.β * Real.log (1 + u) * x ^ p.θ := by
  simp only [flow_apply p, mul_zero, add_zero, one_mul, Real.log_one, zero_mul, sub_zero]

/-- Time-autonomous vector-control dynamics adapter `ℝ → ℝ → (ℝ × ℝ) → ℝ` matching
`Dynamics.IsPiecewiseAdmissibleProcess`. -/
@[expose] noncomputable def vecFlow (p : CounterTerrorParams) (_ : ℝ) (x : ℝ) (uv : ℝ × ℝ) : ℝ :=
  flow p x uv.1 uv.2

lemma vecFlow_def (p : CounterTerrorParams) :
    vecFlow p = fun _ x uv ↦ flow p x uv.1 uv.2 :=
  rfl

@[simp, grind =]
lemma vecFlow_apply (p : CounterTerrorParams) (t x : ℝ) (uv : ℝ × ℝ) :
    vecFlow p t x uv = flow p x uv.1 uv.2 :=
  rfl

/-- Current-value linear running cost `c x + u² + v²` (Section 2, Eq. `(OCP)`). -/
@[expose] def linearCurrentCost (p : CounterTerrorParams) (x u v : ℝ) : ℝ :=
  p.c * x + u ^ 2 + v ^ 2

lemma linearCurrentCost_def (p : CounterTerrorParams) :
    linearCurrentCost p = fun x u v ↦ p.c * x + u ^ 2 + v ^ 2 :=
  rfl

@[simp, grind =]
lemma linearCurrentCost_apply (p : CounterTerrorParams) (x u v : ℝ) :
    linearCurrentCost p x u v = p.c * x + u ^ 2 + v ^ 2 :=
  rfl

/-- Discounted linear running cost `(c x + u² + v²) e^{-rt}` for `vecFlow p`. -/
@[expose] noncomputable def linearCost (p : CounterTerrorParams) (t x : ℝ) (uv : ℝ × ℝ) : ℝ :=
  linearCurrentCost p x uv.1 uv.2 * Real.exp (-p.r * t)

lemma linearCost_def (p : CounterTerrorParams) :
    linearCost p = fun t x uv ↦ linearCurrentCost p x uv.1 uv.2 * Real.exp (-p.r * t) :=
  rfl

@[simp, grind =]
lemma linearCost_apply (p : CounterTerrorParams) (t x : ℝ) (uv : ℝ × ℝ) :
    linearCost p t x uv = (p.c * x + uv.1 ^ 2 + uv.2 ^ 2) * Real.exp (-p.r * t) :=
  rfl

/-- Pontryagin control Hamiltonian for the linear-cost problem:
`linearHamiltonian p t x u v λ = (c x + u² + v²) e^{-rt} + λ * flow p x u v`. -/
@[expose] noncomputable def linearHamiltonian (p : CounterTerrorParams) (t x u v lam : ℝ) : ℝ :=
  linearCost p t x (u, v) + lam * flow p x u v

lemma linearHamiltonian_def (p : CounterTerrorParams) :
    linearHamiltonian p = fun t x u v lam ↦ linearCost p t x (u, v) + lam * flow p x u v :=
  rfl

@[simp, grind =]
lemma linearHamiltonian_apply (p : CounterTerrorParams) (t x u v lam : ℝ) :
    linearHamiltonian p t x u v lam =
      (p.c * x + u ^ 2 + v ^ 2) * Real.exp (-p.r * t) + lam * flow p x u v :=
  rfl

lemma pontryaginHamiltonian_linearCost_eq (p : CounterTerrorParams) (t x lam : ℝ)
    (uv : ℝ × ℝ) :
    pontryaginHamiltonian (vecFlow p) (linearCost p) t x lam uv =
      linearHamiltonian p t x uv.1 uv.2 lam := by
  simp only [pontryaginHamiltonian_apply, Real.inner_apply, linearHamiltonian_apply, vecFlow_apply,
    linearCost_apply]

/-- Current-value strictly convex (quadratic) running cost `c x² + u² + v²` (Section 6.2). -/
@[expose] def quadCurrentCost (p : CounterTerrorParams) (x u v : ℝ) : ℝ :=
  p.c * x ^ 2 + u ^ 2 + v ^ 2

lemma quadCurrentCost_def (p : CounterTerrorParams) :
    quadCurrentCost p = fun x u v ↦ p.c * x ^ 2 + u ^ 2 + v ^ 2 :=
  rfl

@[simp, grind =]
lemma quadCurrentCost_apply (p : CounterTerrorParams) (x u v : ℝ) :
    quadCurrentCost p x u v = p.c * x ^ 2 + u ^ 2 + v ^ 2 :=
  rfl

/-- Discounted quadratic running cost `(c x² + u² + v²) e^{-rt}` (Section 6.2). -/
@[expose] noncomputable def quadCost (p : CounterTerrorParams) (t x : ℝ) (uv : ℝ × ℝ) : ℝ :=
  quadCurrentCost p x uv.1 uv.2 * Real.exp (-p.r * t)

lemma quadCost_def (p : CounterTerrorParams) :
    quadCost p = fun t x uv ↦ quadCurrentCost p x uv.1 uv.2 * Real.exp (-p.r * t) :=
  rfl

@[simp, grind =]
lemma quadCost_apply (p : CounterTerrorParams) (t x : ℝ) (uv : ℝ × ℝ) :
    quadCost p t x uv = (p.c * x ^ 2 + uv.1 ^ 2 + uv.2 ^ 2) * Real.exp (-p.r * t) :=
  rfl

/-- Pontryagin control Hamiltonian for the Section 6.2 quadratic-cost problem. -/
@[expose] noncomputable def quadHamiltonian (p : CounterTerrorParams) (t x u v lam : ℝ) : ℝ :=
  quadCost p t x (u, v) + lam * flow p x u v

lemma quadHamiltonian_def (p : CounterTerrorParams) :
    quadHamiltonian p = fun t x u v lam ↦ quadCost p t x (u, v) + lam * flow p x u v :=
  rfl

@[simp, grind =]
lemma quadHamiltonian_apply (p : CounterTerrorParams) (t x u v lam : ℝ) :
    quadHamiltonian p t x u v lam =
      (p.c * x ^ 2 + u ^ 2 + v ^ 2) * Real.exp (-p.r * t) + lam * flow p x u v :=
  rfl

lemma pontryaginHamiltonian_quadCost_eq (p : CounterTerrorParams) (t x lam : ℝ)
    (uv : ℝ × ℝ) :
    pontryaginHamiltonian (vecFlow p) (quadCost p) t x lam uv =
      quadHamiltonian p t x uv.1 uv.2 lam := by
  simp only [pontryaginHamiltonian_apply, Real.inner_apply, quadHamiltonian_apply, vecFlow_apply,
    quadCost_apply]

/-! ### Exact partial derivatives of the dynamics, costs, and Hamiltonians -/

/-- Closed-form partial derivative `∂f/∂x` of `flow p x u v` for `x > 0`. -/
@[expose] noncomputable def flowDerivX (p : CounterTerrorParams) (x u v : ℝ) : ℝ :=
  (1 + p.ρ * v) * p.k * p.α * x ^ (p.α - 1) - p.μ -
    p.β * Real.log (1 + u) * p.θ * x ^ (p.θ - 1) - p.γ * Real.log (1 + v)

lemma flowDerivX_def (p : CounterTerrorParams) :
    flowDerivX p = fun x u v ↦
      (1 + p.ρ * v) * p.k * p.α * x ^ (p.α - 1) - p.μ -
        p.β * Real.log (1 + u) * p.θ * x ^ (p.θ - 1) - p.γ * Real.log (1 + v) :=
  rfl

@[simp, grind =]
lemma flowDerivX_apply (p : CounterTerrorParams) (x u v : ℝ) :
    flowDerivX p x u v =
      (1 + p.ρ * v) * p.k * p.α * x ^ (p.α - 1) - p.μ -
        p.β * Real.log (1 + u) * p.θ * x ^ (p.θ - 1) - p.γ * Real.log (1 + v) :=
  rfl

/-- Closed-form second state partial derivative `∂²f/∂x²` of `flow p x u v` for `x > 0`. -/
@[expose] noncomputable def flowDerivXX (p : CounterTerrorParams) (x u v : ℝ) : ℝ :=
  (1 + p.ρ * v) * p.k * p.α * (p.α - 1) * x ^ (p.α - 2) -
    p.β * Real.log (1 + u) * p.θ * (p.θ - 1) * x ^ (p.θ - 2)

lemma flowDerivXX_def (p : CounterTerrorParams) :
    flowDerivXX p = fun x u v ↦
      (1 + p.ρ * v) * p.k * p.α * (p.α - 1) * x ^ (p.α - 2) -
        p.β * Real.log (1 + u) * p.θ * (p.θ - 1) * x ^ (p.θ - 2) :=
  rfl

@[simp, grind =]
lemma flowDerivXX_apply (p : CounterTerrorParams) (x u v : ℝ) :
    flowDerivXX p x u v =
      (1 + p.ρ * v) * p.k * p.α * (p.α - 1) * x ^ (p.α - 2) -
        p.β * Real.log (1 + u) * p.θ * (p.θ - 1) * x ^ (p.θ - 2) :=
  rfl

/-- Exact derivative of `x ↦ flow p x u v` at every `x > 0`. -/
theorem hasDerivAt_flow_x (p : CounterTerrorParams) {x : ℝ} (hx : 0 < x) (u v : ℝ) :
    HasDerivAt (fun y ↦ flow p y u v) (flowDerivX p x u v) x := by
  have hxα : HasDerivAt (fun y : ℝ ↦ y ^ p.α) (p.α * x ^ (p.α - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hxθ : HasDerivAt (fun y : ℝ ↦ y ^ p.θ) (p.θ * x ^ (p.θ - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hin : HasDerivAt (fun y ↦ (1 + p.ρ * v) * p.k * y ^ p.α)
      ((1 + p.ρ * v) * p.k * (p.α * x ^ (p.α - 1))) x := hxα.const_mul _
  have ho1 : HasDerivAt (fun y ↦ p.μ * y) p.μ x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul p.μ
  have ho2 : HasDerivAt (fun y ↦ p.β * Real.log (1 + u) * y ^ p.θ)
      (p.β * Real.log (1 + u) * (p.θ * x ^ (p.θ - 1))) x := hxθ.const_mul _
  have ho3 : HasDerivAt (fun y ↦ p.γ * Real.log (1 + v) * y) (p.γ * Real.log (1 + v)) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (p.γ * Real.log (1 + v))
  have htot := (((hin.const_add p.τ).sub ho1).sub ho2).sub ho3
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · simp only [Pi.sub_apply, flow_apply]
  · simp only [flowDerivX_apply]
    ring

/-- Exact second derivative of `x ↦ flowDerivX p x u v` at every `x > 0`. -/
theorem hasDerivAt_flowDerivX_x (p : CounterTerrorParams) {x : ℝ} (hx : 0 < x) (u v : ℝ) :
    HasDerivAt (fun y ↦ flowDerivX p y u v) (flowDerivXX p x u v) x := by
  have hxα : HasDerivAt (fun y : ℝ ↦ y ^ (p.α - 1)) ((p.α - 1) * x ^ (p.α - 1 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hxθ : HasDerivAt (fun y : ℝ ↦ y ^ (p.θ - 1)) ((p.θ - 1) * x ^ (p.θ - 1 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h1 := ((hxα.const_mul ((1 + p.ρ * v) * p.k * p.α)).sub_const p.μ).sub
    ((hxθ.const_mul (p.β * Real.log (1 + u) * p.θ))) |>.sub_const (p.γ * Real.log (1 + v))
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · simp only [Pi.sub_apply, flowDerivX_apply]
  · simp only [flowDerivXX_apply]
    have hα2 : p.α - 1 - 1 = p.α - 2 := by ring
    have hθ2 : p.θ - 1 - 1 = p.θ - 2 := by ring
    rw [hα2, hθ2]
    ring

/-- Exact derivative of `u ↦ flow p x u v` for `-1 < u`. -/
theorem hasDerivAt_flow_u (p : CounterTerrorParams) (x : ℝ) {u : ℝ} (hu : -1 < u) (v : ℝ) :
    HasDerivAt (fun s ↦ flow p x s v) (-(p.β * x ^ p.θ / (1 + u))) u := by
  have h1u : 1 + u ≠ 0 := by linarith
  have hlog : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + u)) u := by
    have h1 := ((hasDerivAt_id' u).const_add 1).log h1u
    simpa only [one_div] using h1
  have ho2 : HasDerivAt (fun s ↦ p.β * Real.log (1 + s) * x ^ p.θ)
      (p.β * (1 / (1 + u)) * x ^ p.θ) u := (hlog.const_mul p.β).mul_const (x ^ p.θ)
  have htot := (((hasDerivAt_const u (p.τ + (1 + p.ρ * v) * p.k * x ^ p.α - p.μ * x)).sub ho2).sub
    (hasDerivAt_const u (p.γ * Real.log (1 + v) * x)))
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [Pi.sub_apply, flow_apply]
  · ring

/-- Exact derivative of `v ↦ flow p x u v` for `-1 < v`. -/
theorem hasDerivAt_flow_v (p : CounterTerrorParams) (x u : ℝ) {v : ℝ} (hv : -1 < v) :
    HasDerivAt (fun s ↦ flow p x u s) (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v)) v := by
  have h1v : 1 + v ≠ 0 := by linarith
  have hlog : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + v)) v := by
    have h1 := ((hasDerivAt_id' v).const_add 1).log h1v
    simpa only [one_div] using h1
  have hin : HasDerivAt (fun s ↦ (1 + p.ρ * s) * p.k * x ^ p.α) (p.ρ * p.k * x ^ p.α) v := by
    have hlin := ((hasDerivAt_id' v).const_mul p.ρ).const_add 1
    simpa only [mul_one] using (hlin.mul_const p.k).mul_const (x ^ p.α)
  have ho3 : HasDerivAt (fun s ↦ p.γ * Real.log (1 + s) * x) (p.γ * (1 / (1 + v)) * x) v :=
    (hlog.const_mul p.γ).mul_const x
  have htot := ((hin.const_add p.τ).sub_const (p.μ * x + p.β * Real.log (1 + u) * x ^ p.θ)).sub ho3
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [Pi.sub_apply, flow_apply]
    ring
  · ring

/-- Exact state derivative `H_x` of `linearHamiltonian p t x u v lam` at `x > 0`. -/
theorem hasDerivAt_linearHamiltonian_x (p : CounterTerrorParams) (t : ℝ) {x : ℝ} (hx : 0 < x)
    (u v lam : ℝ) :
    HasDerivAt (fun y ↦ linearHamiltonian p t y u v lam)
      (p.c * Real.exp (-p.r * t) + lam * flowDerivX p x u v) x := by
  have hcost : HasDerivAt (fun y ↦ (p.c * y + u ^ 2 + v ^ 2) * Real.exp (-p.r * t))
      (p.c * Real.exp (-p.r * t)) x := by
    have hd := ((((hasDerivAt_id' x).const_mul p.c).add_const (u ^ 2)).add_const (v ^ 2)).mul_const
      (Real.exp (-p.r * t))
    exact hd.congr_deriv (by ring)
  have hfl := (hasDerivAt_flow_x p hx u v).const_mul lam
  refine ((hcost.add hfl).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv rfl
  simp only [Pi.add_apply, linearHamiltonian_apply]

/-- Exact state derivative `H_x` of `quadHamiltonian p t x u v lam` at `x > 0`. -/
theorem hasDerivAt_quadHamiltonian_x (p : CounterTerrorParams) (t : ℝ) {x : ℝ} (hx : 0 < x)
    (u v lam : ℝ) :
    HasDerivAt (fun y ↦ quadHamiltonian p t y u v lam)
      (2 * p.c * x * Real.exp (-p.r * t) + lam * flowDerivX p x u v) x := by
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have hcost : HasDerivAt (fun y ↦ (p.c * y ^ 2 + u ^ 2 + v ^ 2) * Real.exp (-p.r * t))
      (p.c * (2 * x) * Real.exp (-p.r * t)) x :=
    (((hsq.const_mul p.c).add_const (u ^ 2)).add_const (v ^ 2)).mul_const (Real.exp (-p.r * t))
  have hfl := (hasDerivAt_flow_x p hx u v).const_mul lam
  refine ((hcost.add hfl).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, quadHamiltonian_apply]
  · ring

/-- Exact water-control derivative `H_u` of `linearHamiltonian p t x u v lam` for `-1 < u`. -/
theorem hasDerivAt_linearHamiltonian_u (p : CounterTerrorParams) (t x : ℝ) {u : ℝ} (hu : -1 < u)
    (v lam : ℝ) :
    HasDerivAt (fun s ↦ linearHamiltonian p t x s v lam)
      (2 * u * Real.exp (-p.r * t) - p.β * lam * x ^ p.θ / (1 + u)) u := by
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
  have hcost : HasDerivAt (fun s ↦ (p.c * x + s ^ 2 + v ^ 2) * Real.exp (-p.r * t))
      (2 * u * Real.exp (-p.r * t)) u :=
    ((hsq.const_add (p.c * x)).add_const (v ^ 2)).mul_const (Real.exp (-p.r * t))
  have hfl := (hasDerivAt_flow_u p x hu v).const_mul lam
  refine ((hcost.add hfl).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, linearHamiltonian_apply]
  · ring

/-- Exact water-control derivative `H_u` of `quadHamiltonian p t x u v lam` for `-1 < u`. -/
theorem hasDerivAt_quadHamiltonian_u (p : CounterTerrorParams) (t x : ℝ) {u : ℝ} (hu : -1 < u)
    (v lam : ℝ) :
    HasDerivAt (fun s ↦ quadHamiltonian p t x s v lam)
      (2 * u * Real.exp (-p.r * t) - p.β * lam * x ^ p.θ / (1 + u)) u := by
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
  have hcost : HasDerivAt (fun s ↦ (p.c * x ^ 2 + s ^ 2 + v ^ 2) * Real.exp (-p.r * t))
      (2 * u * Real.exp (-p.r * t)) u :=
    ((hsq.const_add (p.c * x ^ 2)).add_const (v ^ 2)).mul_const (Real.exp (-p.r * t))
  have hfl := (hasDerivAt_flow_u p x hu v).const_mul lam
  refine ((hcost.add hfl).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, quadHamiltonian_apply]
  · ring

/-- Exact fire-control derivative `H_v` of `linearHamiltonian p t x u v lam` for `-1 < v`. -/
theorem hasDerivAt_linearHamiltonian_v (p : CounterTerrorParams) (t x u : ℝ) {v : ℝ} (hv : -1 < v)
    (lam : ℝ) :
    HasDerivAt (fun s ↦ linearHamiltonian p t x u s lam)
      (2 * v * Real.exp (-p.r * t) + lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v))) v := by
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * v) v := by simpa using hasDerivAt_pow 2 v
  have hcost : HasDerivAt (fun s ↦ (p.c * x + u ^ 2 + s ^ 2) * Real.exp (-p.r * t))
      (2 * v * Real.exp (-p.r * t)) v :=
    (hsq.const_add (p.c * x + u ^ 2)).mul_const (Real.exp (-p.r * t))
  have hfl := (hasDerivAt_flow_v p x u hv).const_mul lam
  refine ((hcost.add hfl).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv rfl
  simp only [Pi.add_apply, linearHamiltonian_apply]

/-- Exact fire-control derivative `H_v` of `quadHamiltonian p t x u v lam` for `-1 < v`. -/
theorem hasDerivAt_quadHamiltonian_v (p : CounterTerrorParams) (t x u : ℝ) {v : ℝ} (hv : -1 < v)
    (lam : ℝ) :
    HasDerivAt (fun s ↦ quadHamiltonian p t x u s lam)
      (2 * v * Real.exp (-p.r * t) + lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v))) v := by
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * v) v := by simpa using hasDerivAt_pow 2 v
  have hcost : HasDerivAt (fun s ↦ (p.c * x ^ 2 + u ^ 2 + s ^ 2) * Real.exp (-p.r * t))
      (2 * v * Real.exp (-p.r * t)) v :=
    (hsq.const_add (p.c * x ^ 2 + u ^ 2)).mul_const (Real.exp (-p.r * t))
  have hfl := (hasDerivAt_flow_v p x u hv).const_mul lam
  refine ((hcost.add hfl).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv rfl
  simp only [Pi.add_apply, quadHamiltonian_apply]

/-! ### Convergence of discounted infinite-horizon objective integrals -/

private lemma tendsto_integral_discounted_of_bdd {r M : ℝ} (hr : 0 < r)
    {g : ℝ → ℝ} (hg_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable g volume 0 T)
    (hg_bdd : ∀ t ≥ 0, |g t| ≤ M) :
    ∃ J : ℝ, Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, g t * Real.exp (-r * t)) atTop (𝓝 J) := by
  have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hg_bdd 0 le_rfl)
  let h : ℝ → ℝ := fun t ↦ g t * Real.exp (-r * t)
  have hh_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable h volume 0 T := fun T hT ↦
    (hg_int T hT).mul_continuousOn
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  have hF_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -Real.exp (-r * s) / r) (Real.exp (-r * t)) t :=
      fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -r * s) (-r) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-r)
    have hd := (hlin.exp.neg).div_const r
    convert hd using 1
    field_simp [hr.ne']
  have hexp_int (T : ℝ) : ∫ t in (0 : ℝ)..T, Real.exp (-r * t) = (1 - Real.exp (-r * T)) / r := by
    have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_deriv t)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T)
    rw [hid]
    have h0 : (-r : ℝ) * 0 = 0 := by ring
    rw [h0, Real.exp_zero]
    ring
  have hh_Ioi : IntegrableOn h (Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (M / r) 0 (fun T ↦ ?_)
      (tendsto_id : Tendsto (fun T : ℝ ↦ T) atTop atTop) ?_
    · rcases le_or_gt T 0 with hT0 | hT0
      · simp [Ioc_eq_empty_of_le hT0]
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT0.le).mp (hh_int T hT0.le)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have hMaj_int : IntervalIntegrable (fun t ↦ M * Real.exp (-r * t)) volume 0 T :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
          M).intervalIntegrable 0 T
      have hmono : ∫ t in (0 : ℝ)..T, ‖h t‖ ≤ ∫ t in (0 : ℝ)..T, M * Real.exp (-r * t) := by
        refine intervalIntegral.integral_mono_on hT (hh_int T hT).norm hMaj_int fun t ht ↦ ?_
        have hexp_pos : 0 < Real.exp (-r * t) := Real.exp_pos _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hexp_pos]
        exact mul_le_mul_of_nonneg_right (hg_bdd t ht.1) hexp_pos.le
      rw [intervalIntegral.integral_const_mul, hexp_int T] at hmono
      have hsub_le : 1 - Real.exp (-r * T) ≤ 1 := by linarith [Real.exp_pos (-r * T)]
      have hdiv_le : M * ((1 - Real.exp (-r * T)) / r) ≤ M / r := by
        calc
          M * ((1 - Real.exp (-r * T)) / r) ≤ M * (1 / r) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub_le hr.le) hM0
          _ = M / r := by ring
      exact hmono.trans hdiv_le
  exact ⟨∫ t in Ioi (0 : ℝ), h t, intervalIntegral_tendsto_integral_Ioi 0 hh_Ioi tendsto_id⟩

/-- Under `0 < p.r`, any trajectory `(x, u, v)` whose `linearCurrentCost` is interval-integrable
on `[0, T]` (`T ≥ 0`) and bounded on `[0, ∞)` has a convergent improper discounted objective
integral (justifying Section 3.2 L300--302). -/
theorem tendsto_linearCost_integral_of_bdd (p : CounterTerrorParams) (hr : 0 < p.r) {M : ℝ}
    {x : ℝ → ℝ} {uv : ℝ → ℝ × ℝ}
    (hint : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun t ↦ linearCurrentCost p (x t) (uv t).1 (uv t).2) volume 0 T)
    (hbdd : ∀ t ≥ 0, |linearCurrentCost p (x t) (uv t).1 (uv t).2| ≤ M) :
    ∃ J : ℝ, Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, linearCost p t (x t) (uv t)) atTop (𝓝 J) := by
  simpa only [linearCost_apply, linearCurrentCost_apply] using
    tendsto_integral_discounted_of_bdd hr hint hbdd

/-- Under `0 < p.r`, any trajectory `(x, u, v)` whose `quadCurrentCost` is interval-integrable on
`[0, T]` (`T ≥ 0`) and bounded on `[0, ∞)` has a convergent improper discounted objective
integral (Section 6.2). -/
theorem tendsto_quadCost_integral_of_bdd (p : CounterTerrorParams) (hr : 0 < p.r) {M : ℝ}
    {x : ℝ → ℝ} {uv : ℝ → ℝ × ℝ}
    (hint : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun t ↦ quadCurrentCost p (x t) (uv t).1 (uv t).2) volume 0 T)
    (hbdd : ∀ t ≥ 0, |quadCurrentCost p (x t) (uv t).1 (uv t).2| ≤ M) :
    ∃ J : ℝ, Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, quadCost p t (x t) (uv t)) atTop (𝓝 J) := by
  simpa only [quadCost_apply, quadCurrentCost_apply] using
    tendsto_integral_discounted_of_bdd hr hint hbdd

/-! ### Uncontrolled Bernoulli dynamics and Section 5.1 normalization / calibration -/

/-- Exact closed-form solution of the uncontrolled Bernoulli dynamics `ẋ = k x^α - μ x`
with initial value `x₀ > 0` (`0 ≤ α < 1`, `μ > 0`):
`x(t) = (k/μ + (x₀^(1 - α) - k/μ) e^{-μ(1 - α)t})^(1 / (1 - α))`. -/
@[expose] noncomputable def uncontrolledSol (p : CounterTerrorParams) (x₀ t : ℝ) : ℝ :=
  (p.k / p.μ + (x₀ ^ (1 - p.α) - p.k / p.μ) * Real.exp (-p.μ * (1 - p.α) * t)) ^
    (1 / (1 - p.α))

lemma uncontrolledSol_def (p : CounterTerrorParams) (x₀ : ℝ) :
    uncontrolledSol p x₀ = fun t ↦
      (p.k / p.μ + (x₀ ^ (1 - p.α) - p.k / p.μ) * Real.exp (-p.μ * (1 - p.α) * t)) ^
        (1 / (1 - p.α)) :=
  rfl

@[simp, grind =]
lemma uncontrolledSol_apply (p : CounterTerrorParams) (x₀ t : ℝ) :
    uncontrolledSol p x₀ t =
      (p.k / p.μ + (x₀ ^ (1 - p.α) - p.k / p.μ) * Real.exp (-p.μ * (1 - p.α) * t)) ^
        (1 / (1 - p.α)) :=
  rfl

private lemma uncontrolledSol_base_pos (p : CounterTerrorParams) (hk : 0 < p.k) (hμ : 0 < p.μ)
    (hα : p.α < 1) {x₀ : ℝ} (hx₀ : 0 < x₀) {t : ℝ} (ht : 0 ≤ t) :
    0 < p.k / p.μ + (x₀ ^ (1 - p.α) - p.k / p.μ) * Real.exp (-p.μ * (1 - p.α) * t) := by
  set E : ℝ := Real.exp (-p.μ * (1 - p.α) * t)
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le)
      (sub_nonneg.mpr hα.le)) ht)
  have hid : p.k / p.μ + (x₀ ^ (1 - p.α) - p.k / p.μ) * E =
      (1 - E) * (p.k / p.μ) + E * x₀ ^ (1 - p.α) := by ring
  rw [hid]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hE_le) (div_pos hk hμ).le)
    (mul_pos hE_pos (Real.rpow_pos_of_pos hx₀ _))

/-- Initial value, strict positivity, and exact Bernoulli ODE verification for `uncontrolledSol`
(Section 5.1 Eq. `(503)`). -/
theorem hasDerivAt_uncontrolledSol (p : CounterTerrorParams) (hk : 0 < p.k) (hμ : 0 < p.μ)
    (hα : p.α < 1) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    uncontrolledSol p x₀ 0 = x₀ ∧
      (∀ t ≥ 0, 0 < uncontrolledSol p x₀ t) ∧
      (∀ t ≥ 0, HasDerivAt (uncontrolledSol p x₀)
        (p.k * (uncontrolledSol p x₀ t) ^ p.α - p.μ * uncontrolledSol p x₀ t) t) := by
  have h1α : 1 - p.α ≠ 0 := sub_ne_zero.mpr hα.ne'
  refine ⟨?_, ?_, ?_⟩
  · simp only [uncontrolledSol_apply, mul_zero, Real.exp_zero, mul_one, add_sub_cancel]
    rw [← Real.rpow_mul hx₀.le, mul_one_div_cancel h1α, Real.rpow_one]
  · intro t ht
    exact Real.rpow_pos_of_pos (uncontrolledSol_base_pos p hk hμ hα hx₀ ht) _
  · intro t ht
    set g : ℝ → ℝ := fun s ↦
      p.k / p.μ + (x₀ ^ (1 - p.α) - p.k / p.μ) * Real.exp (-p.μ * (1 - p.α) * s)
    have hg_pos : 0 < g t := uncontrolledSol_base_pos p hk hμ hα hx₀ ht
    have hE_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-p.μ * (1 - p.α) * s))
        (-p.μ * (1 - p.α) * Real.exp (-p.μ * (1 - p.α) * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -p.μ * (1 - p.α) * s) (-p.μ * (1 - p.α)) t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-p.μ * (1 - p.α))
      have hd := hlin.exp
      simpa only [Function.comp_def, mul_comm] using hd
    have hg_d : HasDerivAt g
        ((x₀ ^ (1 - p.α) - p.k / p.μ) *
          (-p.μ * (1 - p.α) * Real.exp (-p.μ * (1 - p.α) * t))) t :=
      (hE_d.const_mul _).const_add (p.k / p.μ)
    have hpow := (Real.hasDerivAt_rpow_const (Or.inl hg_pos.ne')
      (p := 1 / (1 - p.α))).comp t hg_d
    have hpow_α : (g t ^ (1 / (1 - p.α))) ^ p.α = g t ^ (p.α / (1 - p.α)) := by
      rw [← Real.rpow_mul hg_pos.le, one_div_mul_eq_div]
    have hpow_1 : g t ^ (1 / (1 - p.α) - 1) = g t ^ (p.α / (1 - p.α)) := by
      congr 1; field_simp [h1α]; ring
    have hpow_self : g t ^ (1 / (1 - p.α)) = g t * g t ^ (p.α / (1 - p.α)) := by
      have hexp1 : 1 + p.α / (1 - p.α) = 1 / (1 - p.α) := by field_simp [h1α]; ring
      have hne1 : 1 + p.α / (1 - p.α) ≠ 0 := by
        rw [hexp1]
        exact div_ne_zero one_ne_zero h1α
      rw [← Real.rpow_one_add' hg_pos.le hne1, hexp1]
    have hg_id : (x₀ ^ (1 - p.α) - p.k / p.μ) * Real.exp (-p.μ * (1 - p.α) * t) =
        g t - p.k / p.μ := by dsimp [g]; ring
    have hpow' : HasDerivAt (uncontrolledSol p x₀)
        (1 / (1 - p.α) * g t ^ (1 / (1 - p.α) - 1) *
          ((x₀ ^ (1 - p.α) - p.k / p.μ) *
            (-p.μ * (1 - p.α) * Real.exp (-p.μ * (1 - p.α) * t)))) t :=
      hpow.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp only [Function.comp_def, uncontrolledSol_apply, g])
    refine hpow'.congr_deriv ?_
    dsimp only [uncontrolledSol_apply]
    rw [hpow_1, hpow_α, hpow_self]
    have hid1 : 1 / (1 - p.α) * g t ^ (p.α / (1 - p.α)) *
        ((x₀ ^ (1 - p.α) - p.k / p.μ) *
          (-p.μ * (1 - p.α) * Real.exp (-p.μ * (1 - p.α) * t))) =
        -p.μ * (g t - p.k / p.μ) * g t ^ (p.α / (1 - p.α)) := by
      rw [← hg_id]; field_simp [h1α]
    rw [hid1]
    have hμk : p.μ * (p.k / p.μ) = p.k := mul_div_cancel₀ p.k hμ.ne'
    linear_combination g t ^ (p.α / (1 - p.α)) * hμk

/-- Asymptotic steady-state limit `(k / μ)^(1 / (1 - α))` of `uncontrolledSol`, and equivalence of
the normalized steady state `1` with `k = μ` (Section 5.1 Eq. `(508)`--`(510)`). -/
theorem tendsto_uncontrolledSol (p : CounterTerrorParams) (hk : 0 < p.k) (hμ : 0 < p.μ)
    (hα : p.α < 1) (x₀ : ℝ) :
    Tendsto (uncontrolledSol p x₀) atTop (𝓝 ((p.k / p.μ) ^ (1 / (1 - p.α)))) ∧
      ((p.k / p.μ) ^ (1 / (1 - p.α)) = 1 ↔ p.k = p.μ) := by
  have hrate_neg : -p.μ * (1 - p.α) < 0 := by nlinarith
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-p.μ * (1 - p.α) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hrate_neg)
  have hbase : Tendsto (fun t : ℝ ↦
      p.k / p.μ + (x₀ ^ (1 - p.α) - p.k / p.μ) * Real.exp (-p.μ * (1 - p.α) * t))
      atTop (𝓝 (p.k / p.μ)) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul hexp0)
  have htend : Tendsto (uncontrolledSol p x₀) atTop (𝓝 ((p.k / p.μ) ^ (1 / (1 - p.α)))) :=
    (ContinuousAt.rpow_const continuousAt_id (Or.inl (div_pos hk hμ).ne')).tendsto.comp hbase
  refine ⟨htend, ?_⟩
  have h1α : 0 < 1 / (1 - p.α) := div_pos zero_lt_one (sub_pos.mpr hα)
  have hkμ : 0 < p.k / p.μ := div_pos hk hμ
  constructor
  · intro h
    rcases lt_trichotomy (p.k / p.μ) 1 with hlt | heq | hgt
    · exact absurd h (Real.rpow_lt_one hkμ.le hlt h1α).ne
    · exact (div_eq_one_iff_eq hμ.ne').mp heq
    · exact absurd h (Real.one_lt_rpow hgt h1α).ne'
  · intro h
    rw [h, div_self hμ.ne', Real.one_rpow]

/-- Exact equal-control calibration equivalence for Section 5.1: for positive state `x` and equal
positive water and fire controls `u = v > 0`, `waterOutflow p u x = fireOutflow p v x` holds
if and only if `γ / β = x ^ (θ - 1)`. -/
theorem waterOutflow_eq_fireOutflow_iff (p : CounterTerrorParams) (hβ : 0 < p.β)
    {x u v : ℝ} (hx : 0 < x) (hu : 0 < u) (huv : u = v) :
    waterOutflow p u x = fireOutflow p v x ↔ p.γ / p.β = x ^ (p.θ - 1) := by
  subst huv
  have hlog : 0 < Real.log (1 + u) := Real.log_pos (by linarith)
  simp only [waterOutflow_apply, fireOutflow_apply]
  have hpow : x ^ p.θ = x ^ (p.θ - 1) * x := by
    rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
  rw [hpow, div_eq_iff hβ.ne']
  constructor <;> intro h
  · have h1 : p.β * x ^ (p.θ - 1) * (Real.log (1 + u) * x) = p.γ * (Real.log (1 + u) * x) := by
      linarith
    have h2 : p.β * x ^ (p.θ - 1) = p.γ := mul_right_cancel₀ (mul_pos hlog hx).ne' h1
    linarith
  · calc
      p.β * Real.log (1 + u) * (x ^ (p.θ - 1) * x)
          = (x ^ (p.θ - 1) * p.β) * Real.log (1 + u) * x := by ring
      _ = p.γ * Real.log (1 + u) * x := by rw [h]

/-- Discrepancy in Section 5.1 (L517--520): equation `(518)`--`(519)` writes
`γ / β = x ^ (1 - θ) = 1` at `x = 1 / 10` for Table 1 parameters (`γ = 0.1`, `β = 0.01`,
`θ = 0.1`), whereas all three printed equalities fail at `x = 1 / 10` (and equal controls require
`γ / β = x ^ (θ - 1) ≈ 7.943 ≠ 10`). -/
theorem calibration_ratio_discrepancy_baseCase :
    baseCase.γ / baseCase.β = 10 ∧
      (1 / 10 : ℝ) ^ (1 - baseCase.θ) ≠ 1 ∧
      baseCase.γ / baseCase.β ≠ (1 / 10 : ℝ) ^ (1 - baseCase.θ) ∧
      baseCase.γ / baseCase.β ≠ (1 / 10 : ℝ) ^ (baseCase.θ - 1) := by
  have hratio : baseCase.γ / baseCase.β = 10 := by
    simp only [baseCase]; norm_num
  have hlt1 : (1 / 10 : ℝ) ^ (1 - baseCase.θ) < 1 := by
    have hexp : 0 < 1 - baseCase.θ := by simp only [baseCase]; norm_num
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hexp
  have h10_ne1 : (1 / 10 : ℝ) ^ (1 - baseCase.θ) ≠ 1 := hlt1.ne
  have hne_1sub : baseCase.γ / baseCase.β ≠ (1 / 10 : ℝ) ^ (1 - baseCase.θ) := by
    linarith
  have hpow_neg : (1 / 10 : ℝ) ^ (baseCase.θ - 1) < 10 := by
    have heq : (1 / 10 : ℝ) ^ (baseCase.θ - 1) = (10 : ℝ) ^ (1 - baseCase.θ) := by
      rw [show (1 / 10 : ℝ) = (10 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
      congr 1; ring
    have hexp_lt : 1 - baseCase.θ < 1 := by simp only [baseCase]; norm_num
    have hlt10 : (10 : ℝ) ^ (1 - baseCase.θ) < (10 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt
    rw [heq]
    simpa only [Real.rpow_one] using hlt10
  exact ⟨hratio, h10_ne1, hne_1sub, by linarith⟩

attribute [nolint defsWithUnderscore]
  CounterTerrorParams.τ CounterTerrorParams.ρ CounterTerrorParams.k CounterTerrorParams.α
  CounterTerrorParams.μ CounterTerrorParams.β CounterTerrorParams.θ CounterTerrorParams.γ
  CounterTerrorParams.c CounterTerrorParams.r CounterTerrorParams.Admissible
  CounterTerrorParams.StrictAdmissible baseCase instInhabitedCounterTerrorParams table2Params
  controlSet inflow naturalOutflow waterOutflow fireOutflow flow vecFlow linearCurrentCost
  linearCost linearHamiltonian quadCurrentCost quadCost quadHamiltonian flowDerivX flowDerivXX
  uncontrolledSol

end Papers.arxiv_2501_08706
