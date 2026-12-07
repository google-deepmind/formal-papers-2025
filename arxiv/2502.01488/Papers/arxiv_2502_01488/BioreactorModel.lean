module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niels Krausch, Martin Doff-Sotta, Mark
   Cannon, Peter Neubauer, Mariano Nicolas Cruz Bournazou, "Deep learning adaptive Model
   Predictive Control of Fed-Batch Cultivations", arXiv:2502.01488,
   https://arxiv.org/abs/2502.01488v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.InputConvexNetwork.Basic
public import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Fed-Batch Bioreactor Dynamics and Deep Learning DC Approximation

Formalizes Section 2 of Niels Krausch, Martin Doff-Sotta, Mark Cannon,
Peter Neubauer, and Mariano Nicolas Cruz Bournazou, *"Deep learning adaptive Model Predictive
Control of Fed-Batch Cultivations"* (`arXiv:2502.01488v2`, `batch_bioreactor_tmpc.tex:234-344`).

## Main declarations

- `BioreactorKinetics`: kinetic and stoichiometric constants
  `(\mu_{\max}, K_S, K_i, v, S_i, Y_{X/S}, Y_{P/S}, V_0)` of the fed-batch penicillin bioreactor
  (`batch_bioreactor_tmpc.tex:261-285`).
- `BioreactorKinetics.IsPhysical`: positivity condition on the kinetic constants ensuring
  non-singular Haldane growth kinetics and positive total reactor volume.
- `nominalBioreactorKinetics`: concrete benchmark parameter values from
  `batch_bioreactor_tmpc.tex:274-285`.
- `initialBioreactorState`: initial state vector `x(0) = (1, 0.5, 0, 0)`
  (`batch_bioreactor_tmpc.tex:291-296`).
- `stateUpperBound`, `stateConstraintSet`, `controlUpperBound`, `controlConstraintSet`:
  state and control constraint sets `\mathbb{X}` and `\mathbb{U}` (`\label{eq:XU}`,
  `batch_bioreactor_tmpc.tex:297-299`), with compactness and convexity proofs
  `isCompact_stateConstraintSet`, `convex_stateConstraintSet`,
  `isCompact_controlConstraintSet`, `convex_controlConstraintSet`.
- `haldaneDenom`, `haldaneGrowthRate`: Haldane substrate-inhibited specific growth rate
  `\mu(S) = \mu_{\max} S / (S + K_S + S^2 / K_i)` (`\label{eq:model}`(e),
  `batch_bioreactor_tmpc.tex:271`), with positivity, nonnegativity, and upper bound theorems.
- `bioreactorDrift`, `bioreactorODE`: four-state fed-batch bioreactor vector field `\phi(x, u)`
  and disturbed continuous-time dynamics `\dot{x} = \phi(x, u) + \xi`
  (`\label{eq:original_ct_model}` and `\label{eq:model}`(a)--(d),
  `batch_bioreactor_tmpc.tex:251-273`).
- `joinStateControl`: concatenation `y = (x, u) : Fin (nx + 1) → ℝ` of state `x : Fin nx → ℝ`
  and scalar control `u : ℝ` (`batch_bioreactor_tmpc.tex:313`).
- `icnnLayerEval`, `icnnOutputEval`: explicit layer recursion
  `z_{l+1} = \sigma(G_l z_l + H_l y + b_l)` with `(G_0, z_0) \equiv 0` (`\label{eq:NNrecursion}`,
  `batch_bioreactor_tmpc.tex:305-307`), bridged to the canonical
  `Optimization.Ficnn` carrier (`icnnLayerEval_eq_ficnn_evalHidden`,
  `icnnOutputEval_eq_ficnn_eval`) and proved componentwise convex
  (`convexOn_icnnLayerEval`, `convexOn_icnnOutputEval`, `convexOn_icnnOutputEval_relu`).
- `dcNetApprox`, `dcContinuousODE`: difference-of-convex (DC) neural network representation
  `f_1(x, u) - f_2(x, u) = G_{2,1} z_{2,1}(x, u) - G_{2,2} z_{2,2}(x, u)` and continuous-time
  DC system `\dot{x} = f_1(x, u) - f_2(x, u) + \zeta` (`\label{eq:dc_ct_model}`,
  `batch_bioreactor_tmpc.tex:315-321`).

## Source correspondence

- `\label{eq:original_ct_model}` (`batch_bioreactor_tmpc.tex:251-253`) -> `bioreactorODE`
- `\label{eq:model}`(a)--(e) (`batch_bioreactor_tmpc.tex:261-273`) -> `bioreactorDrift`,
  `haldaneGrowthRate`
- `\label{eq:XU}` (`batch_bioreactor_tmpc.tex:297-299`) -> `stateConstraintSet`,
  `controlConstraintSet`, `isCompact_stateConstraintSet`, `convex_stateConstraintSet`,
  `isCompact_controlConstraintSet`, `convex_controlConstraintSet`
- `\label{eq:NNrecursion}` (`batch_bioreactor_tmpc.tex:305-314`) -> `icnnLayerEval`,
  `icnnOutputEval`, `icnnLayerEval_eq_ficnn_evalHidden`, `convexOn_icnnLayerEval`,
  `convexOn_icnnOutputEval`, `convexOn_icnnOutputEval_relu`
- `\label{eq:dc_ct_model}` (`batch_bioreactor_tmpc.tex:315-321`) -> `dcNetApprox`,
  `dcContinuousODE`, `dcNetApprox_eq_sub_convex`

## Formalization Notes

None in Section 2 (note: `batch_bioreactor_tmpc.tex:282` writes `$Y_{P/X}$` in prose for the
product-per-substrate yield coefficient denoted `$Y_{P/S}$` in equation (2b) at line 265).
-/

public section

open Matrix Set Optimization

namespace Papers.arxiv_2502_01488

/-! ### 1. Bioreactor State, Control Constraint Sets, and Physical Constants -/

/-- Physical kinetic and stoichiometric constants of the isothermal fed-batch bioreactor
(`batch_bioreactor_tmpc.tex:261-285`): maximal specific growth rate `muMax` (`\mu_{\max}`),
substrate affinity constant `kS` (`K_S`), substrate inhibition constant `kI` (`K_i`),
specific production rate `vProd` (`v`), inlet substrate concentration `sIn` (`S_i`),
biomass-to-substrate yield coefficient `yXS` (`Y_{X/S}`), product-to-substrate yield
coefficient `yPS` (`Y_{P/S}`), and initial culture volume `v0` (`V_0`). -/
@[ext]
structure BioreactorKinetics where
  /-- Maximal growth rate `\mu_{\max}` (1/h). -/
  muMax : ℝ
  /-- Substrate affinity constant `K_S` (g/L). -/
  kS : ℝ
  /-- Substrate inhibition constant `K_i` (g/L). -/
  kI : ℝ
  /-- Specific product formation rate `v` (1/h). -/
  vProd : ℝ
  /-- Inlet feed substrate concentration `S_i` (g/L). -/
  sIn : ℝ
  /-- Yield coefficient of biomass per substrate `Y_{X/S}` (g_X / g_S). -/
  yXS : ℝ
  /-- Yield coefficient of product per substrate `Y_{P/S}` (g_P / g_S). -/
  yPS : ℝ
  /-- Initial bioreactor volume `V_0` (L). -/
  v0 : ℝ

/-- Positivity conditions on `BioreactorKinetics` required for non-singular Haldane kinetics,
positive stoichiometric yields, and positive initial reactor volume. -/
def BioreactorKinetics.IsPhysical (p : BioreactorKinetics) : Prop :=
  0 < p.muMax ∧ 0 < p.kS ∧ 0 < p.kI ∧ 0 ≤ p.vProd ∧ 0 ≤ p.sIn ∧
    0 < p.yXS ∧ 0 < p.yPS ∧ 0 < p.v0

theorem BioreactorKinetics.isPhysical_def (p : BioreactorKinetics) :
    p.IsPhysical = (0 < p.muMax ∧ 0 < p.kS ∧ 0 < p.kI ∧ 0 ≤ p.vProd ∧ 0 ≤ p.sIn ∧
      0 < p.yXS ∧ 0 < p.yPS ∧ 0 < p.v0) := by
  rfl

@[simp, grind =]
theorem BioreactorKinetics.isPhysical_iff (p : BioreactorKinetics) :
    p.IsPhysical ↔ 0 < p.muMax ∧ 0 < p.kS ∧ 0 < p.kI ∧ 0 ≤ p.vProd ∧ 0 ≤ p.sIn ∧
      0 < p.yXS ∧ 0 < p.yPS ∧ 0 < p.v0 := by
  rfl

/-- Concrete benchmark bioreactor kinetic parameters from `batch_bioreactor_tmpc.tex:274-285`:
`\mu_{\max} = 0.02`, `K_S = 0.05`, `K_i = 5`, `v = 0.004`, `S_i = 200`, `Y_{X/S} = 0.4`,
`Y_{P/S} = 1.2`, `V_0 = 120`. -/
def nominalBioreactorKinetics : BioreactorKinetics where
  muMax := 0.02
  kS := 0.05
  kI := 5
  vProd := 0.004
  sIn := 200
  yXS := 0.4
  yPS := 1.2
  v0 := 120

/-- The benchmark bioreactor kinetic parameters satisfy `BioreactorKinetics.IsPhysical`. -/
theorem isPhysical_nominalBioreactorKinetics : nominalBioreactorKinetics.IsPhysical := by
  simp only [BioreactorKinetics.isPhysical_iff, nominalBioreactorKinetics]
  norm_num

/-- Initial state vector `x(0) = (X(0), S(0), P(0), V(0)) = (1, 0.5, 0, 0)` of the fed-batch
bioreactor (`batch_bioreactor_tmpc.tex:291-296`). -/
def initialBioreactorState : Fin 4 → ℝ :=
  ![1, 0.5, 0, 0]

theorem initialBioreactorState_def :
    initialBioreactorState = ![1, 0.5, 0, 0] := by
  rfl

@[simp, grind =]
theorem initialBioreactorState_zero : initialBioreactorState 0 = 1 := by
  rfl

@[simp, grind =]
theorem initialBioreactorState_one : initialBioreactorState 1 = 0.5 := by
  rfl

@[simp, grind =]
theorem initialBioreactorState_two : initialBioreactorState 2 = 0 := by
  rfl

@[simp, grind =]
theorem initialBioreactorState_three : initialBioreactorState 3 = 0 := by
  rfl

/-- Upper bound vector `x_{\max} = (3.7, 1, 3, 5)` for the bioreactor state constraint set
`\mathbb{X}` (`\label{eq:XU}`, `batch_bioreactor_tmpc.tex:298`). -/
def stateUpperBound : Fin 4 → ℝ :=
  ![3.7, 1, 3, 5]

theorem stateUpperBound_def :
    stateUpperBound = ![3.7, 1, 3, 5] := by
  rfl

@[simp, grind =]
theorem stateUpperBound_zero : stateUpperBound 0 = 3.7 := by
  rfl

@[simp, grind =]
theorem stateUpperBound_one : stateUpperBound 1 = 1 := by
  rfl

@[simp, grind =]
theorem stateUpperBound_two : stateUpperBound 2 = 3 := by
  rfl

@[simp, grind =]
theorem stateUpperBound_three : stateUpperBound 3 = 5 := by
  rfl

/-- Coordinatewise nonnegativity of `stateUpperBound`. -/
theorem stateUpperBound_nonneg (i : Fin 4) : 0 ≤ stateUpperBound i := by
  fin_cases i <;> norm_num [stateUpperBound]

/-- State constraint box `\mathbb{X} = \{ x \in \mathbb{R}^4 : 0 \le x \le (3.7, 1, 3, 5) \}`
(`\label{eq:XU}`, `batch_bioreactor_tmpc.tex:298`). -/
def stateConstraintSet : Set (Fin 4 → ℝ) :=
  Icc 0 stateUpperBound

theorem stateConstraintSet_def :
    stateConstraintSet = Icc 0 stateUpperBound := by
  rfl

@[simp, grind =]
theorem mem_stateConstraintSet_iff (x : Fin 4 → ℝ) :
    x ∈ stateConstraintSet ↔ (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ stateUpperBound i) := by
  rfl

/-- The state constraint set `\mathbb{X}` is compact (`batch_bioreactor_tmpc.tex:255`). -/
theorem isCompact_stateConstraintSet : IsCompact stateConstraintSet := by
  exact isCompact_Icc

/-- The state constraint set `\mathbb{X}` is convex (`batch_bioreactor_tmpc.tex:255`). -/
theorem convex_stateConstraintSet : Convex ℝ stateConstraintSet := by
  exact convex_Icc 0 stateUpperBound

/-- The initial bioreactor state `x(0) = (1, 0.5, 0, 0)` belongs to `\mathbb{X}`. -/
theorem initialBioreactorState_mem_stateConstraintSet :
    initialBioreactorState ∈ stateConstraintSet := by
  rw [mem_stateConstraintSet_iff]
  constructor
  · intro i
    fin_cases i <;> norm_num [initialBioreactorState]
  · intro i
    fin_cases i <;> norm_num [initialBioreactorState, stateUpperBound]

/-- Upper bound `u_{\max} = 0.2` (L/h) on the substrate feed rate control input
(`\label{eq:XU}`, `batch_bioreactor_tmpc.tex:298`). -/
def controlUpperBound : ℝ :=
  0.2

theorem controlUpperBound_def : controlUpperBound = 0.2 := by
  rfl

/-- Control constraint interval `\mathbb{U} = \{ u \in \mathbb{R} : 0 \le u \le 0.2 \}`
(`\label{eq:XU}`, `batch_bioreactor_tmpc.tex:298`). -/
def controlConstraintSet : Set ℝ :=
  Icc 0 controlUpperBound

theorem controlConstraintSet_def :
    controlConstraintSet = Icc 0 controlUpperBound := by
  rfl

@[simp, grind =]
theorem mem_controlConstraintSet_iff (u : ℝ) :
    u ∈ controlConstraintSet ↔ 0 ≤ u ∧ u ≤ 0.2 := by
  rfl

/-- The control constraint set `\mathbb{U}` is compact (`batch_bioreactor_tmpc.tex:255`). -/
theorem isCompact_controlConstraintSet : IsCompact controlConstraintSet := by
  exact isCompact_Icc

/-- The control constraint set `\mathbb{U}` is convex (`batch_bioreactor_tmpc.tex:255`). -/
theorem convex_controlConstraintSet : Convex ℝ controlConstraintSet := by
  exact convex_Icc 0 controlUpperBound

/-- Zero control input belongs to `\mathbb{U}`. -/
theorem zero_mem_controlConstraintSet : (0 : ℝ) ∈ controlConstraintSet := by
  rw [mem_controlConstraintSet_iff]
  norm_num

/-! ### 2. Haldane Specific Growth Rate and Bioreactor ODE Model -/

/-- Denominator `S + K_S + S^2 / K_i` of the Haldane specific growth rate (`\label{eq:model}`(e),
`batch_bioreactor_tmpc.tex:271`). -/
noncomputable def haldaneDenom (p : BioreactorKinetics) (S : ℝ) : ℝ :=
  S + p.kS + S ^ 2 / p.kI

theorem haldaneDenom_def (p : BioreactorKinetics) (S : ℝ) :
    haldaneDenom p S = S + p.kS + S ^ 2 / p.kI := by
  rfl

@[simp, grind =]
theorem haldaneDenom_zero (p : BioreactorKinetics) :
    haldaneDenom p 0 = p.kS := by
  simp [haldaneDenom]

/-- For physical bioreactor parameters and nonnegative substrate concentration `S \ge 0`,
the Haldane denominator satisfies `K_S \le S + K_S + S^2 / K_i` and is strictly positive. -/
theorem kS_le_haldaneDenom {p : BioreactorKinetics} (hp : p.IsPhysical) {S : ℝ} (hS : 0 ≤ S) :
    p.kS ≤ haldaneDenom p S := by
  have hkI : 0 < p.kI := hp.2.2.1
  have hsq : 0 ≤ S ^ 2 / p.kI := div_nonneg (sq_nonneg S) (le_of_lt hkI)
  dsimp [haldaneDenom]
  linarith

/-- Strict positivity of the Haldane denominator for `S \ge 0`. -/
theorem haldaneDenom_pos {p : BioreactorKinetics} (hp : p.IsPhysical) {S : ℝ} (hS : 0 ≤ S) :
    0 < haldaneDenom p S :=
  lt_of_lt_of_le hp.2.1 (kS_le_haldaneDenom hp hS)

/-- Haldane substrate-inhibited specific growth rate
`\mu(S) = \mu_{\max} \frac{S}{S + K_S + S^2 / K_i}` (`\label{eq:model}`(e),
`batch_bioreactor_tmpc.tex:271`). -/
noncomputable def haldaneGrowthRate (p : BioreactorKinetics) (S : ℝ) : ℝ :=
  p.muMax * (S / haldaneDenom p S)

theorem haldaneGrowthRate_def (p : BioreactorKinetics) (S : ℝ) :
    haldaneGrowthRate p S = p.muMax * (S / (S + p.kS + S ^ 2 / p.kI)) := by
  rfl

@[simp, grind =]
theorem haldaneGrowthRate_zero (p : BioreactorKinetics) :
    haldaneGrowthRate p 0 = 0 := by
  simp [haldaneGrowthRate]

/-- For physical parameters and `S \ge 0`, the Haldane specific growth rate is nonnegative. -/
theorem haldaneGrowthRate_nonneg {p : BioreactorKinetics} (hp : p.IsPhysical)
    {S : ℝ} (hS : 0 ≤ S) :
    0 ≤ haldaneGrowthRate p S := by
  rw [haldaneGrowthRate_def]
  exact mul_nonneg (le_of_lt hp.1) (div_nonneg hS (le_of_lt (haldaneDenom_pos hp hS)))

/-- For physical parameters and `S \ge 0`, the Haldane specific growth rate is bounded above by
the maximal growth rate `\mu_{\max}`. -/
theorem haldaneGrowthRate_le_muMax {p : BioreactorKinetics} (hp : p.IsPhysical)
    {S : ℝ} (hS : 0 ≤ S) :
    haldaneGrowthRate p S ≤ p.muMax := by
  have hden : 0 < haldaneDenom p S := haldaneDenom_pos hp hS
  have hkS : 0 < p.kS := hp.2.1
  have hkI : 0 < p.kI := hp.2.2.1
  have hsq : 0 ≤ S ^ 2 / p.kI := div_nonneg (sq_nonneg S) (le_of_lt hkI)
  have hSle : S ≤ haldaneDenom p S := by
    dsimp [haldaneDenom]
    linarith
  have hdiv : S / haldaneDenom p S ≤ 1 := (div_le_one hden).mpr hSle
  rw [haldaneGrowthRate_def, ← haldaneDenom_def]
  nlinarith [hp.1]

/-- Total culture volume `V_0 + V = V_0 + x_3` at state `x = (X, S, P, V)`. -/
def totalVolume (p : BioreactorKinetics) (x : Fin 4 → ℝ) : ℝ :=
  p.v0 + x 3

theorem totalVolume_def (p : BioreactorKinetics) (x : Fin 4 → ℝ) :
    totalVolume p x = p.v0 + x 3 := by
  rfl

@[simp, grind =]
theorem totalVolume_apply (p : BioreactorKinetics) (x : Fin 4 → ℝ) :
    totalVolume p x = p.v0 + x 3 := by
  rfl

/-- For physical parameters and any state `x \in \mathbb{X}`, the total culture volume
`V_0 + V` is bounded below by `V_0` and hence strictly positive. -/
theorem v0_le_totalVolume_of_mem_stateConstraintSet {p : BioreactorKinetics}
    {x : Fin 4 → ℝ} (hx : x ∈ stateConstraintSet) :
    p.v0 ≤ totalVolume p x := by
  have hx3 : 0 ≤ x 3 := (mem_stateConstraintSet_iff x).mp hx |>.1 3
  dsimp [totalVolume]
  linarith

/-- Strict positivity of `totalVolume p x` on the state constraint set `\mathbb{X}`. -/
theorem totalVolume_pos_of_mem_stateConstraintSet {p : BioreactorKinetics} (hp : p.IsPhysical)
    {x : Fin 4 → ℝ} (hx : x ∈ stateConstraintSet) :
    0 < totalVolume p x :=
  lt_of_lt_of_le hp.2.2.2.2.2.2.2 (v0_le_totalVolume_of_mem_stateConstraintSet hx)

/-- Nominal continuous-time drift field `\phi(x, u) : Fin 4 → ℝ` of the fed-batch bioreactor
for state `x = (X, S, P, V)` and feed rate `u` (`\label{eq:model}`(a)--(d),
`batch_bioreactor_tmpc.tex:261-270`):
- `\dot{X} = \mu(S) X - \frac{u}{V_0 + V} X`
- `\dot{S} = -\mu(S) \frac{X}{Y_{X/S}} - v \frac{X}{Y_{P/S}} + \frac{u}{V_0 + V} (S_i - S)`
- `\dot{P} = v X - \frac{u}{V_0 + V} P`
- `\dot{V} = u`. -/
noncomputable def bioreactorDrift (p : BioreactorKinetics) (x : Fin 4 → ℝ) (u : ℝ) :
    Fin 4 → ℝ :=
  ![haldaneGrowthRate p (x 1) * x 0 - (u / (p.v0 + x 3)) * x 0,
    -haldaneGrowthRate p (x 1) * (x 0 / p.yXS) - p.vProd * (x 0 / p.yPS) +
      (u / (p.v0 + x 3)) * (p.sIn - x 1),
    p.vProd * x 0 - (u / (p.v0 + x 3)) * x 2,
    u]

theorem bioreactorDrift_def (p : BioreactorKinetics) (x : Fin 4 → ℝ) (u : ℝ) :
    bioreactorDrift p x u =
      ![haldaneGrowthRate p (x 1) * x 0 - (u / (p.v0 + x 3)) * x 0,
        -haldaneGrowthRate p (x 1) * (x 0 / p.yXS) - p.vProd * (x 0 / p.yPS) +
          (u / (p.v0 + x 3)) * (p.sIn - x 1),
        p.vProd * x 0 - (u / (p.v0 + x 3)) * x 2,
        u] := by
  rfl

@[simp, grind =]
theorem bioreactorDrift_zero (p : BioreactorKinetics) (x : Fin 4 → ℝ) (u : ℝ) :
    bioreactorDrift p x u 0 =
      haldaneGrowthRate p (x 1) * x 0 - (u / (p.v0 + x 3)) * x 0 := by
  rfl

@[simp, grind =]
theorem bioreactorDrift_one (p : BioreactorKinetics) (x : Fin 4 → ℝ) (u : ℝ) :
    bioreactorDrift p x u 1 =
      -haldaneGrowthRate p (x 1) * (x 0 / p.yXS) - p.vProd * (x 0 / p.yPS) +
        (u / (p.v0 + x 3)) * (p.sIn - x 1) := by
  rfl

@[simp, grind =]
theorem bioreactorDrift_two (p : BioreactorKinetics) (x : Fin 4 → ℝ) (u : ℝ) :
    bioreactorDrift p x u 2 =
      p.vProd * x 0 - (u / (p.v0 + x 3)) * x 2 := by
  rfl

@[simp, grind =]
theorem bioreactorDrift_three (p : BioreactorKinetics) (x : Fin 4 → ℝ) (u : ℝ) :
    bioreactorDrift p x u 3 = u := by
  rfl

/-- Disturbed continuous-time bioreactor dynamics `\dot{x} = \phi(x, u) + \xi`
(`\label{eq:original_ct_model}`, `batch_bioreactor_tmpc.tex:251-254`). -/
noncomputable def bioreactorODE (p : BioreactorKinetics) (x : Fin 4 → ℝ) (u : ℝ)
    (ξ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  bioreactorDrift p x u + ξ

theorem bioreactorODE_def (p : BioreactorKinetics) (x : Fin 4 → ℝ) (u : ℝ) (ξ : Fin 4 → ℝ) :
    bioreactorODE p x u ξ = bioreactorDrift p x u + ξ := by
  rfl

@[simp, grind =]
theorem bioreactorODE_apply (p : BioreactorKinetics) (x : Fin 4 → ℝ) (u : ℝ)
    (ξ : Fin 4 → ℝ) (i : Fin 4) :
    bioreactorODE p x u ξ i = bioreactorDrift p x u i + ξ i := by
  rfl

@[simp, grind =]
theorem bioreactorODE_zero_disturbance (p : BioreactorKinetics) (x : Fin 4 → ℝ) (u : ℝ) :
    bioreactorODE p x u 0 = bioreactorDrift p x u := by
  exact add_zero _

/-! ### 3. Input-Convex Neural Networks (ICNN) and DC Model Decomposition -/

/-- Joint state-control vector `y = (x, u) : Fin (nx + 1) → ℝ` formed by appending the scalar
control input `u : ℝ` at index `Fin.last nx` after the state coordinates `x : Fin nx → ℝ`
(`batch_bioreactor_tmpc.tex:313`). -/
def joinStateControl {nx : ℕ} (x : Fin nx → ℝ) (u : ℝ) : Fin (nx + 1) → ℝ :=
  Fin.snoc x u

theorem joinStateControl_def {nx : ℕ} (x : Fin nx → ℝ) (u : ℝ) :
    joinStateControl x u = Fin.snoc x u := by
  rfl

@[simp, grind =]
theorem joinStateControl_castSucc {nx : ℕ} (x : Fin nx → ℝ) (u : ℝ) (i : Fin nx) :
    joinStateControl x u i.castSucc = x i := by
  simp [joinStateControl]

@[simp, grind =]
theorem joinStateControl_last {nx : ℕ} (x : Fin nx → ℝ) (u : ℝ) :
    joinStateControl x u (Fin.last nx) = u := by
  simp [joinStateControl]

/-- Splitting a vector `y : Fin (nx + 1) → ℝ` into its state prefix and control suffix recovers
`y` under `joinStateControl`. -/
theorem joinStateControl_castSucc_last {nx : ℕ} (y : Fin (nx + 1) → ℝ) :
    joinStateControl (fun r : Fin nx ↦ y r.castSucc) (y (Fin.last nx)) = y := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro r
    simp

/-- The map `(x, u) ↦ joinStateControl x u` preserves affine combinations:
`joinStateControl (a • x₁ + b • x₂) (a * u₁ + b * u₂) =
  a • joinStateControl x₁ u₁ + b • joinStateControl x₂ u₂`. -/
theorem joinStateControl_affine {nx : ℕ} (a b : ℝ) (x₁ x₂ : Fin nx → ℝ) (u₁ u₂ : ℝ) :
    joinStateControl (a • x₁ + b • x₂) (a * u₁ + b * u₂) =
      a • joinStateControl x₁ u₁ + b • joinStateControl x₂ u₂ := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · intro j
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Explicit ICNN layer recursion `z_{l+1} = \sigma(G_l z_l + H_l y + b_l)` for
`l = 0, \ldots, L - 1` with `(G_0, z_0) \equiv 0` (`\label{eq:NNrecursion}`,
`batch_bioreactor_tmpc.tex:304-307`), parameterized by the canonical
`Optimization.Ficnn` structure where `H_0 = net.firstSkip`, `b_0 = net.firstBias`,
`G_{l+1} = net.interWeight l`, `H_{l+1} = net.interSkip l`, and `b_{l+1} = net.interBias l`. -/
def icnnLayerEval {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Ficnn nIn nOut width) (σ : ℝ → ℝ) (y : Fin nIn → ℝ) :
    (l : Fin (k + 1)) → Fin (width l) → ℝ :=
  Fin.induction
    (fun i ↦ σ ((net.firstSkip *ᵥ y + net.firstBias) i))
    (fun l zl i ↦ σ ((net.interWeight l *ᵥ zl + net.interSkip l *ᵥ y + net.interBias l) i))

theorem icnnLayerEval_def {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Ficnn nIn nOut width) (σ : ℝ → ℝ) (y : Fin nIn → ℝ) :
    icnnLayerEval net σ y = net.evalHidden σ y := by
  rfl

/-- Exact bridge between the paper's layer recursion `icnnLayerEval`
and `Optimization.Ficnn.evalHidden`. -/
theorem icnnLayerEval_eq_ficnn_evalHidden {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Ficnn nIn nOut width) (σ : ℝ → ℝ) (y : Fin nIn → ℝ) :
    icnnLayerEval net σ y = net.evalHidden σ y := by
  rfl

/-- Base step `l = 0` of the ICNN layer recursion (`(G_0, z_0) \equiv 0` in
`\label{eq:NNrecursion}`): `z_1 = \sigma(H_0 y + b_0)`. -/
@[simp, grind =]
theorem icnnLayerEval_zero {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Ficnn nIn nOut width) (σ : ℝ → ℝ) (y : Fin nIn → ℝ) :
    icnnLayerEval net σ y 0 = fun i ↦ σ ((net.firstSkip *ᵥ y + net.firstBias) i) := by
  exact net.evalHidden_zero σ y

/-- Inductive step `z_{l+1} = \sigma(G_l z_l + H_l y + b_l)` of the ICNN layer recursion
(`\label{eq:NNrecursion}`, `batch_bioreactor_tmpc.tex:305-307`). -/
@[simp, grind =]
theorem icnnLayerEval_succ {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Ficnn nIn nOut width) (σ : ℝ → ℝ) (y : Fin nIn → ℝ) (l : Fin k) :
    icnnLayerEval net σ y l.succ =
      fun i ↦ σ ((net.interWeight l *ᵥ icnnLayerEval net σ y l.castSucc +
        net.interSkip l *ᵥ y + net.interBias l) i) := by
  exact net.evalHidden_succ σ y l

/-- Output map `f(y; \theta) = G_L z_L(y) + H_L y + b_L` of the ICNN
(`batch_bioreactor_tmpc.tex:304, 320`; when `net.outSkip = 0` and `net.outBias = 0`, this reduces
to `G_{2,i} z_{2,i}`). -/
def icnnOutputEval {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Ficnn nIn nOut width) (σ : ℝ → ℝ) (y : Fin nIn → ℝ) : Fin nOut → ℝ :=
  net.eval σ y

theorem icnnOutputEval_def {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Ficnn nIn nOut width) (σ : ℝ → ℝ) (y : Fin nIn → ℝ) :
    icnnOutputEval net σ y =
      net.outWeight *ᵥ icnnLayerEval net σ y (Fin.last k) + net.outSkip *ᵥ y + net.outBias := by
  rfl

theorem icnnOutputEval_eq_ficnn_eval {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Ficnn nIn nOut width) (σ : ℝ → ℝ) (y : Fin nIn → ℝ) :
    icnnOutputEval net σ y = net.eval σ y := by
  rfl

/-- Pure linear output readout `G_{L} z_{L}(y)` when `net.outSkip = 0` and `net.outBias = 0`
(`batch_bioreactor_tmpc.tex:320`). -/
theorem icnnOutputEval_of_zero_outSkip_outBias {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Ficnn nIn nOut width) (σ : ℝ → ℝ) (y : Fin nIn → ℝ)
    (hSkip : net.outSkip = 0) (hBias : net.outBias = 0) :
    icnnOutputEval net σ y = net.outWeight *ᵥ icnnLayerEval net σ y (Fin.last k) := by
  rw [icnnOutputEval_def, hSkip, hBias, zero_mulVec, add_zero, add_zero]

/-- **ICNN Layer Convexity Theorem** (`batch_bioreactor_tmpc.tex:308-314`):
When the kernel weights `G_l` are entrywise nonnegative (`net.IsNonnegWeights`) and the
activation function `\sigma` is convex and nondecreasing, every component `i` of every layer
activation `y ↦ z_l(y)_i` in `\label{eq:NNrecursion}` is convex on
`\mathbb{R}^{n_{\mathrm{in}}}`. -/
theorem convexOn_icnnLayerEval {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Ficnn nIn nOut width) {σ : ℝ → ℝ}
    (hW : net.IsNonnegWeights) (hσ_conv : ConvexOn ℝ univ σ) (hσ_mono : Monotone σ)
    (l : Fin (k + 1)) (i : Fin (width l)) :
    ConvexOn ℝ univ (fun y ↦ icnnLayerEval net σ y l i) := by
  exact net.convexOn_evalHidden hW hσ_conv hσ_mono l i

/-- **ICNN Output Convexity Theorem** (`batch_bioreactor_tmpc.tex:313-314`):
When the kernel weights `G_l` are entrywise nonnegative and `\sigma` is convex and nondecreasing,
each output coordinate `j` of the ICNN input-output map `y ↦ f(y; \theta)_j` is convex on
`\mathbb{R}^{n_{\mathrm{in}}}`. -/
theorem convexOn_icnnOutputEval {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Ficnn nIn nOut width) {σ : ℝ → ℝ}
    (hW : net.IsNonnegWeights) (hσ_conv : ConvexOn ℝ univ σ) (hσ_mono : Monotone σ)
    (j : Fin nOut) :
    ConvexOn ℝ univ (fun y ↦ icnnOutputEval net σ y j) := by
  exact net.convexOn_eval hW hσ_conv hσ_mono j

/-- **ReLU ICNN Output Convexity Theorem** (`batch_bioreactor_tmpc.tex:311-314`):
With ReLU activation `\sigma(\xi) = \max(\xi, 0) = \mathrm{Real.relu}(\xi)` and nonnegative
kernel weights `G_l \ge 0`, every output coordinate of `icnnOutputEval net Real.relu` is convex
on `\mathbb{R}^{n_{\mathrm{in}}}`. -/
theorem convexOn_icnnOutputEval_relu {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Ficnn nIn nOut width) (hW : net.IsNonnegWeights) (j : Fin nOut) :
    ConvexOn ℝ univ (fun y ↦ icnnOutputEval net Real.relu y j) := by
  exact net.convexOn_eval_relu hW j

/-- Pre-composition with an affine perturbation map `s ↦ joinStateControl (x^\circ + s)
(u^\circ + K \cdot s + c)` preserves global convexity of scalar functions on
`\mathbb{R}^{n_x + 1}`. -/
theorem convexOn_comp_twoDof_affine {nx : ℕ}
    {g : (Fin (nx + 1) → ℝ) → ℝ} (hg : ConvexOn ℝ univ g)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ) (c : ℝ) :
    ConvexOn ℝ univ
      (fun s : Fin nx → ℝ ↦ g (joinStateControl (xNom + s) (uNom + (K ⬝ᵥ s + c)))) := by
  refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hx : xNom + (a • s₁ + b • s₂) = a • (xNom + s₁) + b • (xNom + s₂) := by
    ext i
    have hconst : xNom i = a * xNom i + b * xNom i := by rw [← add_mul, hab, one_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hu : uNom + (K ⬝ᵥ (a • s₁ + b • s₂) + c) =
      a * (uNom + (K ⬝ᵥ s₁ + c)) + b * (uNom + (K ⬝ᵥ s₂ + c)) := by
    have hdot : K ⬝ᵥ (a • s₁ + b • s₂) = a * (K ⬝ᵥ s₁) + b * (K ⬝ᵥ s₂) := by
      simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hconst : uNom + c = a * (uNom + c) + b * (uNom + c) := by
      rw [← add_mul, hab, one_mul]
    linarith
  rw [hx, hu, joinStateControl_affine]
  exact hg.2 (mem_univ _) (mem_univ _) ha hb hab

/-- A ReLU ICNN with nonnegative kernel weights remains componentwise convex along the two-DOF
affine control perturbation `s ↦ (x^\circ + s, u^\circ + K s + c)`. -/
theorem convexOn_icnnOutputEval_relu_twoDof {k nx nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Ficnn (nx + 1) nOut width) (hW : net.IsNonnegWeights)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ) (c : ℝ) (j : Fin nOut) :
    ConvexOn ℝ univ
      (fun s : Fin nx → ℝ ↦
        icnnOutputEval net Real.relu (joinStateControl (xNom + s) (uNom + (K ⬝ᵥ s + c))) j) :=
  convexOn_comp_twoDof_affine (convexOn_icnnOutputEval_relu net hW j) xNom uNom K c

/-- Difference-of-convex (DC) neural network approximation
`f(y) = f_1(y) - f_2(y) = \mathrm{icnnOutputEval}\;\mathrm{net}_1\;\sigma\;y -
\mathrm{icnnOutputEval}\;\mathrm{net}_2\;\sigma\;y` formed by subtracting the outputs of two
ICNN subnetworks (`batch_bioreactor_tmpc.tex:314-320`). -/
def dcNetApprox {k₁ k₂ nIn nOut : ℕ}
    {width₁ : Fin (k₁ + 1) → ℕ} {width₂ : Fin (k₂ + 1) → ℕ}
    (net₁ : Ficnn nIn nOut width₁) (net₂ : Ficnn nIn nOut width₂)
    (σ : ℝ → ℝ) (y : Fin nIn → ℝ) : Fin nOut → ℝ :=
  icnnOutputEval net₁ σ y - icnnOutputEval net₂ σ y

theorem dcNetApprox_def {k₁ k₂ nIn nOut : ℕ}
    {width₁ : Fin (k₁ + 1) → ℕ} {width₂ : Fin (k₂ + 1) → ℕ}
    (net₁ : Ficnn nIn nOut width₁) (net₂ : Ficnn nIn nOut width₂)
    (σ : ℝ → ℝ) (y : Fin nIn → ℝ) :
    dcNetApprox net₁ net₂ σ y = icnnOutputEval net₁ σ y - icnnOutputEval net₂ σ y := by
  rfl

@[simp, grind =]
theorem dcNetApprox_apply {k₁ k₂ nIn nOut : ℕ}
    {width₁ : Fin (k₁ + 1) → ℕ} {width₂ : Fin (k₂ + 1) → ℕ}
    (net₁ : Ficnn nIn nOut width₁) (net₂ : Ficnn nIn nOut width₂)
    (σ : ℝ → ℝ) (y : Fin nIn → ℝ) (j : Fin nOut) :
    dcNetApprox net₁ net₂ σ y j = icnnOutputEval net₁ σ y j - icnnOutputEval net₂ σ y j := by
  rfl

/-- **DC Neural Network Decomposition Theorem** (`batch_bioreactor_tmpc.tex:313-321`):
When both ICNN subnetworks `net₁` and `net₂` have nonnegative kernel weights, the ReLU network
difference `dcNetApprox net₁ net₂ Real.relu` decomposes componentwise as the difference of two
globally convex functions `f_1, f_2 : (Fin nIn → ℝ) → Fin nOut → ℝ`. -/
theorem dcNetApprox_eq_sub_convex {k₁ k₂ nIn nOut : ℕ}
    {width₁ : Fin (k₁ + 1) → ℕ} {width₂ : Fin (k₂ + 1) → ℕ}
    (net₁ : Ficnn nIn nOut width₁) (net₂ : Ficnn nIn nOut width₂)
    (hW₁ : net₁.IsNonnegWeights) (hW₂ : net₂.IsNonnegWeights) :
    (∀ j : Fin nOut, ConvexOn ℝ univ (fun y ↦ icnnOutputEval net₁ Real.relu y j)) ∧
      (∀ j : Fin nOut, ConvexOn ℝ univ (fun y ↦ icnnOutputEval net₂ Real.relu y j)) ∧
      (∀ y : Fin nIn → ℝ,
        dcNetApprox net₁ net₂ Real.relu y =
          icnnOutputEval net₁ Real.relu y - icnnOutputEval net₂ Real.relu y) :=
  ⟨fun j ↦ convexOn_icnnOutputEval_relu net₁ hW₁ j,
   fun j ↦ convexOn_icnnOutputEval_relu net₂ hW₂ j,
   fun _ ↦ rfl⟩

/-- Continuous-time difference-of-convex (DC) model
`\dot{x} = f_1(x, u) - f_2(x, u) + \zeta` (`\label{eq:dc_ct_model}`,
`batch_bioreactor_tmpc.tex:315-318`), where `\zeta` is a bounded disturbance accounting for
the DC approximation error and the original disturbance `\xi`. -/
def dcContinuousODE {nx : ℕ}
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (x : Fin nx → ℝ) (u : ℝ) (ζ : Fin nx → ℝ) : Fin nx → ℝ :=
  f₁ x u - f₂ x u + ζ

theorem dcContinuousODE_def {nx : ℕ}
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (x : Fin nx → ℝ) (u : ℝ) (ζ : Fin nx → ℝ) :
    dcContinuousODE f₁ f₂ x u ζ = f₁ x u - f₂ x u + ζ := by
  rfl

@[simp, grind =]
theorem dcContinuousODE_apply {nx : ℕ}
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (x : Fin nx → ℝ) (u : ℝ) (ζ : Fin nx → ℝ) (i : Fin nx) :
    dcContinuousODE f₁ f₂ x u ζ i = f₁ x u i - f₂ x u i + ζ i := by
  rfl

/-- Exact error-decomposition bridge between the original continuous-time model
`\dot{x} = \phi(x, u) + \xi` and the continuous-time DC model
`\dot{x} = f_1(x, u) - f_2(x, u) + \zeta` (`\label{eq:dc_ct_model}`,
`batch_bioreactor_tmpc.tex:315-319`): setting `\zeta = (\phi(x, u) - (f_1(x, u) - f_2(x, u))) + \xi`
makes the two right-hand sides identical. -/
theorem bioreactorODE_eq_dcContinuousODE (p : BioreactorKinetics)
    (f₁ f₂ : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ) (x : Fin 4 → ℝ) (u : ℝ) (ξ : Fin 4 → ℝ) :
    bioreactorODE p x u ξ =
      dcContinuousODE f₁ f₂ x u ((bioreactorDrift p x u - (f₁ x u - f₂ x u)) + ξ) := by
  ext i
  simp only [bioreactorODE_apply, dcContinuousODE_apply, Pi.add_apply, Pi.sub_apply]
  ring

/-- Error-decomposition bridge specializing `\label{eq:dc_ct_model}` to the ReLU DC neural network
difference `dcNetApprox net₁ net₂ Real.relu (joinStateControl x u)`. -/
theorem bioreactorODE_eq_dcContinuousODE_icnn {k₁ k₂ : ℕ}
    {width₁ : Fin (k₁ + 1) → ℕ} {width₂ : Fin (k₂ + 1) → ℕ}
    (p : BioreactorKinetics)
    (net₁ : Ficnn 5 4 width₁) (net₂ : Ficnn 5 4 width₂)
    (hW₁ : net₁.IsNonnegWeights) (hW₂ : net₂.IsNonnegWeights)
    (x : Fin 4 → ℝ) (u : ℝ) (ξ : Fin 4 → ℝ) :
    let f₁ := fun x' u' ↦ icnnOutputEval net₁ Real.relu (joinStateControl x' u')
    let f₂ := fun x' u' ↦ icnnOutputEval net₂ Real.relu (joinStateControl x' u')
    (∀ j : Fin 4, ConvexOn ℝ univ (fun y ↦ icnnOutputEval net₁ Real.relu y j)) ∧
      (∀ j : Fin 4, ConvexOn ℝ univ (fun y ↦ icnnOutputEval net₂ Real.relu y j)) ∧
      bioreactorODE p x u ξ =
        dcContinuousODE f₁ f₂ x u
          ((bioreactorDrift p x u - dcNetApprox net₁ net₂ Real.relu (joinStateControl x u)) + ξ) :=
  ⟨fun j ↦ convexOn_icnnOutputEval_relu net₁ hW₁ j,
   fun j ↦ convexOn_icnnOutputEval_relu net₂ hW₂ j,
   bioreactorODE_eq_dcContinuousODE p _ _ x u ξ⟩

/-- Concrete two-hidden-layer 32-node architecture width profile `width = ![32, 32]` used for the
bioreactor drift DC approximation (`batch_bioreactor_tmpc.tex:320`: "Each of the two ICNNs
consists of an input layer, two hidden layers with 32 nodes each, and an output layer"). -/
def driftIcnnWidth : Fin 2 → ℕ :=
  ![32, 32]

theorem driftIcnnWidth_def : driftIcnnWidth = ![32, 32] := by
  rfl

@[simp, grind =]
theorem driftIcnnWidth_zero : driftIcnnWidth 0 = 32 := by
  rfl

@[simp, grind =]
theorem driftIcnnWidth_one : driftIcnnWidth 1 = 32 := by
  rfl

/-- Every layer width of `driftIcnnWidth` is positive (`32 > 0`). -/
theorem driftIcnnWidth_pos (l : Fin 2) : 0 < driftIcnnWidth l := by
  fin_cases l <;> norm_num [driftIcnnWidth]

/-- Non-degenerate witness showing that the 5-input (`(X, S, P, V, u)`), 4-output (`\dot{x}`),
2-hidden-layer 32-node ICNN architecture of Section 2 (`batch_bioreactor_tmpc.tex:320`) is
inhabited by a concrete network with nonnegative kernel weights whose ReLU output is
componentwise convex and non-zero on `initialBioreactorState`. -/
theorem exists_driftIcnn_nonnegWeights_convex :
    ∃ net : Ficnn (k := 1) 5 4 driftIcnnWidth,
      net.IsNonnegWeights ∧
        (∀ j : Fin 4, ConvexOn ℝ univ (fun y ↦ icnnOutputEval net Real.relu y j)) ∧
        icnnOutputEval net Real.relu (joinStateControl initialBioreactorState 0.1) ≠ 0 := by
  let inj : Matrix (Fin (driftIcnnWidth 0)) (Fin 5) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let mid : (l : Fin 1) →
      Matrix (Fin (driftIcnnWidth l.succ)) (Fin (driftIcnnWidth l.castSucc)) ℝ :=
    fun _ ↦ Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let proj : Matrix (Fin 4) (Fin (driftIcnnWidth (Fin.last 1))) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let net : Ficnn (k := 1) 5 4 driftIcnnWidth :=
    { firstSkip := inj
      firstBias := 0
      interWeight := mid
      interSkip := fun _ ↦ 0
      interBias := fun _ ↦ 0
      outWeight := proj
      outSkip := 0
      outBias := 0 }
  have hW : net.IsNonnegWeights := by
    rw [Ficnn.isNonnegWeights_iff]
    refine ⟨fun l i j ↦ ?_, fun i j ↦ ?_⟩
    · simp only [net, mid, Matrix.of_apply]
      split_ifs <;> norm_num
    · simp only [net, proj, Matrix.of_apply]
      split_ifs <;> norm_num
  refine ⟨net, hW, fun j ↦ convexOn_icnnOutputEval_relu net hW j, ?_⟩
  intro hzero
  let y := joinStateControl initialBioreactorState 0.1
  have h0 : icnnOutputEval net Real.relu y 0 = 0 := congrFun hzero 0
  rw [icnnOutputEval_of_zero_outSkip_outBias net _ _ rfl rfl] at h0
  let z0Idx : Fin (driftIcnnWidth 0) := ⟨0, driftIcnnWidth_pos 0⟩
  let z1Idx : Fin (driftIcnnWidth (Fin.last 1)) := ⟨0, driftIcnnWidth_pos (Fin.last 1)⟩
  let z0 := icnnLayerEval net Real.relu y 0
  let z1 := icnnLayerEval net Real.relu y (Fin.last 1)
  have hz0 : z0 z0Idx = 1 := by
    dsimp [z0]
    rw [icnnLayerEval_zero]
    have hy0 : y 0 = 1 := joinStateControl_castSucc initialBioreactorState 0.1 0
    change Real.relu ((inj *ᵥ y + (0 : Fin (driftIcnnWidth 0) → ℝ)) z0Idx) = 1
    simp only [add_zero, Matrix.mulVec, dotProduct, inj, Matrix.of_apply, z0Idx,
      Fin.sum_univ_five]
    norm_num [hy0, Real.relu_def]
  have hz1 : z1 z1Idx = 1 := by
    change icnnLayerEval net Real.relu y (0 : Fin 1).succ z1Idx = 1
    rw [icnnLayerEval_succ]
    have hskip : net.interSkip 0 *ᵥ y = 0 := by
      simp [net]
    rw [hskip, add_zero]
    change Real.relu ((mid 0 *ᵥ z0 + (0 : Fin (driftIcnnWidth (0 : Fin 1).succ) → ℝ)) z1Idx) = 1
    rw [add_zero]
    have hmul : (mid 0 *ᵥ z0) z1Idx = 1 := by
      simp only [mid, Matrix.mulVec, dotProduct, Matrix.of_apply, z1Idx]
      change (∑ i : Fin (driftIcnnWidth 0), (if 0 = i.1 then (1 : ℝ) else 0) * z0 i) = 1
      rw [Finset.sum_eq_single z0Idx]
      · have hidx : z0Idx.1 = 0 := rfl
        simp [hidx, hz0]
      · intro b _ hb
        have hne : (0 : ℕ) ≠ b.1 := fun h ↦ hb (Fin.ext h.symm)
        simp [hne]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    rw [hmul]
    norm_num [Real.relu_def]
  have hout : (proj *ᵥ z1) 0 = 1 := by
    simp only [proj, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.val_zero]
    rw [Finset.sum_eq_single z1Idx]
    · have hidx : z1Idx.1 = 0 := rfl
      simp [hidx, hz1]
    · intro b _ hb
      have hne : (0 : ℕ) ≠ b.1 := fun h ↦ hb (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have h0' : (proj *ᵥ z1) 0 = 0 := h0
  linarith

end Papers.arxiv_2502_01488
