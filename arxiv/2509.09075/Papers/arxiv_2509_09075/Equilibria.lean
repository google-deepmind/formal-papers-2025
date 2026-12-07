module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chloe Ngo, Christian Parkinson, Weinan
   Wang, "Optimal Control of an SIR Model with Noncompliance as a Social Contagion",
   arXiv:2509.09075 (v3), https://arxiv.org/abs/2509.09075. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09075.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Autonomous Behavioral SIR Drift and Disease-Free Equilibria

Autonomous constant-control reduction, disease-free state embedding, complete classification of
nonnegative disease-free equilibria (`\eqref{eq:DFEs12}`–`\eqref{eq:DFEs3}`), $\xi \to 0^+$
asymptotics, worst-case values, and $\xi$-derivative/monotonicity of $s_3^*$ for Section 2
(`\label{sec:OurModel}`) of Ngo, Parkinson, and Wang (`arXiv:2509.09075v3`), formalized under
standard Lean axioms.

## Main declarations

* `constControl`, `dfeState`, `autonomousBehavioralSIRDrift`: constant control vector, disease-free
  state embedding $(s, 0, 0, s^*, 0, 0)$, and autonomous behavioral SIR drift.
* `dfe1Susceptible`, `dfe2Compliant`, `dfe2Noncompliant`, `dfe3Discriminant`, `dfe3Compliant`,
  `dfe3Noncompliant`, `nonneg_dfe_iff_of_xi_eq_zero`, `nonneg_dfe_iff_of_xi_mem_Ioc`: coordinates
  and complete classification of nonnegative disease-free equilibria.
* `tendsto_dfe3_nhdsGT_zero_of_le`, `tendsto_dfe3_nhdsGT_zero_of_gt`, `dfe3Compliant_worstCase`,
  `dfe3Noncompliant_worstCase`, `hasDerivAt_dfe3Noncompliant`, `deriv_dfe3Noncompliant_pos`,
  `monotone_dfe3Noncompliant`: $\xi \to 0^+$ limit, worst-case $(\xi, \nu) = (1, 0)$, and
  $\partial s_3^* / \partial\xi > 0$.

## Source correspondence

* `Revised_Manuscript1_clean.tex`, Section 2
  (`\label{sec:OurModel}`): `\eqref{eq:DFEs12}`–`\eqref{eq:DFEs3}` (lines 253–265) and
  $\partial s_3^* / \partial \xi > 0$ (lines 306–311).
-/

public section

open Filter Function Metric Real Set
open scoped Topology

namespace Papers.arxiv_2509_09075

/-! ### 1. Constant Control Vector, Disease-Free State Embedding, and Autonomous Drift -/

/-- Constant four-component policy-maker control vector $(\alpha, \eta, \mu, \nu)$. -/
noncomputable def constControl (α η μ ν : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![α, η, μ, ν]
theorem constControl_def (α η μ ν : ℝ) :
    constControl α η μ ν = WithLp.toLp 2 ![α, η, μ, ν] := by rfl
@[simp] theorem constControl_apply_0 (α η μ ν : ℝ) : constControl α η μ ν 0 = α := by rfl
@[simp] theorem constControl_apply_1 (α η μ ν : ℝ) : constControl α η μ ν 1 = η := by rfl
@[simp] theorem constControl_apply_2 (α η μ ν : ℝ) : constControl α η μ ν 2 = μ := by rfl
@[simp] theorem constControl_apply_3 (α η μ ν : ℝ) : constControl α η μ ν 3 = ν := by rfl
@[grind =] theorem constControl_mem_admissibleControlBox_iff
    {α η μ ν αMax ηMax μMax νMax : ℝ} :
    constControl α η μ ν ∈ admissibleControlBox αMax ηMax μMax νMax ↔
      α ∈ Icc 0 αMax ∧ η ∈ Icc 0 ηMax ∧ μ ∈ Icc 0 μMax ∧ ν ∈ Icc 0 νMax := by
  rw [mem_admissibleControlBox_iff]; simp

/-- Disease-free state embedding $(s, 0, 0, s^*, 0, 0)$ in `EuclideanSpace ℝ (Fin 6)`. -/
noncomputable def dfeState (s sStar : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![s, 0, 0, sStar, 0, 0]
theorem dfeState_def (s sStar : ℝ) :
    dfeState s sStar = WithLp.toLp 2 ![s, 0, 0, sStar, 0, 0] := by rfl
@[simp] theorem dfeState_apply_0 (s sStar : ℝ) : dfeState s sStar 0 = s := by rfl
@[simp] theorem dfeState_apply_1 (s sStar : ℝ) : dfeState s sStar 1 = 0 := by rfl
@[simp] theorem dfeState_apply_2 (s sStar : ℝ) : dfeState s sStar 2 = 0 := by rfl
@[simp] theorem dfeState_apply_3 (s sStar : ℝ) : dfeState s sStar 3 = sStar := by rfl
@[simp] theorem dfeState_apply_4 (s sStar : ℝ) : dfeState s sStar 4 = 0 := by rfl
@[simp] theorem dfeState_apply_5 (s sStar : ℝ) : dfeState s sStar 5 = 0 := by rfl
@[simp] theorem noncompliantPop_dfeState (s sStar : ℝ) :
    noncompliantPop (dfeState s sStar) = sStar := by rw [noncompliantPop_def]; simp
@[simp] theorem totalPop_dfeState (s sStar : ℝ) :
    totalPop (dfeState s sStar) = s + sStar := by rw [totalPop_eq_sum_coords]; simp
@[simp, grind =] theorem dfeState_mem_nonnegOrthant_iff {s sStar : ℝ} :
    dfeState s sStar ∈ ODE.nonnegOrthant (Fin 6) ↔ 0 ≤ s ∧ 0 ≤ sStar := by
  rw [ODE.mem_nonnegOrthant_iff]
  exact ⟨fun h ↦ ⟨h 0, h 3⟩, fun ⟨hs, hsStar⟩ i ↦ by fin_cases i <;> simp [hs, hsStar]⟩
@[simp] theorem dfeState_eq_dfeState_iff {s₁ s₁Star s₂ s₂Star : ℝ} :
    dfeState s₁ s₁Star = dfeState s₂ s₂Star ↔ s₁ = s₂ ∧ s₁Star = s₂Star :=
  ⟨fun h ↦ ⟨by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 6) ↦ x 0) h,
    by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 6) ↦ x 3) h⟩,
    fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl⟩

/-- Any six-compartment state with vanishing infectious and recovered compartments equals
`dfeState (x 0) (x 3)`. -/
theorem eq_dfeState_of_infected_recovered_eq_zero {x : EuclideanSpace ℝ (Fin 6)}
    (hx1 : x 1 = 0) (hx2 : x 2 = 0) (hx4 : x 4 = 0) (hx5 : x 5 = 0) :
    x = dfeState (x 0) (x 3) := by ext i; fin_cases i <;> simp [hx1, hx2, hx4, hx5]

/-- Autonomous behavioral SIR drift under fixed constant controls $(\alpha, \eta, \mu, \nu)$. -/
noncomputable def autonomousBehavioralSIRDrift (b δ β γ ξ μStar α η μ ν : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  behavioralSIRDrift b δ β γ ξ μStar x (constControl α η μ ν)
theorem autonomousBehavioralSIRDrift_def (b δ β γ ξ μStar α η μ ν : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) :
    autonomousBehavioralSIRDrift b δ β γ ξ μStar α η μ ν x =
      behavioralSIRDrift b δ β γ ξ μStar x (constControl α η μ ν) := by rfl
@[simp] theorem autonomousBehavioralSIRDrift_apply (b δ β γ ξ μStar α η μ ν : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    autonomousBehavioralSIRDrift b δ β γ ξ μStar α η μ ν x i =
      behavioralSIRDrift b δ β γ ξ μStar x (constControl α η μ ν) i := by rfl
@[simp] theorem totalPop_autonomousBehavioralSIRDrift (b δ β γ ξ μStar α η μ ν : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) :
    totalPop (autonomousBehavioralSIRDrift b δ β γ ξ μStar α η μ ν x) = b - δ * totalPop x := by
  rw [autonomousBehavioralSIRDrift_def, totalPop_behavioralSIRDrift]

/-- Smoothness ($C^\infty$) of the autonomous constant-control behavioral SIR drift. -/
theorem contDiff_autonomousBehavioralSIRDrift (b δ β γ ξ μStar α η μ ν : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (autonomousBehavioralSIRDrift b δ β γ ξ μStar α η μ ν) :=
  (contDiff_behavioralSIRDrift b δ β γ ξ μStar).comp (contDiff_id.prodMk contDiff_const)

/-- Necessary and sufficient algebraic conditions for `dfeState s sStar` to be an equilibrium. -/
theorem autonomousBehavioralSIRDrift_dfeState_eq_zero_iff
    {b δ β γ ξ μStar α η μ ν s sStar : ℝ} :
    autonomousBehavioralSIRDrift b δ β γ ξ μStar α η μ ν (dfeState s sStar) = 0 ↔
      (1 - ξ) * b - (μStar - μ) * s * sStar + ν * sStar - δ * s = 0 ∧
        ξ * b + (μStar - μ) * s * sStar - ν * sStar - δ * sStar = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 6) ↦ y 0) h
    have h3 := congrArg (fun y : EuclideanSpace ℝ (Fin 6) ↦ y 3) h
    simp only [autonomousBehavioralSIRDrift_apply, behavioralSIRDrift_apply_0,
      behavioralSIRDrift_apply_3, constControl_apply_0, constControl_apply_2,
      constControl_apply_3, dfeState_apply_0, dfeState_apply_1, dfeState_apply_3,
      dfeState_apply_4, noncompliantPop_dfeState, PiLp.zero_apply] at h0 h3
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h3⟩; ext i; fin_cases i <;> simp <;> linarith

/-! ### 2. Disease-Free Equilibria, Classification, and Asymptotics -/

/-- Compliant susceptible coordinate $s_1 = b / \delta$ of the noncompliance-free equilibrium. -/
noncomputable def dfe1Susceptible (b δ : ℝ) : ℝ := b / δ
theorem dfe1Susceptible_def (b δ : ℝ) : dfe1Susceptible b δ = b / δ := by rfl

/-- Compliant susceptible coordinate $s_2 = (\nu + \delta) / (\mu^* - \mu)$ when $\xi = 0$. -/
noncomputable def dfe2Compliant (δ μStar μ ν : ℝ) : ℝ := (ν + δ) / (μStar - μ)
theorem dfe2Compliant_def (δ μStar μ ν : ℝ) :
    dfe2Compliant δ μStar μ ν = (ν + δ) / (μStar - μ) := by rfl

/-- Noncompliant susceptible coordinate $s_2^* = b / \delta - (\nu + \delta) / (\mu^* - \mu)$. -/
noncomputable def dfe2Noncompliant (b δ μStar μ ν : ℝ) : ℝ := b / δ - (ν + δ) / (μStar - μ)
theorem dfe2Noncompliant_def (b δ μStar μ ν : ℝ) :
    dfe2Noncompliant b δ μStar μ ν = b / δ - (ν + δ) / (μStar - μ) := by rfl
@[simp] theorem dfe2Compliant_add_dfe2Noncompliant (b δ μStar μ ν : ℝ) :
    dfe2Compliant δ μStar μ ν + dfe2Noncompliant b δ μStar μ ν = b / δ := by
  rw [dfe2Compliant_def, dfe2Noncompliant_def]; ring

/-- Quadratic discriminant $(b / \delta - (\delta + \nu) / (\mu^* - \mu))^2 +
4 \xi b / (\mu^* - \mu)$ governing the positive-influx equilibrium for $\mu < \mu^*$. -/
noncomputable def dfe3Discriminant (b δ μStar μ ν ξ : ℝ) : ℝ :=
  (b / δ - (δ + ν) / (μStar - μ)) ^ 2 + 4 * ξ * b / (μStar - μ)
theorem dfe3Discriminant_def (b δ μStar μ ν ξ : ℝ) :
    dfe3Discriminant b δ μStar μ ν ξ =
      (b / δ - (δ + ν) / (μStar - μ)) ^ 2 + 4 * ξ * b / (μStar - μ) := by rfl

/-- Nonnegativity of `dfe3Discriminant` when $0 \le b$, $\mu \le \mu^*$, and $0 \le \xi$. -/
theorem dfe3Discriminant_nonneg {b μStar μ ξ : ℝ} (δ ν : ℝ)
    (hb : 0 ≤ b) (hμ : μ ≤ μStar) (hξ : 0 ≤ ξ) : 0 ≤ dfe3Discriminant b δ μStar μ ν ξ := by
  rw [dfe3Discriminant_def]
  exact add_nonneg (sq_nonneg _) (div_nonneg (by positivity) (sub_nonneg.mpr hμ))

/-- Strict positivity of `dfe3Discriminant` when $0 < b$, $\mu < \mu^*$, and $0 < \xi$. -/
theorem dfe3Discriminant_pos {b μStar μ ξ : ℝ} (δ ν : ℝ)
    (hb : 0 < b) (hμ : μ < μStar) (hξ : 0 < ξ) : 0 < dfe3Discriminant b δ μStar μ ν ξ := by
  rw [dfe3Discriminant_def]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (div_pos (by positivity) (sub_pos.mpr hμ))

/-- Compliant susceptible coordinate $s_3$ of the unique nonnegative disease-free equilibrium for
$\xi \in (0, 1]$, extended continuously by $b / \delta - \xi b / (\nu + \delta)$ at
$\mu = \mu^*$. -/
noncomputable def dfe3Compliant (b δ μStar μ ν ξ : ℝ) : ℝ :=
  if μ = μStar then b / δ - ξ * b / (ν + δ)
  else 1 / 2 * (b / δ + (δ + ν) / (μStar - μ) - √(dfe3Discriminant b δ μStar μ ν ξ))
theorem dfe3Compliant_def (b δ μStar μ ν ξ : ℝ) :
    dfe3Compliant b δ μStar μ ν ξ = if μ = μStar then b / δ - ξ * b / (ν + δ)
      else 1 / 2 * (b / δ + (δ + ν) / (μStar - μ) - √(dfe3Discriminant b δ μStar μ ν ξ)) := by rfl
theorem dfe3Compliant_of_ne {b δ μStar μ ν ξ : ℝ} (hμ : μ ≠ μStar) :
    dfe3Compliant b δ μStar μ ν ξ =
      1 / 2 * (b / δ + (δ + ν) / (μStar - μ) - √(dfe3Discriminant b δ μStar μ ν ξ)) := by
  rw [dfe3Compliant_def, ite_eq_right_iff.mpr fun h ↦ absurd h hμ]
theorem dfe3Compliant_of_lt {b δ μStar μ ν ξ : ℝ} (hμ : μ < μStar) :
    dfe3Compliant b δ μStar μ ν ξ =
      1 / 2 * (b / δ + (δ + ν) / (μStar - μ) - √(dfe3Discriminant b δ μStar μ ν ξ)) :=
  dfe3Compliant_of_ne hμ.ne
@[simp] theorem dfe3Compliant_same (b δ μStar ν ξ : ℝ) :
    dfe3Compliant b δ μStar μStar ν ξ = b / δ - ξ * b / (ν + δ) := by
  rw [dfe3Compliant_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Noncompliant susceptible coordinate $s_3^*$ of the unique nonnegative disease-free equilibrium
for $\xi \in (0, 1]$, extended continuously by $\xi b / (\nu + \delta)$ at $\mu = \mu^*$. -/
noncomputable def dfe3Noncompliant (b δ μStar μ ν ξ : ℝ) : ℝ :=
  if μ = μStar then ξ * b / (ν + δ)
  else 1 / 2 * (b / δ - (δ + ν) / (μStar - μ) + √(dfe3Discriminant b δ μStar μ ν ξ))
theorem dfe3Noncompliant_def (b δ μStar μ ν ξ : ℝ) :
    dfe3Noncompliant b δ μStar μ ν ξ = if μ = μStar then ξ * b / (ν + δ)
      else 1 / 2 * (b / δ - (δ + ν) / (μStar - μ) + √(dfe3Discriminant b δ μStar μ ν ξ)) := by rfl
theorem dfe3Noncompliant_of_ne {b δ μStar μ ν ξ : ℝ} (hμ : μ ≠ μStar) :
    dfe3Noncompliant b δ μStar μ ν ξ =
      1 / 2 * (b / δ - (δ + ν) / (μStar - μ) + √(dfe3Discriminant b δ μStar μ ν ξ)) := by
  rw [dfe3Noncompliant_def, ite_eq_right_iff.mpr fun h ↦ absurd h hμ]
theorem dfe3Noncompliant_of_lt {b δ μStar μ ν ξ : ℝ} (hμ : μ < μStar) :
    dfe3Noncompliant b δ μStar μ ν ξ =
      1 / 2 * (b / δ - (δ + ν) / (μStar - μ) + √(dfe3Discriminant b δ μStar μ ν ξ)) :=
  dfe3Noncompliant_of_ne hμ.ne
@[simp] theorem dfe3Noncompliant_same (b δ μStar ν ξ : ℝ) :
    dfe3Noncompliant b δ μStar μStar ν ξ = ξ * b / (ν + δ) := by
  rw [dfe3Noncompliant_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
@[simp] theorem dfe3Compliant_add_dfe3Noncompliant (b δ μStar μ ν ξ : ℝ) :
    dfe3Compliant b δ μStar μ ν ξ + dfe3Noncompliant b δ μStar μ ν ξ = b / δ := by
  rw [dfe3Compliant_def, dfe3Noncompliant_def]; split_ifs <;> ring

/-- When $\xi = 0$ and $\delta \ne 0$, `(dfe1Susceptible b δ, 0)` is an equilibrium. -/
theorem autonomousBehavioralSIRDrift_dfe1_eq_zero {b δ β γ μStar α η μ ν : ℝ} (hδ : δ ≠ 0) :
    autonomousBehavioralSIRDrift b δ β γ 0 μStar α η μ ν
      (dfeState (dfe1Susceptible b δ) 0) = 0 := by
  rw [autonomousBehavioralSIRDrift_dfeState_eq_zero_iff, dfe1Susceptible_def]
  exact ⟨by linarith [mul_div_cancel₀ b hδ], by ring⟩

/-- Membership of the noncompliance-free equilibrium in the nonnegative orthant. -/
theorem dfe1_mem_nonnegOrthant {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) :
    dfeState (dfe1Susceptible b δ) 0 ∈ ODE.nonnegOrthant (Fin 6) :=
  dfeState_mem_nonnegOrthant_iff.mpr ⟨div_nonneg hb hδ, le_rfl⟩

/-- When $\xi = 0$, $\mu < \mu^*$, and $\delta \ne 0$, `(dfe2Compliant, dfe2Noncompliant)` is an
equilibrium of `autonomousBehavioralSIRDrift`. -/
theorem autonomousBehavioralSIRDrift_dfe2_eq_zero {b δ β γ μStar α η μ ν : ℝ}
    (hδ : δ ≠ 0) (hμ : μ < μStar) :
    autonomousBehavioralSIRDrift b δ β γ 0 μStar α η μ ν
      (dfeState (dfe2Compliant δ μStar μ ν) (dfe2Noncompliant b δ μStar μ ν)) = 0 := by
  rw [autonomousBehavioralSIRDrift_dfeState_eq_zero_iff, dfe2Compliant_def, dfe2Noncompliant_def]
  have hm : μStar - μ ≠ 0 := (sub_pos.mpr hμ).ne'
  constructor <;> field_simp [hδ, hm] <;> ring

/-- Nonnegativity criterion for the second disease-free equilibrium ($\delta > 0, \nu \ge 0$). -/
theorem dfe2_mem_nonnegOrthant_iff {b δ μStar μ ν : ℝ}
    (hδ : 0 < δ) (hν : 0 ≤ ν) (hμ : μ < μStar) :
    dfeState (dfe2Compliant δ μStar μ ν) (dfe2Noncompliant b δ μStar μ ν) ∈
      ODE.nonnegOrthant (Fin 6) ↔ (ν + δ) / (μStar - μ) ≤ b / δ := by
  rw [dfeState_mem_nonnegOrthant_iff, dfe2Compliant_def, dfe2Noncompliant_def]
  have hs : 0 ≤ (ν + δ) / (μStar - μ) := div_nonneg (by linarith) (sub_pos.mpr hμ).le
  exact ⟨fun h ↦ sub_nonneg.mp h.2, fun h ↦ ⟨hs, sub_nonneg.mpr h⟩⟩

/-- Strict threshold criterion for `(dfe2Compliant, dfe2Noncompliant)` to be nonnegative and
distinct from `(dfe1Susceptible b δ, 0)`. -/
theorem dfe2_mem_nonnegOrthant_and_ne_dfe1_iff {b δ μStar μ ν : ℝ}
    (hδ : 0 < δ) (hν : 0 ≤ ν) (hμ : μ < μStar) :
    (dfeState (dfe2Compliant δ μStar μ ν) (dfe2Noncompliant b δ μStar μ ν) ∈
        ODE.nonnegOrthant (Fin 6) ∧
      dfeState (dfe2Compliant δ μStar μ ν) (dfe2Noncompliant b δ μStar μ ν) ≠
        dfeState (dfe1Susceptible b δ) 0) ↔ (ν + δ) / (μStar - μ) < b / δ := by
  rw [dfe2_mem_nonnegOrthant_iff hδ hν hμ, ne_eq, dfeState_eq_dfeState_iff, dfe1Susceptible_def,
    dfe2Compliant_def, dfe2Noncompliant_def]
  exact ⟨fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle fun heq ↦ hne ⟨heq, by linarith⟩,
    fun hlt ↦ ⟨hlt.le, fun h ↦ by linarith [h.2]⟩⟩

private lemma le_of_sub_eq_nonneg {x y z : ℝ} (heq : y - x = z) (hz : 0 ≤ z) : x ≤ y := by
  linarith

private lemma abs_sub_lt_sqrt_dfe3Discriminant {b μStar μ ξ : ℝ} (δ ν : ℝ)
    (hb : 0 < b) (hμ : μ < μStar) (hξ : 0 < ξ) :
    |b / δ - (δ + ν) / (μStar - μ)| < √(dfe3Discriminant b δ μStar μ ν ξ) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
  rw [dfe3Discriminant_def]
  linarith [div_pos (show 0 < 4 * ξ * b by positivity) (sub_pos.mpr hμ)]

/-- Nonnegativity of `dfe3Compliant` for $b \ge 0$, $\delta > 0$, $\nu \ge 0$, $\mu \le \mu^*$, and
$\xi \in [0, 1]$. -/
theorem dfe3Compliant_nonneg {b δ μStar μ ν ξ : ℝ}
    (hb : 0 ≤ b) (hδ : 0 < δ) (hν : 0 ≤ ν) (hμ : μ ≤ μStar) (hξ : ξ ∈ Icc 0 1) :
    0 ≤ dfe3Compliant b δ μStar μ ν ξ := by
  rcases hμ.eq_or_lt with rfl | hμ_lt
  · rw [dfe3Compliant_same, sub_nonneg, div_le_div_iff₀ (by linarith) hδ]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hξ.2 hb) hδ.le).trans
      (by nlinarith)
  · rw [dfe3Compliant_of_lt hμ_lt]
    have hm : 0 < μStar - μ := sub_pos.mpr hμ_lt
    have hsum : 0 ≤ b / δ + (δ + ν) / (μStar - μ) :=
      add_nonneg (div_nonneg hb hδ.le) (div_nonneg (by linarith) hm.le)
    have hsq : dfe3Discriminant b δ μStar μ ν ξ ≤ (b / δ + (δ + ν) / (μStar - μ)) ^ 2 := by
      rw [dfe3Discriminant_def]
      exact le_of_sub_eq_nonneg (z := 4 * b * ((1 - ξ) * δ + ν) / (δ * (μStar - μ)))
        (by field_simp [hδ.ne', hm.ne']; ring)
        (div_nonneg (mul_nonneg (by positivity) (by nlinarith [hξ.2])) (by positivity))
    linarith [(Real.sqrt_le_left hsum).mpr hsq]

/-- Strict positivity of `dfe3Noncompliant` for $b > 0$, $\delta > 0$, $\nu \ge 0$,
$\mu \le \mu^*$, and $\xi > 0$. -/
theorem dfe3Noncompliant_pos {b δ μStar μ ν ξ : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hν : 0 ≤ ν) (hμ : μ ≤ μStar) (hξ : 0 < ξ) :
    0 < dfe3Noncompliant b δ μStar μ ν ξ := by
  rcases hμ.eq_or_lt with rfl | hμ_lt
  · rw [dfe3Noncompliant_same]; exact div_pos (mul_pos hξ hb) (by linarith)
  · rw [dfe3Noncompliant_of_lt hμ_lt]
    linarith [(neg_le_abs _).trans_lt (abs_sub_lt_sqrt_dfe3Discriminant δ ν hb hμ_lt hξ)]

/-- Nonnegativity of `dfe3Noncompliant` for $b \ge 0$, $\delta > 0$, $\nu \ge 0$, $\mu \le \mu^*$,
and $\xi \ge 0$. -/
theorem dfe3Noncompliant_nonneg {b δ μStar μ ν ξ : ℝ}
    (hb : 0 ≤ b) (hδ : 0 < δ) (hν : 0 ≤ ν) (hμ : μ ≤ μStar) (hξ : 0 ≤ ξ) :
    0 ≤ dfe3Noncompliant b δ μStar μ ν ξ := by
  rcases hμ.eq_or_lt with rfl | hμ_lt
  · rw [dfe3Noncompliant_same]; exact div_nonneg (mul_nonneg hξ hb) (by linarith)
  · rw [dfe3Noncompliant_of_lt hμ_lt]
    have hm : 0 < μStar - μ := sub_pos.mpr hμ_lt
    have hle_sq : ((δ + ν) / (μStar - μ) - b / δ) ^ 2 ≤ dfe3Discriminant b δ μStar μ ν ξ := by
      rw [dfe3Discriminant_def]; nlinarith [div_nonneg (show 0 ≤ 4 * ξ * b by positivity) hm.le]
    linarith [(le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_le_sqrt hle_sq)]

/-- Membership of `(dfe3Compliant, dfe3Noncompliant)` in the nonnegative orthant. -/
theorem dfe3_mem_nonnegOrthant {b δ μStar μ ν ξ : ℝ}
    (hb : 0 ≤ b) (hδ : 0 < δ) (hν : 0 ≤ ν) (hμ : μ ≤ μStar) (hξ : ξ ∈ Icc 0 1) :
    dfeState (dfe3Compliant b δ μStar μ ν ξ) (dfe3Noncompliant b δ μStar μ ν ξ) ∈
      ODE.nonnegOrthant (Fin 6) :=
  dfeState_mem_nonnegOrthant_iff.mpr
    ⟨dfe3Compliant_nonneg hb hδ hν hμ hξ, dfe3Noncompliant_nonneg hb hδ hν hμ hξ.1⟩

/-- `(dfe3Compliant, dfe3Noncompliant)` is an equilibrium of `autonomousBehavioralSIRDrift` for
all $b \ge 0$, $\delta > 0$, $\nu \ge 0$, $\mu \le \mu^*$, and $\xi \ge 0$. -/
theorem autonomousBehavioralSIRDrift_dfe3_eq_zero {b δ β γ ξ μStar α η μ ν : ℝ}
    (hb : 0 ≤ b) (hδ : 0 < δ) (hν : 0 ≤ ν) (hμ : μ ≤ μStar) (hξ : 0 ≤ ξ) :
    autonomousBehavioralSIRDrift b δ β γ ξ μStar α η μ ν
      (dfeState (dfe3Compliant b δ μStar μ ν ξ) (dfe3Noncompliant b δ μStar μ ν ξ)) = 0 := by
  rw [autonomousBehavioralSIRDrift_dfeState_eq_zero_iff]
  rcases hμ.eq_or_lt with rfl | hμ_lt
  · rw [dfe3Compliant_same, dfe3Noncompliant_same]
    have hνδ : ν + δ ≠ 0 := by linarith
    constructor <;> field_simp [hδ.ne', hνδ] <;> ring
  · have hm : 0 < μStar - μ := sub_pos.mpr hμ_lt
    have hsq := Real.sq_sqrt (dfe3Discriminant_nonneg δ ν hb hμ hξ)
    have hc3 : ξ * b + (μStar - μ) * dfe3Compliant b δ μStar μ ν ξ *
        dfe3Noncompliant b δ μStar μ ν ξ - ν * dfe3Noncompliant b δ μStar μ ν ξ -
        δ * dfe3Noncompliant b δ μStar μ ν ξ = 0 := by
      rw [dfe3Compliant_of_lt hμ_lt, dfe3Noncompliant_of_lt hμ_lt]
      set R := √(dfe3Discriminant b δ μStar μ ν ξ)
      trans ξ * b + (μStar - μ) / 4 * ((b / δ - (δ + ν) / (μStar - μ)) ^ 2 - R ^ 2)
      · field_simp [hδ.ne', hm.ne']; ring
      · rw [hsq, dfe3Discriminant_def]; field_simp [hm.ne']; ring
    have htot : δ * (dfe3Compliant b δ μStar μ ν ξ + dfe3Noncompliant b δ μStar μ ν ξ) = b := by
      rw [dfe3Compliant_add_dfe3Noncompliant, mul_div_cancel₀ b hδ.ne']
    exact ⟨by linarith, hc3⟩

/-- Complete classification of nonnegative disease-free equilibria when $\xi = 0$. -/
theorem nonneg_dfe_iff_of_xi_eq_zero {b δ β γ μStar α η μ ν : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hν : 0 ≤ ν) (hμ : μ ≤ μStar) {x : EuclideanSpace ℝ (Fin 6)} :
    (x ∈ ODE.nonnegOrthant (Fin 6) ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧
      autonomousBehavioralSIRDrift b δ β γ 0 μStar α η μ ν x = 0) ↔
      x = dfeState (dfe1Susceptible b δ) 0 ∨
        (μ < μStar ∧ (ν + δ) / (μStar - μ) ≤ b / δ ∧
          x = dfeState (dfe2Compliant δ μStar μ ν) (dfe2Noncompliant b δ μStar μ ν)) := by
  constructor
  · rintro ⟨hx_nn, hx1, hx2, hx4, hx5, hdrift⟩
    have hx_eq := eq_dfeState_of_infected_recovered_eq_zero hx1 hx2 hx4 hx5
    rw [hx_eq, autonomousBehavioralSIRDrift_dfeState_eq_zero_iff] at hdrift
    rcases hdrift with ⟨hc0, hc3⟩
    have hx0_sum : x 0 = b / δ - x 3 := by
      linarith [(eq_div_iff hδ.ne').mpr (show (x 0 + x 3) * δ = b by linarith)]
    rcases mul_eq_zero.mp (show x 3 * ((μStar - μ) * x 0 - (ν + δ)) = 0 by linarith) with
      hx3_zero | hlin
    · left; rw [hx_eq, hx0_sum, hx3_zero, sub_zero, ← dfe1Susceptible_def]
    · right
      have hμ_lt : μ < μStar := hμ.eq_or_lt.resolve_left fun h ↦ by subst h; linarith
      have hx0_eq : x 0 = (ν + δ) / (μStar - μ) :=
        (eq_div_iff (sub_pos.mpr hμ_lt).ne').mpr (by linarith)
      refine ⟨hμ_lt, by linarith [hx_nn 3], ?_⟩
      rw [hx_eq, hx0_eq, show x 3 = b / δ - (ν + δ) / (μStar - μ) by linarith,
        ← dfe2Noncompliant_def, ← dfe2Compliant_def]
  · rintro (rfl | ⟨hμ_lt, hle, rfl⟩)
    · exact ⟨dfe1_mem_nonnegOrthant hb.le hδ.le, rfl, rfl, rfl, rfl,
        autonomousBehavioralSIRDrift_dfe1_eq_zero hδ.ne'⟩
    · exact ⟨(dfe2_mem_nonnegOrthant_iff hδ hν hμ_lt).mpr hle, rfl, rfl, rfl, rfl,
        autonomousBehavioralSIRDrift_dfe2_eq_zero hδ.ne' hμ_lt⟩

/-- Complete classification of nonnegative disease-free equilibria when $\xi \in (0, 1]$: the
unique nonnegative disease-free equilibrium is `(dfe3Compliant, dfe3Noncompliant)`. -/
theorem nonneg_dfe_iff_of_xi_mem_Ioc {b δ β γ ξ μStar α η μ ν : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hν : 0 ≤ ν) (hμ : μ ≤ μStar) (hξ : ξ ∈ Ioc 0 1)
    {x : EuclideanSpace ℝ (Fin 6)} :
    (x ∈ ODE.nonnegOrthant (Fin 6) ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧
      autonomousBehavioralSIRDrift b δ β γ ξ μStar α η μ ν x = 0) ↔
      x = dfeState (dfe3Compliant b δ μStar μ ν ξ) (dfe3Noncompliant b δ μStar μ ν ξ) := by
  constructor
  · rintro ⟨hx_nn, hx1, hx2, hx4, hx5, hdrift⟩
    have hx_eq := eq_dfeState_of_infected_recovered_eq_zero hx1 hx2 hx4 hx5
    rw [hx_eq, autonomousBehavioralSIRDrift_dfeState_eq_zero_iff] at hdrift
    rcases hdrift with ⟨hc0, hc3⟩
    have hx0_sum : x 0 = b / δ - x 3 := by
      linarith [(eq_div_iff hδ.ne').mpr (show (x 0 + x 3) * δ = b by linarith)]
    rcases hμ.eq_or_lt with rfl | hμ_lt
    · rw [hx_eq, hx0_sum, (eq_div_iff (show ν + δ ≠ 0 by linarith)).mpr (show x 3 * (ν + δ) = ξ * b
        by linarith), dfe3Compliant_same, dfe3Noncompliant_same]
    · have hm : 0 < μStar - μ := sub_pos.mpr hμ_lt
      have hx3_nn : 0 ≤ x 3 := hx_nn 3
      have hquad : (x 3 - 1 / 2 * (b / δ - (δ + ν) / (μStar - μ))) ^ 2 =
          (1 / 2 * √(dfe3Discriminant b δ μStar μ ν ξ)) ^ 2 := by
        have hsq := Real.sq_sqrt (dfe3Discriminant_nonneg δ ν hb.le hμ hξ.1.le)
        rw [show (1 / 2 * √(dfe3Discriminant b δ μStar μ ν ξ)) ^ 2 =
          1 / 4 * dfe3Discriminant b δ μStar μ ν ξ by nlinarith [hsq], ← sub_eq_zero]
        trans -(ξ * b + (μStar - μ) * (b / δ - x 3) * x 3 - ν * x 3 - δ * x 3) / (μStar - μ)
        · rw [dfe3Discriminant_def]; field_simp [hδ.ne', hm.ne']; ring
        · rw [← hx0_sum, hc3]; simp
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hquad with hpos | hneg
      · have hx3_eq : x 3 = dfe3Noncompliant b δ μStar μ ν ξ := by
          rw [dfe3Noncompliant_of_lt hμ_lt]; linarith
        rw [hx_eq, show x 0 = dfe3Compliant b δ μStar μ ν ξ by
          linarith [dfe3Compliant_add_dfe3Noncompliant b δ μStar μ ν ξ], hx3_eq]
      · linarith [(le_abs_self _).trans_lt (abs_sub_lt_sqrt_dfe3Discriminant δ ν hb hμ_lt hξ.1)]
  · rintro rfl
    exact ⟨dfe3_mem_nonnegOrthant hb.le hδ hν hμ ⟨hξ.1.le, hξ.2⟩, rfl, rfl, rfl, rfl,
      autonomousBehavioralSIRDrift_dfe3_eq_zero hb.le hδ hν hμ hξ.1.le⟩

private lemma tendsto_dfe3_nhdsGT_zero_aux {b δ μStar μ ν : ℝ} (hμ : μ < μStar) :
    Tendsto (fun ξ ↦ (dfe3Compliant b δ μStar μ ν ξ, dfe3Noncompliant b δ μStar μ ν ξ))
      (𝓝[>] 0) (𝓝 (dfe3Compliant b δ μStar μ ν 0, dfe3Noncompliant b δ μStar μ ν 0)) := by
  have hdisc : Continuous (fun ξ ↦ dfe3Discriminant b δ μStar μ ν ξ) := by
    unfold dfe3Discriminant; fun_prop
  have hc1 : Continuous (fun ξ ↦ dfe3Compliant b δ μStar μ ν ξ) := by
    rw [show (fun ξ ↦ dfe3Compliant b δ μStar μ ν ξ) = fun ξ ↦
      1 / 2 * (b / δ + (δ + ν) / (μStar - μ) - √(dfe3Discriminant b δ μStar μ ν ξ)) from
      funext fun _ ↦ dfe3Compliant_of_lt hμ]
    exact continuous_const.mul (continuous_const.sub (Real.continuous_sqrt.comp hdisc))
  have hc2 : Continuous (fun ξ ↦ dfe3Noncompliant b δ μStar μ ν ξ) := by
    rw [show (fun ξ ↦ dfe3Noncompliant b δ μStar μ ν ξ) = fun ξ ↦
      1 / 2 * (b / δ - (δ + ν) / (μStar - μ) + √(dfe3Discriminant b δ μStar μ ν ξ)) from
      funext fun _ ↦ dfe3Noncompliant_of_lt hμ]
    exact continuous_const.mul (continuous_const.add (Real.continuous_sqrt.comp hdisc))
  exact tendsto_nhdsWithin_of_tendsto_nhds ((hc1.prodMk hc2).tendsto 0)

/-- Right-hand limit $\xi \to 0^+$ of `(dfe3Compliant, dfe3Noncompliant)` when
$b / \delta \le (\nu + \delta) / (\mu^* - \mu)$ ($\mu < \mu^*$). -/
theorem tendsto_dfe3_nhdsGT_zero_of_le {b δ μStar μ ν : ℝ}
    (hμ : μ < μStar) (hle : b / δ ≤ (ν + δ) / (μStar - μ)) :
    Tendsto (fun ξ ↦ (dfe3Compliant b δ μStar μ ν ξ, dfe3Noncompliant b δ μStar μ ν ξ))
      (𝓝[>] 0) (𝓝 (dfe1Susceptible b δ, 0)) := by
  have hdisc0 : √(dfe3Discriminant b δ μStar μ ν 0) = (ν + δ) / (μStar - μ) - b / δ := by
    rw [dfe3Discriminant_def, show (b / δ - (δ + ν) / (μStar - μ)) ^ 2 +
      4 * 0 * b / (μStar - μ) = (b / δ - (ν + δ) / (μStar - μ)) ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith)]; ring
  have hval : (dfe3Compliant b δ μStar μ ν 0, dfe3Noncompliant b δ μStar μ ν 0) =
      (dfe1Susceptible b δ, 0) := by
    rw [dfe3Compliant_of_lt hμ, dfe3Noncompliant_of_lt hμ, hdisc0, dfe1Susceptible_def]
    ext <;> dsimp <;> ring
  exact hval ▸ tendsto_dfe3_nhdsGT_zero_aux hμ

/-- Right-hand limit $\xi \to 0^+$ of `(dfe3Compliant, dfe3Noncompliant)` when
$(\nu + \delta) / (\mu^* - \mu) < b / \delta$ ($\mu < \mu^*$). -/
theorem tendsto_dfe3_nhdsGT_zero_of_gt {b δ μStar μ ν : ℝ}
    (hμ : μ < μStar) (hgt : (ν + δ) / (μStar - μ) < b / δ) :
    Tendsto (fun ξ ↦ (dfe3Compliant b δ μStar μ ν ξ, dfe3Noncompliant b δ μStar μ ν ξ))
      (𝓝[>] 0) (𝓝 (dfe2Compliant δ μStar μ ν, dfe2Noncompliant b δ μStar μ ν)) := by
  have hdisc0 : √(dfe3Discriminant b δ μStar μ ν 0) = b / δ - (ν + δ) / (μStar - μ) := by
    rw [dfe3Discriminant_def, show (b / δ - (δ + ν) / (μStar - μ)) ^ 2 +
      4 * 0 * b / (μStar - μ) = (b / δ - (ν + δ) / (μStar - μ)) ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith)]
  have hval : (dfe3Compliant b δ μStar μ ν 0, dfe3Noncompliant b δ μStar μ ν 0) =
      (dfe2Compliant δ μStar μ ν, dfe2Noncompliant b δ μStar μ ν) := by
    rw [dfe3Compliant_of_lt hμ, dfe3Noncompliant_of_lt hμ, hdisc0, dfe2Compliant_def,
      dfe2Noncompliant_def]
    ext <;> dsimp <;> ring
  exact hval ▸ tendsto_dfe3_nhdsGT_zero_aux hμ

/-- Worst-case compliant susceptible equilibrium at $\xi = 1$ and $\nu = 0$: $s_3 = 0$. -/
@[simp] theorem dfe3Compliant_worstCase {b δ μStar μ : ℝ}
    (hb : 0 ≤ b) (hδ : 0 < δ) (hμ : μ ≤ μStar) : dfe3Compliant b δ μStar μ 0 1 = 0 := by
  rcases hμ.eq_or_lt with rfl | hμ_lt
  · rw [dfe3Compliant_same]; ring
  · rw [dfe3Compliant_of_lt hμ_lt]
    have hm : 0 < μStar - μ := sub_pos.mpr hμ_lt
    rw [show dfe3Discriminant b δ μStar μ 0 1 = (b / δ + δ / (μStar - μ)) ^ 2 by
      rw [dfe3Discriminant_def]; field_simp [hδ.ne', hm.ne']; ring,
      Real.sqrt_sq (add_nonneg (div_nonneg hb hδ.le) (div_nonneg hδ.le hm.le))]; ring

/-- Worst-case noncompliant equilibrium at $\xi = 1$ and $\nu = 0$: $s_3^* = b / \delta$. -/
@[simp] theorem dfe3Noncompliant_worstCase {b δ μStar μ : ℝ}
    (hb : 0 ≤ b) (hδ : 0 < δ) (hμ : μ ≤ μStar) : dfe3Noncompliant b δ μStar μ 0 1 = b / δ := by
  linarith [dfe3Compliant_add_dfe3Noncompliant b δ μStar μ 0 1, dfe3Compliant_worstCase hb hδ hμ]

/-- Exact derivative of $\xi \mapsto s_3^*(\xi)$ for $b > 0$, $\mu < \mu^*$, and $\xi > 0$. -/
theorem hasDerivAt_dfe3Noncompliant {b μStar μ ξ : ℝ} (δ ν : ℝ)
    (hb : 0 < b) (hμ : μ < μStar) (hξ : 0 < ξ) :
    HasDerivAt (fun ξ' ↦ dfe3Noncompliant b δ μStar μ ν ξ')
      (b / ((μStar - μ) * √(dfe3Discriminant b δ μStar μ ν ξ))) ξ := by
  rw [show (fun ξ' ↦ dfe3Noncompliant b δ μStar μ ν ξ') = fun ξ' ↦
    1 / 2 * (b / δ - (δ + ν) / (μStar - μ) + √(dfe3Discriminant b δ μStar μ ν ξ')) from
    funext fun _ ↦ dfe3Noncompliant_of_lt hμ]
  have hdisc_pos : 0 < dfe3Discriminant b δ μStar μ ν ξ := dfe3Discriminant_pos δ ν hb hμ hξ
  have hd_disc : HasDerivAt (fun ξ' ↦ dfe3Discriminant b δ μStar μ ν ξ')
      (4 * b / (μStar - μ)) ξ :=
    ((((((hasDerivAt_id ξ).const_mul 4).mul_const b).div_const (μStar - μ)).const_add
      ((b / δ - (δ + ν) / (μStar - μ)) ^ 2)).congr_deriv (by ring))
  refine (((hd_disc.sqrt hdisc_pos.ne').const_add
    (b / δ - (δ + ν) / (μStar - μ))).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  have hm : μStar - μ ≠ 0 := (sub_pos.mpr hμ).ne'
  have hsq_ne : √(dfe3Discriminant b δ μStar μ ν ξ) ≠ 0 := (Real.sqrt_pos.mpr hdisc_pos).ne'
  field_simp [hm, hsq_ne]; ring

/-- Strict positivity of $\partial s_3^* / \partial \xi > 0$ for $b > 0$, $\mu < \mu^*$,
and $\xi > 0$. -/
theorem deriv_dfe3Noncompliant_pos {b μStar μ ξ : ℝ} (δ ν : ℝ)
    (hb : 0 < b) (hμ : μ < μStar) (hξ : 0 < ξ) :
    0 < b / ((μStar - μ) * √(dfe3Discriminant b δ μStar μ ν ξ)) :=
  div_pos hb (mul_pos (sub_pos.mpr hμ) (Real.sqrt_pos.mpr (dfe3Discriminant_pos δ ν hb hμ hξ)))

/-- Monotonicity of $\xi \mapsto s_3^*(\xi)$ for $b \ge 0$, $\delta > 0$, $\nu \ge 0$, and
$\mu \le \mu^*$. -/
theorem monotone_dfe3Noncompliant {b δ μStar μ ν : ℝ}
    (hb : 0 ≤ b) (hδ : 0 < δ) (hν : 0 ≤ ν) (hμ : μ ≤ μStar) :
    Monotone (fun ξ ↦ dfe3Noncompliant b δ μStar μ ν ξ) := by
  intro ξ₁ ξ₂ hξ
  rcases hμ.eq_or_lt with rfl | hμ_lt
  · simp only [dfe3Noncompliant_same]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hξ hb) (by linarith)
  · simp only [dfe3Noncompliant_of_lt hμ_lt]
    have hm : 0 < μStar - μ := sub_pos.mpr hμ_lt
    linarith [Real.sqrt_le_sqrt (show dfe3Discriminant b δ μStar μ ν ξ₁ ≤
      dfe3Discriminant b δ μStar μ ν ξ₂ by
      rw [dfe3Discriminant_def, dfe3Discriminant_def]
      linarith [div_le_div_of_nonneg_right (show 4 * ξ₁ * b ≤ 4 * ξ₂ * b by nlinarith) hm.le])]

end Papers.arxiv_2509_09075
