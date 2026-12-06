module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. V. Peskov, T. M. Lysak, "Simple
   numerical scheme for solving the impregnation equations in a porous pellet",
   arXiv:2501.18939, https://arxiv.org/abs/2501.18939. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18939.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# Constant Capillary Pressure Hydrodynamics

Exact analytical solution of the constant-capillary-pressure liquid imbibition model in a
spherical porous pellet (`arXiv:2501.18939`, Section 4), including the liquid front trajectory
$\rho_f(\tau)$, volumetric imbibition rate $Q(\tau)$, closed-form cumulative entered solute
mass $M_1(\tau)$, and numerical benchmark evaluations.

## Main declarations

- `capillaryReachTime`, `capillaryTimeOfFront`, `capillaryFrontPos`, `capillaryImbibitionRate`:
  dimensionless reach time $\tau_e = 1 / (6\sigma)$, front arrival time polynomial
  $\tau(\rho_f)$, inverse front position $\rho_f(\tau)$ on $[0, 1]$, and volumetric imbibition
  rate $Q(\tau) = \sigma (1 - \rho_f(\tau)) / \rho_f(\tau)$.
- `hasDerivAt_capillaryTimeOfFront`, `strictMonoOn_capillaryTimeOfFront`,
  `continuousOn_capillaryTimeOfFront`, `bijOn_capillaryTimeOfFront_Icc`,
  `bijOn_capillaryTimeOfFront_Ioo`: calculus, monotonicity, continuity, and bijection properties
  of the forward front-time relation on $[0, 1]$ and $(0, 1)$.
- `capillaryFrontPos_mem_Icc`, `capillaryFrontPos_mem_Ioo`,
  `capillaryTimeOfFront_capillaryFrontPos`, `capillaryFrontPos_capillaryTimeOfFront`,
  `capillaryFrontPos_zero`, `capillaryFrontPos_reachTime`, `strictMonoOn_capillaryFrontPos`,
  `continuousOn_capillaryFrontPos`, `hasDerivAt_capillaryFrontPos`: inversion, endpoint values,
  monotonicity, continuity, and derivative of $\rho_f(\tau)$.
- `imbibitionFlux_capillaryFrontPos_eq`, `isImbibitionFluxLaw_capillary`: verification that the
  constant-capillary-pressure front trajectory and imbibition rate satisfy the volumetric
  imbibition flux law.
- `intervalIntegrable_capillaryImbibitionRate`, `integral_capillaryImbibitionRate_eq`,
  `enteredSoluteMass_capillary_eq`, `enteredSoluteMass_capillary_reachTime`: integrability and
  closed-form evaluation of cumulative entered solute mass $M_1(\tau)$.
- `benchmarkReachTime_eq`, `benchmarkEnteredMass_reachTime`, `benchmarkHalfFrontTime_eq`,
  `benchmarkHalfFrontPos_eq`, `benchmarkHalfFrontRate_eq`: exact algebraic checks for the
  numerical benchmark parameters.

## Source correspondence

- `\label{plrf}` (Section 4, constant capillary pressure front-time relation and reach time
  $\tau_e = 1/(6\sigma)$): `capillaryReachTime`, `capillaryTimeOfFront`, `capillaryFrontPos`,
  `bijOn_capillaryTimeOfFront_Icc`, `bijOn_capillaryTimeOfFront_Ioo`,
  `capillaryTimeOfFront_capillaryFrontPos`, `capillaryFrontPos_capillaryTimeOfFront`.
- `\label{Q}` (Section 4, volumetric imbibition rate $Q(\tau)$): `capillaryImbibitionRate`,
  `imbibitionFlux_capillaryFrontPos_eq`, `isImbibitionFluxLaw_capillary`.
- Section 4 cumulative entered solute mass $M_1(\tau)$:
  `intervalIntegrable_capillaryImbibitionRate`, `integral_capillaryImbibitionRate_eq`,
  `enteredSoluteMass_capillary_eq`, `enteredSoluteMass_capillary_reachTime`.
- Section 4 numerical benchmark constants ($\sigma = 5$, $\tau_e = 1/30$, $u^0 = 1$, $\eta = 6$,
  $d = 0.1$, $K^- = 0.1$, $N = 1000$ grid segments, $K^+ \in \{10, 100\}$):
  `benchmarkReachTime_eq`, `benchmarkEnteredMass_reachTime`, `benchmarkHalfFrontTime_eq`,
  `benchmarkHalfFrontPos_eq`, `benchmarkHalfFrontRate_eq` (together with `exampleOneParams` and
  `exampleTwoParams` from `Defs`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_18939

/-- Dimensionless capillary reach time `1 / (6 * σ)` at which the liquid front reaches the
pellet centre `ρ = 1` under constant capillary pressure `σ`. -/
noncomputable def capillaryReachTime (σ : ℝ) : ℝ :=
  1 / (6 * σ)

@[grind =]
theorem capillaryReachTime_def (σ : ℝ) :
    capillaryReachTime σ = 1 / (6 * σ) :=
  rfl

/-- Dimensionless time required for the liquid front to reach inverted radial position `r`
under constant capillary pressure `σ`. -/
noncomputable def capillaryTimeOfFront (σ r : ℝ) : ℝ :=
  (3 * r ^ 2 - 2 * r ^ 3) / (6 * σ)

@[grind =]
theorem capillaryTimeOfFront_def (σ r : ℝ) :
    capillaryTimeOfFront σ r = (3 * r ^ 2 - 2 * r ^ 3) / (6 * σ) :=
  rfl

/-- Dimensionless liquid front position in `[0, 1]` at time `τ` under constant capillary
pressure `σ`, defined as the inverse of `capillaryTimeOfFront σ` on `[0, 1]`. -/
noncomputable def capillaryFrontPos (σ τ : ℝ) : ℝ :=
  Function.invFunOn (capillaryTimeOfFront σ) (Set.Icc 0 1) τ

@[grind =]
theorem capillaryFrontPos_def (σ τ : ℝ) :
    capillaryFrontPos σ τ = Function.invFunOn (capillaryTimeOfFront σ) (Set.Icc 0 1) τ :=
  rfl

/-- Volumetric liquid imbibition rate at dimensionless time `τ` under constant capillary
pressure `σ`. -/
noncomputable def capillaryImbibitionRate (σ τ : ℝ) : ℝ :=
  σ * (1 - capillaryFrontPos σ τ) / capillaryFrontPos σ τ

@[grind =]
theorem capillaryImbibitionRate_def (σ τ : ℝ) :
    capillaryImbibitionRate σ τ =
      σ * (1 - capillaryFrontPos σ τ) / capillaryFrontPos σ τ :=
  rfl

/-- Positivity of the capillary reach time when `0 < σ`. -/
theorem capillaryReachTime_pos (σ : ℝ) (hσ : 0 < σ) :
    0 < capillaryReachTime σ := by
  rw [capillaryReachTime_def]
  positivity

/-- At the outer pellet surface `r = 0`, the front arrival time is `0`. -/
@[simp]
theorem capillaryTimeOfFront_zero (σ : ℝ) :
    capillaryTimeOfFront σ 0 = 0 := by
  rw [capillaryTimeOfFront_def]
  ring

/-- At the pellet centre `r = 1`, the front arrival time equals `capillaryReachTime σ`. -/
@[simp]
theorem capillaryTimeOfFront_one (σ : ℝ) :
    capillaryTimeOfFront σ 1 = capillaryReachTime σ := by
  rw [capillaryTimeOfFront_def, capillaryReachTime_def]
  ring

/-- Derivative of the front arrival time function `r ↦ capillaryTimeOfFront σ r`. -/
theorem hasDerivAt_capillaryTimeOfFront (σ : ℝ) :
    ∀ r, HasDerivAt (capillaryTimeOfFront σ) (r * (1 - r) / σ) r := by
  intro r
  have h2 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (3 * (↑2 * r ^ (2 - 1))) r :=
    (hasDerivAt_pow 2 r).const_mul 3
  have h3 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 3) (2 * (↑3 * r ^ (3 - 1))) r :=
    (hasDerivAt_pow 3 r).const_mul 2
  have h_eq : (3 * (↑2 * r ^ (2 - 1)) - 2 * (↑3 * r ^ (3 - 1))) / (6 * σ) =
      r * (1 - r) / σ := by
    have h6 : (6 : ℝ) ≠ 0 := by norm_num
    calc
      (3 * (↑2 * r ^ (2 - 1)) - 2 * (↑3 * r ^ (3 - 1))) / (6 * σ)
          = (6 * (r * (1 - r))) / (6 * σ) := by norm_num; ring
      _ = r * (1 - r) / σ := mul_div_mul_left _ _ h6
  exact ((h2.sub h3).div_const (6 * σ)).congr_deriv h_eq

/-- Continuity of `capillaryTimeOfFront σ` on `[0, 1]`. -/
theorem continuousOn_capillaryTimeOfFront (σ : ℝ) :
    ContinuousOn (capillaryTimeOfFront σ) (Set.Icc 0 1) := by
  have h_eq : capillaryTimeOfFront σ = fun r : ℝ ↦ (3 * r ^ 2 - 2 * r ^ 3) / (6 * σ) :=
    funext (capillaryTimeOfFront_def σ)
  rw [h_eq]
  fun_prop

/-- Strict monotonicity of `capillaryTimeOfFront σ` on `[0, 1]` for `0 < σ`. -/
theorem strictMonoOn_capillaryTimeOfFront (σ : ℝ) (hσ : 0 < σ) :
    StrictMonoOn (capillaryTimeOfFront σ) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuousOn_capillaryTimeOfFront σ) ?_
  intro r hr
  rw [interior_Icc] at hr
  rw [(hasDerivAt_capillaryTimeOfFront σ r).deriv]
  have hr0 : 0 < r := hr.1
  have hr1 : 0 < 1 - r := sub_pos.mpr hr.2
  positivity

/-- `capillaryTimeOfFront σ` is a bijection from `[0, 1]` onto `[0, capillaryReachTime σ]`
for `0 < σ`. -/
theorem bijOn_capillaryTimeOfFront_Icc (σ : ℝ) (hσ : 0 < σ) :
    Set.BijOn (capillaryTimeOfFront σ) (Set.Icc 0 1)
      (Set.Icc 0 (capillaryReachTime σ)) := by
  have hmono := strictMonoOn_capillaryTimeOfFront σ hσ
  refine ⟨?_, hmono.injOn, ?_⟩
  · intro r hr
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    refine ⟨?_, ?_⟩
    · simpa using hmono.monotoneOn h0 hr hr.1
    · simpa using hmono.monotoneOn hr h1 hr.2
  · change Set.Icc 0 (capillaryReachTime σ) ⊆ capillaryTimeOfFront σ '' Set.Icc 0 1
    have hivt := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
      (continuousOn_capillaryTimeOfFront σ)
    simpa using hivt

/-- `capillaryTimeOfFront σ` is a bijection from `(0, 1)` onto `(0, capillaryReachTime σ)`
for `0 < σ`. -/
theorem bijOn_capillaryTimeOfFront_Ioo (σ : ℝ) (hσ : 0 < σ) :
    Set.BijOn (capillaryTimeOfFront σ) (Set.Ioo 0 1)
      (Set.Ioo 0 (capillaryReachTime σ)) := by
  have hmono := strictMonoOn_capillaryTimeOfFront σ hσ
  have hbij := bijOn_capillaryTimeOfFront_Icc σ hσ
  refine ⟨?_, hmono.injOn.mono Set.Ioo_subset_Icc_self, ?_⟩
  · intro r hr
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have hr' := Set.Ioo_subset_Icc_self hr
    refine ⟨?_, ?_⟩
    · simpa using hmono h0 hr' hr.1
    · simpa using hmono hr' h1 hr.2
  · intro τ hτ
    rcases hbij.surjOn (Set.Ioo_subset_Icc_self hτ) with ⟨r, hr, rfl⟩
    refine ⟨r, ⟨?_, ?_⟩, rfl⟩
    · refine lt_of_le_of_ne hr.1 ?_
      rintro rfl
      simp at hτ
    · refine lt_of_le_of_ne hr.2 ?_
      rintro rfl
      simp at hτ

/-- For `τ ∈ [0, capillaryReachTime σ]`, `capillaryFrontPos σ τ` lies in `[0, 1]`. -/
theorem capillaryFrontPos_mem_Icc (σ : ℝ) (hσ : 0 < σ) :
    ∀ τ ∈ Set.Icc 0 (capillaryReachTime σ), capillaryFrontPos σ τ ∈ Set.Icc 0 1 := by
  intro τ hτ
  rw [capillaryFrontPos_def]
  exact Function.invFunOn_mem ((bijOn_capillaryTimeOfFront_Icc σ hσ).surjOn hτ)

/-- Right-inverse identity `capillaryTimeOfFront σ (capillaryFrontPos σ τ) = τ` on
`[0, capillaryReachTime σ]`. -/
theorem capillaryTimeOfFront_capillaryFrontPos (σ : ℝ) (hσ : 0 < σ) :
    ∀ τ ∈ Set.Icc 0 (capillaryReachTime σ),
      capillaryTimeOfFront σ (capillaryFrontPos σ τ) = τ := by
  intro τ hτ
  rw [capillaryFrontPos_def]
  exact Function.invFunOn_eq ((bijOn_capillaryTimeOfFront_Icc σ hσ).surjOn hτ)

/-- For `τ ∈ (0, capillaryReachTime σ)`, `capillaryFrontPos σ τ` lies in `(0, 1)`. -/
theorem capillaryFrontPos_mem_Ioo (σ : ℝ) (hσ : 0 < σ) :
    ∀ τ ∈ Set.Ioo 0 (capillaryReachTime σ), capillaryFrontPos σ τ ∈ Set.Ioo 0 1 := by
  intro τ hτ
  have hτ' := Set.Ioo_subset_Icc_self hτ
  have hr := capillaryFrontPos_mem_Icc σ hσ τ hτ'
  have heq := capillaryTimeOfFront_capillaryFrontPos σ hσ τ hτ'
  refine ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩
  · intro h0
    rw [← h0, capillaryTimeOfFront_zero] at heq
    linarith [hτ.1]
  · intro h1
    rw [h1, capillaryTimeOfFront_one] at heq
    linarith [hτ.2]

/-- Left-inverse identity `capillaryFrontPos σ (capillaryTimeOfFront σ r) = r` on `[0, 1]`. -/
theorem capillaryFrontPos_capillaryTimeOfFront (σ : ℝ) (hσ : 0 < σ) :
    ∀ r ∈ Set.Icc 0 1, capillaryFrontPos σ (capillaryTimeOfFront σ r) = r := by
  intro r hr
  rw [capillaryFrontPos_def]
  exact (bijOn_capillaryTimeOfFront_Icc σ hσ).injOn.leftInvOn_invFunOn hr

/-- At initial time `τ = 0`, the liquid front starts at the outer pellet surface `ρ_f(0) = 0`. -/
@[simp]
theorem capillaryFrontPos_zero (σ : ℝ) (hσ : 0 < σ) :
    capillaryFrontPos σ 0 = 0 := by
  simpa using capillaryFrontPos_capillaryTimeOfFront σ hσ 0 (by norm_num)

/-- At the reach time `τ = capillaryReachTime σ`, the liquid front reaches `ρ_f(τ_e) = 1`. -/
@[simp]
theorem capillaryFrontPos_reachTime (σ : ℝ) (hσ : 0 < σ) :
    capillaryFrontPos σ (capillaryReachTime σ) = 1 := by
  simpa using capillaryFrontPos_capillaryTimeOfFront σ hσ 1 (by norm_num)

/-- Strict monotonicity of the liquid front position `capillaryFrontPos σ` on
`[0, capillaryReachTime σ]` for `0 < σ`. -/
theorem strictMonoOn_capillaryFrontPos (σ : ℝ) (hσ : 0 < σ) :
    StrictMonoOn (capillaryFrontPos σ) (Set.Icc 0 (capillaryReachTime σ)) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  by_contra hle
  push Not at hle
  have hmem₁ := capillaryFrontPos_mem_Icc σ hσ τ₁ hτ₁
  have hmem₂ := capillaryFrontPos_mem_Icc σ hσ τ₂ hτ₂
  have hmono := (strictMonoOn_capillaryTimeOfFront σ hσ).monotoneOn hmem₂ hmem₁ hle
  rw [capillaryTimeOfFront_capillaryFrontPos σ hσ τ₂ hτ₂,
    capillaryTimeOfFront_capillaryFrontPos σ hσ τ₁ hτ₁] at hmono
  linarith

/-- Continuity of the liquid front position `capillaryFrontPos σ` on
`[0, capillaryReachTime σ]` for `0 < σ`. -/
theorem continuousOn_capillaryFrontPos (σ : ℝ) (hσ : 0 < σ) :
    ContinuousOn (capillaryFrontPos σ) (Set.Icc 0 (capillaryReachTime σ)) := by
  rw [continuousOn_iff_isClosed]
  intro F hF
  refine ⟨capillaryTimeOfFront σ '' (F ∩ Set.Icc 0 1), ?_, ?_⟩
  · have hcomp : IsCompact (F ∩ Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.of_isClosed_subset (hF.inter isClosed_Icc) Set.inter_subset_right
    exact (hcomp.image_of_continuousOn
      ((continuousOn_capillaryTimeOfFront σ).mono Set.inter_subset_right)).isClosed
  · ext τ
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, and_congr_left_iff]
    intro hτI
    constructor
    · intro hτF
      exact ⟨capillaryFrontPos σ τ, ⟨hτF, capillaryFrontPos_mem_Icc σ hσ τ hτI⟩,
        capillaryTimeOfFront_capillaryFrontPos σ hσ τ hτI⟩
    · rintro ⟨r, ⟨hrF, hrI⟩, rfl⟩
      rwa [capillaryFrontPos_capillaryTimeOfFront σ hσ r hrI]

/-- Derivative of `capillaryFrontPos σ` on `(0, capillaryReachTime σ)` for `0 < σ`. -/
theorem hasDerivAt_capillaryFrontPos (σ : ℝ) (hσ : 0 < σ) :
    ∀ τ ∈ Set.Ioo 0 (capillaryReachTime σ),
      HasDerivAt (capillaryFrontPos σ)
        (σ / (capillaryFrontPos σ τ * (1 - capillaryFrontPos σ τ))) τ := by
  intro τ hτ
  have hopen : Set.Ioo 0 (capillaryReachTime σ) ∈ nhds τ := Ioo_mem_nhds hτ.1 hτ.2
  have hcontOn : ContinuousOn (capillaryFrontPos σ) (Set.Ioo 0 (capillaryReachTime σ)) :=
    (continuousOn_capillaryFrontPos σ hσ).mono Set.Ioo_subset_Icc_self
  have hcontAt : ContinuousAt (capillaryFrontPos σ) τ := hcontOn.continuousAt hopen
  have hr : capillaryFrontPos σ τ ∈ Set.Ioo 0 1 := capillaryFrontPos_mem_Ioo σ hσ τ hτ
  have hf : HasDerivAt (capillaryTimeOfFront σ)
      (capillaryFrontPos σ τ * (1 - capillaryFrontPos σ τ) / σ)
      (capillaryFrontPos σ τ) :=
    hasDerivAt_capillaryTimeOfFront σ (capillaryFrontPos σ τ)
  have hf' : capillaryFrontPos σ τ * (1 - capillaryFrontPos σ τ) / σ ≠ 0 := by
    have hr0 : 0 < capillaryFrontPos σ τ := hr.1
    have hr1 : 0 < 1 - capillaryFrontPos σ τ := sub_pos.mpr hr.2
    positivity
  have hfg : ∀ᶠ y in nhds τ,
      capillaryTimeOfFront σ (capillaryFrontPos σ y) = y := by
    refine Filter.eventually_of_mem hopen fun y hy ↦ ?_
    exact capillaryTimeOfFront_capillaryFrontPos σ hσ y (Set.Ioo_subset_Icc_self hy)
  have hinv := HasDerivAt.of_local_left_inverse hcontAt hf hf' hfg
  rwa [inv_div] at hinv

/-- Equivalence between `imbibitionFlux (capillaryFrontPos σ) τ` and
`capillaryImbibitionRate σ τ` on `(0, capillaryReachTime σ)` for `0 < σ`. -/
theorem imbibitionFlux_capillaryFrontPos_eq (σ : ℝ) (hσ : 0 < σ) :
    ∀ τ ∈ Set.Ioo 0 (capillaryReachTime σ),
      imbibitionFlux (capillaryFrontPos σ) τ = capillaryImbibitionRate σ τ := by
  intro τ hτ
  rw [imbibitionFlux_def, capillaryImbibitionRate_def]
  rw [(hasDerivAt_capillaryFrontPos σ hσ τ hτ).deriv]
  have hr : capillaryFrontPos σ τ ∈ Set.Ioo 0 1 := capillaryFrontPos_mem_Ioo σ hσ τ hτ
  have hr0 : capillaryFrontPos σ τ ≠ 0 := ne_of_gt hr.1
  have hr1 : 1 - capillaryFrontPos σ τ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr.2)
  field_simp

/-- The constant-capillary-pressure front trajectory `capillaryFrontPos σ` and imbibition rate
`capillaryImbibitionRate σ` satisfy `IsImbibitionFluxLaw` on `(0, capillaryReachTime σ)`. -/
theorem isImbibitionFluxLaw_capillary (σ : ℝ) (hσ : 0 < σ) :
    ∀ τ ∈ Set.Ioo 0 (capillaryReachTime σ),
      IsImbibitionFluxLaw (capillaryFrontPos σ) (capillaryImbibitionRate σ) τ := by
  intro τ hτ
  rw [isImbibitionFluxLaw_iff, ← imbibitionFlux_def]
  exact (imbibitionFlux_capillaryFrontPos_eq σ hσ τ hτ).symm

private theorem hasDerivAt_capillaryAntideriv (σ : ℝ) (hσ : 0 < σ) :
    ∀ x ∈ Set.Ioo 0 (capillaryReachTime σ),
      HasDerivAt (fun t : ℝ ↦ capillaryFrontPos σ t - capillaryFrontPos σ t ^ 2 +
        capillaryFrontPos σ t ^ 3 / 3) (capillaryImbibitionRate σ x) x := by
  intro x hx
  have hg := hasDerivAt_capillaryFrontPos σ hσ x hx
  have hpoly : HasDerivAt (fun r : ℝ ↦ r - r ^ 2 + r ^ 3 / 3)
      ((1 - capillaryFrontPos σ x) ^ 2) (capillaryFrontPos σ x) := by
    have h1 := hasDerivAt_id (capillaryFrontPos σ x)
    have h2 := hasDerivAt_pow 2 (capillaryFrontPos σ x)
    have h3 := (hasDerivAt_pow 3 (capillaryFrontPos σ x)).div_const 3
    refine ((h1.sub h2).add h3).congr_deriv ?_
    norm_num
    ring
  have hcomp := hpoly.comp x hg
  refine hcomp.congr_deriv ?_
  rw [capillaryImbibitionRate_def]
  have hr : capillaryFrontPos σ x ∈ Set.Ioo 0 1 := capillaryFrontPos_mem_Ioo σ hσ x hx
  have hr0 : capillaryFrontPos σ x ≠ 0 := ne_of_gt hr.1
  have hr1 : 1 - capillaryFrontPos σ x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr.2)
  field_simp

/-- Interval integrability of `capillaryImbibitionRate σ` over `0..τ` for
`τ ∈ [0, capillaryReachTime σ]` when `0 < σ`. -/
theorem intervalIntegrable_capillaryImbibitionRate (σ : ℝ) (hσ : 0 < σ) :
    ∀ τ ∈ Set.Icc 0 (capillaryReachTime σ),
      IntervalIntegrable (capillaryImbibitionRate σ) MeasureTheory.volume 0 τ := by
  intro τ hτ
  let F : ℝ → ℝ := fun x ↦
    capillaryFrontPos σ x - capillaryFrontPos σ x ^ 2 + capillaryFrontPos σ x ^ 3 / 3
  have hcont : ContinuousOn F (Set.uIcc 0 τ) := by
    rw [Set.uIcc_of_le hτ.1]
    have hg : ContinuousOn (capillaryFrontPos σ) (Set.Icc 0 τ) :=
      (continuousOn_capillaryFrontPos σ hσ).mono (Set.Icc_subset_Icc_right hτ.2)
    exact ((hg.sub (hg.pow 2)).add ((hg.pow 3).div_const 3))
  have hderiv : ∀ x ∈ Set.Ioo (min 0 τ) (max 0 τ),
      HasDerivAt F (capillaryImbibitionRate σ x) x := by
    rw [min_eq_left hτ.1, max_eq_right hτ.1]
    exact fun x hx ↦ hasDerivAt_capillaryAntideriv σ hσ x (Set.Ioo_subset_Ioo_right hτ.2 hx)
  have hnonneg : ∀ x ∈ Set.Ioo (min 0 τ) (max 0 τ),
      0 ≤ capillaryImbibitionRate σ x := by
    rw [min_eq_left hτ.1, max_eq_right hτ.1]
    intro x hx
    rw [capillaryImbibitionRate_def]
    have hr := capillaryFrontPos_mem_Ioo σ hσ x (Set.Ioo_subset_Ioo_right hτ.2 hx)
    have hr0 : 0 < capillaryFrontPos σ x := hr.1
    have hr1 : 0 < 1 - capillaryFrontPos σ x := sub_pos.mpr hr.2
    positivity
  exact intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont hderiv hnonneg

/-- Closed-form integral of `capillaryImbibitionRate σ` over `0..τ` for
`τ ∈ [0, capillaryReachTime σ]` when `0 < σ`. -/
theorem integral_capillaryImbibitionRate_eq (σ : ℝ) (hσ : 0 < σ) :
    ∀ τ ∈ Set.Icc 0 (capillaryReachTime σ),
      ∫ ξ in (0 : ℝ)..τ, capillaryImbibitionRate σ ξ =
        capillaryFrontPos σ τ - capillaryFrontPos σ τ ^ 2 +
          capillaryFrontPos σ τ ^ 3 / 3 := by
  intro τ hτ
  let F : ℝ → ℝ := fun x ↦
    capillaryFrontPos σ x - capillaryFrontPos σ x ^ 2 + capillaryFrontPos σ x ^ 3 / 3
  have hcont : ContinuousOn F (Set.Icc 0 τ) := by
    have hg : ContinuousOn (capillaryFrontPos σ) (Set.Icc 0 τ) :=
      (continuousOn_capillaryFrontPos σ hσ).mono (Set.Icc_subset_Icc_right hτ.2)
    exact ((hg.sub (hg.pow 2)).add ((hg.pow 3).div_const 3))
  have hderiv : ∀ x ∈ Set.Ioo 0 τ, HasDerivAt F (capillaryImbibitionRate σ x) x :=
    fun x hx ↦ hasDerivAt_capillaryAntideriv σ hσ x (Set.Ioo_subset_Ioo_right hτ.2 hx)
  have hint := intervalIntegrable_capillaryImbibitionRate σ hσ τ hτ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1 hcont hderiv hint
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    rw [capillaryFrontPos_zero σ hσ]
    ring
  rw [hftc, hF0, sub_zero]

/-- Closed-form cumulative entered solute mass up to time `τ ∈ [0, capillaryReachTime σ]`
under constant capillary pressure `σ`. -/
theorem enteredSoluteMass_capillary_eq (u0 σ : ℝ) (hσ : 0 < σ) :
    ∀ τ ∈ Set.Icc 0 (capillaryReachTime σ),
      enteredSoluteMass u0 (capillaryImbibitionRate σ) τ =
        u0 * (1 - (1 - capillaryFrontPos σ τ) ^ 3) / 3 := by
  intro τ hτ
  rw [enteredSoluteMass_def, integral_capillaryImbibitionRate_eq σ hσ τ hτ]
  ring

/-- At the capillary reach time `τ_e = capillaryReachTime σ`, the cumulative entered solute
mass equals `u0 / 3`. -/
theorem enteredSoluteMass_capillary_reachTime (u0 σ : ℝ) (hσ : 0 < σ) :
    enteredSoluteMass u0 (capillaryImbibitionRate σ) (capillaryReachTime σ) = u0 / 3 := by
  have hτ : capillaryReachTime σ ∈ Set.Icc 0 (capillaryReachTime σ) :=
    ⟨(capillaryReachTime_pos σ hσ).le, le_rfl⟩
  rw [enteredSoluteMass_capillary_eq u0 σ hσ (capillaryReachTime σ) hτ,
    capillaryFrontPos_reachTime σ hσ]
  ring

/-- Benchmark reach time for `σ = 5` equals `1 / 30`. -/
theorem benchmarkReachTime_eq :
    capillaryReachTime 5 = 1 / 30 := by
  rw [capillaryReachTime_def]
  norm_num

/-- Benchmark cumulative entered solute mass at reach time for `σ = 5` and
`exampleOneParams.u0` equals `1 / 3`. -/
theorem benchmarkEnteredMass_reachTime :
    enteredSoluteMass exampleOneParams.u0 (capillaryImbibitionRate 5) (capillaryReachTime 5) =
      1 / 3 := by
  rw [enteredSoluteMass_capillary_reachTime exampleOneParams.u0 5 (by norm_num)]
  have hu0 : exampleOneParams.u0 = 1 := rfl
  rw [hu0]

/-- Benchmark arrival time of the half-radius front `ρ_f = 1 / 2` for `σ = 5` equals `1 / 60`. -/
theorem benchmarkHalfFrontTime_eq :
    capillaryTimeOfFront 5 (1 / 2) = 1 / 60 := by
  rw [capillaryTimeOfFront_def]
  norm_num

/-- Benchmark liquid front position at `τ = 1 / 60` for `σ = 5` equals `1 / 2`. -/
theorem benchmarkHalfFrontPos_eq :
    capillaryFrontPos 5 (1 / 60) = 1 / 2 := by
  rw [← benchmarkHalfFrontTime_eq]
  exact capillaryFrontPos_capillaryTimeOfFront 5 (by norm_num) (1 / 2) (by norm_num)

/-- Benchmark volumetric imbibition rate at `τ = 1 / 60` for `σ = 5` equals `5`. -/
theorem benchmarkHalfFrontRate_eq :
    capillaryImbibitionRate 5 (1 / 60) = 5 := by
  rw [capillaryImbibitionRate_def, benchmarkHalfFrontPos_eq]
  norm_num

end Papers.arxiv_2501_18939

end
