module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Garcia, Nicole LoGiudice, Robert
   Parker, Russell Bent, "Transient Stability-Constrained OPF: Neural Network Surrogate Models
   and Pricing Stability", arXiv:2502.01844 (v1), https://arxiv.org/abs/2502.01844v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import PaperLib.Optimization.Benders.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Problem Formulation for Transient Stability-Constrained OPF (`arXiv:2502.01844`, Section II-A & V)

Formalizes the mathematical optimization models and physical network constraints of Garcia,
LoGiudice, Parker, and Bent (`arXiv:2502.01844`, Section II-A and Section V):

1. **Generator constraint sets and droop reserve bounds**: `GeneratorUnit`, non-convex exact
   feasible set `GeneratorUnit.genFeasibleSet` with non-smooth reserve equality
   `h_j = min h̄_j (ḡ_j - g_j)`, convex polyhedral relaxation `GeneratorUnit.genRelaxedSet`,
   reserve-free set `GeneratorUnit.genReserveFreeSet`, non-convexity across the kink, and the
   droop-control maximum reserve formula `maxDroopReserve`.
2. **Network incidence and polar AC transmission constraints**: bus-generator incidence
   `busIncidenceMatrix`, zonal reserve aggregation `zoneIncidenceMatrix` and
   `systemZoneMatrix`, polar-coordinate AC power flow equations `polarAcRealInjection`,
   `polarAcReactiveInjection`, `polarAcTransmissionSet`, smoothness, and two-bus non-convexity.
3. **TSC-OPF, AC-OPF, and generator profit maximization**: `TscOpfProblem`,
   `TscOpfProblem.IsAcOpfFeasible`, `TscOpfProblem.IsTscOpfFeasible`, threshold-parameter
   monotonicity of feasible sets and infimal dispatch costs, `GeneratorPrices`,
   `IsProfitMaxOptimal`, `IsRelaxedProfitMaxOptimal`, and proportional load scaling `scaleLoad`.

## Main declarations

- `Papers.arxiv_2502_01844.GeneratorUnit`,
  `Papers.arxiv_2502_01844.GeneratorUnit.genFeasibleSet`,
  `Papers.arxiv_2502_01844.GeneratorUnit.genRelaxedSet`,
  `Papers.arxiv_2502_01844.GeneratorUnit.genReserveFreeSet`,
  `Papers.arxiv_2502_01844.convex_genRelaxedSet`,
  `Papers.arxiv_2502_01844.not_convex_genFeasibleSet`,
  `Papers.arxiv_2502_01844.maxDroopReserve`.
- `Papers.arxiv_2502_01844.busIncidenceMatrix`,
  `Papers.arxiv_2502_01844.IsGeneratorBusMatrix`,
  `Papers.arxiv_2502_01844.zoneIncidenceMatrix`,
  `Papers.arxiv_2502_01844.IsZoneMatrix`,
  `Papers.arxiv_2502_01844.systemZoneMatrix`,
  `Papers.arxiv_2502_01844.PolarAcBranch`,
  `Papers.arxiv_2502_01844.PolarAcGrid`,
  `Papers.arxiv_2502_01844.polarAcRealInjection`,
  `Papers.arxiv_2502_01844.polarAcReactiveInjection`,
  `Papers.arxiv_2502_01844.polarAcBranchFromReal`,
  `Papers.arxiv_2502_01844.polarAcBranchFromReactive`,
  `Papers.arxiv_2502_01844.polarAcBranchToReal`,
  `Papers.arxiv_2502_01844.polarAcBranchToReactive`,
  `Papers.arxiv_2502_01844.polarAcTransmissionSet`,
  `Papers.arxiv_2502_01844.contDiff_polarAcRealInjection`,
  `Papers.arxiv_2502_01844.contDiff_polarAcReactiveInjection`,
  `Papers.arxiv_2502_01844.not_convex_polarAcTransmissionSet_twoBus`.
- `Papers.arxiv_2502_01844.TscOpfProblem`,
  `Papers.arxiv_2502_01844.TscOpfProblem.IsAcOpfFeasible`,
  `Papers.arxiv_2502_01844.TscOpfProblem.IsAcOpfOptimal`,
  `Papers.arxiv_2502_01844.TscOpfProblem.IsTscOpfFeasible`,
  `Papers.arxiv_2502_01844.TscOpfProblem.totalCost`,
  `Papers.arxiv_2502_01844.tscOpfFeasibleSet_subset_acOpfFeasibleSet`,
  `Papers.arxiv_2502_01844.tscOpfFeasibleSet_antitone_threshold`,
  `Papers.arxiv_2502_01844.sInf_acOpfCost_le_tscOpfCost`,
  `Papers.arxiv_2502_01844.sInf_tscOpfCost_mono_threshold`,
  `Papers.arxiv_2502_01844.GeneratorPrices`,
  `Papers.arxiv_2502_01844.generatorProfit`,
  `Papers.arxiv_2502_01844.IsProfitMaxOptimal`,
  `Papers.arxiv_2502_01844.IsRelaxedProfitMaxOptimal`,
  `Papers.arxiv_2502_01844.isProfitMaxOptimal_of_relaxed`,
  `Papers.arxiv_2502_01844.scaleLoad`.

## Source correspondence

- `Main.tex` (`arXiv:2502.01844`):
  - Section II-A: generator sets, polar AC transmission constraints, TSC-OPF, AC-OPF,
    and profit maximization.
  - Section V-B and Section V-D1:
    maximum droop reserve formula `maxDroopReserve` and proportional load scaling `scaleLoad`.
  - Section VI-B1 & VI-B3: threshold monotonicity of feasible sets and optimal dispatch cost.

## Formalization Notes

None.
-/

public section

open Matrix

namespace Papers.arxiv_2502_01844

/-! ### 1. Generator Feasible Sets and Droop Reserve Formula -/

/-- Operating limits and generation cost function for a single generator unit: real-power bounds
`[gMin, gMax]`, reactive-power bounds `[rMin, rMax]`, maximum reserve capability `hMax`, and
generation cost `cost g r`. -/
@[ext]
structure GeneratorUnit where
  /-- Minimum real-power generation `g̲_j`. -/
  gMin : ℝ
  /-- Maximum real-power generation `ḡ_j`. -/
  gMax : ℝ
  /-- Minimum reactive-power generation `r̲_j`. -/
  rMin : ℝ
  /-- Maximum reactive-power generation `r̄_j`. -/
  rMax : ℝ
  /-- Maximum reserve capability `h̄_j`. -/
  hMax : ℝ
  /-- Generation cost function `C_j(g_j, r_j)`. -/
  cost : ℝ → ℝ → ℝ

namespace GeneratorUnit

/-- Exact generator feasible set `\mathcal{X}_j` in `ℝ × ℝ × ℝ`, enforcing box bounds on real
and reactive generation, nonnegativity of reserve, and the non-smooth reserve equality
`h_j = min h̄_j (ḡ_j - g_j)`. -/
def genFeasibleSet (unit : GeneratorUnit) : Set (ℝ × ℝ × ℝ) :=
  {x : ℝ × ℝ × ℝ |
    unit.gMin ≤ x.1 ∧ x.1 ≤ unit.gMax ∧
    unit.rMin ≤ x.2.1 ∧ x.2.1 ≤ unit.rMax ∧
    0 ≤ x.2.2 ∧
    x.2.2 = min unit.hMax (unit.gMax - x.1)}

/-- Definitional unfolding of `GeneratorUnit.genFeasibleSet`. -/
theorem genFeasibleSet_def (unit : GeneratorUnit) :
    unit.genFeasibleSet =
      {x : ℝ × ℝ × ℝ |
        unit.gMin ≤ x.1 ∧ x.1 ≤ unit.gMax ∧
        unit.rMin ≤ x.2.1 ∧ x.2.1 ≤ unit.rMax ∧
        0 ≤ x.2.2 ∧
        x.2.2 = min unit.hMax (unit.gMax - x.1)}  := by rfl

@[grind =]
theorem mem_genFeasibleSet_iff (unit : GeneratorUnit) (x : ℝ × ℝ × ℝ) :
    x ∈ unit.genFeasibleSet ↔
      unit.gMin ≤ x.1 ∧ x.1 ≤ unit.gMax ∧
      unit.rMin ≤ x.2.1 ∧ x.2.1 ≤ unit.rMax ∧
      0 ≤ x.2.2 ∧
      x.2.2 = min unit.hMax (unit.gMax - x.1) := by rfl

/-- Convex relaxed generator feasible set obtained by replacing the reserve equality
`h_j = min h̄_j (ḡ_j - g_j)` with the inequality `h_j ≤ min h̄_j (ḡ_j - g_j)`. -/
def genRelaxedSet (unit : GeneratorUnit) : Set (ℝ × ℝ × ℝ) :=
  {x : ℝ × ℝ × ℝ |
    unit.gMin ≤ x.1 ∧ x.1 ≤ unit.gMax ∧
    unit.rMin ≤ x.2.1 ∧ x.2.1 ≤ unit.rMax ∧
    0 ≤ x.2.2 ∧
    x.2.2 ≤ min unit.hMax (unit.gMax - x.1)}

/-- Definitional unfolding of `GeneratorUnit.genRelaxedSet`. -/
theorem genRelaxedSet_def (unit : GeneratorUnit) :
    unit.genRelaxedSet =
      {x : ℝ × ℝ × ℝ |
        unit.gMin ≤ x.1 ∧ x.1 ≤ unit.gMax ∧
        unit.rMin ≤ x.2.1 ∧ x.2.1 ≤ unit.rMax ∧
        0 ≤ x.2.2 ∧
        x.2.2 ≤ min unit.hMax (unit.gMax - x.1)}  := by rfl

@[grind =]
theorem mem_genRelaxedSet_iff (unit : GeneratorUnit) (x : ℝ × ℝ × ℝ) :
    x ∈ unit.genRelaxedSet ↔
      unit.gMin ≤ x.1 ∧ x.1 ≤ unit.gMax ∧
      unit.rMin ≤ x.2.1 ∧ x.2.1 ≤ unit.rMax ∧
      0 ≤ x.2.2 ∧
      x.2.2 ≤ min unit.hMax (unit.gMax - x.1) := by rfl

/-- Reserve-free generator feasible set obtained when reserve is omitted as a stability input and
the non-smooth reserve equality constraint is removed. -/
def genReserveFreeSet (unit : GeneratorUnit) : Set (ℝ × ℝ × ℝ) :=
  {x : ℝ × ℝ × ℝ |
    unit.gMin ≤ x.1 ∧ x.1 ≤ unit.gMax ∧
    unit.rMin ≤ x.2.1 ∧ x.2.1 ≤ unit.rMax ∧
    0 ≤ x.2.2}

/-- Definitional unfolding of `GeneratorUnit.genReserveFreeSet`. -/
theorem genReserveFreeSet_def (unit : GeneratorUnit) :
    unit.genReserveFreeSet =
      {x : ℝ × ℝ × ℝ |
        unit.gMin ≤ x.1 ∧ x.1 ≤ unit.gMax ∧
        unit.rMin ≤ x.2.1 ∧ x.2.1 ≤ unit.rMax ∧
        0 ≤ x.2.2}  := by rfl

@[grind =]
theorem mem_genReserveFreeSet_iff (unit : GeneratorUnit) (x : ℝ × ℝ × ℝ) :
    x ∈ unit.genReserveFreeSet ↔
      unit.gMin ≤ x.1 ∧ x.1 ≤ unit.gMax ∧
      unit.rMin ≤ x.2.1 ∧ x.2.1 ≤ unit.rMax ∧
      0 ≤ x.2.2 := by rfl

/-- Every exact generator dispatch belongs to the convex relaxed generator set. -/
theorem genFeasibleSet_subset_genRelaxedSet (unit : GeneratorUnit) :
    unit.genFeasibleSet ⊆ unit.genRelaxedSet := by
  intro x hx
  rw [mem_genFeasibleSet_iff] at hx
  rw [mem_genRelaxedSet_iff]
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.le⟩

/-- Every relaxed generator dispatch belongs to the reserve-free generator set. -/
theorem genRelaxedSet_subset_genReserveFreeSet (unit : GeneratorUnit) :
    unit.genRelaxedSet ⊆ unit.genReserveFreeSet := by
  intro x hx
  rw [mem_genRelaxedSet_iff] at hx
  rw [mem_genReserveFreeSet_iff]
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1⟩

/-- Polyhedral linear-inequality characterization of `GeneratorUnit.genRelaxedSet`. -/
theorem mem_genRelaxedSet_iff_linear (unit : GeneratorUnit) (x : ℝ × ℝ × ℝ) :
    x ∈ unit.genRelaxedSet ↔
      unit.gMin ≤ x.1 ∧ x.1 ≤ unit.gMax ∧
      unit.rMin ≤ x.2.1 ∧ x.2.1 ≤ unit.rMax ∧
      0 ≤ x.2.2 ∧ x.2.2 ≤ unit.hMax ∧ x.2.2 ≤ unit.gMax - x.1 := by
  simp only [mem_genRelaxedSet_iff unit, le_min_iff]

/-- Nonemptiness of `GeneratorUnit.genFeasibleSet` under consistent box limits and nonnegative
reserve limit, witnessed at maximum real output and zero reserve. -/
theorem nonempty_genFeasibleSet (unit : GeneratorUnit)
    (hg : unit.gMin ≤ unit.gMax) (hr : unit.rMin ≤ unit.rMax) (hh : 0 ≤ unit.hMax) :
    unit.genFeasibleSet.Nonempty := by
  refine ⟨(unit.gMax, unit.rMin, 0), ?_⟩
  rw [mem_genFeasibleSet_iff]
  refine ⟨hg, le_rfl, le_rfl, hr, le_rfl, ?_⟩
  rw [sub_self, min_eq_right hh]

end GeneratorUnit

/-- Convexity of the relaxed generator feasible set `unit.genRelaxedSet`. -/
theorem convex_genRelaxedSet (unit : GeneratorUnit) : Convex ℝ unit.genRelaxedSet := by
  rintro ⟨g₁, r₁, h₁⟩ hx ⟨g₂, r₂, h₂⟩ hy a b ha hb hab
  rw [GeneratorUnit.mem_genRelaxedSet_iff_linear] at hx hy ⊢
  dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx hy ⊢
  have hcomb : ∀ c x y : ℝ, x ≤ c → y ≤ c → a * x + b * y ≤ c := fun c x y hx' hy' ↦ by
    calc a * x + b * y ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
      _ = c := by rw [← add_mul, hab, one_mul]
  have hcombL : ∀ c x y : ℝ, c ≤ x → c ≤ y → c ≤ a * x + b * y := fun c x y hx' hy' ↦ by
    calc c = a * c + b * c := by rw [← add_mul, hab, one_mul]
      _ ≤ a * x + b * y :=
        add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
  refine ⟨hcombL _ _ _ hx.1 hy.1, hcomb _ _ _ hx.2.1 hy.2.1,
    hcombL _ _ _ hx.2.2.1 hy.2.2.1, hcomb _ _ _ hx.2.2.2.1 hy.2.2.2.1,
    hcombL _ _ _ hx.2.2.2.2.1 hy.2.2.2.2.1,
    hcomb _ _ _ hx.2.2.2.2.2.1 hy.2.2.2.2.2.1, ?_⟩
  have hgh : a * (h₁ + g₁) + b * (h₂ + g₂) ≤ unit.gMax :=
    hcomb _ _ _ (by linarith [hx.2.2.2.2.2.2]) (by linarith [hy.2.2.2.2.2.2])
  linarith

/-- Convexity of the reserve-free generator feasible set `unit.genReserveFreeSet`. -/
theorem convex_genReserveFreeSet (unit : GeneratorUnit) : Convex ℝ unit.genReserveFreeSet := by
  rintro ⟨g₁, r₁, h₁⟩ hx ⟨g₂, r₂, h₂⟩ hy a b ha hb hab
  rw [GeneratorUnit.mem_genReserveFreeSet_iff] at hx hy ⊢
  dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx hy ⊢
  have hcomb : ∀ c x y : ℝ, x ≤ c → y ≤ c → a * x + b * y ≤ c := fun c x y hx' hy' ↦ by
    calc a * x + b * y ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
      _ = c := by rw [← add_mul, hab, one_mul]
  have hcombL : ∀ c x y : ℝ, c ≤ x → c ≤ y → c ≤ a * x + b * y := fun c x y hx' hy' ↦ by
    calc c = a * c + b * c := by rw [← add_mul, hab, one_mul]
      _ ≤ a * x + b * y :=
        add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
  exact ⟨hcombL _ _ _ hx.1 hy.1, hcomb _ _ _ hx.2.1 hy.2.1,
    hcombL _ _ _ hx.2.2.1 hy.2.2.1, hcomb _ _ _ hx.2.2.2.1 hy.2.2.2.1,
    hcombL _ _ _ hx.2.2.2.2 hy.2.2.2.2⟩

/-- Non-convexity of the exact generator feasible set `unit.genFeasibleSet` whenever the kink
`ḡ_j - h̄_j` lies strictly above `g̲_j` and `0 < h̄_j`. -/
theorem not_convex_genFeasibleSet (unit : GeneratorUnit)
    (hkink : unit.gMin < unit.gMax - unit.hMax) (hh : 0 < unit.hMax)
    (hr : unit.rMin ≤ unit.rMax) : ¬ Convex ℝ unit.genFeasibleSet := by
  intro hconv
  let x₁ : ℝ × ℝ × ℝ := (unit.gMin, unit.rMin, unit.hMax)
  let x₂ : ℝ × ℝ × ℝ := (unit.gMax, unit.rMin, 0)
  have hx₁ : x₁ ∈ unit.genFeasibleSet := by
    rw [GeneratorUnit.mem_genFeasibleSet_iff]
    refine ⟨le_rfl, by linarith, le_rfl, hr, hh.le, ?_⟩
    exact (min_eq_left (by linarith)).symm
  have hx₂ : x₂ ∈ unit.genFeasibleSet := by
    rw [GeneratorUnit.mem_genFeasibleSet_iff]
    refine ⟨by linarith, le_rfl, le_rfl, hr, le_rfl, ?_⟩
    rw [sub_self, min_eq_right hh.le]
  have hmid := hconv hx₁ hx₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [GeneratorUnit.mem_genFeasibleSet_iff] at hmid
  have heq := hmid.2.2.2.2.2
  simp only [x₁, x₂, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at heq
  have hlt1 : (1 / 2 : ℝ) * unit.hMax + (1 / 2 : ℝ) * 0 < unit.hMax := by linarith
  have hlt2 : (1 / 2 : ℝ) * unit.hMax + (1 / 2 : ℝ) * 0 <
      unit.gMax - ((1 / 2 : ℝ) * unit.gMin + (1 / 2 : ℝ) * unit.gMax) := by linarith
  have hlt_min : (1 / 2 : ℝ) * unit.hMax + (1 / 2 : ℝ) * 0 <
      min unit.hMax (unit.gMax - ((1 / 2 : ℝ) * unit.gMin + (1 / 2 : ℝ) * unit.gMax)) :=
    lt_min hlt1 hlt2
  linarith

/-- Maximum droop reserve capability `h̄_j = ḡ_j (ω_0 - ω_min) / (ν_j ω_0)` for generator `j`
with maximum real output `gMax`, nominal frequency `ω₀`, minimum frequency threshold `ωMin`, and
droop constant `ν`. -/
noncomputable def maxDroopReserve (gMax ω₀ ωMin ν : ℝ) : ℝ :=
  gMax * (ω₀ - ωMin) / (ν * ω₀)

/-- Definitional unfolding of `maxDroopReserve`. -/
theorem maxDroopReserve_def (gMax ω₀ ωMin ν : ℝ) :
    maxDroopReserve gMax ω₀ ωMin ν = gMax * (ω₀ - ωMin) / (ν * ω₀)  := by rfl

@[simp, grind =]
theorem maxDroopReserve_apply (gMax ω₀ ωMin ν : ℝ) :
    maxDroopReserve gMax ω₀ ωMin ν = gMax * (ω₀ - ωMin) / (ν * ω₀)  := by rfl

/-- Nonnegativity of `maxDroopReserve` under physical parameter signs. -/
theorem maxDroopReserve_nonneg {gMax ω₀ ωMin ν : ℝ}
    (hg : 0 ≤ gMax) (hω : ωMin ≤ ω₀) (hν : 0 < ν) (hω₀ : 0 < ω₀) :
    0 ≤ maxDroopReserve gMax ω₀ ωMin ν := by
  rw [maxDroopReserve_apply]
  have hnum : 0 ≤ gMax * (ω₀ - ωMin) := mul_nonneg hg (sub_nonneg.mpr hω)
  have hden : 0 ≤ ν * ω₀ := mul_nonneg hν.le hω₀.le
  exact div_nonneg hnum hden

/-- Monotonicity of `maxDroopReserve` in generator maximum output `gMax`. -/
theorem maxDroopReserve_mono_gMax {g₁ g₂ ω₀ ωMin ν : ℝ}
    (hg : g₁ ≤ g₂) (hω : ωMin ≤ ω₀) (hν : 0 < ν) (hω₀ : 0 < ω₀) :
    maxDroopReserve g₁ ω₀ ωMin ν ≤ maxDroopReserve g₂ ω₀ ωMin ν := by
  simp only [maxDroopReserve_apply]
  have hden : 0 < ν * ω₀ := mul_pos hν hω₀
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hω)) hden.le

/-- Antitonicity of `maxDroopReserve` in minimum frequency threshold `ωMin`. -/
theorem maxDroopReserve_antitone_ωMin {gMax ω₀ ω₁ ω₂ ν : ℝ}
    (hg : 0 ≤ gMax) (hω : ω₁ ≤ ω₂) (hν : 0 < ν) (hω₀ : 0 < ω₀) :
    maxDroopReserve gMax ω₀ ω₂ ν ≤ maxDroopReserve gMax ω₀ ω₁ ν := by
  simp only [maxDroopReserve_apply]
  have hden : 0 < ν * ω₀ := mul_pos hν hω₀
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hω ω₀) hg) hden.le

/-- Antitonicity of `maxDroopReserve` in positive droop constant `ν`. -/
theorem maxDroopReserve_antitone_ν {gMax ω₀ ωMin ν₁ ν₂ : ℝ}
    (hg : 0 ≤ gMax) (hω : ωMin ≤ ω₀) (hν₁ : 0 < ν₁) (hν : ν₁ ≤ ν₂) (hω₀ : 0 < ω₀) :
    maxDroopReserve gMax ω₀ ωMin ν₂ ≤ maxDroopReserve gMax ω₀ ωMin ν₁ := by
  simp only [maxDroopReserve_apply]
  have hnum : 0 ≤ gMax * (ω₀ - ωMin) := mul_nonneg hg (sub_nonneg.mpr hω)
  have hden₁ : 0 < ν₁ * ω₀ := mul_pos hν₁ hω₀
  have hden_le : ν₁ * ω₀ ≤ ν₂ * ω₀ := mul_le_mul_of_nonneg_right hν hω₀.le
  exact div_le_div_of_nonneg_left hnum hden₁ hden_le

/-! ### 2. Network Incidence Matrices and Polar AC Transmission Constraints -/

/-- Canonical generator-to-bus incidence matrix `M ∈ ℝ^{n × m}` with `M_{ij} = 1` when
generator `j` is located at bus `i` and `0` otherwise. -/
def busIncidenceMatrix {n m : ℕ} (busOf : Fin m → Fin n) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i = busOf j then 1 else 0

/-- Definitional unfolding of `busIncidenceMatrix`. -/
theorem busIncidenceMatrix_def {n m : ℕ} (busOf : Fin m → Fin n) :
    busIncidenceMatrix busOf = Matrix.of fun i j ↦ if i = busOf j then 1 else 0  := by rfl

@[simp, grind =]
theorem busIncidenceMatrix_apply {n m : ℕ} (busOf : Fin m → Fin n) (i : Fin n) (j : Fin m) :
    busIncidenceMatrix busOf i j = if i = busOf j then 1 else 0  := by rfl

/-- Predicate asserting that `M ∈ ℝ^{n × m}` is the generator-to-bus incidence matrix associated
with generator bus assignment `busOf : Fin m → Fin n`. -/
def IsGeneratorBusMatrix {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (busOf : Fin m → Fin n) : Prop :=
  ∀ i j, M i j = if i = busOf j then 1 else 0

/-- Definitional unfolding of `IsGeneratorBusMatrix`. -/
theorem isGeneratorBusMatrix_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (busOf : Fin m → Fin n) :
    IsGeneratorBusMatrix M busOf = ∀ i j, M i j = if i = busOf j then 1 else 0 := by rfl

@[grind =]
theorem isGeneratorBusMatrix_iff {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (busOf : Fin m → Fin n) :
    IsGeneratorBusMatrix M busOf ↔ ∀ i j, M i j = if i = busOf j then 1 else 0 := Iff.rfl

theorem isGeneratorBusMatrix_busIncidenceMatrix {n m : ℕ} (busOf : Fin m → Fin n) :
    IsGeneratorBusMatrix (busIncidenceMatrix busOf) busOf := by
  intro i j
  rw [busIncidenceMatrix_apply]

/-- For a generator-to-bus incidence matrix `M`, `(Mᵀ *ᵥ lam) j` equals `lam (busOf j)`. -/
theorem IsGeneratorBusMatrix.transpose_mulVec_apply {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℝ}
    {busOf : Fin m → Fin n} (hM : IsGeneratorBusMatrix M busOf) (lam : Fin n → ℝ) (j : Fin m) :
    (Mᵀ *ᵥ lam) j = lam (busOf j) := by
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
  have hterm : ∀ i : Fin n, M i j * lam i = if i = busOf j then lam i else 0 := fun i ↦ by
    rw [hM i j]
    split_ifs <;> simp
  simp [hterm]

/-- Canonical zone-to-generator incidence matrix `Z ∈ ℝ^{z × m}` with `Z_{kj} = 1` when
generator `j` belongs to zone `k` and `0` otherwise. -/
def zoneIncidenceMatrix {z m : ℕ} (zoneOfGen : Fin m → Fin z) : Matrix (Fin z) (Fin m) ℝ :=
  Matrix.of fun k j ↦ if k = zoneOfGen j then 1 else 0

/-- Definitional unfolding of `zoneIncidenceMatrix`. -/
theorem zoneIncidenceMatrix_def {z m : ℕ} (zoneOfGen : Fin m → Fin z) :
    zoneIncidenceMatrix zoneOfGen = Matrix.of fun k j ↦ if k = zoneOfGen j then 1 else 0 := by rfl

@[simp, grind =]
theorem zoneIncidenceMatrix_apply {z m : ℕ} (zoneOfGen : Fin m → Fin z)
    (k : Fin z) (j : Fin m) :
    zoneIncidenceMatrix zoneOfGen k j = if k = zoneOfGen j then 1 else 0 := by rfl

/-- Predicate asserting that `Z ∈ ℝ^{z × m}` is the `0`-`1` zonal aggregation matrix associated
with generator-to-zone assignment `zoneOfGen : Fin m → Fin z`. -/
def IsZoneMatrix {z m : ℕ} (Z : Matrix (Fin z) (Fin m) ℝ)
    (zoneOfGen : Fin m → Fin z) : Prop :=
  ∀ k j, Z k j = if k = zoneOfGen j then 1 else 0

/-- Definitional unfolding of `IsZoneMatrix`. -/
theorem isZoneMatrix_def {z m : ℕ} (Z : Matrix (Fin z) (Fin m) ℝ)
    (zoneOfGen : Fin m → Fin z) :
    IsZoneMatrix Z zoneOfGen = ∀ k j, Z k j = if k = zoneOfGen j then 1 else 0 := by rfl

@[grind =]
theorem isZoneMatrix_iff {z m : ℕ} (Z : Matrix (Fin z) (Fin m) ℝ)
    (zoneOfGen : Fin m → Fin z) :
    IsZoneMatrix Z zoneOfGen ↔ ∀ k j, Z k j = if k = zoneOfGen j then 1 else 0 := Iff.rfl

theorem isZoneMatrix_zoneIncidenceMatrix {z m : ℕ} (zoneOfGen : Fin m → Fin z) :
    IsZoneMatrix (zoneIncidenceMatrix zoneOfGen) zoneOfGen := by
  intro k j
  rw [zoneIncidenceMatrix_apply]

/-- Updating generator `j`'s reserve `h j` to `t` shifts only coordinate `zoneOfGen j` of `Z *ᵥ h`
by `t - h j`. -/
theorem IsZoneMatrix.mulVec_update {z m : ℕ} {Z : Matrix (Fin z) (Fin m) ℝ}
    {zoneOfGen : Fin m → Fin z} (hZ : IsZoneMatrix Z zoneOfGen)
    (h : Fin m → ℝ) (j : Fin m) (t : ℝ) :
    Z *ᵥ Function.update h j t =
      Function.update (Z *ᵥ h) (zoneOfGen j) ((Z *ᵥ h) (zoneOfGen j) + (t - h j)) := by
  ext k
  simp only [Matrix.mulVec, dotProduct]
  by_cases hk : k = zoneOfGen j
  · subst hk
    rw [Function.update_self, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hZjj : Z (zoneOfGen j) j = 1 := by simp [hZ (zoneOfGen j) j]
    have hrest : ∑ x ∈ Finset.univ.erase j, Z (zoneOfGen j) x * Function.update h j t x =
        ∑ x ∈ Finset.univ.erase j, Z (zoneOfGen j) x * h x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [Function.update_self, hZjj, one_mul, one_mul, hrest]
    ring
  · rw [Function.update_of_ne hk]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x = j
    · subst hx
      have hZkx : Z k x = 0 := by simp [hZ k x, hk]
      simp [hZkx]
    · rw [Function.update_of_ne hx]

/-- Single-zone total system reserve matrix `1ᵀ ∈ ℝ^{1 × m}` used in Input D (`(p, 1ᵀ h)`). -/
def systemZoneMatrix (m : ℕ) : Matrix (Fin 1) (Fin m) ℝ :=
  zoneIncidenceMatrix (fun _ : Fin m ↦ (0 : Fin 1))

/-- Definitional unfolding of `systemZoneMatrix`. -/
theorem systemZoneMatrix_def (m : ℕ) :
    systemZoneMatrix m = zoneIncidenceMatrix (fun _ : Fin m ↦ (0 : Fin 1))  := by rfl

@[simp, grind =]
theorem systemZoneMatrix_apply (m : ℕ) (k : Fin 1) (j : Fin m) :
    systemZoneMatrix m k j = 1 := by
  fin_cases k
  rw [systemZoneMatrix_def, zoneIncidenceMatrix_apply]
  simp

theorem isZoneMatrix_systemZoneMatrix (m : ℕ) :
    IsZoneMatrix (systemZoneMatrix m) (fun _ : Fin m ↦ (0 : Fin 1)) :=
  isZoneMatrix_zoneIncidenceMatrix _

@[simp]
theorem systemZoneMatrix_mulVec (m : ℕ) (h : Fin m → ℝ) :
    (systemZoneMatrix m *ᵥ h) 0 = ∑ j : Fin m, h j := by
  simp [Matrix.mulVec, dotProduct]

/-- Polar AC transmission branch with pi-model/transformer admittance parameters, apparent-power
thermal rating `sMax`, and voltage angle-difference bounds `[dThetaMin, dThetaMax]`
(`arXiv:2502.01844`, Section II-A, citing Cain–O'Neill–Castillo 2012). -/
@[ext]
structure PolarAcBranch (n : ℕ) where
  /-- Sending ("from") bus index. -/
  fromBus : Fin n
  /-- Receiving ("to") bus index. -/
  toBus : Fin n
  /-- Sending-end self conductance `g_ff`. -/
  gFromFrom : ℝ
  /-- Sending-end self susceptance `b_ff`. -/
  bFromFrom : ℝ
  /-- Sending-end mutual conductance `g_ft`. -/
  gFromTo : ℝ
  /-- Sending-end mutual susceptance `b_ft`. -/
  bFromTo : ℝ
  /-- Receiving-end mutual conductance `g_tf`. -/
  gToFrom : ℝ
  /-- Receiving-end mutual susceptance `b_tf`. -/
  bToFrom : ℝ
  /-- Receiving-end self conductance `g_tt`. -/
  gToTo : ℝ
  /-- Receiving-end self susceptance `b_tt`. -/
  bToTo : ℝ
  /-- Apparent-power thermal rating `s̄_e` (enforced via `p^2 + q^2 ≤ s̄_e^2`). -/
  sMax : ℝ
  /-- Minimum voltage angle difference `Δθ̲_e ≤ θ_from - θ_to`. -/
  dThetaMin : ℝ
  /-- Maximum voltage angle difference `θ_from - θ_to ≤ Δθ̄_e`. -/
  dThetaMax : ℝ

/-- Sending-end real-power flow `p^f_e(v, θ)` on a polar AC branch `br`. -/
noncomputable def polarAcBranchFromReal {n : ℕ} (br : PolarAcBranch n)
    (v θ : Fin n → ℝ) : ℝ :=
  br.gFromFrom * v br.fromBus ^ 2 +
    v br.fromBus * v br.toBus *
      (br.gFromTo * Real.cos (θ br.fromBus - θ br.toBus) +
       br.bFromTo * Real.sin (θ br.fromBus - θ br.toBus))

/-- Definitional unfolding of `polarAcBranchFromReal`. -/
theorem polarAcBranchFromReal_def {n : ℕ} (br : PolarAcBranch n) :
    polarAcBranchFromReal br = fun v θ ↦
      br.gFromFrom * v br.fromBus ^ 2 +
        v br.fromBus * v br.toBus *
          (br.gFromTo * Real.cos (θ br.fromBus - θ br.toBus) +
           br.bFromTo * Real.sin (θ br.fromBus - θ br.toBus))  := by rfl

@[simp, grind =]
theorem polarAcBranchFromReal_apply {n : ℕ} (br : PolarAcBranch n) (v θ : Fin n → ℝ) :
    polarAcBranchFromReal br v θ =
      br.gFromFrom * v br.fromBus ^ 2 +
        v br.fromBus * v br.toBus *
          (br.gFromTo * Real.cos (θ br.fromBus - θ br.toBus) +
           br.bFromTo * Real.sin (θ br.fromBus - θ br.toBus))  := by rfl

/-- Sending-end reactive-power flow `q^f_e(v, θ)` on a polar AC branch `br`. -/
noncomputable def polarAcBranchFromReactive {n : ℕ} (br : PolarAcBranch n)
    (v θ : Fin n → ℝ) : ℝ :=
  -br.bFromFrom * v br.fromBus ^ 2 +
    v br.fromBus * v br.toBus *
      (br.gFromTo * Real.sin (θ br.fromBus - θ br.toBus) -
       br.bFromTo * Real.cos (θ br.fromBus - θ br.toBus))

/-- Definitional unfolding of `polarAcBranchFromReactive`. -/
theorem polarAcBranchFromReactive_def {n : ℕ} (br : PolarAcBranch n) :
    polarAcBranchFromReactive br = fun v θ ↦
      -br.bFromFrom * v br.fromBus ^ 2 +
        v br.fromBus * v br.toBus *
          (br.gFromTo * Real.sin (θ br.fromBus - θ br.toBus) -
           br.bFromTo * Real.cos (θ br.fromBus - θ br.toBus))  := by rfl

@[simp, grind =]
theorem polarAcBranchFromReactive_apply {n : ℕ} (br : PolarAcBranch n) (v θ : Fin n → ℝ) :
    polarAcBranchFromReactive br v θ =
      -br.bFromFrom * v br.fromBus ^ 2 +
        v br.fromBus * v br.toBus *
          (br.gFromTo * Real.sin (θ br.fromBus - θ br.toBus) -
           br.bFromTo * Real.cos (θ br.fromBus - θ br.toBus))  := by rfl

/-- Receiving-end real-power flow `p^t_e(v, θ)` on a polar AC branch `br`. -/
noncomputable def polarAcBranchToReal {n : ℕ} (br : PolarAcBranch n)
    (v θ : Fin n → ℝ) : ℝ :=
  br.gToTo * v br.toBus ^ 2 +
    v br.toBus * v br.fromBus *
      (br.gToFrom * Real.cos (θ br.toBus - θ br.fromBus) +
       br.bToFrom * Real.sin (θ br.toBus - θ br.fromBus))

/-- Definitional unfolding of `polarAcBranchToReal`. -/
theorem polarAcBranchToReal_def {n : ℕ} (br : PolarAcBranch n) :
    polarAcBranchToReal br = fun v θ ↦
      br.gToTo * v br.toBus ^ 2 +
        v br.toBus * v br.fromBus *
          (br.gToFrom * Real.cos (θ br.toBus - θ br.fromBus) +
           br.bToFrom * Real.sin (θ br.toBus - θ br.fromBus))  := by rfl

@[simp, grind =]
theorem polarAcBranchToReal_apply {n : ℕ} (br : PolarAcBranch n) (v θ : Fin n → ℝ) :
    polarAcBranchToReal br v θ =
      br.gToTo * v br.toBus ^ 2 +
        v br.toBus * v br.fromBus *
          (br.gToFrom * Real.cos (θ br.toBus - θ br.fromBus) +
           br.bToFrom * Real.sin (θ br.toBus - θ br.fromBus))  := by rfl

/-- Receiving-end reactive-power flow `q^t_e(v, θ)` on a polar AC branch `br`. -/
noncomputable def polarAcBranchToReactive {n : ℕ} (br : PolarAcBranch n)
    (v θ : Fin n → ℝ) : ℝ :=
  -br.bToTo * v br.toBus ^ 2 +
    v br.toBus * v br.fromBus *
      (br.gToFrom * Real.sin (θ br.toBus - θ br.fromBus) -
       br.bToFrom * Real.cos (θ br.toBus - θ br.fromBus))

/-- Definitional unfolding of `polarAcBranchToReactive`. -/
theorem polarAcBranchToReactive_def {n : ℕ} (br : PolarAcBranch n) :
    polarAcBranchToReactive br = fun v θ ↦
      -br.bToTo * v br.toBus ^ 2 +
        v br.toBus * v br.fromBus *
          (br.gToFrom * Real.sin (θ br.toBus - θ br.fromBus) -
           br.bToFrom * Real.cos (θ br.toBus - θ br.fromBus))  := by rfl

@[simp, grind =]
theorem polarAcBranchToReactive_apply {n : ℕ} (br : PolarAcBranch n) (v θ : Fin n → ℝ) :
    polarAcBranchToReactive br v θ =
      -br.bToTo * v br.toBus ^ 2 +
        v br.toBus * v br.fromBus *
          (br.gToFrom * Real.sin (θ br.toBus - θ br.fromBus) -
           br.bToFrom * Real.cos (θ br.toBus - θ br.fromBus))  := by rfl

/-- Smoothness (`C^∞`) of sending-end branch real-power flow `polarAcBranchFromReal` in `(v, θ)`. -/
theorem contDiff_polarAcBranchFromReal {n : ℕ} (br : PolarAcBranch n) :
    ContDiff ℝ ⊤ (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦
      polarAcBranchFromReal br x.1 x.2) := by
  simp only [polarAcBranchFromReal_apply]
  have hv1 : ContDiff ℝ ⊤ (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ x.1 br.fromBus) :=
    (contDiff_pi.1 contDiff_id br.fromBus).comp contDiff_fst
  have hv2 : ContDiff ℝ ⊤ (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ x.1 br.toBus) :=
    (contDiff_pi.1 contDiff_id br.toBus).comp contDiff_fst
  have hdiff : ContDiff ℝ ⊤ (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦
      x.2 br.fromBus - x.2 br.toBus) :=
    ((contDiff_pi.1 contDiff_id br.fromBus).comp contDiff_snd).sub
      ((contDiff_pi.1 contDiff_id br.toBus).comp contDiff_snd)
  exact (contDiff_const.mul (hv1.pow 2)).add
    ((hv1.mul hv2).mul ((contDiff_const.mul (Real.contDiff_cos.comp hdiff)).add
      (contDiff_const.mul (Real.contDiff_sin.comp hdiff))))

/-- Smoothness (`C^∞`) of sending-end branch reactive-power flow `polarAcBranchFromReactive`
in `(v, θ)`. -/
theorem contDiff_polarAcBranchFromReactive {n : ℕ} (br : PolarAcBranch n) :
    ContDiff ℝ ⊤ (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦
      polarAcBranchFromReactive br x.1 x.2) := by
  simp only [polarAcBranchFromReactive_apply]
  have hv1 : ContDiff ℝ ⊤ (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ x.1 br.fromBus) :=
    (contDiff_pi.1 contDiff_id br.fromBus).comp contDiff_fst
  have hv2 : ContDiff ℝ ⊤ (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ x.1 br.toBus) :=
    (contDiff_pi.1 contDiff_id br.toBus).comp contDiff_fst
  have hdiff : ContDiff ℝ ⊤ (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦
      x.2 br.fromBus - x.2 br.toBus) :=
    ((contDiff_pi.1 contDiff_id br.fromBus).comp contDiff_snd).sub
      ((contDiff_pi.1 contDiff_id br.toBus).comp contDiff_snd)
  exact (contDiff_const.mul (hv1.pow 2)).add
    ((hv1.mul hv2).mul ((contDiff_const.mul (Real.contDiff_sin.comp hdiff)).sub
      (contDiff_const.mul (Real.contDiff_cos.comp hdiff))))

/-- Smoothness (`C^∞`) of receiving-end branch real-power flow `polarAcBranchToReal`
in `(v, θ)`. -/
theorem contDiff_polarAcBranchToReal {n : ℕ} (br : PolarAcBranch n) :
    ContDiff ℝ ⊤ (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦
      polarAcBranchToReal br x.1 x.2) := by
  simp only [polarAcBranchToReal_apply]
  have hv1 : ContDiff ℝ ⊤ (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ x.1 br.toBus) :=
    (contDiff_pi.1 contDiff_id br.toBus).comp contDiff_fst
  have hv2 : ContDiff ℝ ⊤ (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ x.1 br.fromBus) :=
    (contDiff_pi.1 contDiff_id br.fromBus).comp contDiff_fst
  have hdiff : ContDiff ℝ ⊤ (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦
      x.2 br.toBus - x.2 br.fromBus) :=
    ((contDiff_pi.1 contDiff_id br.toBus).comp contDiff_snd).sub
      ((contDiff_pi.1 contDiff_id br.fromBus).comp contDiff_snd)
  exact (contDiff_const.mul (hv1.pow 2)).add
    ((hv1.mul hv2).mul ((contDiff_const.mul (Real.contDiff_cos.comp hdiff)).add
      (contDiff_const.mul (Real.contDiff_sin.comp hdiff))))

/-- Smoothness (`C^∞`) of receiving-end branch reactive-power flow `polarAcBranchToReactive`
in `(v, θ)`. -/
theorem contDiff_polarAcBranchToReactive {n : ℕ} (br : PolarAcBranch n) :
    ContDiff ℝ ⊤ (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦
      polarAcBranchToReactive br x.1 x.2) := by
  simp only [polarAcBranchToReactive_apply]
  have hv1 : ContDiff ℝ ⊤ (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ x.1 br.toBus) :=
    (contDiff_pi.1 contDiff_id br.toBus).comp contDiff_fst
  have hv2 : ContDiff ℝ ⊤ (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ x.1 br.fromBus) :=
    (contDiff_pi.1 contDiff_id br.fromBus).comp contDiff_fst
  have hdiff : ContDiff ℝ ⊤ (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦
      x.2 br.toBus - x.2 br.fromBus) :=
    ((contDiff_pi.1 contDiff_id br.toBus).comp contDiff_snd).sub
      ((contDiff_pi.1 contDiff_id br.fromBus).comp contDiff_snd)
  exact (contDiff_const.mul (hv1.pow 2)).add
    ((hv1.mul hv2).mul ((contDiff_const.mul (Real.contDiff_sin.comp hdiff)).sub
      (contDiff_const.mul (Real.contDiff_cos.comp hdiff))))

/-- Bus admittance, voltage magnitude bounds, and branch thermal/angle-difference limits for a
polar AC transmission network on `n` buses (`arXiv:2502.01844`, Section II-A). -/
@[ext]
structure PolarAcGrid (n : ℕ) where
  /-- Nodal conductance matrix `G ∈ ℝ^{n × n}`. -/
  cond : Matrix (Fin n) (Fin n) ℝ
  /-- Nodal susceptance matrix `B ∈ ℝ^{n × n}`. -/
  susc : Matrix (Fin n) (Fin n) ℝ
  /-- Minimum voltage magnitude limit `v̲_i` at each bus. -/
  vMin : Fin n → ℝ
  /-- Maximum voltage magnitude limit `v̄_i` at each bus. -/
  vMax : Fin n → ℝ
  /-- Transmission branches with pi-model admittance, thermal rating, and angle limits. -/
  branches : List (PolarAcBranch n) := []

/-- Polar AC real-power injection `p_i(v, θ)` at bus `i`. -/
noncomputable def polarAcRealInjection {n : ℕ} (grid : PolarAcGrid n)
    (v θ : Fin n → ℝ) (i : Fin n) : ℝ :=
  v i * ∑ k : Fin n,
    v k * (grid.cond i k * Real.cos (θ i - θ k) + grid.susc i k * Real.sin (θ i - θ k))

/-- Definitional unfolding of `polarAcRealInjection`. -/
theorem polarAcRealInjection_def {n : ℕ} (grid : PolarAcGrid n) :
    polarAcRealInjection grid = fun v θ i ↦
      v i * ∑ k : Fin n, v k *
        (grid.cond i k * Real.cos (θ i - θ k) + grid.susc i k * Real.sin (θ i - θ k)) := by rfl

@[simp, grind =]
theorem polarAcRealInjection_apply {n : ℕ} (grid : PolarAcGrid n)
    (v θ : Fin n → ℝ) (i : Fin n) :
    polarAcRealInjection grid v θ i =
      v i * ∑ k : Fin n, v k *
        (grid.cond i k * Real.cos (θ i - θ k) + grid.susc i k * Real.sin (θ i - θ k)) := by rfl

/-- Polar AC reactive-power injection `q_i(v, θ)` at bus `i`. -/
noncomputable def polarAcReactiveInjection {n : ℕ} (grid : PolarAcGrid n)
    (v θ : Fin n → ℝ) (i : Fin n) : ℝ :=
  v i * ∑ k : Fin n,
    v k * (grid.cond i k * Real.sin (θ i - θ k) - grid.susc i k * Real.cos (θ i - θ k))

/-- Definitional unfolding of `polarAcReactiveInjection`. -/
theorem polarAcReactiveInjection_def {n : ℕ} (grid : PolarAcGrid n) :
    polarAcReactiveInjection grid = fun v θ i ↦
      v i * ∑ k : Fin n, v k *
        (grid.cond i k * Real.sin (θ i - θ k) - grid.susc i k * Real.cos (θ i - θ k)) := by rfl

@[simp, grind =]
theorem polarAcReactiveInjection_apply {n : ℕ} (grid : PolarAcGrid n)
    (v θ : Fin n → ℝ) (i : Fin n) :
    polarAcReactiveInjection grid v θ i =
      v i * ∑ k : Fin n, v k *
        (grid.cond i k * Real.sin (θ i - θ k) - grid.susc i k * Real.cos (θ i - θ k)) := by rfl

/-- Polar AC transmission feasible set `\mathcal{T}` of net nodal real and reactive power
injection pairs `(p, q)` induced by voltage magnitudes `v ∈ [vMin, vMax]`, angles `θ`, and branch
thermal apparent-power and angle-difference limits. -/
def polarAcTransmissionSet {n : ℕ} (grid : PolarAcGrid n) :
    Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {pq | ∃ v θ : Fin n → ℝ,
    (∀ i, grid.vMin i ≤ v i ∧ v i ≤ grid.vMax i) ∧
    (∀ b : Fin grid.branches.length,
      let br := grid.branches[b]
      (polarAcBranchFromReal br v θ) ^ 2 + (polarAcBranchFromReactive br v θ) ^ 2 ≤
        br.sMax ^ 2 ∧
      (polarAcBranchToReal br v θ) ^ 2 + (polarAcBranchToReactive br v θ) ^ 2 ≤
        br.sMax ^ 2 ∧
      br.dThetaMin ≤ θ br.fromBus - θ br.toBus ∧
      θ br.fromBus - θ br.toBus ≤ br.dThetaMax) ∧
    pq.1 = polarAcRealInjection grid v θ ∧
    pq.2 = polarAcReactiveInjection grid v θ}

/-- Definitional unfolding of `polarAcTransmissionSet`. -/
theorem polarAcTransmissionSet_def {n : ℕ} (grid : PolarAcGrid n) :
    polarAcTransmissionSet grid =
      {pq | ∃ v θ : Fin n → ℝ,
        (∀ i, grid.vMin i ≤ v i ∧ v i ≤ grid.vMax i) ∧
        (∀ b : Fin grid.branches.length,
          let br := grid.branches[b]
          (polarAcBranchFromReal br v θ) ^ 2 + (polarAcBranchFromReactive br v θ) ^ 2 ≤
            br.sMax ^ 2 ∧
          (polarAcBranchToReal br v θ) ^ 2 + (polarAcBranchToReactive br v θ) ^ 2 ≤
            br.sMax ^ 2 ∧
          br.dThetaMin ≤ θ br.fromBus - θ br.toBus ∧
          θ br.fromBus - θ br.toBus ≤ br.dThetaMax) ∧
        pq.1 = polarAcRealInjection grid v θ ∧
        pq.2 = polarAcReactiveInjection grid v θ}  := by rfl

@[grind =]
theorem mem_polarAcTransmissionSet_iff {n : ℕ} (grid : PolarAcGrid n)
    (pq : (Fin n → ℝ) × (Fin n → ℝ)) :
    pq ∈ polarAcTransmissionSet grid ↔
      ∃ v θ : Fin n → ℝ,
        (∀ i, grid.vMin i ≤ v i ∧ v i ≤ grid.vMax i) ∧
        (∀ b : Fin grid.branches.length,
          let br := grid.branches[b]
          (polarAcBranchFromReal br v θ) ^ 2 + (polarAcBranchFromReactive br v θ) ^ 2 ≤
            br.sMax ^ 2 ∧
          (polarAcBranchToReal br v θ) ^ 2 + (polarAcBranchToReactive br v θ) ^ 2 ≤
            br.sMax ^ 2 ∧
          br.dThetaMin ≤ θ br.fromBus - θ br.toBus ∧
          θ br.fromBus - θ br.toBus ≤ br.dThetaMax) ∧
        pq.1 = polarAcRealInjection grid v θ ∧
        pq.2 = polarAcReactiveInjection grid v θ := by rfl

/-- Smoothness (`C^∞`) of the polar AC real-power injection map in `(v, θ)`. -/
theorem contDiff_polarAcRealInjection {n : ℕ} (grid : PolarAcGrid n) (i : Fin n) :
    ContDiff ℝ ⊤ (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦
      polarAcRealInjection grid x.1 x.2 i) := by
  simp only [polarAcRealInjection_apply grid]
  have hcoord1 : ∀ k : Fin n, ContDiff ℝ ⊤ (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ x.1 k) :=
    fun k ↦ (contDiff_pi.1 contDiff_id k).comp contDiff_fst
  have hcoord2 : ∀ k : Fin n, ContDiff ℝ ⊤ (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ x.2 k) :=
    fun k ↦ (contDiff_pi.1 contDiff_id k).comp contDiff_snd
  refine (hcoord1 i).mul (ContDiff.sum fun k _ ↦ ?_)
  have hdiff : ContDiff ℝ ⊤ (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ x.2 i - x.2 k) :=
    (hcoord2 i).sub (hcoord2 k)
  exact (hcoord1 k).mul ((contDiff_const.mul (Real.contDiff_cos.comp hdiff)).add
    (contDiff_const.mul (Real.contDiff_sin.comp hdiff)))

/-- Smoothness (`C^∞`) of the polar AC reactive-power injection map in `(v, θ)`. -/
theorem contDiff_polarAcReactiveInjection {n : ℕ} (grid : PolarAcGrid n) (i : Fin n) :
    ContDiff ℝ ⊤ (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦
      polarAcReactiveInjection grid x.1 x.2 i) := by
  simp only [polarAcReactiveInjection_apply grid]
  have hcoord1 : ∀ k : Fin n, ContDiff ℝ ⊤ (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ x.1 k) :=
    fun k ↦ (contDiff_pi.1 contDiff_id k).comp contDiff_fst
  have hcoord2 : ∀ k : Fin n, ContDiff ℝ ⊤ (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ x.2 k) :=
    fun k ↦ (contDiff_pi.1 contDiff_id k).comp contDiff_snd
  refine (hcoord1 i).mul (ContDiff.sum fun k _ ↦ ?_)
  have hdiff : ContDiff ℝ ⊤ (fun x : (Fin n → ℝ) × (Fin n → ℝ) ↦ x.2 i - x.2 k) :=
    (hcoord2 i).sub (hcoord2 k)
  exact (hcoord1 k).mul ((contDiff_const.mul (Real.contDiff_sin.comp hdiff)).sub
    (contDiff_const.mul (Real.contDiff_cos.comp hdiff)))

/-- Concrete two-bus lossless unit-voltage AC grid witnessing non-convexity of
`polarAcTransmissionSet`. -/
def twoBusLosslessGrid : PolarAcGrid 2 where
  cond := 0
  susc := Matrix.of fun i j ↦ if i = j then 0 else 1
  vMin := fun _ ↦ 1
  vMax := fun _ ↦ 1

/-- Definitional unfolding of `twoBusLosslessGrid`. -/
theorem twoBusLosslessGrid_def :
    twoBusLosslessGrid =
      { cond := 0
        susc := Matrix.of fun i j ↦ if i = j then 0 else 1
        vMin := fun _ ↦ 1
        vMax := fun _ ↦ 1 } := by rfl

/-- Non-convexity of `polarAcTransmissionSet` on the two-bus lossless unit-voltage AC grid:
the power injection image traces the unit circle `p_0^2 + q_0^2 = 1`, so `(0, -1)` and `(0, 1)`
are AC-feasible while their midpoint `(0, 0)` is infeasible. -/
theorem not_convex_polarAcTransmissionSet_twoBus :
    ¬ Convex ℝ (polarAcTransmissionSet twoBusLosslessGrid) := by
  intro hconv
  let pq₁ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (0, fun _ ↦ -1)
  let pq₂ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (0, fun _ ↦ 1)
  have hpq₁ : pq₁ ∈ polarAcTransmissionSet twoBusLosslessGrid := by
    refine ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ ⟨le_rfl, le_rfl⟩, fun b ↦ Fin.elim0 b, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [pq₁, twoBusLosslessGrid]
    · ext i; fin_cases i <;> simp [pq₁, twoBusLosslessGrid]
  have hpq₂ : pq₂ ∈ polarAcTransmissionSet twoBusLosslessGrid := by
    refine ⟨fun _ ↦ 1, fun i ↦ if i = 0 then Real.pi else 0,
      fun _ ↦ ⟨le_rfl, le_rfl⟩, fun b ↦ Fin.elim0 b, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [pq₂, twoBusLosslessGrid, Real.sin_pi]
    · ext i; fin_cases i <;> simp [pq₂, twoBusLosslessGrid, Real.cos_pi]
  have hmid := hconv hpq₁ hpq₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [mem_polarAcTransmissionSet_iff] at hmid
  obtain ⟨v, θ, hv, _, hp, hq⟩ := hmid
  have hv0 : v 0 = 1 := le_antisymm (hv 0).2 (hv 0).1
  have hv1 : v 1 = 1 := le_antisymm (hv 1).2 (hv 1).1
  have hp0 := congrFun hp 0
  have hq0 := congrFun hq 0
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, pq₁, pq₂, Pi.zero_apply] at hp0 hq0
  rw [polarAcRealInjection_apply, Fin.sum_univ_two] at hp0
  rw [polarAcReactiveInjection_apply, Fin.sum_univ_two] at hq0
  simp only [twoBusLosslessGrid, Matrix.zero_apply, zero_mul, zero_add,
    Matrix.of_apply, mul_zero, add_zero, zero_sub] at hp0 hq0
  rw [hv0, hv1, one_mul, one_mul] at hp0 hq0
  simp only [zero_ne_one, ↓reduceIte, one_mul] at hp0 hq0
  have hsin : Real.sin (θ 0 - θ 1) = 0 := by linarith
  have hcos : Real.cos (θ 0 - θ 1) = 0 := by linarith
  have hid := Real.sin_sq_add_cos_sq (θ 0 - θ 1)
  rw [hsin, hcos] at hid
  norm_num at hid

/-! ### 3. TSC-OPF, AC-OPF, Threshold Monotonicity, and Profit Maximization -/

/-- Full Transient Stability-Constrained Optimal Power Flow (TSC-OPF) problem specification with
`n` buses, `m` generators, `z` zones, and `ρ`-dimensional stability surrogate output. -/
@[ext]
structure TscOpfProblem (n m z ρ : ℕ) where
  /-- Generator units `j ∈ {0, ..., m - 1}`. -/
  units : Fin m → GeneratorUnit
  /-- Bus index `i = busOf j` at which generator `j` is located. -/
  busOf : Fin m → Fin n
  /-- Zone index `k = zoneOfBus i` containing bus `i`. -/
  zoneOfBus : Fin n → Fin z
  /-- Generator-to-bus incidence matrix `M ∈ ℝ^{n × m}`. -/
  genBusMat : Matrix (Fin n) (Fin m) ℝ
  /-- Zonal reserve aggregation matrix `Z ∈ ℝ^{z × m}`. -/
  zoneMat : Matrix (Fin z) (Fin m) ℝ
  /-- Fixed nodal real-power demand `d ∈ ℝ^n`. -/
  pLoad : Fin n → ℝ
  /-- Fixed nodal reactive-power demand `l ∈ ℝ^n`. -/
  qLoad : Fin n → ℝ
  /-- Transmission network feasible set `\mathcal{T} ⊆ ℝ^n × ℝ^n`. -/
  transmissionSet : Set ((Fin n → ℝ) × (Fin n → ℝ))
  /-- Stability surrogate map `f(g, d, r, l, Z h, p) ∈ ℝ^ρ`. -/
  stabilityMap :
    (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ
  /-- Stability threshold vector `c ∈ ℝ^ρ`. -/
  threshold : Fin ρ → ℝ

namespace TscOpfProblem

variable {n m z ρ : ℕ}

/-- Zone index `k = zoneOfBus (busOf j)` of generator `j`. -/
def zoneOfGen (prob : TscOpfProblem n m z ρ) (j : Fin m) : Fin z :=
  prob.zoneOfBus (prob.busOf j)

/-- Definitional unfolding of `TscOpfProblem.zoneOfGen`. -/
theorem zoneOfGen_def (prob : TscOpfProblem n m z ρ) (j : Fin m) :
    prob.zoneOfGen j = prob.zoneOfBus (prob.busOf j)  := by rfl

@[simp, grind =]
theorem zoneOfGen_apply (prob : TscOpfProblem n m z ρ) (j : Fin m) :
    prob.zoneOfGen j = prob.zoneOfBus (prob.busOf j)  := by rfl

/-- Total generation dispatch cost `∑ j, C_j(g_j, r_j)`. -/
def totalCost (prob : TscOpfProblem n m z ρ) (g r : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, (prob.units j).cost (g j) (r j)

/-- Definitional unfolding of `TscOpfProblem.totalCost`. -/
theorem totalCost_def (prob : TscOpfProblem n m z ρ) (g r : Fin m → ℝ) :
    prob.totalCost g r = ∑ j : Fin m, (prob.units j).cost (g j) (r j)  := by rfl

@[simp, grind =]
theorem totalCost_apply (prob : TscOpfProblem n m z ρ) (g r : Fin m → ℝ) :
    prob.totalCost g r = ∑ j : Fin m, (prob.units j).cost (g j) (r j)  := by rfl

/-- AC-OPF feasibility predicate: nodal real/reactive power balance, generator private feasible
sets `\mathcal{X}_j`, and transmission feasibility `(p, q) ∈ \mathcal{T}` (without the stability
constraint). -/
def IsAcOpfFeasible (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) : Prop :=
  prob.pLoad - prob.genBusMat *ᵥ g + p = 0 ∧
  prob.qLoad - prob.genBusMat *ᵥ r + q = 0 ∧
  (∀ j : Fin m, (g j, r j, h j) ∈ (prob.units j).genFeasibleSet) ∧
  (p, q) ∈ prob.transmissionSet

/-- Definitional unfolding of `TscOpfProblem.IsAcOpfFeasible`. -/
theorem isAcOpfFeasible_def (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) :
    prob.IsAcOpfFeasible g r h p q =
      (prob.pLoad - prob.genBusMat *ᵥ g + p = 0 ∧
       prob.qLoad - prob.genBusMat *ᵥ r + q = 0 ∧
       (∀ j : Fin m, (g j, r j, h j) ∈ (prob.units j).genFeasibleSet) ∧
       (p, q) ∈ prob.transmissionSet)  := by rfl

@[grind =]
theorem isAcOpfFeasible_iff (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) :
    prob.IsAcOpfFeasible g r h p q ↔
      prob.pLoad - prob.genBusMat *ᵥ g + p = 0 ∧
      prob.qLoad - prob.genBusMat *ᵥ r + q = 0 ∧
      (∀ j : Fin m, (g j, r j, h j) ∈ (prob.units j).genFeasibleSet) ∧
      (p, q) ∈ prob.transmissionSet := by rfl

/-- AC-OPF global optimality predicate (Section II-A Eq. (1) without Eq. (1c)):
AC-OPF feasibility together with global minimality of `prob.totalCost` over the AC-OPF feasible
set. -/
def IsAcOpfOptimal (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) : Prop :=
  prob.IsAcOpfFeasible g r h p q ∧
  ∀ g' r' h' p' q', prob.IsAcOpfFeasible g' r' h' p' q' →
    prob.totalCost g r ≤ prob.totalCost g' r'

/-- Definitional unfolding of `TscOpfProblem.IsAcOpfOptimal`. -/
theorem isAcOpfOptimal_def (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) :
    prob.IsAcOpfOptimal g r h p q =
      (prob.IsAcOpfFeasible g r h p q ∧
       ∀ g' r' h' p' q', prob.IsAcOpfFeasible g' r' h' p' q' →
         prob.totalCost g r ≤ prob.totalCost g' r')  := by rfl

@[grind =]
theorem isAcOpfOptimal_iff (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) :
    prob.IsAcOpfOptimal g r h p q ↔
      prob.IsAcOpfFeasible g r h p q ∧
      ∀ g' r' h' p' q', prob.IsAcOpfFeasible g' r' h' p' q' →
        prob.totalCost g r ≤ prob.totalCost g' r' := by rfl

/-- Every AC-OPF globally optimal dispatch is AC-OPF feasible. -/
theorem IsAcOpfOptimal.isAcOpfFeasible {prob : TscOpfProblem n m z ρ}
    {g r h : Fin m → ℝ} {p q : Fin n → ℝ}
    (hopt : prob.IsAcOpfOptimal g r h p q) :
    prob.IsAcOpfFeasible g r h p q :=
  hopt.1

/-- TSC-OPF feasibility predicate: AC-OPF feasibility together with the surrogate stability
inequality `f(g, d, r, l, Z h, p) ≥ c`. -/
def IsTscOpfFeasible (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) : Prop :=
  prob.IsAcOpfFeasible g r h p q ∧
  ∀ rIdx : Fin ρ,
    prob.threshold rIdx ≤
      prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx

/-- Definitional unfolding of `TscOpfProblem.IsTscOpfFeasible`. -/
theorem isTscOpfFeasible_def (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) :
    prob.IsTscOpfFeasible g r h p q =
      (prob.IsAcOpfFeasible g r h p q ∧
       ∀ rIdx : Fin ρ,
         prob.threshold rIdx ≤
           prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx)  := by rfl

@[grind =]
theorem isTscOpfFeasible_iff (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) :
    prob.IsTscOpfFeasible g r h p q ↔
      prob.IsAcOpfFeasible g r h p q ∧
      ∀ rIdx : Fin ρ,
        prob.threshold rIdx ≤
          prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx := by rfl

/-- Reserve-free TSC-OPF feasibility predicate (used when reserve is omitted as an input to `f`
and the non-smooth reserve equality constraint is removed). -/
def IsReserveFreeTscOpfFeasible (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) : Prop :=
  prob.pLoad - prob.genBusMat *ᵥ g + p = 0 ∧
  prob.qLoad - prob.genBusMat *ᵥ r + q = 0 ∧
  (∀ j : Fin m, (g j, r j, h j) ∈ (prob.units j).genReserveFreeSet) ∧
  (p, q) ∈ prob.transmissionSet ∧
  ∀ rIdx : Fin ρ,
    prob.threshold rIdx ≤
      prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx

/-- Definitional unfolding of `TscOpfProblem.IsReserveFreeTscOpfFeasible`. -/
theorem isReserveFreeTscOpfFeasible_def (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) :
    prob.IsReserveFreeTscOpfFeasible g r h p q =
      (prob.pLoad - prob.genBusMat *ᵥ g + p = 0 ∧
       prob.qLoad - prob.genBusMat *ᵥ r + q = 0 ∧
       (∀ j : Fin m, (g j, r j, h j) ∈ (prob.units j).genReserveFreeSet) ∧
       (p, q) ∈ prob.transmissionSet ∧
       ∀ rIdx : Fin ρ,
         prob.threshold rIdx ≤
           prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx)  := by rfl

@[grind =]
theorem isReserveFreeTscOpfFeasible_iff (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) :
    prob.IsReserveFreeTscOpfFeasible g r h p q ↔
      prob.pLoad - prob.genBusMat *ᵥ g + p = 0 ∧
      prob.qLoad - prob.genBusMat *ᵥ r + q = 0 ∧
      (∀ j : Fin m, (g j, r j, h j) ∈ (prob.units j).genReserveFreeSet) ∧
      (p, q) ∈ prob.transmissionSet ∧
      ∀ rIdx : Fin ρ,
        prob.threshold rIdx ≤
          prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx := by rfl

/-- Every exact TSC-OPF feasible dispatch is also reserve-free TSC-OPF feasible. -/
theorem IsTscOpfFeasible.isReserveFreeTscOpfFeasible {prob : TscOpfProblem n m z ρ}
    {g r h : Fin m → ℝ} {p q : Fin n → ℝ} (hfeas : prob.IsTscOpfFeasible g r h p q) :
    prob.IsReserveFreeTscOpfFeasible g r h p q := by
  rw [isTscOpfFeasible_iff, isAcOpfFeasible_iff] at hfeas
  rw [isReserveFreeTscOpfFeasible_iff]
  refine ⟨hfeas.1.1, hfeas.1.2.1, fun j ↦ ?_, hfeas.1.2.2.2, hfeas.2⟩
  exact (prob.units j).genRelaxedSet_subset_genReserveFreeSet
    ((prob.units j).genFeasibleSet_subset_genRelaxedSet (hfeas.1.2.2.1 j))

/-- Replace the stability threshold `prob.threshold` with `c'`. -/
def withThreshold (prob : TscOpfProblem n m z ρ) (c' : Fin ρ → ℝ) :
    TscOpfProblem n m z ρ :=
  { prob with threshold := c' }

/-- Definitional unfolding of `TscOpfProblem.withThreshold`. -/
theorem withThreshold_def (prob : TscOpfProblem n m z ρ) (c' : Fin ρ → ℝ) :
    prob.withThreshold c' = { prob with threshold := c' } := by
  exact Eq.refl { prob with threshold := c' }

@[simp, grind =]
theorem withThreshold_threshold (prob : TscOpfProblem n m z ρ) (c' : Fin ρ → ℝ) :
    (prob.withThreshold c').threshold = c'  := by rfl

@[simp, grind =]
theorem withThreshold_totalCost (prob : TscOpfProblem n m z ρ) (c' : Fin ρ → ℝ) :
    (prob.withThreshold c').totalCost = prob.totalCost  := by rfl

@[simp, grind =]
theorem withThreshold_isAcOpfFeasible (prob : TscOpfProblem n m z ρ) (c' : Fin ρ → ℝ) :
    (prob.withThreshold c').IsAcOpfFeasible = prob.IsAcOpfFeasible  := by rfl

/-- Primal variable space `(g, r, h, p, q)` for AC-OPF and TSC-OPF. -/
abbrev OpfDispatch (n m : ℕ) : Type :=
  (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)

/-- Dispatch objective `∑ j, C_j(g_j, r_j)` evaluated on `OpfDispatch n m`. -/
def dispatchCost (prob : TscOpfProblem n m z ρ) (x : OpfDispatch n m) : ℝ :=
  prob.totalCost x.1 x.2.1

/-- Definitional unfolding of `TscOpfProblem.dispatchCost`. -/
theorem dispatchCost_def (prob : TscOpfProblem n m z ρ) (x : OpfDispatch n m) :
    prob.dispatchCost x = prob.totalCost x.1 x.2.1  := by rfl

@[simp, grind =]
theorem dispatchCost_apply (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) :
    prob.dispatchCost (g, r, h, p, q) = prob.totalCost g r  := by rfl

/-- AC-OPF feasible set in `OpfDispatch n m`. -/
def acOpfFeasibleSet (prob : TscOpfProblem n m z ρ) : Set (OpfDispatch n m) :=
  {x | prob.IsAcOpfFeasible x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2}

/-- Definitional unfolding of `TscOpfProblem.acOpfFeasibleSet`. -/
theorem acOpfFeasibleSet_def (prob : TscOpfProblem n m z ρ) :
    prob.acOpfFeasibleSet =
      {x | prob.IsAcOpfFeasible x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2}  := by rfl

@[simp, grind =]
theorem mem_acOpfFeasibleSet_iff (prob : TscOpfProblem n m z ρ) (x : OpfDispatch n m) :
    x ∈ prob.acOpfFeasibleSet ↔
      prob.IsAcOpfFeasible x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by rfl

/-- TSC-OPF feasible set in `OpfDispatch n m`. -/
def tscOpfFeasibleSet (prob : TscOpfProblem n m z ρ) : Set (OpfDispatch n m) :=
  {x | prob.IsTscOpfFeasible x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2}

/-- Definitional unfolding of `TscOpfProblem.tscOpfFeasibleSet`. -/
theorem tscOpfFeasibleSet_def (prob : TscOpfProblem n m z ρ) :
    prob.tscOpfFeasibleSet =
      {x | prob.IsTscOpfFeasible x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2}  := by rfl

@[simp, grind =]
theorem mem_tscOpfFeasibleSet_iff (prob : TscOpfProblem n m z ρ) (x : OpfDispatch n m) :
    x ∈ prob.tscOpfFeasibleSet ↔
      prob.IsTscOpfFeasible x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by rfl

end TscOpfProblem

/-- Every TSC-OPF feasible dispatch is AC-OPF feasible. -/
theorem tscOpfFeasibleSet_subset_acOpfFeasibleSet {n m z ρ : ℕ}
    (prob : TscOpfProblem n m z ρ) :
    prob.tscOpfFeasibleSet ⊆ prob.acOpfFeasibleSet := by
  intro x hx
  rw [TscOpfProblem.mem_tscOpfFeasibleSet_iff prob, TscOpfProblem.isTscOpfFeasible_iff prob] at hx
  rw [TscOpfProblem.mem_acOpfFeasibleSet_iff prob]
  exact hx.1

/-- Increasing the stability threshold `c₁ ≤ c₂` shrinks the TSC-OPF feasible set. -/
theorem tscOpfFeasibleSet_antitone_threshold {n m z ρ : ℕ}
    (prob : TscOpfProblem n m z ρ) {c₁ c₂ : Fin ρ → ℝ} (hc : ∀ r, c₁ r ≤ c₂ r) :
    (prob.withThreshold c₂).tscOpfFeasibleSet ⊆
      (prob.withThreshold c₁).tscOpfFeasibleSet := by
  intro x hx
  rw [TscOpfProblem.mem_tscOpfFeasibleSet_iff, TscOpfProblem.isTscOpfFeasible_iff] at hx ⊢
  rw [TscOpfProblem.withThreshold_isAcOpfFeasible] at hx ⊢
  rw [TscOpfProblem.withThreshold_threshold] at hx ⊢
  refine ⟨hx.1, fun r ↦ (hc r).trans ?_⟩
  simpa [TscOpfProblem.withThreshold] using hx.2 r

/-- Infimal dispatch cost of AC-OPF is at most the infimal dispatch cost of TSC-OPF. -/
theorem sInf_acOpfCost_le_tscOpfCost {n m z ρ : ℕ} (prob : TscOpfProblem n m z ρ)
    (hne : prob.tscOpfFeasibleSet.Nonempty)
    (hbdd : BddBelow (prob.dispatchCost '' prob.acOpfFeasibleSet)) :
    sInf (prob.dispatchCost '' prob.acOpfFeasibleSet) ≤
      sInf (prob.dispatchCost '' prob.tscOpfFeasibleSet) :=
  PaperLib.Optimization.csInf_le_csInf_of_relaxation
    (tscOpfFeasibleSet_subset_acOpfFeasibleSet prob) hne hbdd

/-- Increasing the stability threshold `c₁ ≤ c₂` increases (monotonically) the infimal dispatch
cost of TSC-OPF. -/
theorem sInf_tscOpfCost_mono_threshold {n m z ρ : ℕ} (prob : TscOpfProblem n m z ρ)
    {c₁ c₂ : Fin ρ → ℝ} (hc : ∀ r, c₁ r ≤ c₂ r)
    (hne : (prob.withThreshold c₂).tscOpfFeasibleSet.Nonempty)
    (hbdd : BddBelow (prob.dispatchCost '' (prob.withThreshold c₁).tscOpfFeasibleSet)) :
    sInf (prob.dispatchCost '' (prob.withThreshold c₁).tscOpfFeasibleSet) ≤
      sInf (prob.dispatchCost '' (prob.withThreshold c₂).tscOpfFeasibleSet) :=
  PaperLib.Optimization.csInf_le_csInf_of_relaxation
    (tscOpfFeasibleSet_antitone_threshold prob hc) hne hbdd

/-- Infeasibility of TSC-OPF is upward-closed in the stability threshold `c`. -/
theorem empty_tscOpfFeasibleSet_of_le {n m z ρ : ℕ} (prob : TscOpfProblem n m z ρ)
    {c₁ c₂ : Fin ρ → ℝ} (hc : ∀ r, c₁ r ≤ c₂ r)
    (hempty : (prob.withThreshold c₁).tscOpfFeasibleSet = ∅) :
    (prob.withThreshold c₂).tscOpfFeasibleSet = ∅ :=
  Set.eq_empty_of_subset (tscOpfFeasibleSet_antitone_threshold prob hc) hempty

/-- Prices `(π_j, σ_j, α_j)` paid to generator `j` for real power, reactive power, and reserve. -/
@[ext]
structure GeneratorPrices where
  /-- Real-power price `π_j`. -/
  realPrice : ℝ
  /-- Reactive-power price `σ_j`. -/
  reactivePrice : ℝ
  /-- Reserve price `α_j`. -/
  reservePrice : ℝ

/-- Profit objective `π_j g_j + σ_j r_j + α_j h_j - C_j(g_j, r_j)` of generator `j`. -/
def generatorProfit (unit : GeneratorUnit) (prices : GeneratorPrices)
    (x : ℝ × ℝ × ℝ) : ℝ :=
  prices.realPrice * x.1 + prices.reactivePrice * x.2.1 +
    prices.reservePrice * x.2.2 - unit.cost x.1 x.2.1

/-- Definitional unfolding of `generatorProfit`. -/
theorem generatorProfit_def (unit : GeneratorUnit) (prices : GeneratorPrices) :
    generatorProfit unit prices = fun x : ℝ × ℝ × ℝ ↦
      prices.realPrice * x.1 + prices.reactivePrice * x.2.1 +
        prices.reservePrice * x.2.2 - unit.cost x.1 x.2.1  := by rfl

@[simp, grind =]
theorem generatorProfit_apply (unit : GeneratorUnit) (prices : GeneratorPrices)
    (x : ℝ × ℝ × ℝ) :
    generatorProfit unit prices x =
      prices.realPrice * x.1 + prices.reactivePrice * x.2.1 +
        prices.reservePrice * x.2.2 - unit.cost x.1 x.2.1  := by rfl

/-- Global optimality of `(g_j, r_j, h_j)` for generator `j`'s exact non-convex profit
maximization problem over `\mathcal{X}_j`. -/
def IsProfitMaxOptimal (unit : GeneratorUnit) (prices : GeneratorPrices)
    (x : ℝ × ℝ × ℝ) : Prop :=
  x ∈ unit.genFeasibleSet ∧ IsMaxOn (generatorProfit unit prices) unit.genFeasibleSet x

/-- Definitional unfolding of `IsProfitMaxOptimal`. -/
theorem isProfitMaxOptimal_def (unit : GeneratorUnit) (prices : GeneratorPrices)
    (x : ℝ × ℝ × ℝ) :
    IsProfitMaxOptimal unit prices x =
      (x ∈ unit.genFeasibleSet ∧
       IsMaxOn (generatorProfit unit prices) unit.genFeasibleSet x)  := by rfl

@[grind =]
theorem isProfitMaxOptimal_iff (unit : GeneratorUnit) (prices : GeneratorPrices)
    (x : ℝ × ℝ × ℝ) :
    IsProfitMaxOptimal unit prices x ↔
      x ∈ unit.genFeasibleSet ∧
      IsMaxOn (generatorProfit unit prices) unit.genFeasibleSet x := by rfl

/-- Global optimality of `(g_j, r_j, h_j)` for the convex-relaxed generator profit maximization
problem over `unit.genRelaxedSet`. -/
def IsRelaxedProfitMaxOptimal (unit : GeneratorUnit) (prices : GeneratorPrices)
    (x : ℝ × ℝ × ℝ) : Prop :=
  x ∈ unit.genRelaxedSet ∧ IsMaxOn (generatorProfit unit prices) unit.genRelaxedSet x

/-- Definitional unfolding of `IsRelaxedProfitMaxOptimal`. -/
theorem isRelaxedProfitMaxOptimal_def (unit : GeneratorUnit) (prices : GeneratorPrices)
    (x : ℝ × ℝ × ℝ) :
    IsRelaxedProfitMaxOptimal unit prices x =
      (x ∈ unit.genRelaxedSet ∧
       IsMaxOn (generatorProfit unit prices) unit.genRelaxedSet x)  := by rfl

@[grind =]
theorem isRelaxedProfitMaxOptimal_iff (unit : GeneratorUnit) (prices : GeneratorPrices)
    (x : ℝ × ℝ × ℝ) :
    IsRelaxedProfitMaxOptimal unit prices x ↔
      x ∈ unit.genRelaxedSet ∧
      IsMaxOn (generatorProfit unit prices) unit.genRelaxedSet x := by rfl

/-- Exactness of the convex relaxation for generator profit maximization: any point optimal for
the relaxed problem that is feasible for the exact non-convex set `\mathcal{X}_j` is globally
optimal for `\mathcal{X}_j`. -/
theorem isProfitMaxOptimal_of_relaxed {unit : GeneratorUnit} {prices : GeneratorPrices}
    {x : ℝ × ℝ × ℝ} (hx : x ∈ unit.genFeasibleSet)
    (hrel : IsRelaxedProfitMaxOptimal unit prices x) :
    IsProfitMaxOptimal unit prices x := by
  rw [isRelaxedProfitMaxOptimal_iff] at hrel
  rw [isProfitMaxOptimal_iff]
  refine ⟨hx, fun y hy ↦ hrel.2 (unit.genFeasibleSet_subset_genRelaxedSet hy)⟩

/-- Global optimality of `(g_j, r_j, h_j)` for the reserve-free generator profit maximization
problem over `unit.genReserveFreeSet`. -/
def IsReserveFreeProfitMaxOptimal (unit : GeneratorUnit) (prices : GeneratorPrices)
    (x : ℝ × ℝ × ℝ) : Prop :=
  x ∈ unit.genReserveFreeSet ∧
  IsMaxOn (generatorProfit unit prices) unit.genReserveFreeSet x

/-- Definitional unfolding of `IsReserveFreeProfitMaxOptimal`. -/
theorem isReserveFreeProfitMaxOptimal_def (unit : GeneratorUnit) (prices : GeneratorPrices)
    (x : ℝ × ℝ × ℝ) :
    IsReserveFreeProfitMaxOptimal unit prices x =
      (x ∈ unit.genReserveFreeSet ∧
       IsMaxOn (generatorProfit unit prices) unit.genReserveFreeSet x)  := by rfl

@[grind =]
theorem isReserveFreeProfitMaxOptimal_iff (unit : GeneratorUnit) (prices : GeneratorPrices)
    (x : ℝ × ℝ × ℝ) :
    IsReserveFreeProfitMaxOptimal unit prices x ↔
      x ∈ unit.genReserveFreeSet ∧
      IsMaxOn (generatorProfit unit prices) unit.genReserveFreeSet x := by rfl

/-- Proportional two-stage load scaling (Stage 1 of Section V-D1): scales base real and reactive
loads `(dBase, lBase)` by `totalRealLoad / (∑ i, dBase i)`. -/
noncomputable def scaleLoad {n : ℕ} (dBase lBase : Fin n → ℝ) (totalRealLoad : ℝ) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  let factor := totalRealLoad / ∑ i : Fin n, dBase i
  (fun i ↦ factor * dBase i, fun i ↦ factor * lBase i)

/-- Definitional unfolding of `scaleLoad`. -/
theorem scaleLoad_def {n : ℕ} (dBase lBase : Fin n → ℝ) (totalRealLoad : ℝ) :
    scaleLoad dBase lBase totalRealLoad =
      (fun i ↦ (totalRealLoad / ∑ j : Fin n, dBase j) * dBase i,
       fun i ↦ (totalRealLoad / ∑ j : Fin n, dBase j) * lBase i)  := by rfl

@[simp, grind =]
theorem scaleLoad_fst {n : ℕ} (dBase lBase : Fin n → ℝ) (totalRealLoad : ℝ) (i : Fin n) :
    (scaleLoad dBase lBase totalRealLoad).1 i =
      (totalRealLoad / ∑ j : Fin n, dBase j) * dBase i  := by rfl

@[simp, grind =]
theorem scaleLoad_snd {n : ℕ} (dBase lBase : Fin n → ℝ) (totalRealLoad : ℝ) (i : Fin n) :
    (scaleLoad dBase lBase totalRealLoad).2 i =
      (totalRealLoad / ∑ j : Fin n, dBase j) * lBase i  := by rfl

/-- Total real-power load after Stage-1 scaling equals `totalRealLoad` whenever the base real-power
sum is nonzero. -/
theorem sum_scaleLoad_fst {n : ℕ} (dBase lBase : Fin n → ℝ) (totalRealLoad : ℝ)
    (hsum : ∑ i : Fin n, dBase i ≠ 0) :
    ∑ i : Fin n, (scaleLoad dBase lBase totalRealLoad).1 i = totalRealLoad := by
  simp only [scaleLoad_fst, ← Finset.mul_sum]
  exact div_mul_cancel₀ totalRealLoad hsum

/-- Stage-1 proportional load scaling preserves the reactive-to-real power ratio at every bus
when `totalRealLoad ≠ 0` and the base real-power sum is nonzero. -/
theorem scaleLoad_powerFactor_eq {n : ℕ} (dBase lBase : Fin n → ℝ) (totalRealLoad : ℝ)
    (hsum : ∑ i : Fin n, dBase i ≠ 0) (htot : totalRealLoad ≠ 0) (i : Fin n) :
    (scaleLoad dBase lBase totalRealLoad).2 i / (scaleLoad dBase lBase totalRealLoad).1 i =
      lBase i / dBase i := by
  simp only [scaleLoad_fst, scaleLoad_snd]
  have hfac : totalRealLoad / ∑ j : Fin n, dBase j ≠ 0 := div_ne_zero htot hsum
  exact mul_div_mul_left (lBase i) (dBase i) hfac

end Papers.arxiv_2502_01844
