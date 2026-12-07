module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nahid Sultana, M. M. Rizvi, G. M. Wali Ullah,
and Micah Nehring, "A Multiobjective Optimization Framework for Irrigation Water Allocation",
arXiv:2509.19629, https://arxiv.org/abs/2509.19629v3. Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical models, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original authors or copyright holders is implied.
See README.md. -/

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import PaperLib.Optimization.Multiobjective.ShiftedWeightedConstraint
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic.Linarith

/-!
# Irrigation Water Allocation Models: Variables, Objectives, and Feasible Polyhedra

Formalizes the decision variables, hydrological and economic parameters, dependent water-balance
relations, objective functions `f₁` and `f₂`, polyhedral
feasible sets `X` and box/target refinements, topological compactness and
convexity properties, and single- and multi-objective optimization models (Models 1–3:
`\label{eqmathemodel1}`) from Section 5 and Section 6 of `MOPWA.tex`
(`arXiv:2509.19629`).

## Main declarations

* `Papers.arxiv_2509_19629.IrrigationBasin`: canonical crop-and-month irrigation basin
  parameters `(price, surfCost, cropCoeff, evap, rain, pumpCost, varCost, inflow, targetEnvFlow,
  totalPump, totalArea, minArea)`.
* `Papers.arxiv_2509_19629.IrrigationBasin.surfaceAlloc`,
  `Papers.arxiv_2509_19629.IrrigationBasin.netCropWaterReq`,
  `Papers.arxiv_2509_19629.IrrigationBasin.pumpedWater`: surface water allocation
  `Inflow_m - Env.Flow_m` and groundwater pumping `P_m`.
* `Papers.arxiv_2509_19629.IrrigationBasin.netBenefit`,
  `Papers.arxiv_2509_19629.IrrigationBasin.envFlowDeficit`,
  `IrrigationBasin.biObjective`: net agricultural benefit `f₁`, environmental flow deficiency
  `f₂`, and Model 3
  minimization vector `(-f₁, f₂)`.
* `Papers.arxiv_2509_19629.IrrigationBasin.netBenefit_eq_affine`,
  `Papers.arxiv_2509_19629.IrrigationBasin.envFlowDeficit_eq_zero_iff`,
  `Papers.arxiv_2509_19629.IrrigationBasin.envFlowDeficit_le_theoreticalMax`:
  canonical affine form of `f₁`, exact zero-EFD characterization via `\eqref{tarcon}`, and
  theoretical EFD upper bound.
* `Papers.arxiv_2509_19629.IrrigationBasin.rawFeasibleSet`,
  `Papers.arxiv_2509_19629.IrrigationBasin.feasibleSet`,
  `Papers.arxiv_2509_19629.IrrigationBasin.targetConstrainedSet`,
  `Papers.arxiv_2509_19629.IrrigationBasin.boxFeasibleSet`: feasible polyhedra with convexity,
  closedness, and compactness theorems (`isCompact_feasibleSet`, `isCompact_targetConstrainedSet`,
  `isCompact_boxFeasibleSet`).
* `Papers.arxiv_2509_19629.IrrigationBasin.IsModel1Opt`,
  `Papers.arxiv_2509_19629.IrrigationBasin.IsModel1TargetOpt`,
  `Papers.arxiv_2509_19629.IrrigationBasin.IsModel2Opt`,
  `Papers.arxiv_2509_19629.IrrigationBasin.IsModel3EfficientOn`,
  `IrrigationBasin.IsModel3WeaklyEfficientOn`: exact optimization models and LP duality
  bridge (`isModel1Opt_iff_isIneqPrimalOptimal`).

## Source correspondence

* `MOPWA.tex` (`arXiv:2509.19629`), Section 5 (`\label{Moo}`,
  lines 222–368), Section 6 (`\label{NuExp}`, Equation `\eqref{tarcon}`, line 443), and Section 7
  (`\label{MOP}`, Case Study 7.1 `\label{ex2}` box bounds, line 562).

## Formalization Notes

None in the definitions of Section 5; numerical and scalarization discrepancies in
Section 6, Section 7, and the Appendix are
treated in later modules and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2509_19629

open Multiobjective LinearProgramming

/-- Hydrological, agronomic, and economic parameters defining an irrigation water allocation
basin over finite crop type `C` and planning-period (month) type `M`. -/
@[ext]
structure IrrigationBasin (C M : Type*) where
  /-- Crop production price `P_c` (`AUD/ha`). -/
  price : C → ℝ
  /-- Surface water conveyance cost `C_w` (`AUD/GL`). -/
  surfCost : ℝ
  /-- Crop coefficient `K_{cm}` in month `m` (`dimensionless`). -/
  cropCoeff : C → M → ℝ
  /-- Evapotranspiration `ET_m` in month `m` (`GL/ha`). -/
  evap : M → ℝ
  /-- Effective rainfall `R_m` in month `m` (`GL/ha`). -/
  rain : M → ℝ
  /-- Groundwater pumping cost `C_p` (`AUD/GL`). -/
  pumpCost : ℝ
  /-- Variable cultivation cost `Vcost_c` (`AUD/ha`). -/
  varCost : C → ℝ
  /-- Available river inflow `Inflow_m` in month `m` (`GL`). -/
  inflow : M → ℝ
  /-- Minimum required environmental flow target `Tar.Env.Flow_m` in month `m` (`GL`). -/
  targetEnvFlow : M → ℝ
  /-- Total groundwater pumping capacity `T_pump` (`GL`). -/
  totalPump : ℝ
  /-- Total cultivable land area `T_area` (`ha`). -/
  totalArea : ℝ
  /-- Minimum required crop area `min_area` per crop (`ha`). -/
  minArea : ℝ

/-- Row index type for the inequality-LP representation of Model 1 over `C ⊕ M → ℝ`. -/
inductive Model1Constraint (C : Type*)
  | pumpCap
  | totalArea
  | cropMin (c : C)
  deriving DecidableEq

instance (C : Type*) [Fintype C] : Fintype (Model1Constraint C) :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ C)
    { toFun := fun x ↦ match x with
        | .inl () => .pumpCap
        | .inr (.inl ()) => .totalArea
        | .inr (.inr c) => .cropMin c
      invFun := fun x ↦ match x with
        | .pumpCap => .inl ()
        | .totalArea => .inr (.inl ())
        | .cropMin c => .inr (.inr c)
      left_inv := fun x ↦ by rcases x with ⟨⟩ | ⟨⟩ | c <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t hat ih =>
    have hcont : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hat
    rw [hcont]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

namespace IrrigationBasin

section WaterBalance

variable {C M : Type*} (b : IrrigationBasin C M)

/-- Allocated surface water `Allocation_m = Inflow_m - Env.Flow_m` in period `m` (`GL`). -/
def surfaceAlloc (E : M → ℝ) (m : M) : ℝ := b.inflow m - E m

theorem surfaceAlloc_def (E : M → ℝ) (m : M) :
    b.surfaceAlloc E m = b.inflow m - E m := rfl

@[simp, grind =]
theorem surfaceAlloc_apply (E : M → ℝ) (m : M) :
    b.surfaceAlloc E m = b.inflow m - E m := rfl

end WaterBalance

section CropWater

variable {C M : Type*} [Fintype C] (b : IrrigationBasin C M)

/-- Total net crop water demand `∑ c, (K_{cm} * ET_m - R_m) * X_c` in period `m` (`GL`). -/
def netCropWaterReq (X : C → ℝ) (m : M) : ℝ :=
  ∑ c : C, (b.cropCoeff c m * b.evap m - b.rain m) * X c

theorem netCropWaterReq_def (X : C → ℝ) (m : M) :
    b.netCropWaterReq X m = ∑ c : C, (b.cropCoeff c m * b.evap m - b.rain m) * X c := rfl

@[simp, grind =]
theorem netCropWaterReq_apply (X : C → ℝ) (m : M) :
    b.netCropWaterReq X m = ∑ c : C, (b.cropCoeff c m * b.evap m - b.rain m) * X c := rfl

/-- Pumped groundwater `P_m = ∑ c, (K_{cm} * ET_m - R_m) * X_c - Allocation_m` in period `m`
(`GL`). -/
def pumpedWater (X : C → ℝ) (E : M → ℝ) (m : M) : ℝ :=
  b.netCropWaterReq X m - b.surfaceAlloc E m

theorem pumpedWater_def (X : C → ℝ) (E : M → ℝ) (m : M) :
    b.pumpedWater X E m = b.netCropWaterReq X m - b.surfaceAlloc E m := rfl

@[simp, grind =]
theorem pumpedWater_apply (X : C → ℝ) (E : M → ℝ) (m : M) :
    b.pumpedWater X E m =
      (∑ c : C, (b.cropCoeff c m * b.evap m - b.rain m) * X c) - (b.inflow m - E m) := rfl

/-- Exact water-balance decomposition: `P_m(X, E) = netCropWaterReq X m - inflow m + E m`. -/
theorem pumpedWater_eq_add (X : C → ℝ) (E : M → ℝ) (m : M) :
    b.pumpedWater X E m = b.netCropWaterReq X m - b.inflow m + E m := by
  simp only [pumpedWater_apply, netCropWaterReq_apply]; ring

/-- Conservation identity: surface water supply plus groundwater pumping equals crop water
requirement (`netCropWaterReq X m - P_m = Allocation_m`). -/
theorem netCropWaterReq_sub_pumpedWater (X : C → ℝ) (E : M → ℝ) (m : M) :
    b.netCropWaterReq X m - b.pumpedWater X E m = b.surfaceAlloc E m := by
  simp only [pumpedWater_def]; ring

end CropWater

section AnnualFactors

variable {C M : Type*} [Fintype M] (b : IrrigationBasin C M)

/-- Net marginal return per hectare of crop `c` when water is priced at groundwater pumping cost
`C_p`: `P_c - Vcost_c - C_p * ∑ m, (K_{cm} * ET_m - R_m)`. -/
def cropNetMargin (c : C) : ℝ :=
  b.price c - b.varCost c - b.pumpCost * ∑ m : M, (b.cropCoeff c m * b.evap m - b.rain m)

theorem cropNetMargin_def (c : C) :
    b.cropNetMargin c =
      b.price c - b.varCost c - b.pumpCost * ∑ m : M, (b.cropCoeff c m * b.evap m - b.rain m) := rfl

/-- Total annual crop-coefficient water factor for crop `c`: `∑ m, (K_{cm} * ET_m - R_m)`. -/
def annualWaterFactor (c : C) : ℝ :=
  ∑ m : M, (b.cropCoeff c m * b.evap m - b.rain m)

theorem annualWaterFactor_def (c : C) :
    b.annualWaterFactor c = ∑ m : M, (b.cropCoeff c m * b.evap m - b.rain m) := rfl

end AnnualFactors

section NetBenefitProps

variable {C M : Type*} [Fintype C] [Fintype M] (b : IrrigationBasin C M)

/-- First objective `f₁`: total net agricultural benefit (`AUD`), written
directly in terms of crop price, surface-water cost, pumping cost, and variable crop cost. -/
def netBenefit (p : (C → ℝ) × (M → ℝ)) : ℝ :=
  ∑ c : C, b.price c * p.1 c
    - b.surfCost * ∑ m : M, (b.netCropWaterReq p.1 m - b.pumpedWater p.1 p.2 m)
    - b.pumpCost * ∑ m : M, b.pumpedWater p.1 p.2 m
    - ∑ c : C, b.varCost c * p.1 c

theorem netBenefit_def (p : (C → ℝ) × (M → ℝ)) :
    b.netBenefit p =
      ∑ c : C, b.price c * p.1 c
        - b.surfCost * ∑ m : M, (b.netCropWaterReq p.1 m - b.pumpedWater p.1 p.2 m)
        - b.pumpCost * ∑ m : M, b.pumpedWater p.1 p.2 m
        - ∑ c : C, b.varCost c * p.1 c := rfl

/-- Total pumping sum `∑ m, P_m(X, E)` expressed linearly in `X` and `E`. -/
theorem sum_pumpedWater_eq (X : C → ℝ) (E : M → ℝ) :
    ∑ m : M, b.pumpedWater X E m =
      (∑ c : C, b.annualWaterFactor c * X c) - (∑ m : M, b.inflow m) + ∑ m : M, E m := by
  simp only [pumpedWater_eq_add, netCropWaterReq_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have hcomm : ∑ m : M, ∑ c : C, (b.cropCoeff c m * b.evap m - b.rain m) * X c =
      ∑ c : C, b.annualWaterFactor c * X c := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [annualWaterFactor_def, Finset.sum_mul]
  rw [hcomm]

/-- **Canonical affine form of net benefit `f₁`**:
`f₁(X, E) = ∑ c, cropNetMargin c * X_c + (C_p - C_w) * ∑ m, Inflow_m - (C_p - C_w) * ∑ m, E_m`. -/
theorem netBenefit_eq_affine (p : (C → ℝ) × (M → ℝ)) :
    b.netBenefit p =
      (∑ c : C, b.cropNetMargin c * p.1 c)
        + (b.pumpCost - b.surfCost) * (∑ m : M, b.inflow m)
        - (b.pumpCost - b.surfCost) * (∑ m : M, p.2 m) := by
  have h1 : ∑ m : M, (b.netCropWaterReq p.1 m - b.pumpedWater p.1 p.2 m) =
      (∑ m : M, b.inflow m) - ∑ m : M, p.2 m := by
    simp only [netCropWaterReq_sub_pumpedWater, surfaceAlloc_apply, Finset.sum_sub_distrib]
  have h2 := b.sum_pumpedWater_eq p.1 p.2
  simp only [netBenefit_def, h1, h2, cropNetMargin_def, annualWaterFactor_def]
  have h3 : ∑ c : C,
      (b.price c - b.varCost c - b.pumpCost * ∑ m : M, (b.cropCoeff c m * b.evap m - b.rain m)) *
        p.1 c =
      ∑ c : C, b.price c * p.1 c - ∑ c : C, b.varCost c * p.1 c -
        b.pumpCost * ∑ c : C, (∑ m : M, (b.cropCoeff c m * b.evap m - b.rain m)) * p.1 c := by
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [h3]
  ring

/-- Exact difference in net benefit when holding crop areas `X` fixed and changing environmental
flows from `E₁` to `E₂`. -/
theorem netBenefit_sub_eq_of_eq_crops (X : C → ℝ) (E₁ E₂ : M → ℝ) :
    b.netBenefit (X, E₁) - b.netBenefit (X, E₂) =
      (b.pumpCost - b.surfCost) * ∑ m : M, (E₂ m - E₁ m) := by
  simp only [netBenefit_eq_affine, Finset.sum_sub_distrib]
  ring

/-- `netBenefit` is continuous on `(C → ℝ) × (M → ℝ)`. -/
theorem continuous_netBenefit : Continuous b.netBenefit := by
  have heq : b.netBenefit = fun p ↦
      (∑ c : C, b.cropNetMargin c * p.1 c)
        + (b.pumpCost - b.surfCost) * (∑ m : M, b.inflow m)
        - (b.pumpCost - b.surfCost) * (∑ m : M, p.2 m) :=
    funext b.netBenefit_eq_affine
  rw [heq]
  refine Continuous.sub (Continuous.add ?_ continuous_const) (continuous_const.mul ?_)
  · exact continuous_finset_sum_real Finset.univ
      (fun c (p : (C → ℝ) × (M → ℝ)) ↦ b.cropNetMargin c * p.1 c) fun c _ ↦
      continuous_const.mul ((continuous_apply c).comp continuous_fst)
  · exact continuous_finset_sum_real Finset.univ
      (fun m (p : (C → ℝ) × (M → ℝ)) ↦ p.2 m) fun m _ ↦
      (continuous_apply m).comp continuous_snd

/-- `netBenefit` is an affine functional on `(C → ℝ) × (M → ℝ)`. -/
theorem affine_netBenefit_comb (p₁ p₂ : (C → ℝ) × (M → ℝ)) (a₁ a₂ : ℝ) (hsum : a₁ + a₂ = 1) :
    b.netBenefit (a₁ • p₁ + a₂ • p₂) = a₁ * b.netBenefit p₁ + a₂ * b.netBenefit p₂ := by
  simp only [netBenefit_eq_affine, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  have h1 : ∑ c : C, b.cropNetMargin c * ((a₁ • p₁).1 c + (a₂ • p₂).1 c) =
      a₁ * ∑ c : C, b.cropNetMargin c * p₁.1 c + a₂ * ∑ c : C, b.cropNetMargin c * p₂.1 c := by
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ ↦ by ring)
      (Finset.sum_congr rfl fun c _ ↦ by ring)
  have h2 : ∑ m : M, ((a₁ • p₁).2 m + (a₂ • p₂).2 m) =
      a₁ * ∑ m : M, p₁.2 m + a₂ * ∑ m : M, p₂.2 m := by
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1, h2]
  have hid : (b.pumpCost - b.surfCost) * ∑ m : M, b.inflow m =
      (a₁ + a₂) * ((b.pumpCost - b.surfCost) * ∑ m : M, b.inflow m) := by
    rw [hsum, one_mul]
  linarith

end NetBenefitProps

section EFDProperties

variable {C M : Type*} [Fintype M] (b : IrrigationBasin C M)

/-- Second objective `f₂`: total Environmental Flow Deficiency (`EFD`, in `GL`),
`∑ m, max (Tar.Env.Flow_m - Env.Flow_m) 0`. -/
def envFlowDeficit (E : M → ℝ) : ℝ :=
  ∑ m : M, max (b.targetEnvFlow m - E m) 0

theorem envFlowDeficit_def (E : M → ℝ) :
    b.envFlowDeficit E = ∑ m : M, max (b.targetEnvFlow m - E m) 0 := rfl

/-- Theoretical maximum EFD when all environmental releases are zero:
`∑ m, max (Tar.Env.Flow_m) 0`. -/
def theoreticalMaxEFD : ℝ := ∑ m : M, max (b.targetEnvFlow m) 0

theorem theoreticalMaxEFD_def :
    b.theoreticalMaxEFD = ∑ m : M, max (b.targetEnvFlow m) 0 := rfl

/-- Environmental flow deficiency `f₂` is always nonnegative. -/
theorem envFlowDeficit_nonneg (E : M → ℝ) : 0 ≤ b.envFlowDeficit E :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- `f₂(E) = 0` if and only if every period meets the target flow constraint `\eqref{tarcon}`
(`Tar.Env.Flow_m ≤ Env.Flow_m`). -/
theorem envFlowDeficit_eq_zero_iff (E : M → ℝ) :
    b.envFlowDeficit E = 0 ↔ ∀ m : M, b.targetEnvFlow m ≤ E m := by
  rw [envFlowDeficit_def, Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ le_max_right _ _]
  simp

/-- `f₂` is antitone (nonincreasing) with respect to the pointwise order on environmental flows. -/
theorem antitone_envFlowDeficit : Antitone b.envFlowDeficit := fun _ _ hle ↦
  Finset.sum_le_sum fun m _ ↦ max_le_max (sub_le_sub_left (hle m) _) le_rfl

/-- `f₂(0) = ∑ m, max (Tar.Env.Flow_m) 0 = theoreticalMaxEFD`. -/
theorem envFlowDeficit_zero :
    b.envFlowDeficit 0 = b.theoreticalMaxEFD := by
  simp [envFlowDeficit_def, theoreticalMaxEFD_def]

/-- For every nonnegative environmental flow `E ≥ 0`, EFD is bounded above by
`theoreticalMaxEFD` (attaining `1200 GL` when `|M| = 12` and `Tar.Env.Flow_m = 100`). -/
theorem envFlowDeficit_le_theoreticalMax {E : M → ℝ} (hE : ∀ m, 0 ≤ E m) :
    b.envFlowDeficit E ≤ b.theoreticalMaxEFD :=
  (b.antitone_envFlowDeficit hE).trans_eq b.envFlowDeficit_zero

/-- For nonnegative `E ≥ 0`, `f₂(E) = theoreticalMaxEFD` if and only if `E m = 0` in every
period with positive target `0 < Tar.Env.Flow_m`. -/
theorem envFlowDeficit_eq_theoreticalMax_iff {E : M → ℝ} (hE : ∀ m, 0 ≤ E m) :
    b.envFlowDeficit E = b.theoreticalMaxEFD ↔
      ∀ m : M, 0 < b.targetEnvFlow m → E m = 0 := by
  rw [envFlowDeficit_def, theoreticalMaxEFD_def]
  have hle : ∀ m ∈ (Finset.univ : Finset M),
      max (b.targetEnvFlow m - E m) 0 ≤ max (b.targetEnvFlow m) 0 := fun m _ ↦
    max_le_max (sub_le_self _ (hE m)) le_rfl
  rw [eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib,
    Finset.sum_eq_zero_iff_of_nonneg fun m hm ↦ sub_nonneg.mpr (hle m hm)]
  constructor
  · intro h m hpos
    have hm := (sub_eq_zero.mp (h m (Finset.mem_univ m))).symm
    by_contra hne
    have hEm_pos : 0 < E m := lt_of_le_of_ne (hE m) (Ne.symm hne)
    have hlt : max (b.targetEnvFlow m - E m) 0 < max (b.targetEnvFlow m) 0 :=
      max_lt_iff.mpr ⟨lt_max_of_lt_left (sub_lt_self _ hEm_pos), lt_max_of_lt_left hpos⟩
    exact hlt.ne hm
  · intro h m _
    rw [sub_eq_zero]
    by_cases hpos : 0 < b.targetEnvFlow m
    · rw [h m hpos, sub_zero]
    · have hle0 : b.targetEnvFlow m ≤ 0 := not_lt.mp hpos
      have hsub0 : b.targetEnvFlow m - E m ≤ 0 := sub_nonpos.mpr (hle0.trans (hE m))
      rw [max_eq_right hsub0, max_eq_right hle0]

/-- `envFlowDeficit` is convex on `Set.univ`. -/
theorem convexOn_envFlowDeficit : ConvexOn ℝ Set.univ b.envFlowDeficit := by
  refine ⟨convex_univ, fun E₁ _ E₂ _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  simp only [envFlowDeficit_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hcomb : b.targetEnvFlow m - (t₁ • E₁ + t₂ • E₂) m =
      t₁ * (b.targetEnvFlow m - E₁ m) + t₂ * (b.targetEnvFlow m - E₂ m) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc b.targetEnvFlow m - (t₁ * E₁ m + t₂ * E₂ m)
        = (t₁ + t₂) * b.targetEnvFlow m - (t₁ * E₁ m + t₂ * E₂ m) := by rw [hsum, one_mul]
      _ = t₁ * (b.targetEnvFlow m - E₁ m) + t₂ * (b.targetEnvFlow m - E₂ m) := by ring
  rw [hcomb]
  exact max_le
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₁)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₂))
    (add_nonneg (mul_nonneg ht₁ (le_max_right _ _)) (mul_nonneg ht₂ (le_max_right _ _)))

/-- `envFlowDeficit` is continuous on `M → ℝ`. -/
theorem continuous_envFlowDeficit : Continuous b.envFlowDeficit :=
  continuous_finset_sum_real Finset.univ
    (fun m (E : M → ℝ) ↦ max (b.targetEnvFlow m - E m) 0) fun m _ ↦
      Continuous.max (continuous_const.sub (continuous_apply m)) continuous_const

end EFDProperties

section BiObjectiveDef

variable {C M : Type*} [Fintype C] [Fintype M] (b : IrrigationBasin C M)

/-- Multiobjective minimization vector `(-f₁(X, E), f₂(E))` for Model 3. -/
def biObjective (p : (C → ℝ) × (M → ℝ)) : Fin 2 → ℝ :=
  ![-b.netBenefit p, b.envFlowDeficit p.2]

theorem biObjective_def (p : (C → ℝ) × (M → ℝ)) :
    b.biObjective p = ![-b.netBenefit p, b.envFlowDeficit p.2] := rfl

@[simp, grind =]
theorem biObjective_zero (p : (C → ℝ) × (M → ℝ)) :
    b.biObjective p 0 = -b.netBenefit p := rfl

@[simp, grind =]
theorem biObjective_one (p : (C → ℝ) × (M → ℝ)) :
    b.biObjective p 1 = b.envFlowDeficit p.2 := rfl

/-- Continuity of each coordinate of `biObjective`. -/
theorem continuous_biObjective_coord (i : Fin 2) : Continuous (fun p ↦ b.biObjective p i) := by
  fin_cases i
  · exact b.continuous_netBenefit.neg
  · exact b.continuous_envFlowDeficit.comp continuous_snd

end BiObjectiveDef

section FeasibleSets

variable {C M : Type*} [Fintype C] [Fintype M] (b : IrrigationBasin C M)

/-- The polyhedral set `X` (`lines 306–308`):
`∑ m, P_m ≤ T_pump`, `min_area ≤ X_c`, and `∑ c, X_c ≤ T_area`. -/
def rawFeasibleSet : Set ((C → ℝ) × (M → ℝ)) :=
  {p | (∑ m : M, b.pumpedWater p.1 p.2 m ≤ b.totalPump) ∧
    (∀ c : C, b.minArea ≤ p.1 c) ∧ (∑ c : C, p.1 c ≤ b.totalArea)}

theorem rawFeasibleSet_def :
    b.rawFeasibleSet =
      {p | (∑ m : M, b.pumpedWater p.1 p.2 m ≤ b.totalPump) ∧
        (∀ c : C, b.minArea ≤ p.1 c) ∧ (∑ c : C, p.1 c ≤ b.totalArea)} := rfl

@[simp, grind =]
theorem mem_rawFeasibleSet_iff {p : (C → ℝ) × (M → ℝ)} :
    p ∈ b.rawFeasibleSet ↔
      (∑ m : M, b.pumpedWater p.1 p.2 m ≤ b.totalPump) ∧
        (∀ c : C, b.minArea ≤ p.1 c) ∧ (∑ c : C, p.1 c ≤ b.totalArea) := Iff.rfl

/-- The full feasible set of Models 1–3 (`lines 302, 307, 322, 355`), intersecting `X` with
nonnegativity `X_c ≥ 0` and `Env.Flow_m ≥ 0`. -/
def feasibleSet : Set ((C → ℝ) × (M → ℝ)) :=
  {p | p ∈ b.rawFeasibleSet ∧ (∀ c : C, 0 ≤ p.1 c) ∧ (∀ m : M, 0 ≤ p.2 m)}

theorem feasibleSet_def :
    b.feasibleSet =
      {p | p ∈ b.rawFeasibleSet ∧ (∀ c : C, 0 ≤ p.1 c) ∧ (∀ m : M, 0 ≤ p.2 m)} := rfl

@[simp, grind =]
theorem mem_feasibleSet_iff {p : (C → ℝ) × (M → ℝ)} :
    p ∈ b.feasibleSet ↔
      (∑ m : M, b.pumpedWater p.1 p.2 m ≤ b.totalPump) ∧
        (∀ c : C, b.minArea ≤ p.1 c) ∧ (∑ c : C, p.1 c ≤ b.totalArea) ∧
        (∀ c : C, 0 ≤ p.1 c) ∧ (∀ m : M, 0 ≤ p.2 m) := by
  simp only [feasibleSet_def, Set.mem_ofPred_eq, mem_rawFeasibleSet_iff, and_assoc]

/-- When `0 ≤ min_area`, nonnegativity of `X_c` is redundant in `feasibleSet`. -/
theorem mem_feasibleSet_iff_of_minArea_nonneg (hmin : 0 ≤ b.minArea) {p : (C → ℝ) × (M → ℝ)} :
    p ∈ b.feasibleSet ↔ p ∈ b.rawFeasibleSet ∧ ∀ m : M, 0 ≤ p.2 m := by
  simp only [mem_feasibleSet_iff, mem_rawFeasibleSet_iff]
  exact ⟨fun ⟨hp, hmin', htot, _, hE⟩ ↦ ⟨⟨hp, hmin', htot⟩, hE⟩,
    fun ⟨⟨hp, hmin', htot⟩, hE⟩ ↦ ⟨hp, hmin', htot, fun c ↦ hmin.trans (hmin' c), hE⟩⟩

/-- Target-constrained feasible set (`\eqref{tarcon}`, line 443): `p ∈ feasibleSet` satisfying
`Tar.Env.Flow_m ≤ Env.Flow_m` for every period `m`. -/
def targetConstrainedSet : Set ((C → ℝ) × (M → ℝ)) :=
  {p ∈ b.feasibleSet | ∀ m : M, b.targetEnvFlow m ≤ p.2 m}

theorem targetConstrainedSet_def :
    b.targetConstrainedSet = {p ∈ b.feasibleSet | ∀ m : M, b.targetEnvFlow m ≤ p.2 m} := rfl

@[simp, grind =]
theorem mem_targetConstrainedSet_iff {p : (C → ℝ) × (M → ℝ)} :
    p ∈ b.targetConstrainedSet ↔ p ∈ b.feasibleSet ∧ ∀ m : M, b.targetEnvFlow m ≤ p.2 m :=
  Iff.rfl

/-- `targetConstrainedSet` equals `{p ∈ feasibleSet | envFlowDeficit p.2 = 0}`. -/
theorem targetConstrainedSet_eq_zero_efd :
    b.targetConstrainedSet = {p ∈ b.feasibleSet | b.envFlowDeficit p.2 = 0} := by
  ext p; simp only [Set.mem_ofPred_eq, mem_targetConstrainedSet_iff, b.envFlowDeficit_eq_zero_iff]

theorem targetConstrainedSet_subset : b.targetConstrainedSet ⊆ b.feasibleSet := fun _ hp ↦ hp.1

/-- Box-bounded feasible set (`lines 475, 562`), imposing uniform per-crop upper bound
`X_c ≤ maxCropArea` (e.g. `5000 ha`) and per-month environmental flow upper bound
`E_m ≤ maxEnvFlow` (e.g. `300 GL`). -/
def boxFeasibleSet (maxCropArea maxEnvFlow : ℝ) : Set ((C → ℝ) × (M → ℝ)) :=
  {p ∈ b.feasibleSet | (∀ c : C, p.1 c ≤ maxCropArea) ∧ (∀ m : M, p.2 m ≤ maxEnvFlow)}

theorem boxFeasibleSet_def (maxCropArea maxEnvFlow : ℝ) :
    b.boxFeasibleSet maxCropArea maxEnvFlow =
      {p ∈ b.feasibleSet | (∀ c : C, p.1 c ≤ maxCropArea) ∧ (∀ m : M, p.2 m ≤ maxEnvFlow)} :=
  rfl

@[simp, grind =]
theorem mem_boxFeasibleSet_iff {maxCropArea maxEnvFlow : ℝ} {p : (C → ℝ) × (M → ℝ)} :
    p ∈ b.boxFeasibleSet maxCropArea maxEnvFlow ↔
      p ∈ b.feasibleSet ∧ (∀ c : C, p.1 c ≤ maxCropArea) ∧ (∀ m : M, p.2 m ≤ maxEnvFlow) :=
  Iff.rfl

theorem boxFeasibleSet_subset (maxCropArea maxEnvFlow : ℝ) :
    b.boxFeasibleSet maxCropArea maxEnvFlow ⊆ b.feasibleSet := fun _ hp ↦ hp.1

/-- `feasibleSet` is convex. -/
theorem convex_feasibleSet : Convex ℝ b.feasibleSet := by
  rintro p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ hsum
  simp only [mem_feasibleSet_iff] at hp₁ hp₂ ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hlin : ∑ m : M, b.pumpedWater (t₁ • p₁ + t₂ • p₂).1 (t₁ • p₁ + t₂ • p₂).2 m =
        t₁ * (∑ m : M, b.pumpedWater p₁.1 p₁.2 m) +
          t₂ * (∑ m : M, b.pumpedWater p₂.1 p₂.2 m) := by
      simp only [sum_pumpedWater_eq, Prod.fst_add, Prod.snd_add, Pi.add_apply]
      have hx : ∑ c : C, b.annualWaterFactor c * ((t₁ • p₁).1 c + (t₂ • p₂).1 c) =
          t₁ * ∑ c : C, b.annualWaterFactor c * p₁.1 c +
            t₂ * ∑ c : C, b.annualWaterFactor c * p₂.1 c := by
        simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ ↦ by ring)
          (Finset.sum_congr rfl fun c _ ↦ by ring)
      have he : ∑ m : M, ((t₁ • p₁).2 m + (t₂ • p₂).2 m) =
          t₁ * ∑ m : M, p₁.2 m + t₂ * ∑ m : M, p₂.2 m := by
        simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
      rw [hx, he]
      have hin : ∑ m : M, b.inflow m = (t₁ + t₂) * ∑ m : M, b.inflow m := by
        rw [hsum, one_mul]
      linarith
    rw [hlin]
    calc t₁ * (∑ m : M, b.pumpedWater p₁.1 p₁.2 m) + t₂ * (∑ m : M, b.pumpedWater p₂.1 p₂.2 m)
        ≤ t₁ * b.totalPump + t₂ * b.totalPump :=
          add_le_add (mul_le_mul_of_nonneg_left hp₁.1 ht₁) (mul_le_mul_of_nonneg_left hp₂.1 ht₂)
      _ = b.totalPump := by rw [← add_mul, hsum, one_mul]
  · intro c
    calc b.minArea = (t₁ + t₂) * b.minArea := by rw [hsum, one_mul]
      _ = t₁ * b.minArea + t₂ * b.minArea := add_mul _ _ _
      _ ≤ t₁ * p₁.1 c + t₂ * p₂.1 c :=
          add_le_add (mul_le_mul_of_nonneg_left (hp₁.2.1 c) ht₁)
            (mul_le_mul_of_nonneg_left (hp₂.2.1 c) ht₂)
  · have hsum_x : ∑ c : C, (t₁ • p₁ + t₂ • p₂).1 c =
        t₁ * (∑ c : C, p₁.1 c) + t₂ * (∑ c : C, p₂.1 c) := by
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_x]
    calc t₁ * (∑ c : C, p₁.1 c) + t₂ * (∑ c : C, p₂.1 c)
        ≤ t₁ * b.totalArea + t₂ * b.totalArea :=
          add_le_add (mul_le_mul_of_nonneg_left hp₁.2.2.1 ht₁)
            (mul_le_mul_of_nonneg_left hp₂.2.2.1 ht₂)
      _ = b.totalArea := by rw [← add_mul, hsum, one_mul]
  · intro c
    exact add_nonneg (mul_nonneg ht₁ (hp₁.2.2.2.1 c)) (mul_nonneg ht₂ (hp₂.2.2.2.1 c))
  · intro m
    exact add_nonneg (mul_nonneg ht₁ (hp₁.2.2.2.2 m)) (mul_nonneg ht₂ (hp₂.2.2.2.2 m))

/-- `feasibleSet` is closed in `(C → ℝ) × (M → ℝ)`. -/
theorem isClosed_feasibleSet : IsClosed b.feasibleSet := by
  have heq : b.feasibleSet =
      {p : (C → ℝ) × (M → ℝ) | ∑ m : M, b.pumpedWater p.1 p.2 m ≤ b.totalPump} ∩
        (⋂ c : C, {p | b.minArea ≤ p.1 c}) ∩
        {p | ∑ c : C, p.1 c ≤ b.totalArea} ∩
        (⋂ c : C, {p | 0 ≤ p.1 c}) ∩
        (⋂ m : M, {p | 0 ≤ p.2 m}) := by
    ext p
    simp only [mem_feasibleSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_) ?_
  · have hcont : Continuous (fun p : (C → ℝ) × (M → ℝ) ↦ ∑ m : M, b.pumpedWater p.1 p.2 m) := by
      simp only [sum_pumpedWater_eq]
      refine Continuous.add (Continuous.sub ?_ continuous_const) ?_
      · exact continuous_finset_sum_real Finset.univ
          (fun c (p : (C → ℝ) × (M → ℝ)) ↦ b.annualWaterFactor c * p.1 c) fun c _ ↦
            continuous_const.mul ((continuous_apply c).comp continuous_fst)
      · exact continuous_finset_sum_real Finset.univ
          (fun m (p : (C → ℝ) × (M → ℝ)) ↦ p.2 m) fun m _ ↦
            (continuous_apply m).comp continuous_snd
    exact isClosed_Iic.preimage hcont
  · exact isClosed_iInter fun c ↦
      isClosed_Ici.preimage ((continuous_apply c).comp continuous_fst)
  · exact isClosed_Iic.preimage
      (continuous_finset_sum_real Finset.univ (fun c (p : (C → ℝ) × (M → ℝ)) ↦ p.1 c)
        fun c _ ↦ (continuous_apply c).comp continuous_fst)
  · exact isClosed_iInter fun c ↦
      isClosed_Ici.preimage ((continuous_apply c).comp continuous_fst)
  · exact isClosed_iInter fun m ↦
      isClosed_Ici.preimage ((continuous_apply m).comp continuous_snd)

/-- On `feasibleSet`, every coordinate `p.1 c` lies in `[0, max totalArea 0]` and every
environmental flow `p.2 m` lies in `[0, B]` where
`B = max (totalPump + ∑ m, inflow m + max totalArea 0 * ∑ c, |annualWaterFactor c|) 0`,
yielding a concrete bounding hypercube. -/
theorem feasibleSet_subset_pi_Icc :
    ∃ B : ℝ, 0 ≤ B ∧ b.feasibleSet ⊆
      (Set.pi Set.univ fun _ : C ↦ Set.Icc (0 : ℝ) (max b.totalArea 0)) ×ˢ
        (Set.pi Set.univ fun _ : M ↦ Set.Icc (0 : ℝ) B) := by
  let A : ℝ := max b.totalArea 0
  let B : ℝ := max (b.totalPump + (∑ m : M, b.inflow m) + A * ∑ c : C, |b.annualWaterFactor c|) 0
  refine ⟨B, le_max_right _ _, fun p hp ↦ ?_⟩
  rw [mem_feasibleSet_iff] at hp
  rcases hp with ⟨hpump, _, htot, hX, hE⟩
  refine ⟨fun c _ ↦ ⟨hX c, ?_⟩, fun m _ ↦ ⟨hE m, ?_⟩⟩
  · calc p.1 c ≤ ∑ c' : C, p.1 c' :=
          Finset.single_le_sum (fun c' _ ↦ hX c') (Finset.mem_univ c)
      _ ≤ b.totalArea := htot
      _ ≤ A := le_max_left _ _
  · rw [b.sum_pumpedWater_eq] at hpump
    have hneg_le : -(∑ c : C, b.annualWaterFactor c * p.1 c) ≤
        A * ∑ c : C, |b.annualWaterFactor c| := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      have hXc_le : p.1 c ≤ A :=
        (Finset.single_le_sum (fun c' _ ↦ hX c') (Finset.mem_univ c)).trans
          (htot.trans (le_max_left _ _))
      calc -(b.annualWaterFactor c * p.1 c) ≤ |b.annualWaterFactor c * p.1 c| := neg_le_abs _
        _ = |b.annualWaterFactor c| * |p.1 c| := abs_mul _ _
        _ = |b.annualWaterFactor c| * p.1 c := by rw [abs_of_nonneg (hX c)]
        _ ≤ |b.annualWaterFactor c| * A := mul_le_mul_of_nonneg_left hXc_le (abs_nonneg _)
        _ = A * |b.annualWaterFactor c| := mul_comm _ _
    calc p.2 m ≤ ∑ m' : M, p.2 m' :=
          Finset.single_le_sum (fun m' _ ↦ hE m') (Finset.mem_univ m)
      _ ≤ b.totalPump + (∑ m' : M, b.inflow m') + A * ∑ c : C, |b.annualWaterFactor c| := by
          linarith
      _ ≤ B := le_max_left _ _

/-- `feasibleSet` is compact in `(C → ℝ) × (M → ℝ)`. -/
theorem isCompact_feasibleSet : IsCompact b.feasibleSet := by
  obtain ⟨B, -, hsub⟩ := b.feasibleSet_subset_pi_Icc
  have hbox : IsCompact
      ((Set.pi Set.univ fun _ : C ↦ Set.Icc (0 : ℝ) (max b.totalArea 0)) ×ˢ
        (Set.pi Set.univ fun _ : M ↦ Set.Icc (0 : ℝ) B)) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  exact hbox.of_isClosed_subset b.isClosed_feasibleSet hsub

/-- `targetConstrainedSet` is closed, convex, and compact. -/
theorem isClosed_targetConstrainedSet : IsClosed b.targetConstrainedSet := by
  have heq : b.targetConstrainedSet =
      b.feasibleSet ∩ ⋂ m : M, {p : (C → ℝ) × (M → ℝ) | b.targetEnvFlow m ≤ p.2 m} := by
    ext p; simp only [mem_targetConstrainedSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [heq]
  exact b.isClosed_feasibleSet.inter (isClosed_iInter fun m ↦
    isClosed_Ici.preimage ((continuous_apply m).comp continuous_snd))

theorem convex_targetConstrainedSet : Convex ℝ b.targetConstrainedSet := by
  rintro p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ hsum
  refine ⟨b.convex_feasibleSet hp₁.1 hp₂.1 ht₁ ht₂ hsum, fun m ↦ ?_⟩
  calc b.targetEnvFlow m = (t₁ + t₂) * b.targetEnvFlow m := by rw [hsum, one_mul]
    _ = t₁ * b.targetEnvFlow m + t₂ * b.targetEnvFlow m := add_mul _ _ _
    _ ≤ t₁ * p₁.2 m + t₂ * p₂.2 m :=
        add_le_add (mul_le_mul_of_nonneg_left (hp₁.2 m) ht₁)
          (mul_le_mul_of_nonneg_left (hp₂.2 m) ht₂)

theorem isCompact_targetConstrainedSet : IsCompact b.targetConstrainedSet :=
  b.isCompact_feasibleSet.of_isClosed_subset b.isClosed_targetConstrainedSet
    b.targetConstrainedSet_subset

/-- `boxFeasibleSet maxCropArea maxEnvFlow` is closed, convex, and compact. -/
theorem isClosed_boxFeasibleSet (maxCropArea maxEnvFlow : ℝ) :
    IsClosed (b.boxFeasibleSet maxCropArea maxEnvFlow) := by
  have heq : b.boxFeasibleSet maxCropArea maxEnvFlow =
      b.feasibleSet ∩
        (⋂ c : C, {p : (C → ℝ) × (M → ℝ) | p.1 c ≤ maxCropArea}) ∩
        (⋂ m : M, {p : (C → ℝ) × (M → ℝ) | p.2 m ≤ maxEnvFlow}) := by
    ext p
    simp only [mem_boxFeasibleSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact (b.isClosed_feasibleSet.inter (isClosed_iInter fun c ↦
    isClosed_Iic.preimage ((continuous_apply c).comp continuous_fst))).inter
    (isClosed_iInter fun m ↦ isClosed_Iic.preimage ((continuous_apply m).comp continuous_snd))

theorem convex_boxFeasibleSet (maxCropArea maxEnvFlow : ℝ) :
    Convex ℝ (b.boxFeasibleSet maxCropArea maxEnvFlow) := by
  rintro p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ hsum
  refine ⟨b.convex_feasibleSet hp₁.1 hp₂.1 ht₁ ht₂ hsum, fun c ↦ ?_, fun m ↦ ?_⟩
  · calc (t₁ • p₁ + t₂ • p₂).1 c = t₁ * p₁.1 c + t₂ * p₂.1 c := rfl
      _ ≤ t₁ * maxCropArea + t₂ * maxCropArea :=
          add_le_add (mul_le_mul_of_nonneg_left (hp₁.2.1 c) ht₁)
            (mul_le_mul_of_nonneg_left (hp₂.2.1 c) ht₂)
      _ = maxCropArea := by rw [← add_mul, hsum, one_mul]
  · calc (t₁ • p₁ + t₂ • p₂).2 m = t₁ * p₁.2 m + t₂ * p₂.2 m := rfl
      _ ≤ t₁ * maxEnvFlow + t₂ * maxEnvFlow :=
          add_le_add (mul_le_mul_of_nonneg_left (hp₁.2.2 m) ht₁)
            (mul_le_mul_of_nonneg_left (hp₂.2.2 m) ht₂)
      _ = maxEnvFlow := by rw [← add_mul, hsum, one_mul]

theorem isCompact_boxFeasibleSet (maxCropArea maxEnvFlow : ℝ) :
    IsCompact (b.boxFeasibleSet maxCropArea maxEnvFlow) :=
  b.isCompact_feasibleSet.of_isClosed_subset (b.isClosed_boxFeasibleSet maxCropArea maxEnvFlow)
    (b.boxFeasibleSet_subset maxCropArea maxEnvFlow)

end FeasibleSets

section ModelsAndDuality

variable {C M : Type*} [Fintype C] [Fintype M] (b : IrrigationBasin C M)

/-- **Model 1**: `pStar` maximizes net benefit `f₁` over `feasibleSet`. -/
def IsModel1Opt (pStar : (C → ℝ) × (M → ℝ)) : Prop :=
  pStar ∈ b.feasibleSet ∧ IsMaxOn b.netBenefit b.feasibleSet pStar

theorem isModel1Opt_def (pStar : (C → ℝ) × (M → ℝ)) :
    b.IsModel1Opt pStar = (pStar ∈ b.feasibleSet ∧ IsMaxOn b.netBenefit b.feasibleSet pStar) := rfl

@[simp, grind =]
theorem isModel1Opt_iff {pStar : (C → ℝ) × (M → ℝ)} :
    b.IsModel1Opt pStar ↔ pStar ∈ b.feasibleSet ∧ IsMaxOn b.netBenefit b.feasibleSet pStar :=
  Iff.rfl

/-- **Model 1 under `\eqref{tarcon}`**: `pStar` maximizes net benefit `f₁` over
`targetConstrainedSet`. -/
def IsModel1TargetOpt (pStar : (C → ℝ) × (M → ℝ)) : Prop :=
  pStar ∈ b.targetConstrainedSet ∧ IsMaxOn b.netBenefit b.targetConstrainedSet pStar

theorem isModel1TargetOpt_def (pStar : (C → ℝ) × (M → ℝ)) :
    b.IsModel1TargetOpt pStar =
      (pStar ∈ b.targetConstrainedSet ∧ IsMaxOn b.netBenefit b.targetConstrainedSet pStar) := rfl

@[simp, grind =]
theorem isModel1TargetOpt_iff {pStar : (C → ℝ) × (M → ℝ)} :
    b.IsModel1TargetOpt pStar ↔
      pStar ∈ b.targetConstrainedSet ∧ IsMaxOn b.netBenefit b.targetConstrainedSet pStar :=
  Iff.rfl

/-- **Model 2**: `pStar` minimizes environmental flow deficiency `f₂`
over `feasibleSet`. -/
def IsModel2Opt (pStar : (C → ℝ) × (M → ℝ)) : Prop :=
  pStar ∈ b.feasibleSet ∧ IsMinOn (fun p ↦ b.envFlowDeficit p.2) b.feasibleSet pStar

theorem isModel2Opt_def (pStar : (C → ℝ) × (M → ℝ)) :
    b.IsModel2Opt pStar =
      (pStar ∈ b.feasibleSet ∧ IsMinOn (fun p ↦ b.envFlowDeficit p.2) b.feasibleSet pStar) := rfl

@[simp, grind =]
theorem isModel2Opt_iff {pStar : (C → ℝ) × (M → ℝ)} :
    b.IsModel2Opt pStar ↔
      pStar ∈ b.feasibleSet ∧ IsMinOn (fun p ↦ b.envFlowDeficit p.2) b.feasibleSet pStar :=
  Iff.rfl

/-- **Model 3**: `pStar` is Pareto efficient for `(-f₁, f₂)` over a
feasible subset `S` (such as `b.feasibleSet` or `b.boxFeasibleSet maxCropArea maxEnvFlow`). -/
def IsModel3EfficientOn (S : Set ((C → ℝ) × (M → ℝ))) (pStar : (C → ℝ) × (M → ℝ)) : Prop :=
  IsEfficient S b.biObjective pStar

theorem isModel3EfficientOn_def (S : Set ((C → ℝ) × (M → ℝ))) (pStar : (C → ℝ) × (M → ℝ)) :
    b.IsModel3EfficientOn S pStar = IsEfficient S b.biObjective pStar := rfl

@[simp, grind =]
theorem isModel3EfficientOn_iff {S : Set ((C → ℝ) × (M → ℝ))} {pStar : (C → ℝ) × (M → ℝ)} :
    b.IsModel3EfficientOn S pStar ↔ IsEfficient S b.biObjective pStar := Iff.rfl

/-- Weak Pareto efficiency for Model 3 `(-f₁, f₂)` on `S`. -/
def IsModel3WeaklyEfficientOn (S : Set ((C → ℝ) × (M → ℝ))) (pStar : (C → ℝ) × (M → ℝ)) : Prop :=
  IsWeaklyEfficient S b.biObjective pStar

theorem isModel3WeaklyEfficientOn_def (S : Set ((C → ℝ) × (M → ℝ))) (pStar : (C → ℝ) × (M → ℝ)) :
    b.IsModel3WeaklyEfficientOn S pStar = IsWeaklyEfficient S b.biObjective pStar := rfl

@[simp, grind =]
theorem isModel3WeaklyEfficientOn_iff {S : Set ((C → ℝ) × (M → ℝ))} {pStar : (C → ℝ) × (M → ℝ)} :
    b.IsModel3WeaklyEfficientOn S pStar ↔ IsWeaklyEfficient S b.biObjective pStar := Iff.rfl

/-- Pareto efficiency implies weak Pareto efficiency for Model 3 on any feasible subset `S`. -/
theorem IsModel3EfficientOn.isModel3WeaklyEfficientOn {S : Set ((C → ℝ) × (M → ℝ))}
    {pStar : (C → ℝ) × (M → ℝ)} (h : b.IsModel3EfficientOn S pStar) :
    b.IsModel3WeaklyEfficientOn S pStar := h.isWeaklyEfficient

/-- LP constraint matrix `A` for `A *ᵥ z ≥ rhs` representing `b.feasibleSet` on `C ⊕ M → ℝ`. -/
def model1LPRows [DecidableEq C] : Matrix (Model1Constraint C) (C ⊕ M) ℝ
  | .pumpCap, .inl c => -b.annualWaterFactor c
  | .pumpCap, .inr _ => -1
  | .totalArea, .inl _ => -1
  | .totalArea, .inr _ => 0
  | .cropMin c₀, .inl c => if c = c₀ then 1 else 0
  | .cropMin _, .inr _ => 0

/-- LP right-hand side vector for `model1LPRows *ᵥ z ≥ model1LPRhs`. -/
def model1LPRhs : Model1Constraint C → ℝ
  | .pumpCap => -(b.totalPump + ∑ m : M, b.inflow m)
  | .totalArea => -b.totalArea
  | .cropMin _ => b.minArea

/-- LP minimization cost vector `-∇ f₁` for `min c ⬝ᵥ z` equivalent to `max f₁`. -/
def model1LPCost : C ⊕ M → ℝ
  | .inl c => -b.cropNetMargin c
  | .inr _ => b.pumpCost - b.surfCost

/-- Feasibility equivalence between `b.feasibleSet` and `IsIneqPrimalFeasible` for
`b.model1LPRows`, `b.model1LPRhs`. -/
theorem mem_feasibleSet_iff_isIneqPrimalFeasible [DecidableEq C] {p : (C → ℝ) × (M → ℝ)} :
    p ∈ b.feasibleSet ↔
      IsIneqPrimalFeasible b.model1LPRows b.model1LPRhs (Sum.elim p.1 p.2) := by
  rw [mem_feasibleSet_iff]
  constructor
  · rintro ⟨hpump, hmin, htot, hX, hE⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · cases i with
      | pumpCap =>
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
            model1LPRows, model1LPRhs, neg_mul, Finset.sum_neg_distrib, one_mul]
          rw [b.sum_pumpedWater_eq] at hpump
          linarith
      | totalArea =>
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
            model1LPRows, model1LPRhs, neg_mul, one_mul, zero_mul, Finset.sum_const_zero, add_zero,
            Finset.sum_neg_distrib, neg_le_neg_iff]
          exact htot
      | cropMin c₀ =>
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
            model1LPRows, model1LPRhs, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero]
          exact hmin c₀
    · cases j with
      | inl c => exact hX c
      | inr m => exact hE m
  · rintro ⟨hineq, hnn⟩
    refine ⟨?_, fun c ↦ ?_, ?_, fun c ↦ hnn (.inl c), fun m ↦ hnn (.inr m)⟩
    · have hp := hineq .pumpCap
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        model1LPRows, model1LPRhs, neg_mul, Finset.sum_neg_distrib, one_mul] at hp
      rw [b.sum_pumpedWater_eq]
      linarith
    · have hc := hineq (.cropMin c)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        model1LPRows, model1LPRhs, zero_mul, Finset.sum_const_zero, add_zero] at hc
      simpa using hc
    · have ha := hineq .totalArea
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        model1LPRows, model1LPRhs, neg_mul, one_mul, zero_mul, Finset.sum_const_zero, add_zero,
        Finset.sum_neg_distrib, neg_le_neg_iff] at ha
      exact ha

/-- Linear objective identity linking `model1LPCost ⬝ᵥ Sum.elim p.1 p.2` to `-b.netBenefit p`. -/
theorem model1LPCost_dotProduct (p : (C → ℝ) × (M → ℝ)) :
    b.model1LPCost ⬝ᵥ Sum.elim p.1 p.2 =
      (b.pumpCost - b.surfCost) * (∑ m : M, b.inflow m) - b.netBenefit p := by
  simp only [dotProduct, Fintype.sum_sum_type, model1LPCost, Sum.elim_inl, Sum.elim_inr,
    neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, b.netBenefit_eq_affine]
  ring

/-- **Exact LP optimality equivalence for Model 1**: `pStar` solves Model 1 if and only if
`Sum.elim pStar.1 pStar.2` solves the inequality-form linear program
`IsIneqPrimalOptimal b.model1LPRows b.model1LPRhs b.model1LPCost`. -/
theorem isModel1Opt_iff_isIneqPrimalOptimal [DecidableEq C] {pStar : (C → ℝ) × (M → ℝ)} :
    b.IsModel1Opt pStar ↔
      IsIneqPrimalOptimal b.model1LPRows b.model1LPRhs b.model1LPCost
        (Sum.elim pStar.1 pStar.2) := by
  constructor
  · rintro ⟨hpStar, hmax⟩
    refine ⟨b.mem_feasibleSet_iff_isIneqPrimalFeasible.mp hpStar, fun z hz ↦ ?_⟩
    let q : (C → ℝ) × (M → ℝ) := (fun c ↦ z (.inl c), fun m ↦ z (.inr m))
    have hq_eq : Sum.elim q.1 q.2 = z := by ext x; cases x <;> rfl
    have hq_mem : q ∈ b.feasibleSet :=
      b.mem_feasibleSet_iff_isIneqPrimalFeasible.mpr (hq_eq.symm ▸ hz)
    have hle : b.netBenefit q ≤ b.netBenefit pStar := hmax hq_mem
    rw [← hq_eq, b.model1LPCost_dotProduct, b.model1LPCost_dotProduct]
    linarith
  · rintro ⟨hpStar, hmin⟩
    refine ⟨b.mem_feasibleSet_iff_isIneqPrimalFeasible.mpr hpStar, fun q hq ↦ ?_⟩
    have hle : b.model1LPCost ⬝ᵥ Sum.elim pStar.1 pStar.2 ≤
        b.model1LPCost ⬝ᵥ Sum.elim q.1 q.2 :=
      hmin _ (b.mem_feasibleSet_iff_isIneqPrimalFeasible.mp hq)
    rw [b.model1LPCost_dotProduct, b.model1LPCost_dotProduct] at hle
    exact sub_le_sub_iff_left _ |>.mp hle

/-- Strong LP duality for Model 1: whenever `b.feasibleSet.Nonempty`, Model 1 attains an exact
global maximum `pStar` AND an optimal dual certificate `yStar` with zero duality gap. -/
theorem exists_isModel1Opt_and_dual_of_nonempty (hne : b.feasibleSet.Nonempty) :
    ∃ pStar, b.IsModel1Opt pStar ∧
      let _ : DecidableEq C := Classical.decEq C
      ∃ yStar, IsIneqDualOptimal b.model1LPRows b.model1LPRhs b.model1LPCost yStar ∧
        b.model1LPCost ⬝ᵥ Sum.elim pStar.1 pStar.2 = b.model1LPRhs ⬝ᵥ yStar := by
  classical
  obtain ⟨pStar, hpStar⟩ :=
    b.isCompact_feasibleSet.exists_isMaxOn hne b.continuous_netBenefit.continuousOn
  have hopt : b.IsModel1Opt pStar := ⟨hpStar.1, hpStar.2⟩
  obtain ⟨yStar, hyStar, hgap⟩ :=
    exists_isIneqDualOptimal_of_isIneqPrimalOptimal (b.isModel1Opt_iff_isIneqPrimalOptimal.mp hopt)
  exact ⟨pStar, hopt, yStar, hyStar, hgap.symm⟩

end ModelsAndDuality

end IrrigationBasin

end Papers.arxiv_2509_19629
