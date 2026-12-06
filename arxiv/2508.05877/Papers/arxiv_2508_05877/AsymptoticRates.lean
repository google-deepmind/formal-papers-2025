module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Legault, Panca Jodiawan,
   Jean-François Côté, Leandro C. Coelho, "Superadditivity-based valid inequalities and
   asymptotic bounds for the vehicle routing problem with stochastic demands", arXiv:2508.05877
   (v2), https://arxiv.org/abs/2508.05877. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2508_05877.ContinuousOR
public import Papers.arxiv_2508_05877.DTDRecourse
public import Papers.arxiv_2508_05877.Defs
public import Papers.arxiv_2508_05877.EuclideanRouting

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Asymptotic Rates for CVRP, SDVRP, and Basic-VRPSD

Formalization of Sections 8.1--8.4 of `main_v2.tex`:
the Euclidean i.i.d. stochastic demand model, the almost sure Haimovich--Rinnooy Kan asymptotic
rates for the CVRP (Theorem 9) and SDVRP (Theorem 10), the DTD failure-accounting bounds
(Lemmas 4 and 5), and the almost sure convergence of the Basic-VRPSD under both the OR and DTD
recourse policies to the SDVRP rate (Lemmas 6 and 7, Theorem 11).

## Main declarations
- **Setting**: `Papers.arxiv_2508_05877.EuclideanIIDModel`,
  `Papers.arxiv_2508_05877.EuclideanIIDModel.meanDemand`,
  `Papers.arxiv_2508_05877.EuclideanIIDModel.meanDist`,
  `Papers.arxiv_2508_05877.EuclideanIIDModel.binPackingCap`,
  `Papers.arxiv_2508_05877.EuclideanIIDModel.binPackingAlpha`,
  `Papers.arxiv_2508_05877.euclideanIIDModel_nonempty`.
- **CVRP & SDVRP asymptotic rates**: `Papers.arxiv_2508_05877.haimovich_cvrp_ae` (Theorem 9),
  `Papers.arxiv_2508_05877.haimovich_sdvrp_ae` (Theorem 10).
- **DTD accounting & recourse bound**: `Papers.arxiv_2508_05877.dtdPhi`,
  `Papers.arxiv_2508_05877.sum_dtdPhi_ge_sub_one`, `Papers.arxiv_2508_05877.sum_dtdPhi_le`
  (Lemma 4), `Papers.arxiv_2508_05877.dtdOrientedRecourse_eq_sum_dtdPhi`,
  `Papers.arxiv_2508_05877.dtdOrientedRecourse_le_routeLen_mul` (Lemma 5).
- **Basic-VRPSD asymptotic rate**: `Papers.arxiv_2508_05877.IsBasicVRPSDPartition`,
  `Papers.arxiv_2508_05877.basicVRPSDOptValueOR`,
  `Papers.arxiv_2508_05877.basicVRPSDOptValueDTD`,
  `Papers.arxiv_2508_05877.basicVRPSDOptValueOR_liminf_ge` (Lemma 6),
  `Papers.arxiv_2508_05877.basicVRPSDOptValueDTD_limsup_le` (Lemma 7),
  `Papers.arxiv_2508_05877.basicVRPSDOptValueOR_tendsto_ae`,
  `Papers.arxiv_2508_05877.basicVRPSDOptValueDTD_tendsto_ae` (Theorem 11).

## Source correspondence
- `main_v2.tex`, Sections 8.1--8.4:
  - Section 8.1: i.i.d. compact-support Euclidean model.
  - Section 8.2: CVRP and SDVRP
    almost-sure asymptotic rates.
  - Section 8.3: DTD failure
    accounting and linear route-length recourse bound.
  - Section 8.4: Basic-VRPSD lower/upper asymptotic bounds and convergence.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_05877

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-! ### 1. Section 8.1: Euclidean i.i.d. setting and bin-packing constants -/

section Setting

/-- Euclidean i.i.d. VRPSD asymptotic model: a sequence `(X_i, ξ_i)_{i ≥ 0}` of i.i.d.
location-demand pairs in `Euc2 × ℝ` on a probability space `(Ω, P)`, with locations bounded in a
compact disk of radius `R`, nonnegative integrable demands independent of locations, positive
expected demand `μ` and expected radial distance `dBar`, and positive vehicle capacity `Q`. -/
structure EuclideanIIDModel (Ω : Type*) [MeasurableSpace Ω] where
  /-- Ambient probability measure. -/
  P : Measure Ω
  /-- Customer location sequence in `ℝ²`. -/
  X : ℕ → Ω → Euc2
  /-- Customer demand sequence in `ℝ`. -/
  ξ : ℕ → Ω → ℝ
  /-- Radius of a compact disk containing all customer locations. -/
  R : ℝ
  /-- Vehicle capacity. -/
  Q : ℝ
  /-- Measurability of each location random variable. -/
  X_meas : ∀ i, Measurable (X i)
  /-- Measurability of each demand random variable. -/
  ξ_meas : ∀ i, Measurable (ξ i)
  /-- Mutual independence of the location-demand pairs `(X_i, ξ_i)`. -/
  iIndep : iIndepFun (fun i ω ↦ (X i ω, ξ i ω)) P
  /-- Identical distribution of `(X_i, ξ_i)` with `(X_0, ξ_0)`. -/
  ident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, ξ i ω)) (fun ω ↦ (X 0 ω, ξ 0 ω)) P P
  /-- Independence between customer `i`'s location and demand. -/
  indep_loc_dem : ∀ i, IndepFun (X i) (ξ i) P
  /-- Nonnegativity of the compact-disk radius `R`. -/
  R_nonneg : 0 ≤ R
  /-- Uniform bound `‖X_i ω‖ ≤ R` reflecting a compact support region. -/
  X_norm_le : ∀ i ω, ‖X i ω‖ ≤ R
  /-- Nonnegativity of customer demands. -/
  ξ_nonneg : ∀ i ω, 0 ≤ ξ i ω
  /-- Integrability of customer demand `ξ_0`. -/
  ξ_integrable : Integrable (ξ 0) P
  /-- Positivity of vehicle capacity `Q`. -/
  Q_pos : 0 < Q
  /-- Positivity of expected demand `μ = E[ξ_0]`. -/
  meanDemand_pos : 0 < ∫ ω, ξ 0 ω ∂P
  /-- Positivity of expected radial distance `dBar = E[‖X_0‖]`. -/
  meanDist_pos : 0 < ∫ ω, ‖X 0 ω‖ ∂P

namespace EuclideanIIDModel

variable {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω)

/-- Common law of the customer demands `ξ_i`. -/
@[expose] noncomputable def demandLaw : Measure ℝ :=
  M.P.map (M.ξ 0)

/-- Expected customer demand `μ := E[ξ_0]`. -/
@[expose] noncomputable def meanDemand : ℝ :=
  ∫ ω, M.ξ 0 ω ∂M.P

/-- Expected radial distance from the depot `dBar := E[‖X_0‖]`. -/
@[expose] noncomputable def meanDist : ℝ :=
  ∫ ω, ‖M.X 0 ω‖ ∂M.P

/-- Integer customer-count capacity `κ := ⌊Q / μ⌋` for the homogeneous CVRP. -/
@[expose] noncomputable def binPackingCap : ℕ :=
  Nat.floor (M.Q / M.meanDemand)

/-- Bin-packing constant `α := Q / (μ * κ)` (Eq. (8.1)). -/
@[expose] noncomputable def binPackingAlpha : ℝ :=
  M.Q / (M.meanDemand * (M.binPackingCap : ℝ))

lemma isProbabilityMeasure : IsProbabilityMeasure M.P :=
  M.iIndep.isProbabilityMeasure

lemma iIndep_ξ : iIndepFun M.ξ M.P :=
  M.iIndep.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)

lemma ident_ξ (i : ℕ) : IdentDistrib (M.ξ i) (M.ξ 0) M.P M.P :=
  (M.ident i).comp measurable_snd

lemma hasLaw_ξ (i : ℕ) : HasLaw (M.ξ i) M.demandLaw M.P :=
  ⟨(M.ξ_meas i).aemeasurable, (M.ident_ξ i).map_eq⟩

lemma integrable_ξ (i : ℕ) : Integrable (M.ξ i) M.P :=
  (M.ident_ξ i).integrable_iff.mpr M.ξ_integrable

lemma integral_ξ_eq (i : ℕ) : ∫ ω, M.ξ i ω ∂M.P = M.meanDemand :=
  (M.ident_ξ i).integral_eq

lemma isProbabilityMeasure_demandLaw : IsProbabilityMeasure M.demandLaw :=
  let _ := M.isProbabilityMeasure
  (Measure.isProbabilityMeasure_map_iff (M.ξ_meas 0).aemeasurable).mpr M.isProbabilityMeasure

lemma ae_nonneg_demandLaw : ∀ᵐ s ∂M.demandLaw, 0 ≤ s :=
  let _ := M.isProbabilityMeasure
  (ae_map_iff (M.ξ_meas 0).aemeasurable measurableSet_Ici).mpr
    (Filter.Eventually.of_forall (M.ξ_nonneg 0))

lemma integrable_id_demandLaw : Integrable (id : ℝ → ℝ) M.demandLaw := by
  rw [demandLaw, integrable_map_measure measurable_id.aestronglyMeasurable
    (M.ξ_meas 0).aemeasurable]
  exact M.ξ_integrable

lemma integral_id_demandLaw : ∫ s : ℝ, s ∂M.demandLaw = M.meanDemand := by
  change ∫ s : ℝ, id s ∂M.demandLaw = M.meanDemand
  rw [demandLaw, integral_map (M.ξ_meas 0).aemeasurable measurable_id.aestronglyMeasurable]
  rfl

lemma one_le_binPackingCap (hμQ : M.meanDemand ≤ M.Q) : 1 ≤ M.binPackingCap :=
  Nat.floor_pos.mpr ((one_le_div M.meanDemand_pos).mpr hμQ)

lemma one_le_binPackingAlpha (hμQ : M.meanDemand ≤ M.Q) : 1 ≤ M.binPackingAlpha := by
  have hκ_pos : (0 : ℝ) < (M.binPackingCap : ℝ) := by
    exact_mod_cast M.one_le_binPackingCap hμQ
  have hκ_le : (M.binPackingCap : ℝ) ≤ M.Q / M.meanDemand :=
    Nat.floor_le (div_nonneg M.Q_pos.le M.meanDemand_pos.le)
  have hmul : M.meanDemand * (M.binPackingCap : ℝ) ≤ M.Q :=
    (le_div_iff₀' M.meanDemand_pos).mp hκ_le
  exact (one_le_div (mul_pos M.meanDemand_pos hκ_pos)).mpr hmul

lemma binPackingAlpha_lt_two (hμQ : M.meanDemand ≤ M.Q) : M.binPackingAlpha < 2 := by
  have hκ1 : 1 ≤ M.binPackingCap := M.one_le_binPackingCap hμQ
  have hκ_pos : (0 : ℝ) < (M.binPackingCap : ℝ) := by exact_mod_cast hκ1
  have hlt : M.Q / M.meanDemand < (M.binPackingCap : ℝ) + 1 :=
    Nat.lt_floor_add_one (M.Q / M.meanDemand)
  have hmul : M.Q < M.meanDemand * ((M.binPackingCap : ℝ) + 1) :=
    (div_lt_iff₀' M.meanDemand_pos).mp hlt
  have h2κ : (M.binPackingCap : ℝ) + 1 ≤ 2 * (M.binPackingCap : ℝ) := by
    have : (1 : ℝ) ≤ (M.binPackingCap : ℝ) := by exact_mod_cast hκ1
    linarith
  have hmul2 : M.Q < 2 * (M.meanDemand * (M.binPackingCap : ℝ)) := by
    calc M.Q < M.meanDemand * ((M.binPackingCap : ℝ) + 1) := hmul
      _ ≤ M.meanDemand * (2 * (M.binPackingCap : ℝ)) :=
          mul_le_mul_of_nonneg_left h2κ M.meanDemand_pos.le
      _ = 2 * (M.meanDemand * (M.binPackingCap : ℝ)) := by ring
  exact (div_lt_iff₀ (mul_pos M.meanDemand_pos hκ_pos)).mpr hmul2

lemma binPackingAlpha_mul_sdvrpRate (hμQ : M.meanDemand ≤ M.Q) :
    M.binPackingAlpha * (2 * M.meanDemand * M.meanDist / M.Q) =
      (2 / (M.binPackingCap : ℝ)) * M.meanDist := by
  have hκ_ne : (M.binPackingCap : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_ne_zero (by have := M.one_le_binPackingCap hμQ; omega)).ne'
  rw [binPackingAlpha]
  field_simp [M.Q_pos.ne', M.meanDemand_pos.ne', hκ_ne]
  exact mul_div_cancel_left₀ _ M.meanDemand_pos.ne'

private lemma strong_law_norm :
    ∀ᵐ ω ∂M.P, Tendsto (fun n : ℕ ↦ (∑ i : Fin n, ‖M.X i.1 ω‖) / (n : ℝ))
      atTop (nhds M.meanDist) := by
  let _ := M.isProbabilityMeasure
  let f : ℕ → Ω → ℝ := fun i ω ↦ ‖M.X i ω‖
  have hm : Measurable (fun p : Euc2 × ℝ ↦ ‖p.1‖) :=
    continuous_norm.measurable.comp measurable_fst
  have hf_int : Integrable (f 0) M.P :=
    Integrable.of_bound (continuous_norm.measurable.comp (M.X_meas 0)).aestronglyMeasurable M.R
      (Filter.Eventually.of_forall fun ω ↦ by
        simpa [f, Real.norm_of_nonneg (norm_nonneg _)] using M.X_norm_le 0 ω)
  have hf_ind : Pairwise (Function.onFun (fun x1 x2 ↦ IndepFun x1 x2 M.P) f) :=
    fun i j hij ↦ (M.iIndep.indepFun hij).comp hm hm
  have hf_id : ∀ i : ℕ, IdentDistrib (f i) (f 0) M.P M.P :=
    fun i ↦ (M.ident i).comp hm
  filter_upwards [ProbabilityTheory.strong_law_ae f hf_int hf_ind hf_id] with ω hω
  refine hω.congr fun n ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ‖M.X i ω‖) n, smul_eq_mul, div_eq_inv_mul]

private lemma strong_law_dem_mul_norm :
    ∀ᵐ ω ∂M.P, Tendsto (fun n : ℕ ↦ (∑ i : Fin n, M.ξ i.1 ω * ‖M.X i.1 ω‖) / (n : ℝ))
      atTop (nhds (M.meanDemand * M.meanDist)) := by
  let _ := M.isProbabilityMeasure
  let g : ℕ → Ω → ℝ := fun i ω ↦ M.ξ i ω * ‖M.X i ω‖
  have hm : Measurable (fun p : Euc2 × ℝ ↦ p.2 * ‖p.1‖) :=
    measurable_snd.mul (continuous_norm.measurable.comp measurable_fst)
  have hg_meas0 : Measurable (g 0) :=
    (M.ξ_meas 0).mul (continuous_norm.measurable.comp (M.X_meas 0))
  have hg_int : Integrable (g 0) M.P := by
    refine (M.ξ_integrable.const_mul M.R).mono' hg_meas0.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h1 : 0 ≤ M.ξ 0 ω * ‖M.X 0 ω‖ := mul_nonneg (M.ξ_nonneg 0 ω) (norm_nonneg _)
    rw [Real.norm_of_nonneg h1, mul_comm M.R (M.ξ 0 ω)]
    exact mul_le_mul_of_nonneg_left (M.X_norm_le 0 ω) (M.ξ_nonneg 0 ω)
  have hg_ind : Pairwise (Function.onFun (fun x1 x2 ↦ IndepFun x1 x2 M.P) g) :=
    fun i j hij ↦ (M.iIndep.indepFun hij).comp hm hm
  have hg_id : ∀ i : ℕ, IdentDistrib (g i) (g 0) M.P M.P :=
    fun i ↦ (M.ident i).comp hm
  have hindep0 : IndepFun (M.ξ 0) (fun ω ↦ ‖M.X 0 ω‖) M.P :=
    (M.indep_loc_dem 0).symm.comp measurable_id continuous_norm.measurable
  have hint_eq : ∫ ω, g 0 ω ∂M.P = M.meanDemand * M.meanDist := by
    change ∫ ω, (M.ξ 0 * fun ω' ↦ ‖M.X 0 ω'‖) ω ∂M.P = M.meanDemand * M.meanDist
    exact IndepFun.integral_mul_eq_mul_integral hindep0 (M.ξ_meas 0).aestronglyMeasurable
      (continuous_norm.measurable.comp (M.X_meas 0)).aestronglyMeasurable
  filter_upwards [ProbabilityTheory.strong_law_ae g hg_int hg_ind hg_id] with ω hω
  rw [hint_eq] at hω
  refine hω.congr fun n ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ M.ξ i ω * ‖M.X i ω‖) n, smul_eq_mul, div_eq_inv_mul]

end EuclideanIIDModel

/-- Non-vacuity witness showing that `EuclideanIIDModel` with `meanDemand ≤ Q` is inhabited on a
concrete probability space (`Unit` with Dirac measure, constant unit location, unit demand,
and `Q = 2`). -/
theorem euclideanIIDModel_nonempty :
    ∃ M : EuclideanIIDModel Unit, M.meanDemand ≤ M.Q := by
  let x₀ : Euc2 := EuclideanSpace.equiv (Fin 2) ℝ |>.symm ![1, 0]
  have hx₀_norm : ‖x₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [x₀]
  let P₀ : Measure Unit := Measure.dirac ()
  have _ : IsProbabilityMeasure P₀ := inferInstance
  have hindep_const : IndepFun (fun _ : Unit ↦ x₀) (fun _ : Unit ↦ (1 : ℝ)) P₀ := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    rintro s t _ _
    by_cases ha : x₀ ∈ s <;> by_cases hb : (1 : ℝ) ∈ t <;>
      simp [P₀, ha, hb]
  have hiIndep_const :
      iIndepFun (fun (_ : ℕ) (_ : Unit) ↦ (x₀, (1 : ℝ))) P₀ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases hmem : ∀ i ∈ S, (x₀, (1 : ℝ)) ∈ sets i
    · have hinter : (⋂ i ∈ S, (fun _ : Unit ↦ (x₀, (1 : ℝ))) ⁻¹' sets i) = Set.univ := by
        ext ⟨⟩
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
        exact hmem
      rw [hinter, measure_univ]
      symm
      exact Finset.prod_eq_one fun i hi ↦ by
        have hpre : (fun _ : Unit ↦ (x₀, (1 : ℝ))) ⁻¹' sets i = Set.univ := by
          ext ⟨⟩
          simp only [Set.mem_preimage, Set.mem_univ, iff_true]
          exact hmem i hi
        rw [hpre, measure_univ]
    · push Not at hmem
      rcases hmem with ⟨i₀, hi₀, hnot⟩
      have hinter : (⋂ i ∈ S, (fun _ : Unit ↦ (x₀, (1 : ℝ))) ⁻¹' sets i) = ∅ := by
        ext ⟨⟩; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false,
          iff_false, not_forall]
        exact ⟨i₀, hi₀, hnot⟩
      have hpre0 : (fun _ : Unit ↦ (x₀, (1 : ℝ))) ⁻¹' sets i₀ = ∅ := by
        ext ⟨⟩; simp [hnot]
      rw [hinter, measure_empty]
      symm
      exact Finset.prod_eq_zero hi₀ (by rw [hpre0, measure_empty])
  refine ⟨{
    P := P₀
    X := fun _ _ ↦ x₀
    ξ := fun _ _ ↦ 1
    R := 1
    Q := 2
    X_meas := fun _ ↦ measurable_const
    ξ_meas := fun _ ↦ measurable_const
    iIndep := hiIndep_const
    ident := fun _ ↦ IdentDistrib.refl measurable_const.aemeasurable
    indep_loc_dem := fun _ ↦ hindep_const
    R_nonneg := by norm_num
    X_norm_le := fun _ _ ↦ hx₀_norm.le
    ξ_nonneg := fun _ _ ↦ by norm_num
    ξ_integrable := integrable_const (1 : ℝ)
    Q_pos := by norm_num
    meanDemand_pos := by simp
    meanDist_pos := by simp [hx₀_norm]
  }, ?_⟩
  simp [EuclideanIIDModel.meanDemand]

end Setting

/-! ### 2. Section 8.2: Asymptotic rates for the CVRP and SDVRP -/

section CVRPAndSDVRPRates

private lemma tendsto_sqrt_div_atTop :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (-(1 / 2 : ℝ)))) atTop (nhds 0) :=
    h1.comp tendsto_natCast_atTop_atTop
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Real.sqrt_eq_rpow, eq_div_iff hn_pos.ne']
  nth_rw 2 [← Real.rpow_one (n : ℝ)]
  rw [← Real.rpow_add hn_pos]
  congr 1; norm_num

private lemma tendsto_const_div_atTop (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (nhds 0) := by
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
    (tendsto_const_nhds (x := c)).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_linear_sqrt_err_div_atTop (a b : ℝ) :
    Tendsto (fun n : ℕ ↦ (a * Real.sqrt (n : ℝ) + b) / (n : ℝ)) atTop (nhds 0) := by
  have h := ((tendsto_const_nhds (x := a)).mul tendsto_sqrt_div_atTop).add
    (tendsto_const_div_atTop b)
  simp only [mul_zero, add_zero] at h
  refine h.congr fun n ↦ ?_
  ring

/-- Theorem 9: under `μ ≤ Q`, the per-customer CVRP optimal value
converges almost surely to `α * (2 * μ * dBar / Q)`. -/
theorem haimovich_cvrp_ae {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω)
    (hμQ : M.meanDemand ≤ M.Q) :
    ∀ᵐ ω ∂M.P, Tendsto (fun n : ℕ ↦ cvrpOptValue (fun i : Fin n ↦ M.X i.1 ω)
      M.binPackingCap / (n : ℝ)) atTop
      (nhds (M.binPackingAlpha * (2 * M.meanDemand * M.meanDist / M.Q))) := by
  rw [M.binPackingAlpha_mul_sdvrpRate hμQ]
  have hκ1 : 1 ≤ M.binPackingCap := M.one_le_binPackingCap hμQ
  filter_upwards [M.strong_law_norm] with ω hω
  have hlim_lo : Tendsto (fun n : ℕ ↦ (2 / (M.binPackingCap : ℝ)) *
      ((∑ i : Fin n, ‖M.X i.1 ω‖) / (n : ℝ))) atTop
      (nhds ((2 / (M.binPackingCap : ℝ)) * M.meanDist)) :=
    tendsto_const_nhds.mul hω
  have hlim_hi : Tendsto (fun n : ℕ ↦ (2 / (M.binPackingCap : ℝ)) *
      ((∑ i : Fin n, ‖M.X i.1 ω‖) / (n : ℝ)) +
      (24 * M.R * Real.sqrt (n : ℝ) + 26 * M.R) / (n : ℝ)) atTop
      (nhds ((2 / (M.binPackingCap : ℝ)) * M.meanDist)) := by
    simpa using hlim_lo.add (tendsto_linear_sqrt_err_div_atTop (24 * M.R) (26 * M.R))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hrad := cvrpOptValue_ge_radial (fun i : Fin n ↦ M.X i.1 ω) hκ1
    rw [show (2 / (M.binPackingCap : ℝ)) * ((∑ i : Fin n, ‖M.X i.1 ω‖) / (n : ℝ)) =
        ((2 / (M.binPackingCap : ℝ)) * ∑ i : Fin n, ‖M.X i.1 ω‖) / (n : ℝ) by ring]
    exact div_le_div_of_nonneg_right hrad hn_pos.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    let x : Fin n → Euc2 := fun i ↦ M.X i.1 ω
    have hx : ∀ i : Fin n, ‖x i‖ ≤ M.R := fun i ↦ M.X_norm_le i.1 ω
    obtain ⟨p, hp_nodup, hp_nodes, hp_len⟩ := exists_strip_tour_le_sqrt M.R_nonneg x hx
    have hcvrp := cvrpOptValue_le_of_tour x hκ1 hp_nodup hp_nodes
    have hle : cvrpOptValue x M.binPackingCap ≤
        (2 / (M.binPackingCap : ℝ)) * ∑ i : Fin n, ‖x i‖ +
          (24 * M.R * Real.sqrt (n : ℝ) + 26 * M.R) := by
      nlinarith [M.R_nonneg, Real.sqrt_nonneg (n : ℝ)]
    rw [show (2 / (M.binPackingCap : ℝ)) * ((∑ i : Fin n, ‖M.X i.1 ω‖) / (n : ℝ)) +
        (24 * M.R * Real.sqrt (n : ℝ) + 26 * M.R) / (n : ℝ) =
        ((2 / (M.binPackingCap : ℝ)) * ∑ i : Fin n, ‖x i‖ +
          (24 * M.R * Real.sqrt (n : ℝ) + 26 * M.R)) / (n : ℝ) by ring]
    exact div_le_div_of_nonneg_right hle hn_pos.le

/-- Theorem 10: the per-customer SDVRP optimal value converges
almost surely to `2 * μ * dBar / Q`. -/
theorem haimovich_sdvrp_ae {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω) :
    ∀ᵐ ω ∂M.P, Tendsto (fun n : ℕ ↦ sdvrpOptValue (fun i : Fin n ↦ M.X i.1 ω)
      (fun i : Fin n ↦ M.ξ i.1 ω) M.Q / (n : ℝ)) atTop
      (nhds (2 * M.meanDemand * M.meanDist / M.Q)) := by
  have hrate : (2 / M.Q) * (M.meanDemand * M.meanDist) =
      2 * M.meanDemand * M.meanDist / M.Q := by ring
  rw [← hrate]
  filter_upwards [M.strong_law_dem_mul_norm] with ω hω
  have hlim_lo : Tendsto (fun n : ℕ ↦ (2 / M.Q) *
      ((∑ i : Fin n, M.ξ i.1 ω * ‖M.X i.1 ω‖) / (n : ℝ))) atTop
      (nhds ((2 / M.Q) * (M.meanDemand * M.meanDist))) :=
    tendsto_const_nhds.mul hω
  have hlim_hi : Tendsto (fun n : ℕ ↦ (2 / M.Q) *
      ((∑ i : Fin n, M.ξ i.1 ω * ‖M.X i.1 ω‖) / (n : ℝ)) +
      (16 * M.R * Real.sqrt (n : ℝ) + 22 * M.R) / (n : ℝ)) atTop
      (nhds ((2 / M.Q) * (M.meanDemand * M.meanDist))) := by
    simpa using hlim_lo.add (tendsto_linear_sqrt_err_div_atTop (16 * M.R) (22 * M.R))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hrad := sdvrpOptValue_ge_radial (fun i : Fin n ↦ M.X i.1 ω) M.Q_pos
      (fun i ↦ M.ξ_nonneg i.1 ω)
    rw [show (2 / M.Q) * ((∑ i : Fin n, M.ξ i.1 ω * ‖M.X i.1 ω‖) / (n : ℝ)) =
        ((2 / M.Q) * ∑ i : Fin n, M.ξ i.1 ω * ‖M.X i.1 ω‖) / (n : ℝ) by ring]
    exact div_le_div_of_nonneg_right hrad hn_pos.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    let x : Fin n → Euc2 := fun i ↦ M.X i.1 ω
    let dem : Fin n → ℝ := fun i ↦ M.ξ i.1 ω
    have hx : ∀ i : Fin n, ‖x i‖ ≤ M.R := fun i ↦ M.X_norm_le i.1 ω
    obtain ⟨p, hp_nodup, hp_nodes, hp_len⟩ := exists_strip_tour_le_sqrt M.R_nonneg x hx
    have hsd := sdvrpOptValue_le_of_tour x M.Q_pos (fun i ↦ M.ξ_nonneg i.1 ω) M.R_nonneg hx
      hp_nodup hp_nodes
    have hle : sdvrpOptValue x dem M.Q ≤ (2 / M.Q) * ∑ i : Fin n, dem i * ‖x i‖ +
        (16 * M.R * Real.sqrt (n : ℝ) + 22 * M.R) := by
      linarith
    rw [show (2 / M.Q) * ((∑ i : Fin n, M.ξ i.1 ω * ‖M.X i.1 ω‖) / (n : ℝ)) +
        (16 * M.R * Real.sqrt (n : ℝ) + 22 * M.R) / (n : ℝ) =
        ((2 / M.Q) * ∑ i : Fin n, dem i * ‖x i‖ +
          (16 * M.R * Real.sqrt (n : ℝ) + 22 * M.R)) / (n : ℝ) by ring]
    exact div_le_div_of_nonneg_right hle hn_pos.le

end CVRPAndSDVRPRates

/-! ### 3. Section 8.3: DTD accounting and linear recourse bound -/

section DTDAccounting

/-- Expected number of DTD restocking failures at 0-indexed position `j` along an i.i.d.
sequence `ξ : ℕ → Ω → ℝ` (Eq. (8.4), shifted from 1-indexed `j + 1` to `j`). -/
@[expose] noncomputable def dtdPhi {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Q : ℝ) (ξ : ℕ → Ω → ℝ) (j : ℕ) : ℝ :=
  ∑' l : ℕ, P.real (dtdFailureEvent Q ξ (List.range (j + 1)) ⟨j, by simp⟩ l)

lemma dtdPhi_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Q : ℝ)
    (ξ : ℕ → Ω → ℝ) (j : ℕ) :
    dtdPhi P Q ξ j =
      ∑' l : ℕ, P.real (dtdFailureEvent Q ξ (List.range (j + 1)) ⟨j, by simp⟩ l) := rfl

lemma dtdPhi_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Q : ℝ)
    (ξ : ℕ → Ω → ℝ) (j : ℕ) : 0 ≤ dtdPhi P Q ξ j :=
  tsum_nonneg fun _ ↦ measureReal_nonneg

private lemma failureTripsReal_Q_eq_tsum_ite {Q S : ℝ} (hQ : 0 < Q) :
    (failureTripsReal Q S Q : ℝ) =
      ∑' l : ℕ, (if ((l + 1 : ℕ) : ℝ) * Q < S then (1 : ℝ) else 0) := by
  by_cases hSQ : S ≤ Q
  · rw [failureTripsReal_eq_zero_of_le hSQ, Nat.cast_zero]
    have hz : ∀ l : ℕ, ¬ ((l : ℝ) + 1) * Q < S := fun l ↦
      not_lt.mpr (hSQ.trans (le_mul_of_one_le_left hQ.le
        (by linarith [show (0 : ℝ) ≤ l from Nat.cast_nonneg l])))
    simp [hz]
  · have hQs : Q < S := not_le.mp hSQ
    rw [failureTripsReal_of_lt hQs]
    set m := Nat.ceil ((S - Q) / Q)
    have hm_pos : 0 < m := Nat.ceil_pos.mpr (div_pos (sub_pos.mpr hQs) hQ)
    have hci := (Nat.ceil_eq_iff hm_pos.ne').mp rfl
    have hm_lt : (m : ℝ) * Q < S := by
      have hm1 : (m : ℝ) - 1 < (S - Q) / Q := by
        rw [Nat.cast_sub hm_pos, Nat.cast_one] at hci; exact hci.1
      linarith [(lt_div_iff₀ hQ).mp hm1]
    have hS_le : S ≤ ((m : ℝ) + 1) * Q := by
      have := (div_le_iff₀ hQ).mp hci.2; linarith
    have hiff : ∀ l : ℕ, ((l : ℝ) + 1) * Q < S ↔ l < m := fun l ↦
      ⟨fun hlt ↦ Nat.lt_of_succ_lt_succ (Nat.cast_lt.mp (by
          push_cast; exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hlt hS_le) hQ.le)),
       fun hl ↦ by
          have hl1 : (l : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hl
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hl1 hQ.le) hm_lt⟩
    rw [tsum_eq_sum (s := Finset.range m) fun l hl ↦ by
      rw [Finset.mem_range, ← hiff] at hl; push_cast; exact ite_eq_right_iff.mpr (absurd · hl)]
    have hsum : ∑ l ∈ Finset.range m, (if ((l + 1 : ℕ) : ℝ) * Q < S then (1 : ℝ) else 0) =
        ∑ _l ∈ Finset.range m, (1 : ℝ) := Finset.sum_congr rfl fun l hl ↦ by
      rw [Finset.mem_range, ← hiff] at hl; push_cast; exact ite_eq_left_iff.mpr (absurd hl)
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma integrable_failureTripsReal_Q {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : ℝ} (hQ : 0 < Q) {S : Ω → ℝ} (hS_m : Measurable S)
    (hS_nn : ∀ ω, 0 ≤ S ω) (hS_int : Integrable S P) :
    Integrable (fun ω ↦ (failureTripsReal Q (S ω) Q : ℝ)) P := by
  have hm : Measurable fun ω ↦ (failureTripsReal Q (S ω) Q : ℝ) :=
    (measurable_from_top.comp measurable_failureTripsReal).comp (hS_m.prodMk measurable_const)
  refine ((hS_int.div_const Q).add (integrable_const 1)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact failureTripsReal_le_div_add_one hQ (hS_nn ω) hQ.le

private lemma ofReal_failureTripsReal_step_eq_tsum {Ω : Type*} {Q : ℝ}
    (hQ : 0 < Q) (ξ : ℕ → Ω → ℝ) (hξ_nn : ∀ i ω, 0 ≤ ξ i ω) (k : ℕ) (ω : Ω) :
    ENNReal.ofReal ((failureTripsReal Q (∑ r : Fin (k + 1), ξ r.1 ω) Q : ℝ) -
        (failureTripsReal Q (∑ r : Fin k, ξ r.1 ω) Q : ℝ)) =
      ∑' l : ℕ, (dtdFailureEvent Q ξ (List.range (k + 1)) ⟨k, by simp⟩ l).indicator
        (1 : Ω → ENNReal) ω := by
  let S_pre : ℝ := ∑ r : Fin k, ξ r.1 ω
  let X_k : ℝ := ξ k ω
  let S_post : ℝ := ∑ r : Fin (k + 1), ξ r.1 ω
  have hS_post : S_post = S_pre + X_k := by
    dsimp [S_post, S_pre, X_k]; rw [Fin.sum_univ_castSucc]; simp [Fin.val_castSucc]
  have hX_nn : 0 ≤ X_k := hξ_nn k ω
  have hmem_iff : ∀ l : ℕ,
      ω ∈ dtdFailureEvent Q ξ (List.range (k + 1)) ⟨k, by simp⟩ l ↔
        S_pre ≤ ((l + 1 : ℕ) : ℝ) * Q ∧ ((l + 1 : ℕ) : ℝ) * Q < S_post := fun l ↦ by
    rw [mem_dtdFailureEvent_iff]
    have h1 : (∑ r : Fin k, ξ ((List.range (k + 1))[r.1]'(by simp [Nat.lt_succ_of_lt r.2])) ω) =
        S_pre :=
      Finset.sum_congr rfl fun r _ ↦ by simp only [List.getElem_range]
    have h2 : (∑ r : Fin (k + 1), ξ ((List.range (k + 1))[r.1]'(by
        rw [List.length_range]; exact r.2)) ω) = S_post :=
      Finset.sum_congr rfl fun r _ ↦ by simp only [List.getElem_range]
    rw [h1, h2]
  have h_ind_real : ∀ l : ℕ,
      ((dtdFailureEvent Q ξ (List.range (k + 1)) ⟨k, by simp⟩ l).indicator
        (1 : Ω → ENNReal) ω).toReal =
        (if ((l + 1 : ℕ) : ℝ) * Q < S_post then (1 : ℝ) else 0) -
          (if ((l + 1 : ℕ) : ℝ) * Q < S_pre then (1 : ℝ) else 0) := fun l ↦ by
    by_cases hm : ω ∈ dtdFailureEvent Q ξ (List.range (k + 1)) ⟨k, by simp⟩ l
    · obtain ⟨h1, h2⟩ := (hmem_iff l).mp hm
      rw [Set.indicator_of_mem hm, Pi.one_apply, ENNReal.toReal_one, ite_eq_left_iff.mpr
        (absurd h2), ite_eq_right_iff.mpr (absurd · (not_lt.mpr h1)), sub_zero]
    · rw [Set.indicator_of_notMem hm, ENNReal.toReal_zero]
      have hnot := mt (hmem_iff l).mpr hm
      by_cases hpost : ((l + 1 : ℕ) : ℝ) * Q < S_post
      · have hpre := Classical.byContradiction fun hc ↦ hnot ⟨not_lt.mp hc, hpost⟩
        rw [ite_eq_left_iff.mpr (absurd hpost), ite_eq_left_iff.mpr (absurd hpre), sub_self]
      · have hpre : ¬ ((l + 1 : ℕ) : ℝ) * Q < S_pre :=
          fun h ↦ hpost (lt_of_lt_of_le h (hS_post ▸ le_add_of_nonneg_right hX_nn))
        rw [ite_eq_right_iff.mpr (absurd · hpost), ite_eq_right_iff.mpr (absurd · hpre), sub_zero]
  let B : ℕ := Nat.ceil (S_post / Q)
  have hnot_lt : ∀ y : ℝ, y ≤ S_post → ∀ l ∉ Finset.range B, ¬ ((l + 1 : ℕ) : ℝ) * Q < y :=
    fun y hy l hl hlt ↦ by
      have h1 : S_post ≤ (B : ℝ) * Q := (div_le_iff₀ hQ).mp (Nat.le_ceil _)
      have h2 : (B : ℝ) * Q < ((l + 1 : ℕ) : ℝ) * Q := mul_lt_mul_of_pos_right
        (by exact_mod_cast Nat.lt_succ_of_le (Nat.le_of_not_lt (Finset.mem_range.not.mp hl))) hQ
      linarith
  have hsupp_ind : ∀ l ∉ Finset.range B,
      (dtdFailureEvent Q ξ (List.range (k + 1)) ⟨k, by simp⟩ l).indicator
        (1 : Ω → ENNReal) ω = 0 := fun l hl ↦
    Set.indicator_of_notMem (fun hm ↦ hnot_lt S_post le_rfl l hl ((hmem_iff l).mp hm).2) _
  have htsum_real :
      (∑' l : ℕ, ((dtdFailureEvent Q ξ (List.range (k + 1)) ⟨k, by simp⟩ l).indicator
          (1 : Ω → ENNReal) ω).toReal) =
        (failureTripsReal Q S_post Q : ℝ) - (failureTripsReal Q S_pre Q : ℝ) := by
    simp_rw [h_ind_real]
    rw [(summable_of_ne_finset_zero (s := Finset.range B) fun l hl ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (hnot_lt S_post le_rfl l hl)).tsum_sub
        (summable_of_ne_finset_zero (s := Finset.range B) fun l hl ↦
          ite_eq_right_iff.mpr fun h ↦
            absurd h (hnot_lt S_pre (hS_post ▸ le_add_of_nonneg_right hX_nn) l hl)),
      ← failureTripsReal_Q_eq_tsum_ite hQ (S := S_post),
      ← failureTripsReal_Q_eq_tsum_ite hQ (S := S_pre)]
  symm
  rw [tsum_eq_sum hsupp_ind, ← show (∑ l ∈ Finset.range B,
      ((dtdFailureEvent Q ξ (List.range (k + 1)) ⟨k, by simp⟩ l).indicator
        (1 : Ω → ENNReal) ω).toReal) =
      (failureTripsReal Q S_post Q : ℝ) - (failureTripsReal Q S_pre Q : ℝ) from htsum_real ▸
    (tsum_eq_sum fun l hl ↦ by rw [hsupp_ind l hl, ENNReal.toReal_zero]).symm,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
  exact Finset.sum_congr rfl fun l _ ↦ (ENNReal.ofReal_toReal (ne_of_lt
    (lt_of_le_of_lt (Set.indicator_le (fun _ _ ↦ le_rfl) ω) ENNReal.one_lt_top))).symm

private lemma measurableSet_dtdFailureEvent_range {Ω : Type*} [MeasurableSpace Ω] (Q : ℝ)
    (ξ : ℕ → Ω → ℝ) (hξ_m : ∀ i, Measurable (ξ i)) (k l : ℕ) :
    MeasurableSet (dtdFailureEvent Q ξ (List.range (k + 1)) ⟨k, by simp⟩ l) := by
  have h1 : Measurable fun ω ↦
      ∑ r : Fin k, ξ ((List.range (k + 1))[r.1]'(by simp [Nat.lt_succ_of_lt r.2])) ω :=
    Finset.measurable_sum _ fun r _ ↦ hξ_m _
  have h2 : Measurable fun ω ↦
      ∑ r : Fin (k + 1), ξ ((List.range (k + 1))[r.1]'(by
        rw [List.length_range]; exact r.2)) ω :=
    Finset.measurable_sum _ fun r _ ↦ hξ_m _
  exact (h1 measurableSet_Iic).inter (h2 measurableSet_Ioi)

/-- Sum of expected failure probabilities `dtdPhi` over the first `j` positions equals the
expected total number of restocking trips over the first `j` customers. -/
theorem sum_dtdPhi_eq_integral_failureTripsReal {Ω : Type*} [MeasurableSpace Ω]
    (M : EuclideanIIDModel Ω) (j : ℕ) :
    ∑ k ∈ Finset.range j, dtdPhi M.P M.Q M.ξ k =
      ∫ ω, (failureTripsReal M.Q (∑ k : Fin j, M.ξ k.1 ω) M.Q : ℝ) ∂M.P := by
  let _ := M.isProbabilityMeasure
  induction j with
  | zero => simp [failureTripsReal_eq_zero_of_le M.Q_pos.le]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    let S_pre : Ω → ℝ := fun ω ↦ ∑ r : Fin k, M.ξ r.1 ω
    let S_post : Ω → ℝ := fun ω ↦ ∑ r : Fin (k + 1), M.ξ r.1 ω
    have hpre_m : Measurable S_pre := Finset.measurable_sum _ fun r _ ↦ M.ξ_meas r.1
    have hpost_m : Measurable S_post := Finset.measurable_sum _ fun r _ ↦ M.ξ_meas r.1
    have hpre_nn : ∀ ω, 0 ≤ S_pre ω := fun ω ↦ Finset.sum_nonneg fun r _ ↦ M.ξ_nonneg r.1 ω
    have hpost_nn : ∀ ω, 0 ≤ S_post ω := fun ω ↦ Finset.sum_nonneg fun r _ ↦ M.ξ_nonneg r.1 ω
    have hpre_int : Integrable S_pre M.P := integrable_finsetSum _ fun r _ ↦ M.integrable_ξ r.1
    have hpost_int : Integrable S_post M.P := integrable_finsetSum _ fun r _ ↦ M.integrable_ξ r.1
    have hRpre_int := integrable_failureTripsReal_Q M.Q_pos hpre_m hpre_nn hpre_int
    have hRpost_int := integrable_failureTripsReal_Q M.Q_pos hpost_m hpost_nn hpost_int
    have hdiff_nn : ∀ ω, 0 ≤ (failureTripsReal M.Q (S_post ω) M.Q : ℝ) -
        (failureTripsReal M.Q (S_pre ω) M.Q : ℝ) := fun ω ↦ by
      have hS_eq : S_post ω = S_pre ω + M.ξ k ω := by
        dsimp [S_post, S_pre]; rw [Fin.sum_univ_castSucc]; simp [Fin.val_castSucc]
      have hadd := failureTripsReal_add (Q := M.Q) (s₁ := S_pre ω) (s₂ := M.ξ k ω) (q := M.Q)
        M.Q_pos (M.ξ_nonneg k ω)
      rw [← hS_eq] at hadd
      have hle : failureTripsReal M.Q (S_pre ω) M.Q ≤ failureTripsReal M.Q (S_post ω) M.Q := by
        rw [hadd]; exact Nat.le_add_right _ _
      exact sub_nonneg.mpr (Nat.cast_le.mpr hle)
    have hdiff_int : Integrable (fun ω ↦ (failureTripsReal M.Q (S_post ω) M.Q : ℝ) -
        (failureTripsReal M.Q (S_pre ω) M.Q : ℝ)) M.P := hRpost_int.sub hRpre_int
    have hstep : ∫ ω, ((failureTripsReal M.Q (S_post ω) M.Q : ℝ) -
        (failureTripsReal M.Q (S_pre ω) M.Q : ℝ)) ∂M.P = dtdPhi M.P M.Q M.ξ k := by
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hdiff_nn)
        hdiff_int.aestronglyMeasurable]
      dsimp only [S_post, S_pre]
      simp_rw [ofReal_failureTripsReal_step_eq_tsum M.Q_pos M.ξ M.ξ_nonneg k]
      have hm_set : ∀ l : ℕ, MeasurableSet
          (dtdFailureEvent M.Q M.ξ (List.range (k + 1)) ⟨k, by simp⟩ l) := fun l ↦
        measurableSet_dtdFailureEvent_range M.Q M.ξ M.ξ_meas k l
      have hmeas_ind : ∀ l : ℕ, AEMeasurable ((dtdFailureEvent M.Q M.ξ
          (List.range (k + 1)) ⟨k, by simp⟩ l).indicator (1 : Ω → ENNReal)) M.P :=
        fun l ↦ (measurable_const.indicator (hm_set l)).aemeasurable
      rw [lintegral_tsum hmeas_ind]
      have hlint : ∀ l : ℕ, ∫⁻ ω, (dtdFailureEvent M.Q M.ξ (List.range (k + 1))
          ⟨k, by simp⟩ l).indicator (1 : Ω → ENNReal) ω ∂M.P =
          M.P (dtdFailureEvent M.Q M.ξ (List.range (k + 1)) ⟨k, by simp⟩ l) := fun l ↦ by
        rw [lintegral_indicator (hm_set l)]; simp
      simp_rw [hlint]
      rw [ENNReal.tsum_toReal_eq (fun l ↦ measure_ne_top M.P _), dtdPhi_def]
      rfl
    rw [integral_sub hRpost_int hRpre_int] at hstep
    linarith

/-- Lemma 4 (lower bound):
`j * μ / Q - 1 ≤ ∑ k ∈ Finset.range j, dtdPhi P Q ξ k`. -/
theorem sum_dtdPhi_ge_sub_one {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω) (j : ℕ) :
    (j : ℝ) * M.meanDemand / M.Q - 1 ≤ ∑ k ∈ Finset.range j, dtdPhi M.P M.Q M.ξ k := by
  let _ := M.isProbabilityMeasure
  rw [sum_dtdPhi_eq_integral_failureTripsReal]
  let S : Ω → ℝ := fun ω ↦ ∑ k : Fin j, M.ξ k.1 ω
  have hS_m : Measurable S := Finset.measurable_sum _ fun k _ ↦ M.ξ_meas k.1
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦ Finset.sum_nonneg fun k _ ↦ M.ξ_nonneg k.1 ω
  have hS_int : Integrable S M.P := integrable_finsetSum _ fun k _ ↦ M.integrable_ξ k.1
  have hR_int := integrable_failureTripsReal_Q M.Q_pos hS_m hS_nn hS_int
  have hpt : ∀ ω, S ω / M.Q - 1 ≤ (failureTripsReal M.Q (S ω) M.Q : ℝ) := fun ω ↦ by
    have hq_nn : 0 ≤ residualAfterReal M.Q (S ω) M.Q := residualAfterReal_nonneg M.Q_pos
    rw [residualAfterReal_def] at hq_nn
    rw [sub_le_iff_le_add, div_le_iff₀ M.Q_pos, add_mul, one_mul]
    linarith
  have hmono := integral_mono ((hS_int.div_const M.Q).sub (integrable_const 1)) hR_int hpt
  have hint_S : ∫ ω, S ω ∂M.P = (j : ℝ) * M.meanDemand := by
    rw [integral_finsetSum _ fun k _ ↦ M.integrable_ξ k.1]
    simp [M.integral_ξ_eq]
  change (∫ ω, (S ω / M.Q - 1) ∂M.P) ≤ _ at hmono
  rw [integral_sub (hS_int.div_const M.Q) (integrable_const 1), integral_div, integral_const,
    probReal_univ, smul_eq_mul, mul_one, hint_S] at hmono
  exact hmono

/-- Lemma 4 (upper bound):
`∑ k ∈ Finset.range j, dtdPhi P Q ξ k ≤ j * μ / Q`. -/
theorem sum_dtdPhi_le {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω) (j : ℕ) :
    ∑ k ∈ Finset.range j, dtdPhi M.P M.Q M.ξ k ≤ (j : ℝ) * M.meanDemand / M.Q := by
  let _ := M.isProbabilityMeasure
  rw [sum_dtdPhi_eq_integral_failureTripsReal]
  let S : Ω → ℝ := fun ω ↦ ∑ k : Fin j, M.ξ k.1 ω
  have hS_m : Measurable S := Finset.measurable_sum _ fun k _ ↦ M.ξ_meas k.1
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦ Finset.sum_nonneg fun k _ ↦ M.ξ_nonneg k.1 ω
  have hS_int : Integrable S M.P := integrable_finsetSum _ fun k _ ↦ M.integrable_ξ k.1
  have hR_int := integrable_failureTripsReal_Q M.Q_pos hS_m hS_nn hS_int
  have hpt : ∀ ω, (failureTripsReal M.Q (S ω) M.Q : ℝ) ≤ S ω / M.Q := fun ω ↦ by
    have hq_le : residualAfterReal M.Q (S ω) M.Q ≤ M.Q :=
      residualAfterReal_le M.Q_pos (hS_nn ω) le_rfl
    rw [residualAfterReal_def] at hq_le
    rw [le_div_iff₀ M.Q_pos]
    linarith
  have hmono := integral_mono hR_int (hS_int.div_const M.Q) hpt
  have hint_S : ∫ ω, S ω ∂M.P = (j : ℝ) * M.meanDemand := by
    rw [integral_finsetSum _ fun k _ ↦ M.integrable_ξ k.1]
    simp [M.integral_ξ_eq]
  rw [integral_div, hint_S] at hmono
  exact hmono

/-- Oriented DTD expected recourse along a `Nodup` route `p` in `Fin n` simplifies to the
order-independent formula Eq. (8.6): `∑ j, 2 * dtdPhi P Q ξ j * ‖x p[j]‖`. -/
theorem dtdOrientedRecourse_eq_sum_dtdPhi {Ω : Type*} [MeasurableSpace Ω]
    (M : EuclideanIIDModel Ω) {n : ℕ} (x : Fin n → Euc2) {p : List (Fin n)} (hp : p.Nodup) :
    dtdOrientedRecourse (eucMetricCost x) 0 M.Q M.P (fun i : Fin n ↦ M.ξ i.1) p =
      ∑ j : Fin p.length, 2 * dtdPhi M.P M.Q M.ξ j.1 * ‖x p[j]‖ := by
  let _ := M.isProbabilityMeasure
  rw [dtdOrientedRecourse_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [failureCost_eucMetricCost, zero_add]
  have hprob_eq : ∀ l : ℕ, M.P.real (dtdFailureEvent M.Q (fun i : Fin n ↦ M.ξ i.1) p j l) =
      M.P.real (dtdFailureEvent M.Q M.ξ (List.range (j.1 + 1)) ⟨j.1, by simp⟩ l) := by
    intro l
    let σ : Fin (j.1 + 1) → ℕ := fun k ↦ (p[k.1]'(Nat.lt_of_lt_of_le k.isLt j.2)).1
    have hσ_inj : Function.Injective σ := by
      intro k₁ k₂ heq
      let k₁' : Fin p.length := ⟨k₁.1, Nat.lt_of_lt_of_le k₁.isLt j.2⟩
      let k₂' : Fin p.length := ⟨k₂.1, Nat.lt_of_lt_of_le k₂.isLt j.2⟩
      have hget : p[k₁'] = p[k₂'] := Fin.ext heq
      have hfin := (List.nodup_iff_injective_getElem.mp hp) hget
      have hval : k₁'.1 = k₂'.1 := congrArg Fin.val hfin
      exact Fin.ext hval
    let idFin : Fin (j.1 + 1) → ℕ := fun k ↦ k.1
    have hid_inj : Function.Injective idFin := Fin.val_injective
    let ξσ : Ω → Fin (j.1 + 1) → ℝ := fun ω k ↦ M.ξ (σ k) ω
    let ξid : Ω → Fin (j.1 + 1) → ℝ := fun ω k ↦ M.ξ (idFin k) ω
    have hmap_σ : M.P.map ξσ = Measure.pi fun _ ↦ M.P.map (M.ξ 0) := by
      have hi := (M.iIndep_ξ.precomp hσ_inj).map_fun_eq_pi_map
        (fun k ↦ (M.ξ_meas (σ k)).aemeasurable)
      refine hi.trans ?_
      congr 1; funext k; exact (M.ident_ξ (σ k)).map_eq
    have hmap_id : M.P.map ξid = Measure.pi fun _ ↦ M.P.map (M.ξ 0) := by
      have hi := (M.iIndep_ξ.precomp hid_inj).map_fun_eq_pi_map
        (fun k ↦ (M.ξ_meas (idFin k)).aemeasurable)
      refine hi.trans ?_
      congr 1; funext k; exact (M.ident_ξ (idFin k)).map_eq
    let E : Set (Fin (j.1 + 1) → ℝ) :=
      {v | (∑ k : Fin j.1, v k.castSucc) ≤ ((l + 1 : ℕ) : ℝ) * M.Q ∧
        ((l + 1 : ℕ) : ℝ) * M.Q < ∑ k : Fin (j.1 + 1), v k}
    have hE_m : MeasurableSet E := by
      have hm1 : Measurable fun v : Fin (j.1 + 1) → ℝ ↦ ∑ k : Fin j.1, v k.castSucc :=
        Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply _
      have hm2 : Measurable fun v : Fin (j.1 + 1) → ℝ ↦ ∑ k : Fin (j.1 + 1), v k :=
        Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply _
      exact (hm1 measurableSet_Iic).inter (hm2 measurableSet_Ioi)
    have hpre_σ : ξσ ⁻¹' E = dtdFailureEvent M.Q (fun i : Fin n ↦ M.ξ i.1) p j l := by
      ext ω; simp [E, ξσ, σ]
    have hpre_id : ξid ⁻¹' E =
        dtdFailureEvent M.Q M.ξ (List.range (j.1 + 1)) ⟨j.1, by simp⟩ l := by
      ext ω
      simp only [Set.mem_preimage, mem_dtdFailureEvent_iff, ξid, idFin]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · convert h1 using 1
          exact Finset.sum_congr rfl fun k _ ↦ by
            simp only [List.getElem_range]; rfl
        · convert h2 using 1
          exact Finset.sum_congr rfl fun k _ ↦ by simp only [List.getElem_range]
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · convert h1 using 1
          exact Finset.sum_congr rfl fun k _ ↦ by
            simp only [List.getElem_range]; rfl
        · convert h2 using 1
          exact Finset.sum_congr rfl fun k _ ↦ by simp only [List.getElem_range]
    have hmeas_σ : Measurable ξσ := Measurable.of_eval fun k ↦ M.ξ_meas (σ k)
    have hmeas_id : Measurable ξid := Measurable.of_eval fun k ↦ M.ξ_meas (idFin k)
    have hP_eq : M.P (dtdFailureEvent M.Q (fun i : Fin n ↦ M.ξ i.1) p j l) =
        M.P (dtdFailureEvent M.Q M.ξ (List.range (j.1 + 1)) ⟨j.1, by simp⟩ l) := by
      rw [← hpre_σ, ← hpre_id, ← Measure.map_apply hmeas_σ hE_m,
        ← Measure.map_apply hmeas_id hE_m, hmap_σ, hmap_id]
    simp [Measure.real, hP_eq]
  have htsum : (∑' l : ℕ, M.P.real (dtdFailureEvent M.Q (fun i : Fin n ↦ M.ξ i.1) p j l)) =
      dtdPhi M.P M.Q M.ξ j.1 := by
    rw [dtdPhi_def]; exact tsum_congr hprob_eq
  rw [htsum]; ring

/-- Lemma 5: for any `Nodup` route `p`, its oriented DTD
expected recourse satisfies `\bar{\mathcal{Q}}^{\mathrm{DTD}}_p ≤ L(p) * (p.length * μ / Q)`. -/
theorem dtdOrientedRecourse_le_routeLen_mul {Ω : Type*} [MeasurableSpace Ω]
    (M : EuclideanIIDModel Ω) {n : ℕ} (x : Fin n → Euc2) {p : List (Fin n)} (hp : p.Nodup) :
    dtdOrientedRecourse (eucMetricCost x) 0 M.Q M.P (fun i : Fin n ↦ M.ξ i.1) p ≤
      routeLen x p * ((p.length : ℝ) * M.meanDemand / M.Q) := by
  rw [dtdOrientedRecourse_eq_sum_dtdPhi M x hp]
  have h1 : ∑ j : Fin p.length, 2 * dtdPhi M.P M.Q M.ξ j.1 * ‖x p[j]‖ ≤
      ∑ j : Fin p.length, dtdPhi M.P M.Q M.ξ j.1 * routeLen x p := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [show 2 * dtdPhi M.P M.Q M.ξ j.1 * ‖x p[j]‖ =
        dtdPhi M.P M.Q M.ξ j.1 * (2 * ‖x p[j]‖) by ring]
    exact mul_le_mul_of_nonneg_left (two_mul_norm_le_routeLen x (List.getElem_mem j.2))
      (dtdPhi_nonneg M.P M.Q M.ξ j.1)
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_right (sum_dtdPhi_le M p.length)
    (routeLen_nonneg x p)).trans_eq (mul_comm _ _))

end DTDAccounting

/-! ### 4. Section 8.4: Asymptotic rate of the Basic-VRPSD -/

section BasicVRPSDAsymptotic

/-- A finite collection `π` of routes on `Fin n` is a feasible first-stage partition for the
Basic-VRPSD (unrestricted number of routes and no expected-capacity constraint) if every route is
nonempty and `Nodup`, routes are pairwise node-disjoint, and their union covers `Finset.univ`. -/
@[expose] def IsBasicVRPSDPartition {n : ℕ} (π : Finset (List (Fin n))) : Prop :=
  (∀ p ∈ π, p ≠ [] ∧ p.Nodup) ∧
    (Set.Pairwise (π : Set (List (Fin n))) fun p₁ p₂ ↦ Disjoint (pathNodes p₁) (pathNodes p₂)) ∧
    (∀ i : Fin n, ∃ p ∈ π, i ∈ pathNodes p)

lemma isBasicVRPSDPartition_def {n : ℕ} (π : Finset (List (Fin n))) :
    IsBasicVRPSDPartition π ↔
      (∀ p ∈ π, p ≠ [] ∧ p.Nodup) ∧
        (Set.Pairwise (π : Set (List (Fin n))) fun p₁ p₂ ↦
          Disjoint (pathNodes p₁) (pathNodes p₂)) ∧
        (∀ i : Fin n, ∃ p ∈ π, i ∈ pathNodes p) := Iff.rfl

lemma isBasicVRPSDPartition_iff {n : ℕ} (π : Finset (List (Fin n))) :
    IsBasicVRPSDPartition π ↔
      (∀ p ∈ π, p ≠ [] ∧ p.Nodup) ∧
        (Set.Pairwise (π : Set (List (Fin n))) fun p₁ p₂ ↦
          Disjoint (pathNodes p₁) (pathNodes p₂)) ∧
        (∀ i : Fin n, ∃ p ∈ π, i ∈ pathNodes p) := Iff.rfl

private lemma exists_singleton_isBasicVRPSDPartition (n : ℕ) :
    ∃ π : Finset (List (Fin n)), IsBasicVRPSDPartition π := by
  classical
  refine ⟨Finset.univ.image (fun i : Fin n ↦ [i]), fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_,
      fun i ↦ ⟨[i], Finset.mem_image_of_mem _ (Finset.mem_univ i), by simp⟩⟩
  · rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact ⟨List.cons_ne_nil i [], List.nodup_singleton i⟩
  · rw [Finset.mem_coe, Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨i₁, _, rfl⟩
    rcases hp₂ with ⟨i₂, _, rfl⟩
    have hij : i₁ ≠ i₂ := fun h ↦ hne (by rw [h])
    simpa using hij

private lemma isBasicVRPSDPartition_singleton_tour {n : ℕ} (hn : 0 < n) {p : List (Fin n)}
    (hp_nodup : p.Nodup) (hp_nodes : pathNodes p = Finset.univ) :
    IsBasicVRPSDPartition ({p} : Finset (List (Fin n))) := by
  refine ⟨fun q hq ↦ ?_, by simp, fun i ↦ ⟨p, Finset.mem_singleton_self p, ?_⟩⟩
  · rw [Finset.mem_singleton.mp hq]
    refine ⟨fun hnil ↦ ?_, hp_nodup⟩
    have hmem : (⟨0, hn⟩ : Fin n) ∈ pathNodes p := by rw [hp_nodes]; exact Finset.mem_univ _
    rw [hnil, pathNodes_nil] at hmem
    simp at hmem
  · rw [hp_nodes]; exact Finset.mem_univ i

/-- Optimal value `V_n^{OR}(x)` of the Basic-VRPSD under the continuous-support OR policy (`bF =
bP = 0`). -/
@[expose] noncomputable def basicVRPSDOptValueOR {n : ℕ} (x : Fin n → Euc2) (Q : ℝ)
    (law : Fin n → Measure ℝ) : ℝ :=
  sInf ((fun π ↦ ∑ p ∈ π, (routeLen x p + orRecourseReal (eucMetricCost x) 0 0 Q law p)) ''
    {π | IsBasicVRPSDPartition π})

lemma basicVRPSDOptValueOR_def {n : ℕ} (x : Fin n → Euc2) (Q : ℝ) (law : Fin n → Measure ℝ) :
    basicVRPSDOptValueOR x Q law =
      sInf ((fun π ↦ ∑ p ∈ π, (routeLen x p + orRecourseReal (eucMetricCost x) 0 0 Q law p)) ''
        {π | IsBasicVRPSDPartition π}) := rfl

/-- Optimal value `V_n^{DTD}(x)` of the Basic-VRPSD under the DTD policy (`bF = 0`). -/
@[expose] noncomputable def basicVRPSDOptValueDTD {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (x : Fin n → Euc2) (Q : ℝ) (P : Measure Ω) (ξ : Fin n → Ω → ℝ) : ℝ :=
  sInf ((fun π ↦ ∑ p ∈ π, (routeLen x p + dtdRecourse (eucMetricCost x) 0 Q P ξ p)) ''
    {π | IsBasicVRPSDPartition π})

lemma basicVRPSDOptValueDTD_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (x : Fin n → Euc2)
    (Q : ℝ) (P : Measure Ω) (ξ : Fin n → Ω → ℝ) :
    basicVRPSDOptValueDTD x Q P ξ =
      sInf ((fun π ↦ ∑ p ∈ π, (routeLen x p + dtdRecourse (eucMetricCost x) 0 Q P ξ p)) ''
        {π | IsBasicVRPSDPartition π}) := rfl

theorem basicVRPSDOptValueOR_nonneg {n : ℕ} (x : Fin n → Euc2) (Q : ℝ) (law : Fin n → Measure ℝ) :
    0 ≤ basicVRPSDOptValueOR x Q law := by
  refine Real.sInf_nonneg ?_; rintro _ ⟨π, _, rfl⟩
  exact Finset.sum_nonneg fun p _ ↦
    add_nonneg (routeLen_nonneg x p) (orRecourseReal_nonneg (eucMetricCost x) le_rfl le_rfl Q law p)

theorem basicVRPSDOptValueDTD_nonneg {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (x : Fin n → Euc2)
    (Q : ℝ) (P : Measure Ω) (ξ : Fin n → Ω → ℝ) :
    0 ≤ basicVRPSDOptValueDTD x Q P ξ := by
  refine Real.sInf_nonneg ?_; rintro _ ⟨π, _, rfl⟩
  exact Finset.sum_nonneg fun p _ ↦
    add_nonneg (routeLen_nonneg x p) (dtdRecourse_nonneg (eucMetricCost x) le_rfl Q P ξ p)

theorem basicVRPSDOptValueOR_le_of_partition {n : ℕ} (x : Fin n → Euc2) (Q : ℝ)
    (law : Fin n → Measure ℝ) {π : Finset (List (Fin n))} (hπ : IsBasicVRPSDPartition π) :
    basicVRPSDOptValueOR x Q law ≤
      ∑ p ∈ π, (routeLen x p + orRecourseReal (eucMetricCost x) 0 0 Q law p) := by
  refine csInf_le ⟨0, ?_⟩ ⟨π, hπ, rfl⟩
  rintro _ ⟨π', _, rfl⟩
  exact Finset.sum_nonneg fun p _ ↦
    add_nonneg (routeLen_nonneg x p) (orRecourseReal_nonneg (eucMetricCost x) le_rfl le_rfl Q law p)

theorem basicVRPSDOptValueDTD_le_of_partition {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (x : Fin n → Euc2) (Q : ℝ) (P : Measure Ω) (ξ : Fin n → Ω → ℝ)
    {π : Finset (List (Fin n))} (hπ : IsBasicVRPSDPartition π) :
    basicVRPSDOptValueDTD x Q P ξ ≤
      ∑ p ∈ π, (routeLen x p + dtdRecourse (eucMetricCost x) 0 Q P ξ p) := by
  refine csInf_le ⟨0, ?_⟩ ⟨π, hπ, rfl⟩
  rintro _ ⟨π', _, rfl⟩
  exact Finset.sum_nonneg fun p _ ↦
    add_nonneg (routeLen_nonneg x p) (dtdRecourse_nonneg (eucMetricCost x) le_rfl Q P ξ p)

/-- For any realization `x`, the Basic-VRPSD optimal value under OR never exceeds that under DTD. -/
theorem basicVRPSDOptValueOR_le_dtd {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω)
    {n : ℕ} (x : Fin n → Euc2) :
    basicVRPSDOptValueOR x M.Q (fun _ ↦ M.demandLaw) ≤
      basicVRPSDOptValueDTD x M.Q M.P (fun i : Fin n ↦ M.ξ i.1) := by
  obtain ⟨π₀, hπ₀⟩ := exists_singleton_isBasicVRPSDPartition n
  refine le_csInf ⟨_, π₀, hπ₀, rfl⟩ ?_
  rintro _ ⟨π, hπ, rfl⟩
  refine (basicVRPSDOptValueOR_le_of_partition x M.Q (fun _ ↦ M.demandLaw) hπ).trans ?_
  refine Finset.sum_le_sum fun p hp ↦ add_le_add le_rfl ?_
  exact orRecourseReal_le_dtdRecourse (eucMetricCost x) le_rfl le_rfl M.Q_pos
    (M.iIndep_ξ.precomp Fin.val_injective) (fun i ↦ M.hasLaw_ξ i.1)
    (fun i ↦ M.ξ_nonneg i.1) (fun i ↦ M.integrable_ξ i.1) (hπ.1 p hp).2

private lemma basicVRPSDOptValueDTD_div_le_const {Ω : Type*} [MeasurableSpace Ω]
    (M : EuclideanIIDModel Ω) (ω : Ω) {n : ℕ} (hn : 1 ≤ n) :
    basicVRPSDOptValueDTD (fun i : Fin n ↦ M.X i.1 ω) M.Q M.P (fun i : Fin n ↦ M.ξ i.1) /
        (n : ℝ) ≤
      2 * M.R * (1 + M.meanDemand / M.Q) := by
  classical
  let x : Fin n → Euc2 := fun i ↦ M.X i.1 ω
  obtain ⟨π₀, hπ₀⟩ := exists_singleton_isBasicVRPSDPartition n
  let π : Finset (List (Fin n)) := Finset.univ.image (fun i : Fin n ↦ [i])
  have hπ : IsBasicVRPSDPartition π := by
    refine ⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_,
        fun i ↦ ⟨[i], Finset.mem_image_of_mem _ (Finset.mem_univ i), by simp⟩⟩
    · rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact ⟨List.cons_ne_nil i [], List.nodup_singleton i⟩
    · rw [Finset.mem_coe, Finset.mem_image] at hp₁ hp₂
      rcases hp₁ with ⟨i₁, _, rfl⟩
      rcases hp₂ with ⟨i₂, _, rfl⟩
      have hij : i₁ ≠ i₂ := fun h ↦ hne (by rw [h])
      simpa using hij
  have hle := basicVRPSDOptValueDTD_le_of_partition x M.Q M.P (fun i : Fin n ↦ M.ξ i.1) hπ
  have hsum_le : ∑ p ∈ π, (routeLen x p + dtdRecourse (eucMetricCost x) 0 M.Q M.P
      (fun i : Fin n ↦ M.ξ i.1) p) ≤ (n : ℝ) * (2 * M.R * (1 + M.meanDemand / M.Q)) := by
    rw [Finset.sum_image (fun i₁ _ i₂ _ h ↦ by simpa using h)]
    calc ∑ i : Fin n, (routeLen x [i] +
          dtdRecourse (eucMetricCost x) 0 M.Q M.P (fun k : Fin n ↦ M.ξ k.1) [i])
        ≤ ∑ i : Fin n, (2 * M.R + (2 * M.R) * (1 * M.meanDemand / M.Q)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hr : routeLen x [i] ≤ 2 * M.R := by
            rw [routeLen_singleton]; exact mul_le_mul_of_nonneg_left (M.X_norm_le i.1 ω) zero_le_two
          have hd1 : dtdRecourse (eucMetricCost x) 0 M.Q M.P (fun k : Fin n ↦ M.ξ k.1) [i] ≤
              dtdOrientedRecourse (eucMetricCost x) 0 M.Q M.P (fun k : Fin n ↦ M.ξ k.1) [i] :=
            min_le_left _ _
          have hd2 := dtdOrientedRecourse_le_routeLen_mul M x (List.nodup_singleton i)
          simp only [List.length_singleton, Nat.cast_one] at hd2
          have hd3 : routeLen x [i] * (1 * M.meanDemand / M.Q) ≤
              (2 * M.R) * (1 * M.meanDemand / M.Q) :=
            mul_le_mul_of_nonneg_right hr
              (div_nonneg (mul_nonneg zero_le_one M.meanDemand_pos.le) M.Q_pos.le)
          linarith
      _ = (n : ℝ) * (2 * M.R * (1 + M.meanDemand / M.Q)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring_nf
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact (div_le_iff₀ hn_pos).mpr (by linarith)

private lemma isBoundedUnder_or_div {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω)
    (ω : Ω) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
        basicVRPSDOptValueOR (fun i : Fin n ↦ M.X i.1 ω) M.Q (fun _ ↦ M.demandLaw) / (n : ℝ)) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦
        basicVRPSDOptValueOR (fun i : Fin n ↦ M.X i.1 ω) M.Q (fun _ ↦ M.demandLaw) / (n : ℝ)) := by
  refine ⟨⟨2 * M.R * (1 + M.meanDemand / M.Q), eventually_map.mpr
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)⟩,
      ⟨0, eventually_map.mpr (Eventually.of_forall fun _n ↦
        div_nonneg (basicVRPSDOptValueOR_nonneg _ _ _) (Nat.cast_nonneg _))⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle := basicVRPSDOptValueOR_le_dtd M (fun i : Fin n ↦ M.X i.1 ω)
  exact (div_le_div_of_nonneg_right hle hn_pos.le).trans
    (basicVRPSDOptValueDTD_div_le_const M ω hn)

private lemma isBoundedUnder_dtd_div {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω)
    (ω : Ω) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
        basicVRPSDOptValueDTD (fun i : Fin n ↦ M.X i.1 ω) M.Q M.P
          (fun i : Fin n ↦ M.ξ i.1) / (n : ℝ)) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦
        basicVRPSDOptValueDTD (fun i : Fin n ↦ M.X i.1 ω) M.Q M.P
          (fun i : Fin n ↦ M.ξ i.1) / (n : ℝ)) :=
  ⟨⟨2 * M.R * (1 + M.meanDemand / M.Q), eventually_map.mpr
      ((eventually_ge_atTop 1).mono fun _n hn ↦
        basicVRPSDOptValueDTD_div_le_const M ω hn)⟩,
   ⟨0, eventually_map.mpr (Eventually.of_forall fun _n ↦
      div_nonneg (basicVRPSDOptValueDTD_nonneg _ _ _ _) (Nat.cast_nonneg _))⟩⟩

/-- Deterministic radial lower bound for the Basic-VRPSD under the OR policy (Eq. (8.12)). -/
theorem basicVRPSDOptValueOR_ge_radial {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω)
    {n : ℕ} (x : Fin n → Euc2) :
    (2 * M.meanDemand / M.Q) * ∑ i : Fin n, ‖x i‖ ≤
      basicVRPSDOptValueOR x M.Q (fun _ ↦ M.demandLaw) := by
  classical
  let _ := M.isProbabilityMeasure_demandLaw
  obtain ⟨π₀, hπ₀⟩ := exists_singleton_isBasicVRPSDPartition n
  refine le_csInf ⟨_, π₀, hπ₀, rfl⟩ ?_
  rintro _ ⟨π, hπ, rfl⟩
  have hpart : ∀ p ∈ π, (2 * M.meanDemand / M.Q) * ∑ i ∈ pathNodes p, ‖x i‖ ≤
      routeLen x p + orRecourseReal (eucMetricCost x) 0 0 M.Q (fun _ ↦ M.demandLaw) p := by
    intro p hp
    have hrad := routeLen_add_orRecourseReal_ge_radial x M.Q_pos
      (fun _ ↦ M.ae_nonneg_demandLaw) (fun _ ↦ M.integrable_id_demandLaw) p
    have hsum_p : (p.map (fun i ↦ (∫ s : ℝ, s ∂M.demandLaw) * ‖x i‖)).sum =
        M.meanDemand * ∑ i ∈ pathNodes p, ‖x i‖ := by
      simp_rw [M.integral_id_demandLaw, Finset.mul_sum, pathNodes_def]
      convert (List.sum_toFinset (fun i ↦ M.meanDemand * ‖x i‖) (hπ.1 p hp).2).symm
    rw [hsum_p] at hrad
    linarith [show (2 / M.Q) * (M.meanDemand * ∑ i ∈ pathNodes p, ‖x i‖) =
        (2 * M.meanDemand / M.Q) * ∑ i ∈ pathNodes p, ‖x i‖ by ring]
  have huniv : π.biUnion pathNodes = Finset.univ := by
    ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]; exact hπ.2.2 i
  calc (2 * M.meanDemand / M.Q) * ∑ i : Fin n, ‖x i‖
      = (2 * M.meanDemand / M.Q) * ∑ i ∈ π.biUnion pathNodes, ‖x i‖ := by rw [huniv]
    _ = ∑ p ∈ π, (2 * M.meanDemand / M.Q) * ∑ i ∈ pathNodes p, ‖x i‖ := by
        rw [Finset.sum_biUnion hπ.2.1, Finset.mul_sum]
    _ ≤ ∑ p ∈ π, (routeLen x p +
          orRecourseReal (eucMetricCost x) 0 0 M.Q (fun _ ↦ M.demandLaw) p) :=
        Finset.sum_le_sum hpart

/-- Lemma 6: almost surely, the liminf of the per-customer OR
Basic-VRPSD optimal value is at least `2 * μ * dBar / Q`. -/
theorem basicVRPSDOptValueOR_liminf_ge {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω) :
    ∀ᵐ ω ∂M.P, 2 * M.meanDemand * M.meanDist / M.Q ≤
      liminf (fun n : ℕ ↦ basicVRPSDOptValueOR (fun i : Fin n ↦ M.X i.1 ω) M.Q
        (fun _ ↦ M.demandLaw) / (n : ℝ)) atTop := by
  filter_upwards [M.strong_law_norm] with ω hω
  have hrate : (2 * M.meanDemand / M.Q) * M.meanDist = 2 * M.meanDemand * M.meanDist / M.Q := by
    ring
  have hlim_lo : Tendsto (fun n : ℕ ↦ (2 * M.meanDemand / M.Q) *
      ((∑ i : Fin n, ‖M.X i.1 ω‖) / (n : ℝ))) atTop
      (nhds (2 * M.meanDemand * M.meanDist / M.Q)) := by
    rw [← hrate]; exact tendsto_const_nhds.mul hω
  have hbd := isBoundedUnder_or_div M ω
  rw [← hlim_lo.liminf_eq]
  refine liminf_le_liminf ?_ hlim_lo.isBoundedUnder_ge hbd.1.isCoboundedUnder_ge
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrad := basicVRPSDOptValueOR_ge_radial M (fun i : Fin n ↦ M.X i.1 ω)
  rw [show (2 * M.meanDemand / M.Q) * ((∑ i : Fin n, ‖M.X i.1 ω‖) / (n : ℝ)) =
      ((2 * M.meanDemand / M.Q) * ∑ i : Fin n, ‖M.X i.1 ω‖) / (n : ℝ) by ring]
  exact div_le_div_of_nonneg_right hrad hn_pos.le

private lemma summation_by_parts_range (a b : ℕ → ℝ) (m' : ℕ) :
    ∑ j ∈ Finset.range (m' + 1), a j * b j =
      (∑ k ∈ Finset.range (m' + 1), a k) * b m' -
        ∑ j ∈ Finset.range m', (∑ k ∈ Finset.range (j + 1), a k) * (b (j + 1) - b j) := by
  induction m' with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := fun j ↦
        (∑ r ∈ Finset.range (j + 1), a r) * (b (j + 1) - b j))]
    have hsplit : ∑ r ∈ Finset.range (k + 1 + 1), a r =
        (∑ r ∈ Finset.range (k + 1), a r) + a (k + 1) := Finset.sum_range_succ _ _
    rw [hsplit]; ring

private lemma sum_norm_sub_succ_le_pathFlow {n : ℕ} (x : Fin n → Euc2) :
    ∀ p : List (Fin n),
      (∑ j ∈ Finset.range (p.length - 1),
        if hj : j + 1 < p.length then |‖x p[j]‖ - ‖x p[j + 1]‖| else 0) ≤
      pathFlow (eucMetricCost x).cost p
  | [] => by simp
  | [_] => by simp
  | u :: v :: rest => by
    have hlen : (u :: v :: rest).length - 1 = rest.length + 1 := by simp
    rw [hlen, Finset.sum_range_succ']
    have h0 : |‖x u‖ - ‖x v‖| ≤ ‖x u - x v‖ := abs_norm_sub_norm_le (x u) (x v)
    have ih := sum_norm_sub_succ_le_pathFlow x (v :: rest)
    have hlen2 : (v :: rest).length - 1 = rest.length := by simp
    rw [hlen2] at ih
    have htail : ∑ j ∈ Finset.range rest.length,
        (if hj : j + 1 + 1 < (u :: v :: rest).length then
          |‖x (u :: v :: rest)[j + 1]‖ - ‖x (u :: v :: rest)[j + 1 + 1]‖| else 0) =
        ∑ j ∈ Finset.range rest.length,
          (if hj : j + 1 < (v :: rest).length then
            |‖x (v :: rest)[j]‖ - ‖x (v :: rest)[j + 1]‖| else 0) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j + 1 < (v :: rest).length := by rw [Finset.mem_range] at hj; simp; omega
      have hj'' : j + 1 + 1 < (u :: v :: rest).length := by simp; omega
      simp only [hj', hj'', ↓reduceDIte, List.getElem_cons_succ]
    rw [htail]
    simp only [pathFlow_cons_cons, eucMetricCost_cost, eucPt_some,
      show (0 : ℕ) + 1 < (u :: v :: rest).length by simp, ↓reduceDIte, List.getElem_cons_zero]
    rw [show (u :: v :: rest)[1] = v from rfl]
    linarith

private lemma dtdOrientedRecourse_tour_le {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω)
    (ω : Ω) {n : ℕ} (hn : 1 ≤ n) {p : List (Fin n)} (hp_nodup : p.Nodup)
    (hp_nodes : pathNodes p = Finset.univ) :
    let x : Fin n → Euc2 := fun i ↦ M.X i.1 ω
    dtdOrientedRecourse (eucMetricCost x) 0 M.Q M.P (fun i : Fin n ↦ M.ξ i.1) p ≤
      (2 * M.meanDemand / M.Q) * ∑ i : Fin n, ‖x i‖ + 2 * routeLen x p + 2 * M.R := by
  intro x
  rw [dtdOrientedRecourse_eq_sum_dtdPhi M x hp_nodup]
  have hp_len : p.length = n := by
    rw [← pathNodes_card_eq_length hp_nodup, hp_nodes, Finset.card_univ, Fintype.card_fin]
  have hp_ne : p ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
  let a : ℕ → ℝ := fun k ↦ dtdPhi M.P M.Q M.ξ k - M.meanDemand / M.Q
  let b : ℕ → ℝ := fun j ↦ if hj : j < p.length then ‖x p[j]‖ else 0
  have hS_abs : ∀ m : ℕ, |∑ k ∈ Finset.range m, a k| ≤ 1 := fun m ↦ by
    have hsum_a : ∑ k ∈ Finset.range m, a k =
        (∑ k ∈ Finset.range m, dtdPhi M.P M.Q M.ξ k) - (m : ℝ) * M.meanDemand / M.Q := by
      simp only [a, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hsum_a]
    exact abs_le.mpr ⟨by linarith [sum_dtdPhi_ge_sub_one M m],
      by linarith [sum_dtdPhi_le M m]⟩
  have hdecomp : ∑ j : Fin p.length, 2 * dtdPhi M.P M.Q M.ξ j.1 * ‖x p[j]‖ =
      (2 * M.meanDemand / M.Q) * ∑ i : Fin n, ‖x i‖ +
        2 * ∑ j ∈ Finset.range p.length, a j * b j := by
    have hlead : ∑ j : Fin p.length, ‖x p[j]‖ = ∑ i : Fin n, ‖x i‖ := by
      have hinj : Function.Injective (fun j : Fin p.length ↦ p[j]) := fun j₁ j₂ heq ↦
        Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hp_nodup) heq))
      have himg : Finset.univ.image (fun j : Fin p.length ↦ p[j]) = Finset.univ := by
        ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        have him : i ∈ p := mem_pathNodes_iff.mp (hp_nodes ▸ Finset.mem_univ i)
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp him
        exact ⟨⟨k, hk⟩, hkeq⟩
      rw [← himg, Finset.sum_image fun j₁ _ j₂ _ heq ↦ hinj heq]
    have hsplit : ∑ j : Fin p.length, 2 * dtdPhi M.P M.Q M.ξ j.1 * ‖x p[j]‖ =
        (2 * M.meanDemand / M.Q) * ∑ j : Fin p.length, ‖x p[j]‖ +
          2 * ∑ j : Fin p.length, a j.1 * b j.1 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change 2 * dtdPhi M.P M.Q M.ξ j.1 * ‖x p[j.1]‖ =
        2 * M.meanDemand / M.Q * ‖x p[j.1]‖ + 2 * (a j.1 * b j.1)
      simp only [a, b, j.2, ↓reduceDIte]; ring
    rw [hsplit, hlead, Fin.sum_univ_eq_sum_range (fun j ↦ a j * b j)]
  rw [hdecomp]
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (show p.length ≠ 0 by omega)
  have hm'1 : p.length = m' + 1 := hm'
  have hparts := summation_by_parts_range a b m'
  rw [← hm'1] at hparts
  have hrem_abs : |∑ j ∈ Finset.range p.length, a j * b j| ≤
    pathFlow (eucMetricCost x).cost p + M.R := by
    rw [hparts]
    have htri := abs_sub ((∑ k ∈ Finset.range p.length, a k) * b m')
      (∑ j ∈ Finset.range m', (∑ k ∈ Finset.range (j + 1), a k) * (b (j + 1) - b j))
    have hterm1 : |(∑ k ∈ Finset.range p.length, a k) * b m'| ≤ M.R := by
      rw [abs_mul]
      have hm'_lt : m' < p.length := by omega
      have hb_le : |b m'| ≤ M.R := by
        simp only [b, hm'_lt, ↓reduceDIte, abs_norm]; exact M.X_norm_le _ ω
      calc |∑ k ∈ Finset.range p.length, a k| * |b m'|
          ≤ 1 * M.R := mul_le_mul (hS_abs p.length) hb_le (abs_nonneg _) zero_le_one
        _ = M.R := one_mul M.R
    have hterm2 : |∑ j ∈ Finset.range m', (∑ k ∈ Finset.range (j + 1), a k) *
        (b (j + 1) - b j)| ≤ pathFlow (eucMetricCost x).cost p := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hm'_eq : m' = p.length - 1 := by omega
      calc ∑ j ∈ Finset.range m', |(∑ k ∈ Finset.range (j + 1), a k) * (b (j + 1) - b j)|
          ≤ ∑ j ∈ Finset.range m', |b (j + 1) - b j| := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (hS_abs (j + 1))
        _ = ∑ j ∈ Finset.range (p.length - 1),
              if hj : j + 1 < p.length then |‖x p[j]‖ - ‖x p[j + 1]‖| else 0 := by
            rw [← hm'_eq]; refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj2 : j + 1 < p.length := by rw [Finset.mem_range, hm'_eq] at hj; omega
            have hj1 : j < p.length := by omega
            simp only [b, hj1, hj2, ↓reduceDIte, abs_sub_comm]
        _ ≤ pathFlow (eucMetricCost x).cost p := sum_norm_sub_succ_le_pathFlow x p
    linarith
  have hflow_le : pathFlow (eucMetricCost x).cost p ≤ routeLen x p := by
    cases p with
    | nil => exact absurd rfl hp_ne
    | cons u rest =>
      rw [routeLen_cons]
      have hlast := norm_nonneg (x ((u :: rest).getLast (List.cons_ne_nil u rest)))
      linarith [norm_nonneg (x u)]
  linarith [(abs_le.mp hrem_abs).2]

/-- Lemma 7: almost surely, the limsup of the per-customer DTD
Basic-VRPSD optimal value is at most `2 * μ * dBar / Q`. -/
theorem basicVRPSDOptValueDTD_limsup_le {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω) :
    ∀ᵐ ω ∂M.P,
      limsup (fun n : ℕ ↦ basicVRPSDOptValueDTD (fun i : Fin n ↦ M.X i.1 ω) M.Q M.P
        (fun i : Fin n ↦ M.ξ i.1) / (n : ℝ)) atTop ≤
      2 * M.meanDemand * M.meanDist / M.Q := by
  filter_upwards [M.strong_law_norm] with ω hω
  have hlim_hi : Tendsto (fun n : ℕ ↦ (2 * M.meanDemand / M.Q) *
      ((∑ i : Fin n, ‖M.X i.1 ω‖) / (n : ℝ)) +
      (24 * M.R * Real.sqrt (n : ℝ) + 26 * M.R) / (n : ℝ)) atTop
      (nhds (2 * M.meanDemand * M.meanDist / M.Q)) := by
    have h1 := tendsto_const_nhds (x := 2 * M.meanDemand / M.Q) |>.mul hω
    have h2 := h1.add (tendsto_linear_sqrt_err_div_atTop (24 * M.R) (26 * M.R))
    simpa [show (2 * M.meanDemand / M.Q) * M.meanDist + 0 =
        2 * M.meanDemand * M.meanDist / M.Q by ring] using h2
  have hbd := isBoundedUnder_dtd_div M ω
  rw [← hlim_hi.limsup_eq]
  refine limsup_le_limsup ?_ hbd.2.isCoboundedUnder_le hlim_hi.isBoundedUnder_le
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let x : Fin n → Euc2 := fun i ↦ M.X i.1 ω
  have hx : ∀ i : Fin n, ‖x i‖ ≤ M.R := fun i ↦ M.X_norm_le i.1 ω
  obtain ⟨p, hp_nodup, hp_nodes, hp_len⟩ := exists_strip_tour_le_sqrt M.R_nonneg x hx
  have hpart : IsBasicVRPSDPartition ({p} : Finset (List (Fin n))) :=
    isBasicVRPSDPartition_singleton_tour hn hp_nodup hp_nodes
  have hopt := basicVRPSDOptValueDTD_le_of_partition x M.Q M.P (fun i : Fin n ↦ M.ξ i.1) hpart
  rw [Finset.sum_singleton] at hopt
  have hdtd_le : dtdRecourse (eucMetricCost x) 0 M.Q M.P (fun i : Fin n ↦ M.ξ i.1) p ≤
      dtdOrientedRecourse (eucMetricCost x) 0 M.Q M.P (fun i : Fin n ↦ M.ξ i.1) p :=
    min_le_left _ _
  have hrec := dtdOrientedRecourse_tour_le M ω hn hp_nodup hp_nodes
  have hle : basicVRPSDOptValueDTD x M.Q M.P (fun i : Fin n ↦ M.ξ i.1) ≤
      (2 * M.meanDemand / M.Q) * ∑ i : Fin n, ‖x i‖ +
        (24 * M.R * Real.sqrt (n : ℝ) + 26 * M.R) := by
    linarith
  rw [show (2 * M.meanDemand / M.Q) * ((∑ i : Fin n, ‖M.X i.1 ω‖) / (n : ℝ)) +
      (24 * M.R * Real.sqrt (n : ℝ) + 26 * M.R) / (n : ℝ) =
      ((2 * M.meanDemand / M.Q) * ∑ i : Fin n, ‖x i‖ +
        (24 * M.R * Real.sqrt (n : ℝ) + 26 * M.R)) / (n : ℝ) by ring]
  exact div_le_div_of_nonneg_right hle hn_pos.le

/-- Theorem 11 (OR policy): almost surely, the per-customer OR Basic-VRPSD optimal value converges
to `2 * μ * dBar / Q`. -/
theorem basicVRPSDOptValueOR_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω) :
    ∀ᵐ ω ∂M.P, Tendsto (fun n : ℕ ↦ basicVRPSDOptValueOR (fun i : Fin n ↦ M.X i.1 ω) M.Q
      (fun _ ↦ M.demandLaw) / (n : ℝ)) atTop
      (nhds (2 * M.meanDemand * M.meanDist / M.Q)) := by
  filter_upwards [basicVRPSDOptValueOR_liminf_ge M, basicVRPSDOptValueDTD_limsup_le M] with
      ω hinf hsup
  have hbd_or := isBoundedUnder_or_div M ω
  have hbd_dtd := isBoundedUnder_dtd_div M ω
  have hle_sup : limsup (fun n : ℕ ↦ basicVRPSDOptValueOR (fun i : Fin n ↦ M.X i.1 ω) M.Q
      (fun _ ↦ M.demandLaw) / (n : ℝ)) atTop ≤
      limsup (fun n : ℕ ↦ basicVRPSDOptValueDTD (fun i : Fin n ↦ M.X i.1 ω) M.Q M.P
        (fun i : Fin n ↦ M.ξ i.1) / (n : ℝ)) atTop :=
    limsup_le_limsup (Eventually.of_forall fun n ↦
      div_le_div_of_nonneg_right (basicVRPSDOptValueOR_le_dtd M _) (Nat.cast_nonneg n))
      hbd_or.2.isCoboundedUnder_le hbd_dtd.1
  exact tendsto_of_le_liminf_of_limsup_le hinf (hle_sup.trans hsup) hbd_or.1 hbd_or.2

/-- Theorem 11 (DTD policy): almost surely, the per-customer DTD Basic-VRPSD optimal value
converges to `2 * μ * dBar / Q`. -/
theorem basicVRPSDOptValueDTD_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] (M : EuclideanIIDModel Ω) :
    ∀ᵐ ω ∂M.P, Tendsto (fun n : ℕ ↦ basicVRPSDOptValueDTD (fun i : Fin n ↦ M.X i.1 ω) M.Q M.P
      (fun i : Fin n ↦ M.ξ i.1) / (n : ℝ)) atTop
      (nhds (2 * M.meanDemand * M.meanDist / M.Q)) := by
  filter_upwards [basicVRPSDOptValueOR_liminf_ge M, basicVRPSDOptValueDTD_limsup_le M] with
      ω hinf hsup
  have hbd_or := isBoundedUnder_or_div M ω
  have hbd_dtd := isBoundedUnder_dtd_div M ω
  have hle_inf : liminf (fun n : ℕ ↦ basicVRPSDOptValueOR (fun i : Fin n ↦ M.X i.1 ω) M.Q
      (fun _ ↦ M.demandLaw) / (n : ℝ)) atTop ≤
      liminf (fun n : ℕ ↦ basicVRPSDOptValueDTD (fun i : Fin n ↦ M.X i.1 ω) M.Q M.P
        (fun i : Fin n ↦ M.ξ i.1) / (n : ℝ)) atTop :=
    liminf_le_liminf (Eventually.of_forall fun n ↦
      div_le_div_of_nonneg_right (basicVRPSDOptValueOR_le_dtd M _) (Nat.cast_nonneg n))
      hbd_or.2 hbd_dtd.1.isCoboundedUnder_ge
  exact tendsto_of_le_liminf_of_limsup_le (hinf.trans hle_inf) hsup hbd_dtd.1 hbd_dtd.2

end BasicVRPSDAsymptotic

attribute [nolint defsWithUnderscore] EuclideanIIDModel.P EuclideanIIDModel.X
  EuclideanIIDModel.ξ EuclideanIIDModel.R EuclideanIIDModel.Q EuclideanIIDModel.demandLaw
  EuclideanIIDModel.meanDemand EuclideanIIDModel.meanDist EuclideanIIDModel.binPackingCap
  EuclideanIIDModel.binPackingAlpha dtdPhi IsBasicVRPSDPartition basicVRPSDOptValueOR
  basicVRPSDOptValueDTD

end Papers.arxiv_2508_05877
