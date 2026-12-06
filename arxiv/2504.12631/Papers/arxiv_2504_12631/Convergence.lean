module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Geometry-preserving
   Numerical Scheme for Riemannian Stochastic Differential Equations", arXiv:2504.12631v1,
   https://arxiv.org/abs/2504.12631v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12631.StepDiscretizationError
public import Papers.arxiv_2504_12631.SphereGeometry

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Finance.SimpleStrategy.Basic

/-!
# Strong Convergence Analysis: Lemma 3 and Theorem 2 (`expEMPath` vs. Exact SDE Solution)

This module formalizes **Lemma 3** comparing the continuous auxiliary process `auxProcess` (`x_δ`)
to any exact manifold SDE solution `x` (`IsManifoldSDESolution`) via Grönwall stability on
`[0, T]`, and **Theorem 2** (`thm:cov-rate`) establishing the strong convergence order
`(1 - ε) / 2` of the Exponential Euler--Maruyama scheme `expEMPath` on general manifolds
`zeroLocus h`, together with its codimension-`1` and compact-manifold corollaries under standard
Lean axioms.

## Main declarations

* `auxConvConst`, `auxConvConst_def`, `auxConvConst_pos`, `expEMConvConst`,
  `expEMConvConst_def`, `expEMConvConst_pos`, `expEMAlg1ConvConst`, `expEMAlg1ConvConst_def`,
  `expEMAlg1ConvConst_pos`: explicit `M`-independent convergence constants.
* `aestronglyMeasurable_sSup_auxProcess_sub_sol`, `memLp_sSup_auxProcess_sub_sol`,
  `integral_sq_sSup_auxProcess_sub_sol_le`: measurability, `L²` integrability, and **Lemma 3**
  `O(δ^{1 - ε})` bound comparing `auxProcess` and `x`.
* `aestronglyMeasurable_sSup_expEMPath_sub_sol`, `memLp_sSup_expEMPath_sub_sol`,
  `integral_sq_sSup_expEMPath_sub_sol_le`, `strongOrder_expEMPath_sub_sol_le`: **Theorem 2**
  (`thm:cov-rate`) squared and strong-order `(1 - ε) / 2` convergence rates for `expEMPath`.
* `integral_sq_sSup_expEMPath_sub_sol_le_of_one`,
  `strongOrder_expEMPath_sub_sol_le_of_one`: codimension-`1` variants under
  `HasGradLowerBound h L₁`.
* `strongOrder_expEMPath_sub_sol_of_isCompact`: compact-manifold corollary deducing Assumptions 3
  and 4 automatically from `IsRegularZeroLocus h` and `IsCompact (zeroLocus h)`.
* `aestronglyMeasurable_sSup_expEMPathAlg1_sub_sol`, `memLp_sSup_expEMPathAlg1_sub_sol`,
  `integral_sq_sSup_expEMPathAlg1_sub_sol_le`, `strongOrder_expEMPathAlg1_sub_sol_le`,
  `integral_sq_sSup_expEMPathAlg1_sub_sol_le_of_one`,
  `strongOrder_expEMPathAlg1_sub_sol_le_of_one`, `strongOrder_expEMPathAlg1_sub_sol_of_isCompact`:
  matching **Theorem 2** strong convergence theorems for Algorithm 1's literal right-endpoint
  interpolation `expEMPathAlg1`.

## Source correspondence

* Section 3.2 (strong convergence order definition) and Section 5 (Lemma 3 and Theorem 2,
  `thm:cov-rate`) of Wang and Solo (arXiv:2504.12631v1).

## Formalization Notes

* For codimension `m ≥ 2`, `strongOrder_expEMPath_sub_sol_le` uses `HasNormalCoercivity h L₁`
  (automatically satisfied on compact regular zero loci by
  `IsRegularZeroLocus.exists_hasNormalCoercivity_of_isCompact`), while
  `strongOrder_expEMPath_sub_sol_le_of_one` retains literal `HasGradLowerBound h L₁` for `m = 1`
  (see `README.md#formalization-notes`).
-/

public section
noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2504_12631

/-! ### 1. Explicit convergence constants and positivity -/
section Constants

/-- Explicit `M`-independent constant for Lemma 3 (`auxProcess` vs. exact solution `x`). -/
def auxConvConst (_n m d : ℕ) (L₁ L₂ L₃ L C : ℝ) (T : ℝ≥0) (ε : ℝ) : ℝ :=
  let K := 6 * L ^ 2 * (4 * (T : ℝ) + (d : ℝ) ^ 2)
  24 * L ^ 2 * ((T : ℝ) + (d : ℝ) ^ 2) * (T : ℝ) *
    (1 + K * (T : ℝ) * Real.exp (K * (T : ℝ))) *
    stepDiscretizationConst m d L₁ L₂ L₃ C T ε

/-- Definitional unfolding of `auxConvConst`. -/
theorem auxConvConst_def (n m d : ℕ) (L₁ L₂ L₃ L C : ℝ) (T : ℝ≥0) (ε : ℝ) :
    auxConvConst n m d L₁ L₂ L₃ L C T ε =
      24 * L ^ 2 * ((T : ℝ) + (d : ℝ) ^ 2) * (T : ℝ) *
        (1 + 6 * L ^ 2 * (4 * (T : ℝ) + (d : ℝ) ^ 2) * (T : ℝ) *
          Real.exp (6 * L ^ 2 * (4 * (T : ℝ) + (d : ℝ) ^ 2) * (T : ℝ))) *
        stepDiscretizationConst m d L₁ L₂ L₃ C T ε := by
  rfl

/-- Positivity of `auxConvConst` whenever `L > 0`, `C > 0`, `T > 0`, and `ε > 0`. -/
theorem auxConvConst_pos (n m d : ℕ) {L₁ L₂ L₃ L C ε : ℝ} (hL : 0 < L) (hC : 0 < C)
    {T : ℝ≥0} (hT : 0 < T) (hε : 0 < ε) :
    0 < auxConvConst n m d L₁ L₂ L₃ L C T ε := by
  rw [auxConvConst_def]
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.2 hT
  have hstep := stepDiscretizationConst_pos m d (L₁ := L₁) (L₂ := L₂) (L₃ := L₃) hC hT hε
  positivity

private lemma auxConvConst_nonneg (n m d : ℕ) {L₁ L₂ L₃ L C ε : ℝ} (hC : 0 < C)
    {T : ℝ≥0} (hT : 0 < T) (hε : 0 < ε) :
    0 ≤ auxConvConst n m d L₁ L₂ L₃ L C T ε := by
  rw [auxConvConst_def]
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.2 hT
  have hstep := (stepDiscretizationConst_pos m d (L₁ := L₁) (L₂ := L₂) (L₃ := L₃) hC hT hε).le
  positivity

/-- Explicit `M`-independent constant for Theorem 2 (`expEMPath` vs. exact solution `x`). -/
def expEMConvConst (n m d : ℕ) (L₁ L₂ L₃ L C : ℝ) (T : ℝ≥0) (ε : ℝ) : ℝ :=
  2 * (stepDiscretizationConst m d L₁ L₂ L₃ C T ε + auxConvConst n m d L₁ L₂ L₃ L C T ε)

/-- Definitional unfolding of `expEMConvConst`. -/
theorem expEMConvConst_def (n m d : ℕ) (L₁ L₂ L₃ L C : ℝ) (T : ℝ≥0) (ε : ℝ) :
    expEMConvConst n m d L₁ L₂ L₃ L C T ε =
      2 * (stepDiscretizationConst m d L₁ L₂ L₃ C T ε + auxConvConst n m d L₁ L₂ L₃ L C T ε) := by
  rfl

/-- Positivity of `expEMConvConst` whenever `C > 0`, `T > 0`, and `ε > 0`. -/
theorem expEMConvConst_pos (n m d : ℕ) {L₁ L₂ L₃ L C ε : ℝ} (hC : 0 < C)
    {T : ℝ≥0} (hT : 0 < T) (hε : 0 < ε) :
    0 < expEMConvConst n m d L₁ L₂ L₃ L C T ε := by
  rw [expEMConvConst_def]
  have hstep := stepDiscretizationConst_pos m d (L₁ := L₁) (L₂ := L₂) (L₃ := L₃) hC hT hε
  have haux := auxConvConst_nonneg n m d (L₁ := L₁) (L₂ := L₂) (L₃ := L₃) (L := L) hC hT hε
  linarith

/-- Explicit `M`-independent constant for Theorem 2 using Algorithm 1's right-endpoint
interpolation `expEMPathAlg1`. -/
def expEMAlg1ConvConst (n m d : ℕ) (L₁ L₂ L₃ L C : ℝ) (T : ℝ≥0) (ε : ℝ) : ℝ :=
  2 * expEMConvConst n m d L₁ L₂ L₃ L C T ε +
    16 * C ^ 2 * (T : ℝ) * (T : ℝ) ^ ε +
    4 * C ^ 2 * (d : ℝ) ^ 2 * (2 * (4 * (T : ℝ)) ^ ε / ε + 4 * (T : ℝ) ^ ε)

/-- Definitional unfolding of `expEMAlg1ConvConst`. -/
theorem expEMAlg1ConvConst_def (n m d : ℕ) (L₁ L₂ L₃ L C : ℝ) (T : ℝ≥0) (ε : ℝ) :
    expEMAlg1ConvConst n m d L₁ L₂ L₃ L C T ε =
      2 * expEMConvConst n m d L₁ L₂ L₃ L C T ε +
        16 * C ^ 2 * (T : ℝ) * (T : ℝ) ^ ε +
        4 * C ^ 2 * (d : ℝ) ^ 2 * (2 * (4 * (T : ℝ)) ^ ε / ε + 4 * (T : ℝ) ^ ε) := by
  rfl

/-- Positivity of `expEMAlg1ConvConst` whenever `C > 0`, `T > 0`, and `ε > 0`. -/
theorem expEMAlg1ConvConst_pos (n m d : ℕ) {L₁ L₂ L₃ L C ε : ℝ} (hC : 0 < C)
    {T : ℝ≥0} (hT : 0 < T) (hε : 0 < ε) :
    0 < expEMAlg1ConvConst n m d L₁ L₂ L₃ L C T ε := by
  rw [expEMAlg1ConvConst_def]
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.2 hT
  have hconv := expEMConvConst_pos n m d (L₁ := L₁) (L₂ := L₂) (L₃ := L₃) (L := L) hC hT hε
  positivity

end Constants

/-! ### 2. Lemma 3 (`auxProcess` vs. exact SDE solution `x`) -/
section Lemma3

variable {n m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {αs : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
    {α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
  {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (n + m))} {x₀ : Ω → EuclideanSpace ℝ (Fin (n + m))}

private lemma timeMeasure_eq_nnvolume (T : ℝ≥0) :
    timeMeasure T = nnvolume.restrict (Set.Ioc 0 T) := by
  rw [timeMeasure_def, ← nnvolume_def]

private lemma integral_timeMeasure_eq_intervalIntegral {f : ℝ≥0 → ℝ} (T : ℝ≥0) :
    ∫ s, f s ∂(timeMeasure T) = ∫ r in (0 : ℝ)..(T : ℝ), f r.toNNReal := by
  rw [intervalIntegral.integral_of_le T.coe_nonneg, ← map_coe_timeMeasure T,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp only [Real.toNNReal_coe]

private lemma init_stronglyMeasurable_of_sol
    {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    (hsol : IsManifoldSDESolution h ℱ W P hW αs α x x₀) :
    StronglyMeasurable[ℱ 0] x₀ := by
  have hpi : StronglyMeasurable[ℱ 0] (fun ω i ↦ x₀ ω i) := by
    let _ : MeasurableSpace Ω := ℱ 0
    exact (measurable_pi_iff.mpr fun i ↦
      (hsol.coord_isMultiItoProcess i).stronglyMeasurable_init.measurable).stronglyMeasurable
  have heq : (fun ω ↦ WithLp.toLp 2 (fun i ↦ x₀ ω i)) = x₀ := funext fun ω ↦ rfl
  simpa only [heq] using
    (PiLp.continuous_toLp 2 (fun _ : Fin (n + m) ↦ ℝ)).comp_stronglyMeasurable hpi

private lemma isMultiItoProcess_auxProcess_sub_sol [IsProbabilityMeasure P]
    {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    (hr : IsRegularZeroLocus h) {L C : ℝ} (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (T : ℝ≥0) (M : ℕ)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀))
    (hsol : IsManifoldSDESolution h ℱ W P hW αs α x x₀)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) :
    ∀ i : Fin (n + m), IsMultiItoProcess ℱ W P hW
      (fun t ω ↦ auxProcess h αs α ℱ W P hW T M x₀ t ω i - x t ω i)
      (fun _ ↦ 0)
      (simpleHolding (gridPt T M) M (fun k ω' ↦
          (αs (expEMIterate h αs α W T M x₀ k ω') +
            stratToItoDrift α (expEMIterate h αs α W T M x₀ k ω')) i) -
        fun t ω ↦ (αs (x t ω) + stratToItoDrift α (x t ω)) i)
      (fun j ↦ simpleHolding (gridPt T M) M (fun k ω' ↦
          α j (expEMIterate h αs α W T M x₀ k ω') i) -
        fun t ω ↦ α j (x t ω) i) := by
  intro i
  have hx₀_sm := init_stronglyMeasurable_of_sol hsol
  have hx₀_lp : ∀ i', MemLp (fun ω ↦ x₀ ω i') 2 P :=
    fun i' ↦ (hsol.coord_isMultiItoProcess i').memLp_init
  have hprocδ := isMultiItoProcess_auxProcess_of_lipschitz (hW := hW) hr hL hC T M hx₀_mem
    hx₀_sm hx₀_lp hW_cont i
  have hprocx := hsol.coord_isMultiItoProcess i
  have ha_bi := hprocδ.brownianIntegrable_drift.sub hprocx.brownianIntegrable_drift
  have hb_bi := fun j ↦ (hprocδ.brownianIntegrable_diff j).sub (hprocx.brownianIntegrable_diff j)
  rw [isMultiItoProcess_iff]
  refine ⟨stronglyMeasurable_const, memLp_const 0,
    hprocδ.isStronglyPredictable_X.sub hprocx.isStronglyPredictable_X, ?_,
    fun t ↦ (hprocδ.memLp_X t).sub (hprocx.memLp_X t), ha_bi, hb_bi, fun t ↦ ?_⟩
  · filter_upwards [hprocδ.ae_continuous_X, hprocx.ae_continuous_X] with ω h1 h2
    exact h1.sub h2
  · have haδ_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦
        simpleHolding (gridPt T M) M (fun k ω' ↦
          (αs (expEMIterate h αs α W T M x₀ k ω') +
            stratToItoDrift α (expEMIterate h αs α W T M x₀ k ω')) i) s ω)
        (Set.Ioc 0 t) nnvolume := by
      simpa only [IntegrableOn, timeMeasure_eq_nnvolume, Function.uncurry_apply_pair] using
        ((hprocδ.brownianIntegrable_drift.memLp_timeMeasure t).integrable one_le_two).prod_left_ae
    have hax_int : ∀ᵐ ω ∂P, IntegrableOn
        (fun s ↦ (αs (x s ω) + stratToItoDrift α (x s ω)) i) (Set.Ioc 0 t) nnvolume := by
      simpa only [IntegrableOn, timeMeasure_eq_nnvolume, Function.uncurry_apply_pair] using
        ((hprocx.brownianIntegrable_drift.memLp_timeMeasure t).integrable one_le_two).prod_left_ae
    have hito_sub : ∀ᵐ ω ∂P, ∀ j : Fin d, (hW j).itoIntegral
        (simpleHolding (gridPt T M) M (fun k ω' ↦
            α j (expEMIterate h αs α W T M x₀ k ω') i) -
          fun s ω' ↦ α j (x s ω') i) t ω =
        (hW j).itoIntegral (simpleHolding (gridPt T M) M (fun k ω' ↦
            α j (expEMIterate h αs α W T M x₀ k ω') i)) t ω -
          (hW j).itoIntegral (fun s ω' ↦ α j (x s ω') i) t ω :=
      ae_all_iff.mpr fun j ↦ ((hW j).itoIntegral_sub_indist (hW_cont j)
        (hprocδ.brownianIntegrable_diff j) (hprocx.brownianIntegrable_diff j)).ae_eq_eval t
    filter_upwards [hprocδ.ae_eq t, hprocx.ae_eq t, haδ_int, hax_int, hito_sub] with
      ω hδ hx hIδ hIx hito
    rw [hδ, hx, zero_add]
    have hI_sub : (∫ s in Set.Ioc 0 t, (simpleHolding (gridPt T M) M (fun k ω' ↦
          (αs (expEMIterate h αs α W T M x₀ k ω') +
            stratToItoDrift α (expEMIterate h αs α W T M x₀ k ω')) i) -
          fun s ω' ↦ (αs (x s ω') + stratToItoDrift α (x s ω')) i) s ω ∂nnvolume) =
        (∫ s in Set.Ioc 0 t, simpleHolding (gridPt T M) M (fun k ω' ↦
          (αs (expEMIterate h αs α W T M x₀ k ω') +
            stratToItoDrift α (expEMIterate h αs α W T M x₀ k ω')) i) s ω ∂nnvolume) -
        (∫ s in Set.Ioc 0 t, (αs (x s ω) + stratToItoDrift α (x s ω)) i ∂nnvolume) :=
      integral_sub hIδ hIx
    have hsum_sub : (∑ j : Fin d, (hW j).itoIntegral
          (simpleHolding (gridPt T M) M (fun k ω' ↦
              α j (expEMIterate h αs α W T M x₀ k ω') i) -
            fun s ω' ↦ α j (x s ω') i) t ω) =
        (∑ j : Fin d, (hW j).itoIntegral (simpleHolding (gridPt T M) M (fun k ω' ↦
            α j (expEMIterate h αs α W T M x₀ k ω') i)) t ω) -
        ∑ j : Fin d, (hW j).itoIntegral (fun s ω' ↦ α j (x s ω') i) t ω := by
      simp_rw [hito, Finset.sum_sub_distrib]
    rw [hI_sub, hsum_sub]; ring

private lemma icc_subset_closure_ratGridIcc (T : ℝ≥0) :
    Set.Icc 0 T ⊆ closure (ratGridIcc 0 T) := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · exact subset_closure (mem_ratGridIcc_iff.2 ⟨Or.inl rfl, le_rfl, zero_le⟩)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q, hq1, hq2⟩ :=
    exists_rat_btwn (max_lt (NNReal.coe_pos.2 hs_pos) (sub_lt_self (s : ℝ) hε))
  have hq_nn : 0 ≤ (q : ℝ) := ((le_max_left _ _).trans_lt hq1).le
  have hq_le_s : Real.toNNReal (q : ℝ) ≤ s := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq_nn]; exact hq2.le
  refine ⟨Real.toNNReal (q : ℝ),
    mem_ratGridIcc_iff.2 ⟨Or.inr (Or.inr ⟨q, rfl⟩), zero_le, hq_le_s.trans hs.2⟩, ?_⟩
  rw [NNReal.dist_eq, Real.coe_toNNReal _ hq_nn, abs_of_nonneg (sub_nonneg.2 hq2.le)]
  linarith [(le_max_right _ _).trans_lt hq1]

private lemma sSup_Icc_eq_iSup_rat {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    sSup (f '' Set.Icc 0 T) = ⨆ p : ratGridIcc 0 T, f p.1 := by
  have hsub : ratGridIcc 0 T ⊆ Set.Icc 0 T := fun _ hp ↦ (mem_ratGridIcc_iff.1 hp).2
  have _ : Nonempty (ratGridIcc 0 T) :=
    ⟨⟨0, mem_ratGridIcc_iff.2 ⟨Or.inl rfl, le_rfl, zero_le⟩⟩⟩
  have hbdd : BddAbove (f '' Set.Icc 0 T) := (isCompact_Icc.image hf).bddAbove
  have hbdd_r : BddAbove (Set.range fun p : ratGridIcc 0 T ↦ f p.1) :=
    let ⟨B, hB⟩ := hbdd; ⟨B, by rintro _ ⟨p, rfl⟩; exact hB ⟨p.1, hsub p.2, rfl⟩⟩
  refine le_antisymm (csSup_le ⟨f 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_)
    (ciSup_le fun p ↦ le_csSup hbdd ⟨p.1, hsub p.2, rfl⟩)
  rintro _ ⟨t, ht, rfl⟩
  have hmem : ratGridIcc 0 T ⊆ {u : ℝ≥0 | f u ≤ ⨆ p : ratGridIcc 0 T, f p.1} := fun u hu ↦ by
    rw [Set.mem_ofPred_eq]; exact le_ciSup hbdd_r ⟨u, hu⟩
  exact closure_minimal hmem (isClosed_le hf continuous_const)
    (icc_subset_closure_ratGridIcc T ht)

/-- Almost-sure strong measurability of `ω₀ ↦ sup_{0 ≤ t ≤ T} ‖x_δ(t) - x(t)‖`. -/
theorem aestronglyMeasurable_sSup_auxProcess_sub_sol (hr : IsRegularZeroLocus h) {L C : ℝ}
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀)) (T : ℝ≥0) (M : ℕ)
    (hsol : IsManifoldSDESolution h ℱ W P hW.coord_isFilteredPreBrownianReal αs α x x₀)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) :
    AEStronglyMeasurable (fun ω₀ ↦ sSup ((fun t : ℝ≥0 ↦
      ‖auxProcess h αs α ℱ W P hW.coord_isFilteredPreBrownianReal T M x₀ t ω₀ - x t ω₀‖) ''
        Set.Icc 0 T)) P := by
  have := hW.isProbabilityMeasure
  let hWf := hW.coord_isFilteredPreBrownianReal
  have _ : Countable (ratGridIcc 0 T) := (countable_ratGridIcc 0 T).to_subtype
  have hproc := isMultiItoProcess_auxProcess_sub_sol (hW := hWf) hr hL hC T M hW_cont hsol hx₀_mem
  have hnorm_sm : ∀ t : ℝ≥0, StronglyMeasurable (fun ω₀ ↦
      ‖auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ - x t ω₀‖) := fun t ↦ by
    have hpi : StronglyMeasurable (fun ω₀ i ↦
        auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ i - x t ω₀ i) :=
      (measurable_pi_iff.mpr fun i ↦
        (((hproc i).isStronglyPredictable_X.stronglyAdapted t).mono
          (ℱ.le t)).measurable).stronglyMeasurable
    have heq : (fun ω₀ ↦ ‖auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ - x t ω₀‖) =
        fun ω₀ ↦ ‖WithLp.toLp 2 (fun i ↦
          auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ i - x t ω₀ i)‖ := rfl
    rw [heq]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin (n + m) ↦ ℝ)).norm.comp_stronglyMeasurable hpi
  have hae_cont : ∀ᵐ ω₀ ∂P, Continuous
      (fun t ↦ ‖auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ - x t ω₀‖) := by
    filter_upwards [auxProcess_ae_continuous (hW := hWf) hr hL hC T M hx₀_mem
        (init_stronglyMeasurable_of_sol hsol)
        (fun i ↦ (hsol.coord_isMultiItoProcess i).memLp_init) hW_cont,
      hsol.ae_continuous] with ω₀ hδ hx
    exact (hδ.sub hx).norm
  have hae_eq : (fun ω₀ ↦ sSup ((fun t : ℝ≥0 ↦
        ‖auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)) =ᵐ[P]
      fun ω₀ ↦ ⨆ p : ratGridIcc 0 T,
        ‖auxProcess h αs α ℱ W P hWf T M x₀ p.1 ω₀ - x p.1 ω₀‖ :=
    hae_cont.mono fun ω₀ hcont ↦ sSup_Icc_eq_iSup_rat hcont T
  exact (AEMeasurable.iSup fun p : ratGridIcc 0 T ↦
    (hnorm_sm p.1).aestronglyMeasurable.aemeasurable).aestronglyMeasurable.congr hae_eq.symm

/-- `L²(P)` integrability of `ω₀ ↦ sup_{0 ≤ t ≤ T} ‖x_δ(t) - x(t)‖`. -/
theorem memLp_sSup_auxProcess_sub_sol (hr : IsRegularZeroLocus h) {L C : ℝ}
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀)) (T : ℝ≥0) (M : ℕ)
    (hsol : IsManifoldSDESolution h ℱ W P hW.coord_isFilteredPreBrownianReal αs α x x₀)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) :
    MemLp (fun ω₀ ↦ sSup ((fun t : ℝ≥0 ↦
      ‖auxProcess h αs α ℱ W P hW.coord_isFilteredPreBrownianReal T M x₀ t ω₀ - x t ω₀‖) ''
        Set.Icc 0 T)) 2 P := by
  have := hW.isProbabilityMeasure
  let hWf := hW.coord_isFilteredPreBrownianReal
  have haesm := aestronglyMeasurable_sSup_auxProcess_sub_sol hr hL hC hW hW_cont T M hsol hx₀_mem
  have hproc := isMultiItoProcess_auxProcess_sub_sol (hW := hWf) hr hL hC T M hW_cont hsol hx₀_mem
  let maj : Ω → ℝ := fun ω₀ ↦ ∑ i : Fin (n + m),
    sSup ((fun t : ℝ≥0 ↦ |auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ i - x t ω₀ i|) '' Set.Icc 0 T)
  have hmaj_lp : MemLp maj 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hproc i).memLp_sSup_abs_Icc hW_cont T
  have hdom : ∀ᵐ ω₀ ∂P, ‖sSup ((fun t : ℝ≥0 ↦
      ‖auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)‖ ≤ ‖maj ω₀‖ := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hproc i).ae_continuous_X] with ω₀ hcont
    let S (i : Fin (n + m)) : ℝ := sSup ((fun t : ℝ≥0 ↦
      |auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ i - x t ω₀ i|) '' Set.Icc 0 T)
    have hS_nn : ∀ i, 0 ≤ S i := fun i ↦
      Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
    have hsup_nn : 0 ≤ sSup ((fun t : ℝ≥0 ↦
        ‖auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T) :=
      Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
    have hle : sSup ((fun t : ℝ≥0 ↦
        ‖auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T) ≤ maj ω₀ := by
      refine csSup_le ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      have hcoord : ∀ i, (auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ i - x t ω₀ i) ^ 2 ≤ S i ^ 2 :=
        fun i ↦ by
          have h1 : |auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ i - x t ω₀ i| ≤ S i :=
            le_csSup (isCompact_Icc.image (hcont i).abs).bddAbove ⟨t, ht, rfl⟩
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hnorm_sq : ‖auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ - x t ω₀‖ ^ 2 ≤
          (∑ i : Fin (n + m), S i) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc ∑ i : Fin (n + m), (auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ i - x t ω₀ i) ^ 2
            ≤ ∑ i : Fin (n + m), S i ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
          _ ≤ (∑ i : Fin (n + m), S i) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hS_nn i
      exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ ↦ hS_nn i)).1 hnorm_sq
    rw [Real.norm_of_nonneg hsup_nn, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ hS_nn i)]
    exact hle
  exact hmaj_lp.mono haesm hdom

private lemma simpleHolding_eq_expEMPath_of_notMem {n m d : ℕ} {Ω : Type*}
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
      {αs : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
    {α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
      {W : Fin d → ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M) {x₀ : Ω → EuclideanSpace ℝ (Fin (n + m))}
    (f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))) (i : Fin (n + m))
      {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 T)
    (hsF : s ∉ (Finset.image (gridPt T M) (Finset.range (M + 1)) : Set ℝ≥0)) (ω : Ω) :
    simpleHolding (gridPt T M) M
        (fun k ω' ↦ f (expEMIterate h αs α W T M x₀ k ω') i) s ω =
      f (expEMPath h αs α W T M x₀ s ω) i := by
  have hs_ne_T : s ≠ T := fun heq ↦ hsF (by
    rw [Finset.coe_image, Set.mem_image]
    exact ⟨M, by simp, by rw [gridPt_self hM.ne', heq]⟩)
  have hs_lt : s < T := lt_of_le_of_ne hs.2 hs_ne_T
  obtain ⟨hk, hs_Ico⟩ := gridIndex_lt_and_mem_Ico hT hM hs_lt
  set k := gridIndex T M s
  have hs_ne_k : s ≠ gridPt T M k := fun heq ↦ hsF (by
    rw [Finset.coe_image, Set.mem_image]
    exact ⟨k, by simp [Nat.lt_succ_of_lt hk], heq.symm⟩)
  have hs_Ioc : s ∈ Set.Ioc (gridPt T M k) (gridPt T M (k + 1)) :=
    ⟨lt_of_le_of_ne hs_Ico.1 hs_ne_k.symm, hs_Ico.2.le⟩
  rw [expEMPath_eq_iterate_of_mem_Ico hT hM hk hs_Ico ω,
    simpleHolding_of_mem_Ioc ((gridPt_monotone T M).monotoneOn _) hk hs_Ioc ω]

private lemma nnvolume_finset_eq_zero (F : Finset ℝ≥0) : nnvolume (F : Set ℝ≥0) = 0 := by
  have hle : nnvolume (F : Set ℝ≥0) ≤ ∑ p ∈ F, nnvolume ({p} : Set ℝ≥0) := by
    rw [show (F : Set ℝ≥0) = ⋃ p ∈ F, ({p} : Set ℝ≥0) by ext x; simp]
    exact measure_biUnion_finset_le F fun p ↦ ({p} : Set ℝ≥0)
  have hzero : ∑ p ∈ F, nnvolume ({p} : Set ℝ≥0) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by
      simpa only [Set.Icc_self, tsub_self, ENNReal.coe_zero] using TauCeti.nnvolume_Icc p p
  exact le_zero_iff.mp (hle.trans_eq hzero)

/-- **Lemma 3**: Uniform $L^2$ convergence bound `O(δ^{1 - ε})` comparing `auxProcess` (`x_δ`)
and an exact manifold SDE solution `x` on `[0, T]`. -/
theorem integral_sq_sSup_auxProcess_sub_sol_le {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    (hh : ContDiff ℝ 3 h) {L₁ L₂ L₃ L C : ℝ} (hc : HasNormalCoercivity h L₁)
    (hb : HasHigherDerivBounds h L₂ L₃) (htan : IsTangentCoeff h αs α)
    (hα_diff : ∀ x ∈ zeroLocus h, ∀ j, DifferentiableAt ℝ (α j) x)
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀)) {T : ℝ≥0} {M : ℕ} (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hsol : IsManifoldSDESolution h ℱ W P hW.coord_isFilteredPreBrownianReal αs α x x₀)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) :
    ∫ ω₀, (sSup ((fun t : ℝ≥0 ↦
      ‖auxProcess h αs α ℱ W P hW.coord_isFilteredPreBrownianReal T M x₀ t ω₀ - x t ω₀‖) ''
        Set.Icc 0 T)) ^ 2 ∂P ≤
      auxConvConst n m d L₁ L₂ L₃ L C T ε * (gridStep T M : ℝ) ^ (1 - ε) := by
  have := hW.isProbabilityMeasure
  let hr := IsRegularZeroLocus.of_hasNormalCoercivity hh hc
  let hWf := hW.coord_isFilteredPreBrownianReal
  let xHat := expEMIterate h αs α W T M x₀
  let xHatPath := expEMPath h αs α W T M x₀
  let xδ := auxProcess h αs α ℱ W P hWf T M x₀
  let X (i : Fin (n + m)) (t : ℝ≥0) (ω₀ : Ω) : ℝ := xδ t ω₀ i - x t ω₀ i
  let adiff (i : Fin (n + m)) :=
    simpleHolding (gridPt T M) M
        (fun k ω' ↦ (αs (xHat k ω') + stratToItoDrift α (xHat k ω')) i) -
      fun t ω₀ ↦ (αs (x t ω₀) + stratToItoDrift α (x t ω₀)) i
  let bdiff (i : Fin (n + m)) (j : Fin d) :=
    simpleHolding (gridPt T M) M (fun k ω' ↦ α j (xHat k ω') i) -
      fun t ω₀ ↦ α j (x t ω₀) i
  have hX := isMultiItoProcess_auxProcess_sub_sol (hW := hWf) hr hL hC T M hW_cont hsol hx₀_mem
  let S₂ (ω₀ : Ω) : ℝ := sSup ((fun t : ℝ≥0 ↦ ‖xHatPath t ω₀ - xδ t ω₀‖) '' Set.Icc 0 T)
  have hS2_lp : MemLp S₂ 2 P := memLp_sSup_expEMPath_sub_auxProcess hr htan hα_diff hc hb hL hC
    hW hW_cont hT hM hx₀_mem (init_stronglyMeasurable_of_sol hsol)
  have hS2_bd := integral_sq_sSup_expEMPath_sub_auxProcess_le hh hc hb htan hα_diff hL hC hW
    hW_cont hT hε hM hx₀_mem (init_stronglyMeasurable_of_sol hsol)
  have hS2_bdd_ae := bddAbove_norm_expEMPath_sub_auxProcess_ae (hW := hWf) hr htan hα_diff hL hC
    hT hM hx₀_mem (init_stronglyMeasurable_of_sol hsol) hW_cont
  let F : Finset ℝ≥0 := Finset.image (gridPt T M) (Finset.range (M + 1))
  have hF_null : nnvolume (F : Set ℝ≥0) = 0 := nnvolume_finset_eq_zero F
  let φ (r : ℝ) : ℝ := ∑ i : Fin (n + m), ∫ ω₀, (X i r.toNNReal ω₀) ^ 2 ∂P
  let E_S2 : ℝ := ∫ ω₀, (S₂ ω₀) ^ 2 ∂P
  have hE_S2_nn : 0 ≤ E_S2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hprod_bound : ∀ {u : ℝ≥0}, u ≤ T →
      (∑ i : Fin (n + m), ∫ p, (adiff i p.1 p.2) ^ 2 ∂((timeMeasure u).prod P)) ≤
        8 * L ^ 2 * ((u : ℝ) * E_S2 + ∫ r in (0 : ℝ)..(u : ℝ), φ r) ∧
      (∑ i : Fin (n + m), ∑ j : Fin d,
        ∫ p, (bdiff i j p.1 p.2) ^ 2 ∂((timeMeasure u).prod P)) ≤
        2 * (d : ℝ) * L ^ 2 * ((u : ℝ) * E_S2 + ∫ r in (0 : ℝ)..(u : ℝ), φ r) := by
    intro u hu
    let μ := (timeMeasure u).prod P
    have ha_int_i (i : Fin (n + m)) : Integrable (fun p : ℝ≥0 × Ω ↦ (adiff i p.1 p.2) ^ 2) μ :=
      ((hX i).brownianIntegrable_drift.memLp_timeMeasure u).integrable_sq
    have hb_int_ij (i : Fin (n + m)) (j : Fin d) :
        Integrable (fun p : ℝ≥0 × Ω ↦ (bdiff i j p.1 p.2) ^ 2) μ :=
      (((hX i).brownianIntegrable_diff j).memLp_timeMeasure u).integrable_sq
    have hS2_prod_int : Integrable (fun p : ℝ≥0 × Ω ↦ (S₂ p.2) ^ 2) μ :=
      hS2_lp.integrable_sq.comp_snd (timeMeasure u)
    have hX_int_i (i : Fin (n + m)) : Integrable (fun p : ℝ≥0 × Ω ↦ (X i p.1 p.2) ^ 2) μ :=
      ((hX i).memLp_timeMeasure hW_cont u).integrable_sq
    have hX_sum_int : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ i : Fin (n + m), (X i p.1 p.2) ^ 2) μ :=
      integrable_finsetSum Finset.univ fun i _ ↦ hX_int_i i
    have hG_int : Integrable (fun p : ℝ≥0 × Ω ↦
        2 * (S₂ p.2) ^ 2 + 2 * ∑ i : Fin (n + m), (X i p.1 p.2) ^ 2) μ :=
      (hS2_prod_int.const_mul 2).add (hX_sum_int.const_mul 2)
    have hG_eval : ∫ p : ℝ≥0 × Ω,
        (2 * (S₂ p.2) ^ 2 + 2 * ∑ i : Fin (n + m), (X i p.1 p.2) ^ 2) ∂μ =
        2 * ((u : ℝ) * E_S2 + ∫ r in (0 : ℝ)..(u : ℝ), φ r) := by
      have h1 : ∫ p : ℝ≥0 × Ω, (S₂ p.2) ^ 2 ∂μ = (u : ℝ) * E_S2 := by
        rw [integral_prod_symm _ hS2_prod_int]
        simp_rw [integral_const, smul_eq_mul, Measure.real, timeMeasure_univ, ENNReal.coe_toReal]
        rw [integral_const_mul]
      have h2 : ∫ p : ℝ≥0 × Ω, (∑ i : Fin (n + m), (X i p.1 p.2) ^ 2) ∂μ =
          ∫ r in (0 : ℝ)..(u : ℝ), φ r := by
        rw [integral_finsetSum Finset.univ fun i _ ↦ hX_int_i i]
        have hpi : ∀ i : Fin (n + m), ∫ p : ℝ≥0 × Ω, (X i p.1 p.2) ^ 2 ∂μ =
            ∫ s, ∫ ω₀, (X i s ω₀) ^ 2 ∂P ∂(timeMeasure u) :=
          fun i ↦ integral_prod _ (hX_int_i i)
        simp_rw [hpi]
        rw [← integral_finsetSum Finset.univ fun i _ ↦ (hX_int_i i).integral_prod_left,
          integral_timeMeasure_eq_intervalIntegral u]
      rw [integral_add (hS2_prod_int.const_mul 2) (hX_sum_int.const_mul 2),
        integral_const_mul, integral_const_mul, h1, h2]
      ring
    have hs_mem : ∀ᵐ s ∂(timeMeasure u), s ∈ Set.Ioc 0 u ∧ s ∉ (F : Set ℝ≥0) := by
      refine (by rw [timeMeasure_eq_nnvolume]; exact ae_restrict_mem measurableSet_Ioc :
        ∀ᵐ s ∂(timeMeasure u), s ∈ Set.Ioc 0 u).and ?_
      rw [ae_iff]; simp only [not_not, timeMeasure_eq_nnvolume]
      exact le_zero_iff.mp ((Measure.restrict_apply_le _ _).trans_eq hF_null)
    have hp_ae : ∀ᵐ p ∂μ, p.1 ∈ Set.Ioc 0 u ∧ p.1 ∉ (F : Set ℝ≥0) ∧
        (∀ t, x t p.2 ∈ zeroLocus h) ∧
        BddAbove ((fun t : ℝ≥0 ↦ ‖xHatPath t p.2 - xδ t p.2‖) '' Set.Icc 0 T) := by
      have h1 := (Measure.quasiMeasurePreserving_fst (μ := timeMeasure u) (ν := P)).ae hs_mem
      have h2 := (Measure.quasiMeasurePreserving_snd (μ := timeMeasure u) (ν := P)).ae
        hsol.mem_zeroLocus
      have h3 := (Measure.quasiMeasurePreserving_snd (μ := timeMeasure u) (ν := P)).ae hS2_bdd_ae
      filter_upwards [h1, h2, h3] with p ⟨hs1, hs2⟩ hx2 hb2
      exact ⟨hs1, hs2, hx2, hb2⟩
    have ha_ae : (fun p : ℝ≥0 × Ω ↦ ∑ i : Fin (n + m), (adiff i p.1 p.2) ^ 2) ≤ᵐ[μ]
        fun p ↦ (4 * L ^ 2) * (2 * (S₂ p.2) ^ 2 + 2 * ∑ i : Fin (n + m), (X i p.1 p.2) ^ 2) := by
      filter_upwards [hp_ae] with p ⟨hp_Ioc, hp_F, hx_mem, hbdd⟩
      have hp_T : p.1 ∈ Set.Ioc 0 T := ⟨hp_Ioc.1, hp_Ioc.2.trans hu⟩
      have hadiff_eq : ∀ i, adiff i p.1 p.2 =
          ((αs (xHatPath p.1 p.2) + stratToItoDrift α (xHatPath p.1 p.2)) -
            (αs (x p.1 p.2) + stratToItoDrift α (x p.1 p.2))) i := fun i ↦ by
        dsimp only [adiff, xHat, xHatPath]
        simp only [Pi.sub_apply]
        rw [simpleHolding_eq_expEMPath_of_notMem (h := h) (αs := αs) (α := α) (W := W)
          (x₀ := x₀) hT hM (fun y ↦ αs y + stratToItoDrift α y) i hp_T hp_F p.2]
        rfl
      have hnorm_le : ‖(αs (xHatPath p.1 p.2) + stratToItoDrift α (xHatPath p.1 p.2)) -
          (αs (x p.1 p.2) + stratToItoDrift α (x p.1 p.2))‖ ≤
          2 * L * ‖xHatPath p.1 p.2 - x p.1 p.2‖ := by
        have hx1 := expEMPath_mem_zeroLocus (αs := αs) (α := α) (W := W) T M (hx₀_mem p.2) p.1
        have hx2 := hx_mem p.1
        calc ‖(αs (xHatPath p.1 p.2) + stratToItoDrift α (xHatPath p.1 p.2)) -
              (αs (x p.1 p.2) + stratToItoDrift α (x p.1 p.2))‖
            = ‖(αs (xHatPath p.1 p.2) - αs (x p.1 p.2)) +
                (stratToItoDrift α (xHatPath p.1 p.2) - stratToItoDrift α (x p.1 p.2))‖ := by
              congr 1; abel
          _ ≤ ‖αs (xHatPath p.1 p.2) - αs (x p.1 p.2)‖ +
                ‖stratToItoDrift α (xHatPath p.1 p.2) - stratToItoDrift α (x p.1 p.2)‖ :=
              norm_add_le _ _
          _ ≤ L * ‖xHatPath p.1 p.2 - x p.1 p.2‖ + L * ‖xHatPath p.1 p.2 - x p.1 p.2‖ :=
              add_le_add (hL.sub_le_αs hx1 hx2) (hL.sub_le_αd hx1 hx2)
          _ = 2 * L * ‖xHatPath p.1 p.2 - x p.1 p.2‖ := by ring
      have hsq_dist : ‖xHatPath p.1 p.2 - x p.1 p.2‖ ^ 2 ≤
          2 * (S₂ p.2) ^ 2 + 2 * ∑ i : Fin (n + m), (X i p.1 p.2) ^ 2 := by
        have htri : ‖xHatPath p.1 p.2 - x p.1 p.2‖ ≤
            ‖xHatPath p.1 p.2 - xδ p.1 p.2‖ + ‖xδ p.1 p.2 - x p.1 p.2‖ := by
          simpa only [sub_add_sub_cancel] using
            norm_add_le (xHatPath p.1 p.2 - xδ p.1 p.2) (xδ p.1 p.2 - x p.1 p.2)
        have hS2_le : ‖xHatPath p.1 p.2 - xδ p.1 p.2‖ ≤ S₂ p.2 :=
          le_csSup hbdd ⟨p.1, ⟨zero_le, hp_T.2⟩, rfl⟩
        have hS2_nn : 0 ≤ S₂ p.2 := (norm_nonneg _).trans hS2_le
        have hsq2 : ‖xHatPath p.1 p.2 - x p.1 p.2‖ ^ 2 ≤
            2 * (S₂ p.2) ^ 2 + 2 * ‖xδ p.1 p.2 - x p.1 p.2‖ ^ 2 := by
          have h1 : ‖xHatPath p.1 p.2 - x p.1 p.2‖ ^ 2 ≤
              (S₂ p.2 + ‖xδ p.1 p.2 - x p.1 p.2‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (htri.trans (add_le_add hS2_le le_rfl)) 2
          nlinarith [sq_nonneg (S₂ p.2 - ‖xδ p.1 p.2 - x p.1 p.2‖)]
        have hxδ_sq : ‖xδ p.1 p.2 - x p.1 p.2‖ ^ 2 = ∑ i : Fin (n + m), (X i p.1 p.2) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]; rfl
        rwa [hxδ_sq] at hsq2
      calc ∑ i : Fin (n + m), (adiff i p.1 p.2) ^ 2
          = ‖(αs (xHatPath p.1 p.2) + stratToItoDrift α (xHatPath p.1 p.2)) -
              (αs (x p.1 p.2) + stratToItoDrift α (x p.1 p.2))‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [hadiff_eq]
        _ ≤ (2 * L * ‖xHatPath p.1 p.2 - x p.1 p.2‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ = (4 * L ^ 2) * ‖xHatPath p.1 p.2 - x p.1 p.2‖ ^ 2 := by ring
        _ ≤ (4 * L ^ 2) * (2 * (S₂ p.2) ^ 2 + 2 * ∑ i : Fin (n + m), (X i p.1 p.2) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_dist (by positivity)
    have hb_ae : (fun p : ℝ≥0 × Ω ↦ ∑ j : Fin d, ∑ i : Fin (n + m), (bdiff i j p.1 p.2) ^ 2) ≤ᵐ[μ]
        fun p ↦ ((d : ℝ) * L ^ 2) *
          (2 * (S₂ p.2) ^ 2 + 2 * ∑ i : Fin (n + m), (X i p.1 p.2) ^ 2) := by
      filter_upwards [hp_ae] with p ⟨hp_Ioc, hp_F, hx_mem, hbdd⟩
      have hp_T : p.1 ∈ Set.Ioc 0 T := ⟨hp_Ioc.1, hp_Ioc.2.trans hu⟩
      have hb_term : ∀ j : Fin d, ∑ i : Fin (n + m), (bdiff i j p.1 p.2) ^ 2 ≤
          L ^ 2 * ‖xHatPath p.1 p.2 - x p.1 p.2‖ ^ 2 := fun j ↦ by
        have hbdiff_eq : ∀ i, bdiff i j p.1 p.2 = (α j (xHatPath p.1 p.2) - α j (x p.1 p.2)) i :=
          fun i ↦ by
            dsimp only [bdiff, xHat, xHatPath]
            simp only [Pi.sub_apply]
            rw [simpleHolding_eq_expEMPath_of_notMem (h := h) (αs := αs) (α := α) (W := W)
              (x₀ := x₀) hT hM (α j) i hp_T hp_F p.2]
            rfl
        have hx1 := expEMPath_mem_zeroLocus (αs := αs) (α := α) (W := W) T M (hx₀_mem p.2) p.1
        have hle := hL.sub_le_α hx1 (hx_mem p.1) j
        calc ∑ i : Fin (n + m), (bdiff i j p.1 p.2) ^ 2
            = ‖α j (xHatPath p.1 p.2) - α j (x p.1 p.2)‖ ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [hbdiff_eq]
          _ ≤ (L * ‖xHatPath p.1 p.2 - x p.1 p.2‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hle 2
          _ = L ^ 2 * ‖xHatPath p.1 p.2 - x p.1 p.2‖ ^ 2 := by ring
      have hsq_dist : ‖xHatPath p.1 p.2 - x p.1 p.2‖ ^ 2 ≤
          2 * (S₂ p.2) ^ 2 + 2 * ∑ i : Fin (n + m), (X i p.1 p.2) ^ 2 := by
        have htri : ‖xHatPath p.1 p.2 - x p.1 p.2‖ ≤
            ‖xHatPath p.1 p.2 - xδ p.1 p.2‖ + ‖xδ p.1 p.2 - x p.1 p.2‖ := by
          simpa only [sub_add_sub_cancel] using
            norm_add_le (xHatPath p.1 p.2 - xδ p.1 p.2) (xδ p.1 p.2 - x p.1 p.2)
        have hS2_le : ‖xHatPath p.1 p.2 - xδ p.1 p.2‖ ≤ S₂ p.2 :=
          le_csSup hbdd ⟨p.1, ⟨zero_le, hp_T.2⟩, rfl⟩
        have hsq2 : ‖xHatPath p.1 p.2 - x p.1 p.2‖ ^ 2 ≤
            2 * (S₂ p.2) ^ 2 + 2 * ‖xδ p.1 p.2 - x p.1 p.2‖ ^ 2 := by
          have h1 : ‖xHatPath p.1 p.2 - x p.1 p.2‖ ^ 2 ≤
              (S₂ p.2 + ‖xδ p.1 p.2 - x p.1 p.2‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (htri.trans (add_le_add hS2_le le_rfl)) 2
          nlinarith [sq_nonneg (S₂ p.2 - ‖xδ p.1 p.2 - x p.1 p.2‖)]
        have hxδ_sq : ‖xδ p.1 p.2 - x p.1 p.2‖ ^ 2 = ∑ i : Fin (n + m), (X i p.1 p.2) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]; rfl
        rwa [hxδ_sq] at hsq2
      calc ∑ j : Fin d, ∑ i : Fin (n + m), (bdiff i j p.1 p.2) ^ 2
          ≤ ∑ _j : Fin d, L ^ 2 * ‖xHatPath p.1 p.2 - x p.1 p.2‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hb_term j
        _ = ((d : ℝ) * L ^ 2) * ‖xHatPath p.1 p.2 - x p.1 p.2‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ ((d : ℝ) * L ^ 2) * (2 * (S₂ p.2) ^ 2 + 2 * ∑ i : Fin (n + m), (X i p.1 p.2) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_dist (by positivity)
    refine ⟨?_, ?_⟩
    · have ha_sum_int :
          Integrable (fun p : ℝ≥0 × Ω ↦ ∑ i : Fin (n + m), (adiff i p.1 p.2) ^ 2) μ :=
        integrable_finsetSum Finset.univ fun i _ ↦ ha_int_i i
      rw [← integral_finsetSum Finset.univ fun i _ ↦ ha_int_i i]
      exact (integral_mono_ae ha_sum_int (hG_int.const_mul (4 * L ^ 2)) ha_ae).trans_eq
        (by rw [integral_const_mul, hG_eval]; ring)
    · have hb_sum_int : Integrable
          (fun p : ℝ≥0 × Ω ↦ ∑ j : Fin d, ∑ i : Fin (n + m), (bdiff i j p.1 p.2) ^ 2) μ :=
        integrable_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun i _ ↦ hb_int_ij i j
      rw [Finset.sum_comm]
      have hsum_j : ∀ j : Fin d,
          (∑ i : Fin (n + m), ∫ p, (bdiff i j p.1 p.2) ^ 2 ∂μ) =
            ∫ p, ∑ i : Fin (n + m), (bdiff i j p.1 p.2) ^ 2 ∂μ :=
        fun j ↦ (integral_finsetSum Finset.univ fun i _ ↦ hb_int_ij i j).symm
      rw [Finset.sum_congr rfl fun j _ ↦ hsum_j j,
        ← integral_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun i _ ↦ hb_int_ij i j]
      exact (integral_mono_ae hb_sum_int (hG_int.const_mul ((d : ℝ) * L ^ 2)) hb_ae).trans_eq
        (by rw [integral_const_mul, hG_eval]; ring)
  let K_gron : ℝ := 6 * L ^ 2 * (4 * (T : ℝ) + (d : ℝ) ^ 2)
  have hK_nn : 0 ≤ K_gron := by positivity
  have hφ_cont : ContinuousOn φ (Set.Icc 0 (T : ℝ)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    let S (ω₀ : Ω) : ℝ := sSup ((fun s ↦ |X i s ω₀|) '' Set.Icc 0 T)
    refine continuous_of_dominated (bound := fun ω₀ ↦ (S ω₀) ^ 2)
      (fun r ↦ ((hX i).memLp_X r.1.toNNReal).integrable_sq.aestronglyMeasurable)
      (fun r ↦ ?_) ((hX i).memLp_sSup_abs_Icc hW_cont T).integrable_sq ?_
    · filter_upwards [(hX i).ae_continuous_X] with ω₀ hω
      have hr_le : r.1.toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ r.2.1]; exact r.2.2
      have hle : |X i r.1.toNNReal ω₀| ≤ S ω₀ :=
        le_csSup (isCompact_Icc.image hω.abs).bddAbove ⟨r.1.toNNReal, ⟨zero_le, hr_le⟩, rfl⟩
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (X i r.1.toNNReal ω₀)]
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    · filter_upwards [(hX i).ae_continuous_X] with ω₀ hω
      exact (hω.comp (continuous_real_toNNReal.comp continuous_subtype_val)).pow 2
  have hφ_ineq : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ),
      φ r ≤ K_gron * (T : ℝ) * E_S2 + K_gron * ∫ v in (0 : ℝ)..r, φ v := by
    intro r hr_mem
    let u : ℝ≥0 := r.toNNReal
    have hu_coe : (u : ℝ) = r := Real.coe_toNNReal r hr_mem.1
    have huT : u ≤ T := by rw [← NNReal.coe_le_coe, hu_coe]; exact hr_mem.2
    obtain ⟨hpa, hpb⟩ := hprod_bound huT
    have hstep_sum : φ r ≤
        3 * (u : ℝ) * (∑ i : Fin (n + m),
          ∫ p, (adiff i p.1 p.2) ^ 2 ∂((timeMeasure u).prod P)) +
        3 * (d : ℝ) * (∑ i : Fin (n + m), ∑ j : Fin d,
          ∫ p, (bdiff i j p.1 p.2) ^ 2 ∂((timeMeasure u).prod P)) := by
      have hpt : ∀ i : Fin (n + m), ∫ ω₀, (X i u ω₀) ^ 2 ∂P ≤
          3 * (u : ℝ) * (∫ p, (adiff i p.1 p.2) ^ 2 ∂((timeMeasure u).prod P)) +
          3 * (d : ℝ) * ∑ j : Fin d,
            ∫ p, (bdiff i j p.1 p.2) ^ 2 ∂((timeMeasure u).prod P) := fun i ↦ by
        have h := (hX i).integral_sq_le_of_le hW_cont (T := u) le_rfl
        simpa only [Fintype.card_fin, zero_pow two_ne_zero, integral_zero, mul_zero, zero_add]
          using h
      calc φ r = ∑ i : Fin (n + m), ∫ ω₀, (X i u ω₀) ^ 2 ∂P := rfl
        _ ≤ ∑ i : Fin (n + m),
              (3 * (u : ℝ) * (∫ p, (adiff i p.1 p.2) ^ 2 ∂((timeMeasure u).prod P)) +
                3 * (d : ℝ) * ∑ j : Fin d,
                  ∫ p, (bdiff i j p.1 p.2) ^ 2 ∂((timeMeasure u).prod P)) :=
            Finset.sum_le_sum fun i _ ↦ hpt i
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hG_nn : 0 ≤ (u : ℝ) * E_S2 + ∫ v in (0 : ℝ)..(u : ℝ), φ v := by
      have hint_nn : 0 ≤ ∫ v in (0 : ℝ)..(u : ℝ), φ v :=
        intervalIntegral.integral_nonneg u.coe_nonneg fun v _ ↦
          Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      exact add_nonneg (mul_nonneg u.coe_nonneg hE_S2_nn) hint_nn
    have hcoeff_u : 3 * (u : ℝ) * (8 * L ^ 2) + 3 * (d : ℝ) * (2 * (d : ℝ) * L ^ 2) ≤ K_gron := by
      dsimp only [K_gron]
      have hu_r : (u : ℝ) ≤ (T : ℝ) := hr_mem.2.trans_eq' hu_coe.symm
      nlinarith [sq_nonneg L]
    have hG_le : (u : ℝ) * E_S2 + ∫ v in (0 : ℝ)..(u : ℝ), φ v ≤
        (T : ℝ) * E_S2 + ∫ v in (0 : ℝ)..r, φ v := by
      rw [hu_coe]
      exact add_le_add (mul_le_mul_of_nonneg_right hr_mem.2 hE_S2_nn) le_rfl
    calc φ r
        ≤ 3 * (u : ℝ) * (8 * L ^ 2 * ((u : ℝ) * E_S2 + ∫ v in (0 : ℝ)..(u : ℝ), φ v)) +
            3 * (d : ℝ) * (2 * (d : ℝ) * L ^ 2 *
              ((u : ℝ) * E_S2 + ∫ v in (0 : ℝ)..(u : ℝ), φ v)) :=
          hstep_sum.trans (add_le_add (mul_le_mul_of_nonneg_left hpa (by positivity))
            (mul_le_mul_of_nonneg_left hpb (by positivity)))
      _ = (3 * (u : ℝ) * (8 * L ^ 2) + 3 * (d : ℝ) * (2 * (d : ℝ) * L ^ 2)) *
            ((u : ℝ) * E_S2 + ∫ v in (0 : ℝ)..(u : ℝ), φ v) := by ring
      _ ≤ K_gron * ((u : ℝ) * E_S2 + ∫ v in (0 : ℝ)..(u : ℝ), φ v) :=
          mul_le_mul_of_nonneg_right hcoeff_u hG_nn
      _ ≤ K_gron * ((T : ℝ) * E_S2 + ∫ v in (0 : ℝ)..r, φ v) :=
          mul_le_mul_of_nonneg_left hG_le hK_nn
      _ = K_gron * (T : ℝ) * E_S2 + K_gron * ∫ v in (0 : ℝ)..r, φ v := by ring
  have hgron : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ),
      φ r ≤ K_gron * (T : ℝ) * Real.exp (K_gron * (T : ℝ)) * E_S2 := fun r hr_mem ↦ by
    have h1 := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hK_nn hφ_ineq r hr_mem
    rw [sub_zero] at h1
    have hexp : Real.exp (K_gron * r) ≤ Real.exp (K_gron * (T : ℝ)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hr_mem.2 hK_nn)
    exact h1.trans (by
      have hpos : 0 ≤ K_gron * (T : ℝ) * E_S2 := by positivity
      calc (K_gron * (T : ℝ) * E_S2) * Real.exp (K_gron * r)
          ≤ (K_gron * (T : ℝ) * E_S2) * Real.exp (K_gron * (T : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp hpos
        _ = K_gron * (T : ℝ) * Real.exp (K_gron * (T : ℝ)) * E_S2 := by ring)
  have hint_φ : ∫ r in (0 : ℝ)..(T : ℝ), φ r ≤
      (T : ℝ) * (K_gron * (T : ℝ) * Real.exp (K_gron * (T : ℝ)) * E_S2) := by
    have hmono : ∫ r in (0 : ℝ)..(T : ℝ), φ r ≤
        ∫ _ in (0 : ℝ)..(T : ℝ), K_gron * (T : ℝ) * Real.exp (K_gron * (T : ℝ)) * E_S2 :=
      intervalIntegral.integral_mono_on T.coe_nonneg
        (hφ_cont.mono (by rw [Set.uIcc_of_le T.coe_nonneg])).intervalIntegrable
        intervalIntegrable_const fun r hr_mem ↦ hgron r hr_mem
    simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] using hmono
  have hGT_bd : (T : ℝ) * E_S2 + ∫ r in (0 : ℝ)..(T : ℝ), φ r ≤
      (T : ℝ) * (1 + K_gron * (T : ℝ) * Real.exp (K_gron * (T : ℝ))) * E_S2 := by
    linarith
  obtain ⟨hTa, hTb⟩ := hprod_bound le_rfl
  have hmax_sum : ∫ ω₀, (sSup ((fun t : ℝ≥0 ↦ ‖xδ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)) ^ 2 ∂P ≤
      ∑ i : Fin (n + m), ∫ ω₀, (sSup ((fun s ↦ |X i s ω₀|) '' Set.Icc 0 T)) ^ 2 ∂P := by
    have hmem3 := memLp_sSup_auxProcess_sub_sol hr hL hC hW hW_cont T M hsol hx₀_mem
    have hsum_int : Integrable (fun ω₀ ↦
        ∑ i : Fin (n + m), (sSup ((fun s ↦ |X i s ω₀|) '' Set.Icc 0 T)) ^ 2) P :=
      integrable_finsetSum Finset.univ fun i _ ↦
        ((hX i).memLp_sSup_abs_Icc hW_cont T).integrable_sq
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      ((hX i).memLp_sSup_abs_Icc hW_cont T).integrable_sq]
    refine integral_mono_ae hmem3.integrable_sq hsum_int ?_
    filter_upwards [ae_all_iff.mpr fun i ↦ (hX i).ae_continuous_X] with ω₀ hcont
    have hsup_nn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖xδ t ω₀ - x t ω₀‖) '' Set.Icc 0 T) :=
      Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
    have hsq_nn : 0 ≤ ∑ i : Fin (n + m), (sSup ((fun s ↦ |X i s ω₀|) '' Set.Icc 0 T)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hle_sqrt : sSup ((fun t : ℝ≥0 ↦ ‖xδ t ω₀ - x t ω₀‖) '' Set.Icc 0 T) ≤
        Real.sqrt (∑ i : Fin (n + m), (sSup ((fun s ↦ |X i s ω₀|) '' Set.Icc 0 T)) ^ 2) := by
      refine csSup_le ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      rw [← Real.sqrt_sq (norm_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change (X i t ω₀) ^ 2 ≤ _
      rw [← sq_abs (X i t ω₀)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (le_csSup (isCompact_Icc.image (hcont i).abs).bddAbove ⟨t, ht, rfl⟩) 2
    exact ((sq_le_sq₀ hsup_nn (Real.sqrt_nonneg _)).2 hle_sqrt).trans_eq (Real.sq_sqrt hsq_nn)
  have hmax_coeff : ∑ i : Fin (n + m), ∫ ω₀, (sSup ((fun s ↦ |X i s ω₀|) '' Set.Icc 0 T)) ^ 2 ∂P ≤
      3 * (T : ℝ) * (∑ i : Fin (n + m), ∫ p, (adiff i p.1 p.2) ^ 2 ∂((timeMeasure T).prod P)) +
      12 * (d : ℝ) * (∑ i : Fin (n + m), ∑ j : Fin d,
        ∫ p, (bdiff i j p.1 p.2) ^ 2 ∂((timeMeasure T).prod P)) := by
    calc ∑ i : Fin (n + m), ∫ ω₀, (sSup ((fun s ↦ |X i s ω₀|) '' Set.Icc 0 T)) ^ 2 ∂P
        ≤ ∑ i : Fin (n + m),
            (3 * (T : ℝ) * (∫ p, (adiff i p.1 p.2) ^ 2 ∂((timeMeasure T).prod P)) +
              12 * (d : ℝ) * ∑ j : Fin d,
                ∫ p, (bdiff i j p.1 p.2) ^ 2 ∂((timeMeasure T).prod P)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simpa only [Fintype.card_fin, zero_pow two_ne_zero, integral_zero, mul_zero, zero_add]
            using (hX i).integral_sq_sSup_abs_le hW_cont T
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc ∫ ω₀, (sSup ((fun t : ℝ≥0 ↦ ‖xδ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)) ^ 2 ∂P
      ≤ 3 * (T : ℝ) * (8 * L ^ 2 * ((T : ℝ) * E_S2 + ∫ r in (0 : ℝ)..(T : ℝ), φ r)) +
          12 * (d : ℝ) * (2 * (d : ℝ) * L ^ 2 *
            ((T : ℝ) * E_S2 + ∫ r in (0 : ℝ)..(T : ℝ), φ r)) :=
        hmax_sum.trans (hmax_coeff.trans (add_le_add
          (mul_le_mul_of_nonneg_left hTa (by positivity))
          (mul_le_mul_of_nonneg_left hTb (by positivity))))
    _ = 24 * L ^ 2 * ((T : ℝ) + (d : ℝ) ^ 2) *
          ((T : ℝ) * E_S2 + ∫ r in (0 : ℝ)..(T : ℝ), φ r) := by
        ring
    _ ≤ 24 * L ^ 2 * ((T : ℝ) + (d : ℝ) ^ 2) *
          ((T : ℝ) * (1 + K_gron * (T : ℝ) * Real.exp (K_gron * (T : ℝ))) * E_S2) :=
        mul_le_mul_of_nonneg_left hGT_bd (by positivity)
    _ ≤ 24 * L ^ 2 * ((T : ℝ) + (d : ℝ) ^ 2) *
          ((T : ℝ) * (1 + K_gron * (T : ℝ) * Real.exp (K_gron * (T : ℝ))) *
            (stepDiscretizationConst m d L₁ L₂ L₃ C T ε * (gridStep T M : ℝ) ^ (1 - ε))) := by
        gcongr
    _ = auxConvConst n m d L₁ L₂ L₃ L C T ε * (gridStep T M : ℝ) ^ (1 - ε) := by
        rw [auxConvConst_def]; dsimp only [K_gron]; ring

end Lemma3

/-! ### 3. Theorem 2 (`thm:cov-rate`) and strong convergence corollaries -/
section Theorem2

variable {n m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {αs : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
    {α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
  {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (n + m))} {x₀ : Ω → EuclideanSpace ℝ (Fin (n + m))}

private lemma sSup_Icc_eq_max_rat_sol {f : ℝ≥0 → ℝ} {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M)
    (hcont : ∀ k : Fin M, ContinuousOn f (Set.Ico (gridPt T M k.1) (gridPt T M (k.1 + 1))))
    (hbdd : BddAbove (f '' Set.Icc 0 T)) :
    sSup (f '' Set.Icc 0 T) = max (f T) (⨆ p : {t : ℝ≥0 // t ∈ ratGridIcc 0 T ∪
      (Set.range (fun k : Fin M ↦ gridPt T M k.1))}, f p.1) := by
  let S : Set ℝ≥0 := ratGridIcc 0 T ∪ Set.range (fun k : Fin M ↦ gridPt T M k.1)
  have hS_sub : S ⊆ Set.Icc 0 T := by
    rintro t (ht | ⟨k, rfl⟩)
    · exact (mem_ratGridIcc_iff.1 ht).2
    · exact ⟨zero_le, gridPt_le_of_le hM.ne' k.2.le⟩
  have _ : Nonempty S := ⟨⟨0, Or.inl (mem_ratGridIcc_iff.2 ⟨Or.inl rfl, le_rfl, zero_le⟩)⟩⟩
  have hbdd_S : BddAbove (Set.range fun p : S ↦ f p.1) :=
    let ⟨B, hB⟩ := hbdd; ⟨B, by rintro _ ⟨p, rfl⟩; exact hB ⟨p.1, hS_sub p.2, rfl⟩⟩
  refine le_antisymm (csSup_le ⟨f 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_)
    (max_le (le_csSup hbdd ⟨T, ⟨zero_le, le_rfl⟩, rfl⟩)
      (ciSup_le fun p ↦ le_csSup hbdd ⟨p.1, hS_sub p.2, rfl⟩))
  rintro _ ⟨t, ht, rfl⟩; obtain h_eq | ht_lt := ht.2.eq_or_lt
  · rw [h_eq]; exact le_max_left _ _
  · obtain ⟨hk, ht_Ico⟩ := gridIndex_lt_and_mem_Ico hT hM ht_lt
    let k : Fin M := ⟨gridIndex T M t, hk⟩
    refine le_trans ?_ (le_max_right _ _); by_contra hgt; push Not at hgt
    obtain ⟨ε, _, hball⟩ := Metric.mem_nhdsWithin_iff.1
      ((hcont k t ht_Ico).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hgt))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (lt_min (by linarith : (t : ℝ) < (t : ℝ) + ε) (NNReal.coe_lt_coe.2 ht_Ico.2))
    let s : ℝ≥0 := Real.toNNReal (q : ℝ)
    have hsc : (s : ℝ) = (q : ℝ) := Real.coe_toNNReal _ ((NNReal.coe_nonneg t).trans hq1.le)
    have hs_Ico : s ∈ Set.Ico (gridPt T M k.1) (gridPt T M (k.1 + 1)) :=
      ⟨ht_Ico.1.trans (NNReal.coe_le_coe.1 (hsc ▸ hq1.le)),
       NNReal.coe_lt_coe.1 (hsc ▸ hq2.trans_le (min_le_right _ _))⟩
    have hs_ball : s ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, NNReal.dist_eq, hsc, abs_of_nonneg (by linarith)]
      linarith [hq2.trans_le (min_le_left _ _)]
    exact (hball ⟨hs_ball, hs_Ico⟩).not_ge (le_ciSup hbdd_S ⟨s, Or.inl (mem_ratGridIcc_iff.2
      ⟨Or.inr (Or.inr ⟨q, rfl⟩), zero_le, hs_Ico.2.le.trans (gridPt_le_of_le hM.ne' k.2)⟩)⟩)

private lemma bddAbove_expEMPath_sub_sol_ae {T : ℝ≥0} {M : ℕ}
    {hWf : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hsol : IsManifoldSDESolution h ℱ W P hWf αs α x x₀) :
    ∀ᵐ ω₀ ∂P, BddAbove ((fun t : ℝ≥0 ↦
      ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T) := by
  filter_upwards [hsol.ae_continuous] with ω₀ hxc
  obtain ⟨B, hB⟩ := (isCompact_Icc.image hxc.norm).bddAbove
  refine ⟨(∑ k ∈ Finset.range (M + 1), ‖expEMIterate h αs α W T M x₀ k ω₀‖) + B, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hle_hat : ‖expEMPath h αs α W T M x₀ t ω₀‖ ≤
      ∑ k ∈ Finset.range (M + 1), ‖expEMIterate h αs α W T M x₀ k ω₀‖ := by
    rw [expEMPath_def]
    exact Finset.single_le_sum (f := fun k ↦ ‖expEMIterate h αs α W T M x₀ k ω₀‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le (gridIndex_le T M t)))
  exact (norm_sub_le _ _).trans (add_le_add hle_hat (hB ⟨t, ht, rfl⟩))

/-- Almost-sure strong measurability of `ω₀ ↦ sup_{0 ≤ t ≤ T} ‖x̂(t) - x(t)‖`. -/
theorem aestronglyMeasurable_sSup_expEMPath_sub_sol (hr : IsRegularZeroLocus h) {L : ℝ}
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L) (hW : IsFilteredIndepPreBrownian ℱ W P)
    {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M)
    (hsol : IsManifoldSDESolution h ℱ W P hW.coord_isFilteredPreBrownianReal αs α x x₀)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) :
    AEStronglyMeasurable (fun ω₀ ↦ sSup ((fun t : ℝ≥0 ↦
      ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)) P := by
  have := hW.isProbabilityMeasure
  let S : Set ℝ≥0 := ratGridIcc 0 T ∪ Set.range (fun k : Fin M ↦ gridPt T M k.1)
  have _ : Countable S := ((countable_ratGridIcc 0 T).union (Set.countable_range _)).to_subtype
  have hx₀_sm := init_stronglyMeasurable_of_sol hsol
  have hpath_sm : ∀ t : ℝ≥0, StronglyMeasurable (fun ω₀ ↦
      ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖) := fun t ↦ by
    have hhat : StronglyMeasurable (fun ω₀ ↦ expEMPath h αs α W T M x₀ t ω₀) := by
      have heq : (fun ω₀ ↦ expEMPath h αs α W T M x₀ t ω₀) =
          expEMIterate h αs α W T M x₀ (gridIndex T M t) :=
        funext fun ω₀ ↦ expEMPath_def T M t ω₀
      rw [heq]
      exact (expEMIterate_stronglyMeasurable_of_lipschitz hr hL T M hx₀_mem hx₀_sm hW.2.2.1
        (gridIndex T M t)).mono (ℱ.le _)
    have hx_pi : StronglyMeasurable (fun ω₀ i ↦ x t ω₀ i) :=
      (measurable_pi_iff.mpr fun i ↦
        (((hsol.coord_isMultiItoProcess i).isStronglyPredictable_X.stronglyAdapted t).mono
          (ℱ.le t)).measurable).stronglyMeasurable
    have hx_sm : StronglyMeasurable (fun ω₀ ↦ x t ω₀) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin (n + m) ↦ ℝ)).comp_stronglyMeasurable hx_pi
    exact (hhat.sub hx_sm).norm
  have hcont_ae : ∀ᵐ ω₀ ∂P, ∀ k : Fin M, ContinuousOn (fun t : ℝ≥0 ↦
      ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖)
      (Set.Ico (gridPt T M k.1) (gridPt T M (k.1 + 1))) := by
    filter_upwards [hsol.ae_continuous] with ω₀ hxc k
    have heq : Set.EqOn
        (fun t : ℝ≥0 ↦ ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖)
        (fun t : ℝ≥0 ↦ ‖expEMIterate h αs α W T M x₀ k.1 ω₀ - x t ω₀‖)
        (Set.Ico (gridPt T M k.1) (gridPt T M (k.1 + 1))) := fun t ht ↦ by
      dsimp only; rw [expEMPath_eq_iterate_of_mem_Ico hT hM k.2 ht ω₀]
    exact ContinuousOn.congr (Continuous.continuousOn (continuous_const.sub hxc).norm) heq
  have hae_eq : (fun ω₀ ↦ sSup ((fun t : ℝ≥0 ↦
        ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)) =ᵐ[P]
      fun ω₀ ↦ max ‖expEMPath h αs α W T M x₀ T ω₀ - x T ω₀‖
        (⨆ p : S, ‖expEMPath h αs α W T M x₀ p.1 ω₀ - x p.1 ω₀‖) := by
    filter_upwards [hcont_ae, bddAbove_expEMPath_sub_sol_ae hsol] with ω₀ hcont hbdd
    exact sSup_Icc_eq_max_rat_sol hT hM hcont hbdd
  exact ((hpath_sm T).aestronglyMeasurable.aemeasurable.sup
    (AEMeasurable.iSup fun p : S ↦
      (hpath_sm p.1).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable.congr hae_eq.symm

/-- `L²(P)` integrability of `ω₀ ↦ sup_{0 ≤ t ≤ T} ‖x̂(t) - x(t)‖`. -/
theorem memLp_sSup_expEMPath_sub_sol (hr : IsRegularZeroLocus h) (htan : IsTangentCoeff h αs α)
    (hα_diff : ∀ x ∈ zeroLocus h, ∀ j, DifferentiableAt ℝ (α j) x) {L₁ L₂ L₃ L C : ℝ}
    (hc : HasNormalCoercivity h L₁) (hb : HasHigherDerivBounds h L₂ L₃)
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀)) {T : ℝ≥0} {M : ℕ} (hT : 0 < T)
    (hM : 0 < M)
    (hsol : IsManifoldSDESolution h ℱ W P hW.coord_isFilteredPreBrownianReal αs α x x₀)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) :
    MemLp (fun ω₀ ↦ sSup ((fun t : ℝ≥0 ↦
      ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)) 2 P := by
  have := hW.isProbabilityMeasure
  let hWf := hW.coord_isFilteredPreBrownianReal
  have haesm := aestronglyMeasurable_sSup_expEMPath_sub_sol hr hL hW hT hM hsol hx₀_mem
  have hlp2 := memLp_sSup_expEMPath_sub_auxProcess hr htan hα_diff hc hb hL hC hW hW_cont hT hM
    hx₀_mem (init_stronglyMeasurable_of_sol hsol)
  have hlp3 := memLp_sSup_auxProcess_sub_sol hr hL hC hW hW_cont T M hsol hx₀_mem
  have hbdd2 := bddAbove_norm_expEMPath_sub_auxProcess_ae (hW := hWf) hr htan hα_diff hL hC hT hM
    hx₀_mem (init_stronglyMeasurable_of_sol hsol) hW_cont
  have hcont3 : ∀ᵐ ω₀ ∂P, Continuous
      (fun t ↦ ‖auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ - x t ω₀‖) := by
    filter_upwards [auxProcess_ae_continuous (hW := hWf) hr hL hC T M hx₀_mem
        (init_stronglyMeasurable_of_sol hsol)
        (fun i ↦ (hsol.coord_isMultiItoProcess i).memLp_init) hW_cont,
      hsol.ae_continuous] with ω₀ hδ hx
    exact (hδ.sub hx).norm
  have hdom : ∀ᵐ ω₀ ∂P, ‖sSup ((fun t : ℝ≥0 ↦
      ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)‖ ≤
      ‖sSup ((fun t : ℝ≥0 ↦ ‖expEMPath h αs α W T M x₀ t ω₀ -
          auxProcess h αs α ℱ W P hWf T M x₀ t ω₀‖) '' Set.Icc 0 T) +
        sSup ((fun t : ℝ≥0 ↦ ‖auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ - x t ω₀‖) ''
          Set.Icc 0 T)‖ := by
    filter_upwards [hbdd2, hcont3] with ω₀ hb2 hc3
    have hb3 : BddAbove ((fun t : ℝ≥0 ↦
        ‖auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T) :=
      (isCompact_Icc.image hc3).bddAbove
    have hnn1 : 0 ≤ sSup ((fun t : ℝ≥0 ↦
        ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T) :=
      Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
    have hnn2 : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖expEMPath h αs α W T M x₀ t ω₀ -
        auxProcess h αs α ℱ W P hWf T M x₀ t ω₀‖) '' Set.Icc 0 T) :=
      Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
    have hnn3 : 0 ≤ sSup ((fun t : ℝ≥0 ↦
        ‖auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T) :=
      Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
    have hle : sSup ((fun t : ℝ≥0 ↦
        ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T) ≤
        sSup ((fun t : ℝ≥0 ↦ ‖expEMPath h αs α W T M x₀ t ω₀ -
            auxProcess h αs α ℱ W P hWf T M x₀ t ω₀‖) '' Set.Icc 0 T) +
          sSup ((fun t : ℝ≥0 ↦
            ‖auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T) := by
      refine csSup_le ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      have htri : ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖ ≤
          ‖expEMPath h αs α W T M x₀ t ω₀ - auxProcess h αs α ℱ W P hWf T M x₀ t ω₀‖ +
          ‖auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ - x t ω₀‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le
          (expEMPath h αs α W T M x₀ t ω₀ - auxProcess h αs α ℱ W P hWf T M x₀ t ω₀)
          (auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ - x t ω₀)
      exact htri.trans (add_le_add (le_csSup hb2 ⟨t, ht, rfl⟩) (le_csSup hb3 ⟨t, ht, rfl⟩))
    rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg (add_nonneg hnn2 hnn3)]
    exact hle
  exact (hlp2.add hlp3).mono haesm hdom

/-- **Theorem 2 (`thm:cov-rate`, squared $L^2$ form)**: Uniform $L^2$ convergence bound
`O(δ^{1 - ε})` for the Exponential Euler--Maruyama scheme `expEMPath` against any exact manifold
SDE solution `x` on `[0, T]`. -/
theorem integral_sq_sSup_expEMPath_sub_sol_le {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    (hh : ContDiff ℝ 3 h) {L₁ L₂ L₃ L C : ℝ} (hc : HasNormalCoercivity h L₁)
    (hb : HasHigherDerivBounds h L₂ L₃) (htan : IsTangentCoeff h αs α)
    (hα_diff : ∀ x ∈ zeroLocus h, ∀ j, DifferentiableAt ℝ (α j) x)
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀)) {T : ℝ≥0} {M : ℕ} (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hsol : IsManifoldSDESolution h ℱ W P hW.coord_isFilteredPreBrownianReal αs α x x₀)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) :
    ∫ ω₀, (sSup ((fun t : ℝ≥0 ↦
      ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)) ^ 2 ∂P ≤
      expEMConvConst n m d L₁ L₂ L₃ L C T ε * (gridStep T M : ℝ) ^ (1 - ε) := by
  have := hW.isProbabilityMeasure
  let hr := IsRegularZeroLocus.of_hasNormalCoercivity hh hc
  let hWf := hW.coord_isFilteredPreBrownianReal
  have hx₀_sm := init_stronglyMeasurable_of_sol hsol
  have hmem_tot := memLp_sSup_expEMPath_sub_sol hr htan hα_diff hc hb hL hC hW hW_cont hT hM hsol
    hx₀_mem
  have hmem2 := memLp_sSup_expEMPath_sub_auxProcess hr htan hα_diff hc hb hL hC hW hW_cont hT hM
    hx₀_mem hx₀_sm
  have hmem3 := memLp_sSup_auxProcess_sub_sol hr hL hC hW hW_cont T M hsol hx₀_mem
  have hbd2 := integral_sq_sSup_expEMPath_sub_auxProcess_le hh hc hb htan hα_diff hL hC hW hW_cont
    hT hε hM hx₀_mem hx₀_sm
  have hbd3 := integral_sq_sSup_auxProcess_sub_sol_le hh hc hb htan hα_diff hL hC hW hW_cont hT hε
    hM hsol hx₀_mem
  have hbdd2 := bddAbove_norm_expEMPath_sub_auxProcess_ae (hW := hWf) hr htan hα_diff hL hC hT hM
    hx₀_mem hx₀_sm hW_cont
  have hcont3 : ∀ᵐ ω₀ ∂P, Continuous
      (fun t ↦ ‖auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ - x t ω₀‖) := by
    filter_upwards [auxProcess_ae_continuous (hW := hWf) hr hL hC T M hx₀_mem hx₀_sm
        (fun i ↦ (hsol.coord_isMultiItoProcess i).memLp_init) hW_cont,
      hsol.ae_continuous] with ω₀ hδ hx
    exact (hδ.sub hx).norm
  have hae_sq : (fun ω₀ ↦ (sSup ((fun t : ℝ≥0 ↦
        ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)) ^ 2) ≤ᵐ[P]
      fun ω₀ ↦ 2 * (sSup ((fun t : ℝ≥0 ↦ ‖expEMPath h αs α W T M x₀ t ω₀ -
          auxProcess h αs α ℱ W P hWf T M x₀ t ω₀‖) '' Set.Icc 0 T)) ^ 2 +
        2 * (sSup ((fun t : ℝ≥0 ↦
          ‖auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)) ^ 2 := by
    filter_upwards [hbdd2, hcont3] with ω₀ hb2 hc3
    have hb3 : BddAbove ((fun t : ℝ≥0 ↦
        ‖auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T) :=
      (isCompact_Icc.image hc3).bddAbove
    have hnn1 : 0 ≤ sSup ((fun t : ℝ≥0 ↦
        ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T) :=
      Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
    have hle : sSup ((fun t : ℝ≥0 ↦
        ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T) ≤
        sSup ((fun t : ℝ≥0 ↦ ‖expEMPath h αs α W T M x₀ t ω₀ -
            auxProcess h αs α ℱ W P hWf T M x₀ t ω₀‖) '' Set.Icc 0 T) +
          sSup ((fun t : ℝ≥0 ↦
            ‖auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T) := by
      refine csSup_le ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      have htri : ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖ ≤
          ‖expEMPath h αs α W T M x₀ t ω₀ - auxProcess h αs α ℱ W P hWf T M x₀ t ω₀‖ +
          ‖auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ - x t ω₀‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le
          (expEMPath h αs α W T M x₀ t ω₀ - auxProcess h αs α ℱ W P hWf T M x₀ t ω₀)
          (auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ - x t ω₀)
      exact htri.trans (add_le_add (le_csSup hb2 ⟨t, ht, rfl⟩) (le_csSup hb3 ⟨t, ht, rfl⟩))
    have hsq := pow_le_pow_left₀ hnn1 hle 2
    nlinarith [sq_nonneg (sSup ((fun t : ℝ≥0 ↦ ‖expEMPath h αs α W T M x₀ t ω₀ -
        auxProcess h αs α ℱ W P hWf T M x₀ t ω₀‖) '' Set.Icc 0 T) -
      sSup ((fun t : ℝ≥0 ↦ ‖auxProcess h αs α ℱ W P hWf T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T))]
  have hmono := integral_mono_ae hmem_tot.integrable_sq
    ((hmem2.integrable_sq.const_mul 2).add (hmem3.integrable_sq.const_mul 2)) hae_sq
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add (hmem2.integrable_sq.const_mul 2) (hmem3.integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul] at hmono
  calc ∫ ω₀, (sSup ((fun t : ℝ≥0 ↦ ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖) ''
        Set.Icc 0 T)) ^ 2 ∂P
      ≤ 2 * (stepDiscretizationConst m d L₁ L₂ L₃ C T ε * (gridStep T M : ℝ) ^ (1 - ε)) +
          2 * (auxConvConst n m d L₁ L₂ L₃ L C T ε * (gridStep T M : ℝ) ^ (1 - ε)) := by
        linarith
    _ = expEMConvConst n m d L₁ L₂ L₃ L C T ε * (gridStep T M : ℝ) ^ (1 - ε) := by
        rw [expEMConvConst_def]; ring

/-- **Theorem 2 (`thm:cov-rate`, strong convergence order `(1 - ε) / 2`)**: the Exponential
Euler--Maruyama scheme `expEMPath` converges strongly to the exact manifold SDE solution `x` on
`[0, T]` with order `(1 - ε) / 2` for every `ε > 0`. -/
theorem strongOrder_expEMPath_sub_sol_le {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    (hh : ContDiff ℝ 3 h) {L₁ L₂ L₃ L C : ℝ} (hc : HasNormalCoercivity h L₁)
    (hb : HasHigherDerivBounds h L₂ L₃) (htan : IsTangentCoeff h αs α)
    (hα_diff : ∀ x ∈ zeroLocus h, ∀ j, DifferentiableAt ℝ (α j) x)
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀)) {T : ℝ≥0} {M : ℕ} (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hsol : IsManifoldSDESolution h ℱ W P hW.coord_isFilteredPreBrownianReal αs α x x₀)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) :
    (∫ ω₀, (sSup ((fun t : ℝ≥0 ↦
      ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)) ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤
      Real.sqrt (expEMConvConst n m d L₁ L₂ L₃ L C T ε) *
        (gridStep T M : ℝ) ^ ((1 - ε) / 2) := by
  have hsq := integral_sq_sSup_expEMPath_sub_sol_le hh hc hb htan hα_diff hL hC hW hW_cont hT hε
    hM hsol hx₀_mem
  have hK_nn : 0 ≤ expEMConvConst n m d L₁ L₂ L₃ L C T ε :=
    (expEMConvConst_pos n m d hC.pos hT hε).le
  have hδ_nn : 0 ≤ (gridStep T M : ℝ) := NNReal.coe_nonneg _
  have hrpow := Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hsq
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [Real.mul_rpow hK_nn (Real.rpow_nonneg hδ_nn _),
    ← Real.sqrt_eq_rpow (expEMConvConst n m d L₁ L₂ L₃ L C T ε),
    ← Real.rpow_mul hδ_nn, show (1 - ε) * (1 / 2 : ℝ) = (1 - ε) / 2 by ring] at hrpow
  exact hrpow

/-- Codimension-`1` specialization of `integral_sq_sSup_expEMPath_sub_sol_le` under
`HasGradLowerBound h L₁`. -/
theorem integral_sq_sSup_expEMPath_sub_sol_le_of_one
    {h : EuclideanSpace ℝ (Fin (n + 1)) → Fin 1 → ℝ}
    {αs : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {α : Fin d → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (n + 1))} {x₀ : Ω → EuclideanSpace ℝ (Fin (n + 1))}
    (hh : ContDiff ℝ 3 h) {L₁ L₂ L₃ L C : ℝ} (hg : HasGradLowerBound h L₁)
    (hb : HasHigherDerivBounds h L₂ L₃) (htan : IsTangentCoeff h αs α)
    (hα_diff : ∀ x ∈ zeroLocus h, ∀ j, DifferentiableAt ℝ (α j) x)
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀)) {T : ℝ≥0} {M : ℕ} (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hsol : IsManifoldSDESolution h ℱ W P hW.coord_isFilteredPreBrownianReal αs α x x₀)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) :
    ∫ ω₀, (sSup ((fun t : ℝ≥0 ↦
      ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)) ^ 2 ∂P ≤
      expEMConvConst n 1 d L₁ L₂ L₃ L C T ε * (gridStep T M : ℝ) ^ (1 - ε) :=
  integral_sq_sSup_expEMPath_sub_sol_le hh hg.hasNormalCoercivity_of_one hb htan hα_diff hL hC hW
    hW_cont hT hε hM hsol hx₀_mem

/-- Codimension-`1` specialization of `strongOrder_expEMPath_sub_sol_le` under
`HasGradLowerBound h L₁`. -/
theorem strongOrder_expEMPath_sub_sol_le_of_one {h : EuclideanSpace ℝ (Fin (n + 1)) → Fin 1 → ℝ}
    {αs : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {α : Fin d → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (n + 1))} {x₀ : Ω → EuclideanSpace ℝ (Fin (n + 1))}
    (hh : ContDiff ℝ 3 h) {L₁ L₂ L₃ L C : ℝ} (hg : HasGradLowerBound h L₁)
    (hb : HasHigherDerivBounds h L₂ L₃) (htan : IsTangentCoeff h αs α)
    (hα_diff : ∀ x ∈ zeroLocus h, ∀ j, DifferentiableAt ℝ (α j) x)
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀)) {T : ℝ≥0} {M : ℕ} (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hsol : IsManifoldSDESolution h ℱ W P hW.coord_isFilteredPreBrownianReal αs α x x₀)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) :
    (∫ ω₀, (sSup ((fun t : ℝ≥0 ↦
      ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)) ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤
      Real.sqrt (expEMConvConst n 1 d L₁ L₂ L₃ L C T ε) *
        (gridStep T M : ℝ) ^ ((1 - ε) / 2) :=
  strongOrder_expEMPath_sub_sol_le hh hg.hasNormalCoercivity_of_one hb htan hα_diff hL hC hW
    hW_cont hT hε hM hsol hx₀_mem

/-- **Compact-manifold strong convergence corollary**: on any compact regular zero locus
`zeroLocus h`, normal coercivity (`L₁`) and higher-derivative bounds (`L₂, L₃`) hold
automatically, yielding `O(δ^{(1 - ε) / 2})` strong convergence with constants independent of the
time-step count `M`. -/
theorem strongOrder_expEMPath_sub_sol_of_isCompact (hr : IsRegularZeroLocus h)
    (hK : IsCompact (zeroLocus h)) (htan : IsTangentCoeff h αs α)
    (hα_diff : ∀ x ∈ zeroLocus h, ∀ j, DifferentiableAt ℝ (α j) x) {L C : ℝ}
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀))
    (hsol : IsManifoldSDESolution h ℱ W P hW.coord_isFilteredPreBrownianReal αs α x x₀)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) :
    ∃ L₁ L₂ L₃ : ℝ, HasNormalCoercivity h L₁ ∧ HasHigherDerivBounds h L₂ L₃ ∧
      ∀ {T : ℝ≥0} {ε : ℝ}, 0 < T → 0 < ε → ∀ {M : ℕ}, 0 < M →
        (∫ ω₀, (sSup ((fun t : ℝ≥0 ↦
          ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)) ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤
          Real.sqrt (expEMConvConst n m d L₁ L₂ L₃ L C T ε) *
            (gridStep T M : ℝ) ^ ((1 - ε) / 2) := by
  obtain ⟨L₁, hL₁⟩ := hr.exists_hasNormalCoercivity_of_isCompact hK
  obtain ⟨L₂, L₃, hL₂₃⟩ := hr.exists_hasHigherDerivBounds_of_isCompact hK
  exact ⟨L₁, L₂, L₃, hL₁, hL₂₃, fun {T ε} hT hε {M} hM ↦
    strongOrder_expEMPath_sub_sol_le hr.contDiff hL₁ hL₂₃ htan hα_diff hL hC hW hW_cont hT hε hM
      hsol hx₀_mem⟩

private lemma sSup_Icc_eq_max_rat_sol_Ioc {f : ℝ≥0 → ℝ} {T : ℝ≥0} {M : ℕ} (hT : 0 < T)
    (hM : 0 < M)
    (hcont : ∀ k : Fin M, ContinuousOn f (Set.Ioc (gridPt T M k.1) (gridPt T M (k.1 + 1))))
    (hbdd : BddAbove (f '' Set.Icc 0 T)) :
    sSup (f '' Set.Icc 0 T) = max (f 0) (⨆ p : {t : ℝ≥0 // t ∈ ratGridIcc 0 T ∪
      (Set.range (fun k : Fin M ↦ gridPt T M (k.1 + 1)))}, f p.1) := by
  let S : Set ℝ≥0 := ratGridIcc 0 T ∪ Set.range (fun k : Fin M ↦ gridPt T M (k.1 + 1))
  have hS_sub : S ⊆ Set.Icc 0 T := by
    rintro t (ht | ⟨k, rfl⟩)
    · exact (mem_ratGridIcc_iff.1 ht).2
    · exact ⟨zero_le, gridPt_le_of_le hM.ne' k.2⟩
  have _ : Nonempty S := ⟨⟨0, Or.inl (mem_ratGridIcc_iff.2 ⟨Or.inl rfl, le_rfl, zero_le⟩)⟩⟩
  have hbdd_S : BddAbove (Set.range fun p : S ↦ f p.1) :=
    let ⟨B, hB⟩ := hbdd; ⟨B, by rintro _ ⟨p, rfl⟩; exact hB ⟨p.1, hS_sub p.2, rfl⟩⟩
  refine le_antisymm (csSup_le ⟨f 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_)
    (max_le (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
      (ciSup_le fun p ↦ le_csSup hbdd ⟨p.1, hS_sub p.2, rfl⟩))
  rintro _ ⟨t, ht, rfl⟩; obtain h_eq | ht_pos := ht.1.eq_or_lt
  · rw [← h_eq]; exact le_max_left _ _
  · obtain ⟨hk, ht_Ioc⟩ := gridRightIndex_mem_Ioc_of_pos_of_le hT hM ht_pos ht.2
    let k : Fin M := ⟨gridRightIndex T M t - 1, hk⟩
    have ht_Ioc' : t ∈ Set.Ioc (gridPt T M k.1) (gridPt T M (k.1 + 1)) := by
      simpa [k, Nat.sub_add_cancel (gridRightIndex_pos_of_pos_of_le hT hM ht_pos)] using ht_Ioc
    refine le_trans ?_ (le_max_right _ _)
    obtain ht_end | ht_lt := ht_Ioc'.2.eq_or_lt
    · exact le_ciSup hbdd_S ⟨t, Or.inr ⟨k, ht_end.symm⟩⟩
    · by_contra hgt; push Not at hgt
      obtain ⟨ε, _, hball⟩ := Metric.mem_nhdsWithin_iff.1
        ((hcont k t ht_Ioc').preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hgt))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
        (lt_min (by linarith : (t : ℝ) < (t : ℝ) + ε) (NNReal.coe_lt_coe.2 ht_lt))
      let s : ℝ≥0 := Real.toNNReal (q : ℝ)
      have hsc : (s : ℝ) = (q : ℝ) := Real.coe_toNNReal _ ((NNReal.coe_nonneg t).trans hq1.le)
      have hs_Ioc : s ∈ Set.Ioc (gridPt T M k.1) (gridPt T M (k.1 + 1)) :=
        ⟨ht_Ioc'.1.trans (NNReal.coe_lt_coe.1 (hsc ▸ hq1)),
         (NNReal.coe_lt_coe.1 (hsc ▸ hq2.trans_le (min_le_right _ _))).le⟩
      have hs_ball : s ∈ Metric.ball t ε := by
        rw [Metric.mem_ball, NNReal.dist_eq, hsc, abs_of_nonneg (by linarith)]
        linarith [hq2.trans_le (min_le_left _ _)]
      exact (hball ⟨hs_ball, hs_Ioc⟩).not_ge (le_ciSup hbdd_S ⟨s, Or.inl (mem_ratGridIcc_iff.2
        ⟨Or.inr (Or.inr ⟨q, rfl⟩), zero_le, hs_Ioc.2.trans (gridPt_le_of_le hM.ne' k.2)⟩)⟩)

/-- Almost-sure strong measurability of `ω₀ ↦ sup_{0 ≤ t ≤ T} ‖expEMPathAlg1(t) - x(t)‖`. -/
theorem aestronglyMeasurable_sSup_expEMPathAlg1_sub_sol (hr : IsRegularZeroLocus h) {L : ℝ}
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L) (hW : IsFilteredIndepPreBrownian ℱ W P)
    {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M)
    (hsol : IsManifoldSDESolution h ℱ W P hW.coord_isFilteredPreBrownianReal αs α x x₀)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) :
    AEStronglyMeasurable (fun ω₀ ↦ sSup ((fun t : ℝ≥0 ↦
      ‖expEMPathAlg1 h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)) P := by
  have := hW.isProbabilityMeasure
  let S : Set ℝ≥0 := ratGridIcc 0 T ∪ Set.range (fun k : Fin M ↦ gridPt T M (k.1 + 1))
  have _ : Countable S := ((countable_ratGridIcc 0 T).union (Set.countable_range _)).to_subtype
  have hx₀_sm := init_stronglyMeasurable_of_sol hsol
  have hpath_sm : ∀ t : ℝ≥0, StronglyMeasurable (fun ω₀ ↦
      ‖expEMPathAlg1 h αs α W T M x₀ t ω₀ - x t ω₀‖) := fun t ↦ by
    have hhat : StronglyMeasurable (fun ω₀ ↦ expEMPathAlg1 h αs α W T M x₀ t ω₀) := by
      have heq : (fun ω₀ ↦ expEMPathAlg1 h αs α W T M x₀ t ω₀) =
          expEMIterate h αs α W T M x₀ (gridRightIndex T M t) :=
        funext fun ω₀ ↦ expEMPathAlg1_def T M t ω₀
      rw [heq]; exact (expEMIterate_stronglyMeasurable_of_lipschitz hr hL T M hx₀_mem hx₀_sm
        hW.2.2.1 (gridRightIndex T M t)).mono (ℱ.le _)
    have hx_pi : StronglyMeasurable (fun ω₀ i ↦ x t ω₀ i) :=
      (measurable_pi_iff.mpr fun i ↦
        (((hsol.coord_isMultiItoProcess i).isStronglyPredictable_X.stronglyAdapted t).mono
          (ℱ.le t)).measurable).stronglyMeasurable
    exact (hhat.sub ((PiLp.continuous_toLp 2 (fun _ : Fin (n + m) ↦ ℝ)).comp_stronglyMeasurable
      hx_pi)).norm
  have hcont_ae : ∀ᵐ ω₀ ∂P, ∀ k : Fin M, ContinuousOn (fun t : ℝ≥0 ↦
      ‖expEMPathAlg1 h αs α W T M x₀ t ω₀ - x t ω₀‖)
      (Set.Ioc (gridPt T M k.1) (gridPt T M (k.1 + 1))) := by
    filter_upwards [hsol.ae_continuous] with ω₀ hxc k
    have heq : Set.EqOn
        (fun t : ℝ≥0 ↦ ‖expEMPathAlg1 h αs α W T M x₀ t ω₀ - x t ω₀‖)
        (fun t : ℝ≥0 ↦ ‖expEMIterate h αs α W T M x₀ (k.1 + 1) ω₀ - x t ω₀‖)
        (Set.Ioc (gridPt T M k.1) (gridPt T M (k.1 + 1))) := fun t ht ↦ by
      dsimp only; rw [expEMPathAlg1_eq_iterate_of_mem_Ioc hT hM k.2 ht ω₀]
    exact ContinuousOn.congr (Continuous.continuousOn (continuous_const.sub hxc).norm) heq
  have hbdd_ae : ∀ᵐ ω₀ ∂P, BddAbove ((fun t : ℝ≥0 ↦
      ‖expEMPathAlg1 h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T) := by
    filter_upwards [hsol.ae_continuous] with ω₀ hxc
    obtain ⟨B, hB⟩ := (isCompact_Icc.image hxc.norm).bddAbove
    refine ⟨(∑ k ∈ Finset.range (M + 1), ‖expEMIterate h αs α W T M x₀ k ω₀‖) + B, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hB ⟨t, ht, rfl⟩))
    rw [expEMPathAlg1_def]
    exact Finset.single_le_sum (f := fun k ↦ ‖expEMIterate h αs α W T M x₀ k ω₀‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le (gridRightIndex_le T M t)))
  have hae_eq : (fun ω₀ ↦ sSup ((fun t : ℝ≥0 ↦
        ‖expEMPathAlg1 h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)) =ᵐ[P]
      fun ω₀ ↦ max ‖expEMPathAlg1 h αs α W T M x₀ 0 ω₀ - x 0 ω₀‖
        (⨆ p : S, ‖expEMPathAlg1 h αs α W T M x₀ p.1 ω₀ - x p.1 ω₀‖) := by
    filter_upwards [hcont_ae, hbdd_ae] with ω₀ hcont hbdd
    exact sSup_Icc_eq_max_rat_sol_Ioc hT hM hcont hbdd
  exact ((hpath_sm 0).aestronglyMeasurable.aemeasurable.sup (AEMeasurable.iSup fun p : S ↦
    (hpath_sm p.1).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable.congr hae_eq.symm

private lemma norm_expEMPathAlg1_sub_expEMPath_le_ae {C : ℝ}
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀)) {T : ℝ≥0} {M : ℕ}
    (hT : 0 < T) (hM : 0 < M) (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) :
    ∀ᵐ ω₀ ∂P, ∀ t ∈ Set.Icc 0 T,
      ‖expEMPathAlg1 h αs α W T M x₀ t ω₀ - expEMPath h αs α W T M x₀ t ω₀‖ ≤
        2 * C * (gridStep T M : ℝ) + C * ∑ j : Fin d, gridOsc (W j) T M ω₀ := by
  filter_upwards [ae_all_iff.mpr hW_cont] with ω₀ hcont t ht
  have hnn : 0 ≤ 2 * C * (gridStep T M : ℝ) + C * ∑ j : Fin d, gridOsc (W j) T M ω₀ :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.pos.le) (NNReal.coe_nonneg _))
      (mul_nonneg hC.pos.le (Finset.sum_nonneg fun j _ ↦ gridOsc_nonneg (W j) T M ω₀))
  rcases expEMPathAlg1_sub_expEMPath_eq_zero_or_succ hT hM ht ω₀ with heq | ⟨k, hk, h1, h2⟩
  · rw [heq, sub_self, norm_zero]; exact hnn
  · rw [h1, h2]
    refine (norm_expEMIterate_succ_sub_le hC T M (hx₀_mem ω₀) k).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hC.pos.le))
    simpa only [gridPt_def, gridStep_def] using gridOsc_ge_abs_sub (hcont j) ⟨k, hk⟩
      ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) zero_le, le_rfl⟩

private lemma sSup_expEMPathAlg1_sub_sol_le_ae {C : ℝ}
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀)) {T : ℝ≥0} {M : ℕ}
    (hT : 0 < T) (hM : 0 < M) {hWf : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hsol : IsManifoldSDESolution h ℱ W P hWf αs α x x₀)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) :
    ∀ᵐ ω₀ ∂P, sSup ((fun t : ℝ≥0 ↦
        ‖expEMPathAlg1 h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T) ≤
      sSup ((fun t : ℝ≥0 ↦ ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T) +
        (2 * C * (gridStep T M : ℝ) + C * ∑ j : Fin d, gridOsc (W j) T M ω₀) := by
  filter_upwards [norm_expEMPathAlg1_sub_expEMPath_le_ae hC hW_cont hT hM hx₀_mem,
    bddAbove_expEMPath_sub_sol_ae (T := T) (M := M) hsol] with ω₀ hd hbd
  refine csSup_le ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_; rintro _ ⟨t, ht, rfl⟩
  have htri : ‖expEMPathAlg1 h αs α W T M x₀ t ω₀ - x t ω₀‖ ≤
      ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖ +
      ‖expEMPathAlg1 h αs α W T M x₀ t ω₀ - expEMPath h αs α W T M x₀ t ω₀‖ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (expEMPath h αs α W T M x₀ t ω₀) _).trans_eq
      (add_comm _ _)
  exact htri.trans (add_le_add (le_csSup hbd ⟨t, ht, rfl⟩) (hd t ht))

/-- `L²(P)` integrability of `ω₀ ↦ sup_{0 ≤ t ≤ T} ‖expEMPathAlg1(t) - x(t)‖`. -/
theorem memLp_sSup_expEMPathAlg1_sub_sol (hr : IsRegularZeroLocus h) (htan : IsTangentCoeff h αs α)
    (hα_diff : ∀ x ∈ zeroLocus h, ∀ j, DifferentiableAt ℝ (α j) x) {L₁ L₂ L₃ L C : ℝ}
    (hc : HasNormalCoercivity h L₁) (hb : HasHigherDerivBounds h L₂ L₃)
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀)) {T : ℝ≥0} {M : ℕ} (hT : 0 < T)
    (hM : 0 < M)
    (hsol : IsManifoldSDESolution h ℱ W P hW.coord_isFilteredPreBrownianReal αs α x x₀)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) :
    MemLp (fun ω₀ ↦ sSup ((fun t : ℝ≥0 ↦
      ‖expEMPathAlg1 h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)) 2 P := by
  have := hW.isProbabilityMeasure
  have haesm := aestronglyMeasurable_sSup_expEMPathAlg1_sub_sol hr hL hW hT hM hsol hx₀_mem
  have hlp_left := memLp_sSup_expEMPath_sub_sol hr htan hα_diff hc hb hL hC hW hW_cont hT hM
    hsol hx₀_mem
  have hlp_osc : MemLp (fun ω₀ ↦ 2 * C * (gridStep T M : ℝ) +
      C * ∑ j : Fin d, gridOsc (W j) T M ω₀) 2 P :=
    (memLp_const _).add ((memLp_sum_gridOsc (fun j ↦ ⟨hW.2.1 j, hW_cont j⟩) T M).const_mul C)
  have hdom : ∀ᵐ ω₀ ∂P, ‖sSup ((fun t : ℝ≥0 ↦
      ‖expEMPathAlg1 h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)‖ ≤
      ‖sSup ((fun t : ℝ≥0 ↦ ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T) +
        (2 * C * (gridStep T M : ℝ) + C * ∑ j : Fin d, gridOsc (W j) T M ω₀)‖ := by
    filter_upwards [sSup_expEMPathAlg1_sub_sol_le_ae hC hW_cont hT hM hsol hx₀_mem] with ω₀ hle
    rw [Real.norm_of_nonneg (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)),
      Real.norm_of_nonneg (add_nonneg
        (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _))
        (add_nonneg (by positivity [hC.pos])
          (mul_nonneg hC.pos.le (Finset.sum_nonneg fun j _ ↦ gridOsc_nonneg (W j) T M ω₀))))]
    exact hle
  exact (hlp_left.add hlp_osc).mono haesm hdom

/-- **Theorem 2 (`thm:cov-rate`, squared $L^2$ form for Algorithm 1 `alg:exp-eu`)**:
Uniform $L^2$ convergence bound `O(δ^{1 - ε})` for the literal Algorithm 1 right-endpoint
trajectory `expEMPathAlg1` against any exact manifold SDE solution `x` on `[0, T]`. -/
theorem integral_sq_sSup_expEMPathAlg1_sub_sol_le
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    (hh : ContDiff ℝ 3 h) {L₁ L₂ L₃ L C : ℝ} (hc : HasNormalCoercivity h L₁)
    (hb : HasHigherDerivBounds h L₂ L₃) (htan : IsTangentCoeff h αs α)
    (hα_diff : ∀ x ∈ zeroLocus h, ∀ j, DifferentiableAt ℝ (α j) x)
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀)) {T : ℝ≥0} {M : ℕ} (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hsol : IsManifoldSDESolution h ℱ W P hW.coord_isFilteredPreBrownianReal αs α x x₀)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) :
    ∫ ω₀, (sSup ((fun t : ℝ≥0 ↦
      ‖expEMPathAlg1 h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)) ^ 2 ∂P ≤
      expEMAlg1ConvConst n m d L₁ L₂ L₃ L C T ε * (gridStep T M : ℝ) ^ (1 - ε) := by
  have := hW.isProbabilityMeasure
  let hr := IsRegularZeroLocus.of_hasNormalCoercivity hh hc
  let δ := (gridStep T M : ℝ)
  have hδ_pos : 0 < δ := NNReal.coe_pos.2 (gridStep_pos hT hM)
  have hδ_le_T : δ ≤ (T : ℝ) :=
    (mul_gridStep_eq T hM) ▸ le_mul_of_one_le_left (NNReal.coe_nonneg _) (by exact_mod_cast hM)
  have hδ2_le : δ ^ 2 ≤ (T : ℝ) * (T : ℝ) ^ ε * δ ^ (1 - ε) := by
    have hδ_pow : δ ≤ (T : ℝ) ^ ε * δ ^ (1 - ε) :=
      (by rw [← Real.rpow_add hδ_pos, add_sub_cancel, Real.rpow_one] :
          δ = δ ^ ε * δ ^ (1 - ε)).trans_le
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hδ_pos.le hδ_le_T hε.le) (by positivity))
    exact ((sq δ).trans_le (mul_le_mul hδ_le_T hδ_pow hδ_pos.le (NNReal.coe_nonneg T))).trans_eq
      (by ring)
  have hmem_alg := memLp_sSup_expEMPathAlg1_sub_sol hr htan hα_diff hc hb hL hC hW hW_cont hT hM
    hsol hx₀_mem
  have hmem_left := memLp_sSup_expEMPath_sub_sol hr htan hα_diff hc hb hL hC hW hW_cont hT hM
    hsol hx₀_mem
  have hbd_left := integral_sq_sSup_expEMPath_sub_sol_le hh hc hb htan hα_diff hL hC hW hW_cont
    hT hε hM hsol hx₀_mem
  let f1 : Ω → ℝ := fun ω₀ ↦
    2 * (sSup ((fun t : ℝ≥0 ↦ ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)) ^ 2
  let f2 : Ω → ℝ := fun _ ↦ 16 * C ^ 2 * δ ^ 2
  let f3 : Ω → ℝ := fun ω₀ ↦ 4 * C ^ 2 * (∑ j : Fin d, gridOsc (W j) T M ω₀) ^ 2
  have hf1_int : Integrable f1 P := hmem_left.integrable_sq.const_mul 2
  have hf2_int : Integrable f2 P := integrable_const _
  have hf3_int : Integrable f3 P :=
    (integrable_sq_sum_gridOsc (fun j ↦ ⟨hW.2.1 j, hW_cont j⟩) T M).const_mul _
  have hosc_bd : ∫ ω₀, f3 ω₀ ∂P ≤
      4 * C ^ 2 * (d : ℝ) ^ 2 * (2 * (4 * (T : ℝ)) ^ ε / ε + 4 * (T : ℝ) ^ ε) * δ ^ (1 - ε) := by
    dsimp only [f3]; rw [integral_const_mul]
    have hosc := integral_sq_sum_gridOsc_le (fun j ↦ ⟨hW.2.1 j, hW_cont j⟩) hT hε hM
    rw [← gridStep_def] at hosc
    exact (mul_le_mul_of_nonneg_left hosc (by positivity)).trans_eq (by ring)
  have hae_sq : (fun ω₀ ↦ (sSup ((fun t : ℝ≥0 ↦
        ‖expEMPathAlg1 h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)) ^ 2) ≤ᵐ[P]
      (f1 + f2) + f3 := by
    filter_upwards [sSup_expEMPathAlg1_sub_sol_le_ae hC hW_cont hT hM hsol hx₀_mem] with ω₀ hle
    have hnn1 : 0 ≤ sSup ((fun t : ℝ≥0 ↦
        ‖expEMPathAlg1 h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T) :=
      Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
    set A := sSup ((fun t : ℝ≥0 ↦ ‖expEMPath h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)
    set G := ∑ j : Fin d, gridOsc (W j) T M ω₀
    have hsq := pow_le_pow_left₀ hnn1 hle 2
    dsimp only [Pi.add_apply, f1, f2, f3]
    nlinarith [sq_nonneg (A - (2 * C * δ + C * G)), sq_nonneg (2 * C * δ - C * G)]
  have hmono := integral_mono_ae hmem_alg.integrable_sq ((hf1_int.add hf2_int).add hf3_int) hae_sq
  simp only [Pi.add_apply] at hmono
  have hf12_int : Integrable (fun ω ↦ f1 ω + f2 ω) P := hf1_int.add hf2_int
  rw [integral_add hf12_int hf3_int, integral_add hf1_int hf2_int,
    integral_const_mul, integral_const, probReal_univ, one_smul] at hmono
  have h16 : 16 * C ^ 2 * δ ^ 2 ≤ 16 * C ^ 2 * (T : ℝ) * (T : ℝ) ^ ε * δ ^ (1 - ε) :=
    (mul_le_mul_of_nonneg_left hδ2_le (by positivity)).trans_eq (by ring)
  refine hmono.trans ?_; rw [expEMAlg1ConvConst_def]; nlinarith [hbd_left, hosc_bd, h16]

/-- **Theorem 2 (`thm:cov-rate`, strong convergence order `(1 - ε) / 2` for Algorithm 1
`alg:exp-eu`)**: the literal Algorithm 1 trajectory `expEMPathAlg1` converges strongly to the exact
manifold SDE solution `x` on `[0, T]` with order `(1 - ε) / 2` for every `ε > 0`. -/
theorem strongOrder_expEMPathAlg1_sub_sol_le
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    (hh : ContDiff ℝ 3 h) {L₁ L₂ L₃ L C : ℝ} (hc : HasNormalCoercivity h L₁)
    (hb : HasHigherDerivBounds h L₂ L₃) (htan : IsTangentCoeff h αs α)
    (hα_diff : ∀ x ∈ zeroLocus h, ∀ j, DifferentiableAt ℝ (α j) x)
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀)) {T : ℝ≥0} {M : ℕ} (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hsol : IsManifoldSDESolution h ℱ W P hW.coord_isFilteredPreBrownianReal αs α x x₀)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) :
    (∫ ω₀, (sSup ((fun t : ℝ≥0 ↦
      ‖expEMPathAlg1 h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)) ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤
      Real.sqrt (expEMAlg1ConvConst n m d L₁ L₂ L₃ L C T ε) *
        (gridStep T M : ℝ) ^ ((1 - ε) / 2) := by
  have hsq := integral_sq_sSup_expEMPathAlg1_sub_sol_le hh hc hb htan hα_diff hL hC hW hW_cont
    hT hε hM hsol hx₀_mem
  have hrpow := Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hsq
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [Real.mul_rpow (expEMAlg1ConvConst_pos n m d hC.pos hT hε).le
      (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
    ← Real.sqrt_eq_rpow (expEMAlg1ConvConst n m d L₁ L₂ L₃ L C T ε),
    ← Real.rpow_mul (NNReal.coe_nonneg _), show (1 - ε) * (1 / 2 : ℝ) = (1 - ε) / 2 by ring]
    at hrpow
  exact hrpow

/-- Codimension-`1` specialization of `integral_sq_sSup_expEMPathAlg1_sub_sol_le` under
`HasGradLowerBound h L₁`. -/
theorem integral_sq_sSup_expEMPathAlg1_sub_sol_le_of_one
    {h : EuclideanSpace ℝ (Fin (n + 1)) → Fin 1 → ℝ}
    {αs : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {α : Fin d → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (n + 1))} {x₀ : Ω → EuclideanSpace ℝ (Fin (n + 1))}
    (hh : ContDiff ℝ 3 h) {L₁ L₂ L₃ L C : ℝ} (hg : HasGradLowerBound h L₁)
    (hb : HasHigherDerivBounds h L₂ L₃) (htan : IsTangentCoeff h αs α)
    (hα_diff : ∀ x ∈ zeroLocus h, ∀ j, DifferentiableAt ℝ (α j) x)
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀)) {T : ℝ≥0} {M : ℕ} (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hsol : IsManifoldSDESolution h ℱ W P hW.coord_isFilteredPreBrownianReal αs α x x₀)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) :
    ∫ ω₀, (sSup ((fun t : ℝ≥0 ↦
      ‖expEMPathAlg1 h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)) ^ 2 ∂P ≤
      expEMAlg1ConvConst n 1 d L₁ L₂ L₃ L C T ε * (gridStep T M : ℝ) ^ (1 - ε) :=
  integral_sq_sSup_expEMPathAlg1_sub_sol_le hh hg.hasNormalCoercivity_of_one hb htan hα_diff hL hC
    hW hW_cont hT hε hM hsol hx₀_mem

/-- Codimension-`1` specialization of `strongOrder_expEMPathAlg1_sub_sol_le` under
`HasGradLowerBound h L₁`. -/
theorem strongOrder_expEMPathAlg1_sub_sol_le_of_one
    {h : EuclideanSpace ℝ (Fin (n + 1)) → Fin 1 → ℝ}
    {αs : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {α : Fin d → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (n + 1))} {x₀ : Ω → EuclideanSpace ℝ (Fin (n + 1))}
    (hh : ContDiff ℝ 3 h) {L₁ L₂ L₃ L C : ℝ} (hg : HasGradLowerBound h L₁)
    (hb : HasHigherDerivBounds h L₂ L₃) (htan : IsTangentCoeff h αs α)
    (hα_diff : ∀ x ∈ zeroLocus h, ∀ j, DifferentiableAt ℝ (α j) x)
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀)) {T : ℝ≥0} {M : ℕ} (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hsol : IsManifoldSDESolution h ℱ W P hW.coord_isFilteredPreBrownianReal αs α x x₀)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) :
    (∫ ω₀, (sSup ((fun t : ℝ≥0 ↦
      ‖expEMPathAlg1 h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)) ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤
      Real.sqrt (expEMAlg1ConvConst n 1 d L₁ L₂ L₃ L C T ε) *
        (gridStep T M : ℝ) ^ ((1 - ε) / 2) :=
  strongOrder_expEMPathAlg1_sub_sol_le hh hg.hasNormalCoercivity_of_one hb htan hα_diff hL hC hW
    hW_cont hT hε hM hsol hx₀_mem

/-- **Compact-manifold strong convergence corollary for Algorithm 1 (`alg:exp-eu`)**: on any
compact regular zero locus `zeroLocus h`, `expEMPathAlg1` achieves `O(δ^{(1 - ε) / 2})` strong
convergence with constants independent of the time-step count `M`. -/
theorem strongOrder_expEMPathAlg1_sub_sol_of_isCompact (hr : IsRegularZeroLocus h)
    (hK : IsCompact (zeroLocus h)) (htan : IsTangentCoeff h αs α)
    (hα_diff : ∀ x ∈ zeroLocus h, ∀ j, DifferentiableAt ℝ (α j) x) {L C : ℝ}
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀))
    (hsol : IsManifoldSDESolution h ℱ W P hW.coord_isFilteredPreBrownianReal αs α x x₀)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) :
    ∃ L₁ L₂ L₃ : ℝ, HasNormalCoercivity h L₁ ∧ HasHigherDerivBounds h L₂ L₃ ∧
      ∀ {T : ℝ≥0} {ε : ℝ}, 0 < T → 0 < ε → ∀ {M : ℕ}, 0 < M →
        (∫ ω₀, (sSup ((fun t : ℝ≥0 ↦
          ‖expEMPathAlg1 h αs α W T M x₀ t ω₀ - x t ω₀‖) '' Set.Icc 0 T)) ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤
          Real.sqrt (expEMAlg1ConvConst n m d L₁ L₂ L₃ L C T ε) *
            (gridStep T M : ℝ) ^ ((1 - ε) / 2) := by
  obtain ⟨L₁, hL₁⟩ := hr.exists_hasNormalCoercivity_of_isCompact hK
  obtain ⟨L₂, L₃, hL₂₃⟩ := hr.exists_hasHigherDerivBounds_of_isCompact hK
  exact ⟨L₁, L₂, L₃, hL₁, hL₂₃, fun {T ε} hT hε {M} hM ↦
    strongOrder_expEMPathAlg1_sub_sol_le hr.contDiff hL₁ hL₂₃ htan hα_diff hL hC hW hW_cont
      hT hε hM hsol hx₀_mem⟩

end Theorem2

end Papers.arxiv_2504_12631
