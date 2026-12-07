module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William De Deyn, Michael Herty, Giovanni
   Samaey, "Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based
   Optimization", arXiv:2511.21466 (v3), https://arxiv.org/abs/2511.21466. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_21466.BarronSpace

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Quantitative $O(M^{-1/2})$ Barron Approximation Bounds and Witnesses

This module formalizes the $O(M^{-1/2})$ Barron approximation bound and non-vacuity/sharpness
witnesses for Section 2 of De Deyn, Herty, and Samaey,
*Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based Optimization*
(`arXiv:2511.21466v3`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Quantitative $O(M^{-1/2})$ Barron approximation bound**: probabilistic Maurey variance
   reduction on `Measure.pi` yielding `exists_scaledTwoLayerNet_integral_sq_le_of_representsOn`,
   the Barron-space bound `exists_scaledTwoLayerNet_integral_sq_le_three_barronNorm_sq_div`,
   and the `L²` convex-hull bridge `exists_scaledTwoLayerNet_integral_sq_le_of_mem_convexHull_L2`.
2. **Non-vacuity and sharpness witnesses**: exact Barron norm evaluation for a nonzero single ReLU
   neuron (`barronNormOn_single_neuron_witness`) and a two-neuron $M^{-1}$ approximation-rate
   sharpness witness (`exists_two_neuron_exact_approx_rate_witness`).

## Main declarations

* `symmUnitCube`, `exists_scaledTwoLayerNet_integral_sq_le_of_representsOn`,
  `exists_scaledTwoLayerNet_integral_sq_le_three_barronNorm_sq_div`,
  `exists_scaledTwoLayerNet_integral_sq_le_of_mem_convexHull_L2`.
* `barronNormOn_single_neuron_witness`, `exists_two_neuron_exact_approx_rate_witness`.

## Source correspondence

* `main.tex`:
  * Section 2, `\eqref{intro:approx_bound}`:
    `exists_scaledTwoLayerNet_integral_sq_le_of_representsOn`,
    `exists_scaledTwoLayerNet_integral_sq_le_three_barronNorm_sq_div`,
    `exists_scaledTwoLayerNet_integral_sq_le_of_mem_convexHull_L2`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2511_21466

/-! ### 1. Quantitative $O(M^{-1/2})$ Barron Approximation Bound -/

section BarronApprox

/-- The symmetric closed unit cube $[-1, 1]^d \subset \mathbb{R}^d$. -/
def symmUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, x.ofLp j ∈ Icc (-1 : ℝ) 1}

theorem symmUnitCube_def (d : ℕ) :
    symmUnitCube d = {x | ∀ j : Fin d, x.ofLp j ∈ Icc (-1 : ℝ) 1} := rfl

@[simp, grind =] theorem mem_symmUnitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ symmUnitCube d ↔ ∀ j : Fin d, x.ofLp j ∈ Icc (-1 : ℝ) 1 := Iff.rfl

theorem mem_symmUnitCube_iff_abs_le_one {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ symmUnitCube d ↔ ∀ j : Fin d, |x.ofLp j| ≤ 1 :=
  forall_congr' fun _ ↦ abs_le.symm

theorem unitCube_subset_symmUnitCube (d : ℕ) : unitCube d ⊆ symmUnitCube d :=
  fun _ hx j ↦ ⟨by linarith [(hx j).1], (hx j).2⟩

private lemma abs_neuronEval_relu_le_cost_of_abs_le_one {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ j : Fin d, |x.ofLp j| ≤ 1) (θ : ParamSpace d) :
    |neuronEval Real.relu θ x| ≤ neuronBarronCost θ := by
  rw [neuronEval_def, neuronBarronCost_def, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_of_nonneg (Real.relu_nonneg _)]
  calc Real.relu (⟪paramW θ, x⟫ + paramB θ)
      ≤ |⟪paramW θ, x⟫| + |paramB θ| := (Real.relu_le_abs _).trans (abs_add_le _ _)
    _ ≤ (∑ j : Fin d, |(paramW θ).ofLp j|) + |paramB θ| := by
        gcongr
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
        calc |∑ j : Fin d, x.ofLp j * (paramW θ).ofLp j|
            ≤ ∑ j : Fin d, |(paramW θ).ofLp j| * |x.ofLp j| :=
              (Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, mul_comm])
          _ ≤ ∑ j : Fin d, |(paramW θ).ofLp j| * 1 :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
          _ = ∑ j : Fin d, |(paramW θ).ofLp j| := by simp

private lemma exists_le_of_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P) {c : ℝ}
    (hc : ∫ ω, f ω ∂P ≤ c) : ∃ ω, f ω ≤ c := by
  by_contra! hlt
  have hg_pos : ∀ ω, 0 < f ω - c := fun ω ↦ sub_pos.mpr (hlt ω)
  have hg_int : Integrable (fun ω ↦ f ω - c) P := hf.sub (integrable_const c)
  have hsupp : Function.support (fun ω ↦ f ω - c) = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ (hg_pos ω).ne'
  have hpos : 0 < ∫ ω, (f ω - c) ∂P := by
    rw [integral_pos_iff_support_of_nonneg (fun ω ↦ (hg_pos ω).le) hg_int, hsupp]
    simp
  rw [integral_sub hf (integrable_const c), integral_const, probReal_univ, one_smul] at hpos
  linarith

private lemma ae_pi_of_ae_coord {ι : Type*} [Fintype ι] {Ω : Type*}
    [MeasurableSpace Ω] {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀] {S : Set Ω}
    (hS : MeasurableSet S) (hae : ∀ᵐ θ ∂μ₀, θ ∈ S) :
    ∀ᵐ Θ ∂(Measure.pi (fun _ : ι ↦ μ₀)), ∀ i : ι, Θ i ∈ S := by
  classical
  rw [ae_iff]; simp_rw [not_forall]
  have hsub : {Θ : ι → Ω | ∃ i, Θ i ∉ S} ⊆ ⋃ i : ι, (fun Θ : ι → Ω ↦ Θ i) ⁻¹' Sᶜ := by
    rintro Θ ⟨i, hi⟩; exact Set.mem_iUnion.mpr ⟨i, hi⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  rw [← Measure.map_apply (measurable_pi_apply i) hS.compl, Measure.pi_map_eval]
  simp only [measure_univ, Finset.prod_const_one, one_smul]
  exact mem_ae_iff.mp hae

private lemma integral_pi_avg_sub_sq {d M : ℕ} (hM : 0 < M)
    {μ₀ : Measure (ParamSpace d)} [IsProbabilityMeasure μ₀]
    {h : ParamSpace d → ℝ} (h_meas : Measurable h) {C : ℝ} (hC0 : 0 ≤ C)
    (hC_ae : ∀ᵐ θ ∂μ₀, |h θ| ≤ C) (h_mean : ∫ θ, h θ ∂μ₀ = 0) :
    ∫ Θ : Fin M → ParamSpace d, ((M : ℝ)⁻¹ * ∑ m : Fin M, h (Θ m)) ^ 2
      ∂(Measure.pi (fun _ : Fin M ↦ μ₀)) =
      (M : ℝ)⁻¹ * ∫ θ, h θ ^ 2 ∂μ₀ := by
  let μM : Measure (Fin M → ParamSpace d) := Measure.pi (fun _ : Fin M ↦ μ₀)
  have hS_meas : MeasurableSet {θ : ParamSpace d | |h θ| ≤ C} :=
    measurableSet_le (continuous_abs.measurable.comp h_meas) measurable_const
  have hae_pi : ∀ᵐ Θ ∂μM, ∀ m : Fin M, |h (Θ m)| ≤ C := ae_pi_of_ae_coord hS_meas hC_ae
  have hint_prod :
      ∀ m n : Fin M, Integrable (fun Θ : Fin M → ParamSpace d ↦ h (Θ m) * h (Θ n)) μM :=
    fun m n ↦ Integrable.of_bound
      ((h_meas.comp (measurable_pi_apply m)).mul
        (h_meas.comp (measurable_pi_apply n))).aestronglyMeasurable
      (C * C) (hae_pi.mono fun Θ hΘ ↦ by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hΘ m) (hΘ n) (abs_nonneg _) hC0)
  have hint_sum : ∀ m : Fin M,
      Integrable (fun Θ : Fin M → ParamSpace d ↦ ∑ n : Fin M, h (Θ m) * h (Θ n)) μM :=
    fun m ↦ integrable_finsetSum Finset.univ fun n _ ↦ hint_prod m n
  have hindep : iIndepFun (fun (m : Fin M) (Θ : Fin M → ParamSpace d) ↦ h (Θ m)) μM :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin M ↦ μ₀) (X := fun _ θ ↦ h θ)
      (fun _ ↦ h_meas.aemeasurable)
  have hexp : ∀ Θ : Fin M → ParamSpace d,
      ((M : ℝ)⁻¹ * ∑ m : Fin M, h (Θ m)) ^ 2 =
        (M : ℝ)⁻¹ ^ 2 * ∑ m : Fin M, ∑ n : Fin M, h (Θ m) * h (Θ n) := fun Θ ↦ by
    rw [mul_pow, sq (∑ m : Fin M, h (Θ m)), Finset.sum_mul_sum]
  simp_rw [hexp]
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun m _ ↦ hint_sum m)]
  have hterm : ∀ m : Fin M,
      (∫ Θ, ∑ n : Fin M, h (Θ m) * h (Θ n) ∂μM) = ∫ θ, h θ ^ 2 ∂μ₀ := by
    intro m
    rw [integral_finsetSum Finset.univ (fun n _ ↦ hint_prod m n), Finset.sum_eq_single m]
    · have hmap := integral_map (μ := μM) (measurable_pi_apply m).aemeasurable
        (h_meas.pow_const 2).aestronglyMeasurable
      simp only [μM, Measure.pi_map_eval, measure_univ, Finset.prod_const_one, one_smul] at hmap
      simpa only [sq] using hmap.symm
    · intro n _ hnm
      have hind := (hindep.indepFun hnm.symm).integral_fun_mul_eq_mul_integral
        (h_meas.comp (measurable_pi_apply m)).aestronglyMeasurable
        (h_meas.comp (measurable_pi_apply n)).aestronglyMeasurable
      have hm0 : ∫ Θ, h (Θ m) ∂μM = 0 := by
        have hmap := integral_map (μ := μM) (measurable_pi_apply m).aemeasurable
          h_meas.aestronglyMeasurable
        simp only [μM, Measure.pi_map_eval, measure_univ, Finset.prod_const_one, one_smul] at hmap
        exact hmap.symm.trans h_mean
      rw [hind, hm0, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ m) hmem
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hMne]

/-- **Probabilistic Maurey–Barron approximation theorem**: if `μ ∈ P₂(ℝ^{d+2})` represents `g` on
`X ⊆ [-1, 1]^d` with `neuronBarronCost ≤ B` on `supp(μ)` and `P` is a probability measure
supported on `X`, then for every width `M ≥ 1` there exists a width-`M` scaled ReLU network with
squared $L^2(P)$ error at most `(B ^ 2 - ∫ x, g x ^ 2 ∂P) / M`. -/
theorem exists_scaledTwoLayerNet_integral_sq_le_of_representsOn {d M : ℕ} (hM : 0 < M)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : ∀ x ∈ X, ∀ j : Fin d, |x.ofLp j| ≤ 1)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] (hPX : ∀ᵐ x ∂P, x ∈ X)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {μ : TauCeti.WassersteinSpace 2 (ParamSpace d)}
    (hrep : RepresentsOn X Real.relu μ g) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ θ ∈ ((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)).support,
      neuronBarronCost θ ≤ B) :
    ∃ (w : Fin M → EuclideanSpace ℝ (Fin d)) (b c : Fin M → ℝ),
      ∫ x, (g x - scaledTwoLayerNet Real.relu w b c x) ^ 2 ∂P ≤
        (B ^ 2 - ∫ x, g x ^ 2 ∂P) / (M : ℝ) := by
  let μ₀ : Measure (ParamSpace d) := (μ : ProbabilityMeasure (ParamSpace d))
  let μM : Measure (Fin M → ParamSpace d) := Measure.pi (fun _ : Fin M ↦ μ₀)
  let gμ : EuclideanSpace ℝ (Fin d) → ℝ := meanFieldNet Real.relu μ
  have hgμ_cont : Continuous gμ := continuous_meanFieldNet_relu μ
  have hae_supp : ∀ᵐ θ ∂μ₀, θ ∈ μ₀.support := Measure.support_mem_ae
  have hae_pi : ∀ᵐ Θ ∂μM, ∀ m : Fin M, Θ m ∈ μ₀.support :=
    ae_pi_of_ae_coord Measure.isClosed_support.measurableSet hae_supp
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hgμ_bd : ∀ x ∈ X, |gμ x| ≤ B := fun x hx ↦ by
    rw [show gμ x = ∫ θ, neuronEval Real.relu θ x ∂μ₀ from rfl]
    calc |∫ θ, neuronEval Real.relu θ x ∂μ₀|
        ≤ ∫ θ, |neuronEval Real.relu θ x| ∂μ₀ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun θ ↦ neuronEval Real.relu θ x)
      _ ≤ ∫ _, B ∂μ₀ := by
          refine integral_mono_ae (integrable_neuronEval_relu μ x).abs (integrable_const B) ?_
          filter_upwards [hae_supp] with θ hθ
          exact (abs_neuronEval_relu_le_cost_of_abs_le_one (hX x hx) θ).trans (hB θ hθ)
      _ = B := by rw [integral_const, probReal_univ, one_smul]
  have hnet_bd : ∀ (x : EuclideanSpace ℝ (Fin d)) (Θ : Fin M → ParamSpace d),
      (∀ j : Fin d, |x.ofLp j| ≤ 1) → (∀ m : Fin M, Θ m ∈ μ₀.support) →
      |scaledTwoLayerNet Real.relu (fun m ↦ paramW (Θ m)) (fun m ↦ paramB (Θ m))
        (fun m ↦ paramC (Θ m)) x| ≤ B := fun x Θ hx hΘ ↦ by
    rw [scaledTwoLayerNet_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))]
    calc (M : ℝ)⁻¹ * |∑ m : Fin M, paramC (Θ m) * Real.relu (⟪paramW (Θ m), x⟫ + paramB (Θ m))|
        ≤ (M : ℝ)⁻¹ * ∑ m : Fin M, |neuronEval Real.relu (Θ m) x| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (inv_nonneg.mpr (Nat.cast_nonneg M))
      _ ≤ (M : ℝ)⁻¹ * ∑ _ : Fin M, B := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun m _ ↦
            (abs_neuronEval_relu_le_cost_of_abs_le_one hx (Θ m)).trans (hB (Θ m) (hΘ m)))
          (inv_nonneg.mpr (Nat.cast_nonneg M))
      _ = B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hMne]
  let F : EuclideanSpace ℝ (Fin d) → (Fin M → ParamSpace d) → ℝ := fun x Θ ↦
    (gμ x - scaledTwoLayerNet Real.relu (fun m ↦ paramW (Θ m)) (fun m ↦ paramB (Θ m))
      (fun m ↦ paramC (Θ m)) x) ^ 2
  have hF_cont : Continuous (Function.uncurry F) := by
    refine ((hgμ_cont.comp continuous_fst).sub ?_).pow 2
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun m _ ↦ ?_)
    have hm : Continuous (fun z : EuclideanSpace ℝ (Fin d) × (Fin M → ParamSpace d) ↦ z.2 m) :=
      (continuous_apply m).comp continuous_snd
    exact (continuous_paramC d |>.comp hm).mul (Real.continuous_relu.comp
      (((continuous_paramW d |>.comp hm).inner continuous_fst).add
        (continuous_paramB d |>.comp hm)))
  have hae_prod : ∀ᵐ z : EuclideanSpace ℝ (Fin d) × (Fin M → ParamSpace d) ∂(P.prod μM),
      z.1 ∈ X ∧ ∀ m : Fin M, z.2 m ∈ μ₀.support :=
    (Measure.quasiMeasurePreserving_fst.ae hPX).and (Measure.quasiMeasurePreserving_snd.ae hae_pi)
  have hF_int : Integrable (Function.uncurry F) (P.prod μM) := by
    refine Integrable.of_bound hF_cont.aestronglyMeasurable ((2 * B) ^ 2) ?_
    filter_upwards [hae_prod] with ⟨x, Θ⟩ ⟨hx, hΘ⟩
    dsimp only [Function.uncurry, F]
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
    have habs : |gμ x - scaledTwoLayerNet Real.relu (fun m ↦ paramW (Θ m))
        (fun m ↦ paramB (Θ m)) (fun m ↦ paramC (Θ m)) x| ≤ 2 * B :=
      (abs_sub _ _).trans (by linarith [hgμ_bd x hx, hnet_bd x Θ (hX x hx) hΘ])
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hpoint : ∀ x ∈ X, (∫ Θ, F x Θ ∂μM) ≤ (B ^ 2 - g x ^ 2) / (M : ℝ) := by
    intro x hx
    let h : ParamSpace d → ℝ := fun θ ↦ neuronEval Real.relu θ x - gμ x
    have hh_meas : Measurable h :=
      ((continuous_neuronEval_param Real.continuous_relu x).sub continuous_const).measurable
    have hh_bd : ∀ᵐ θ ∂μ₀, |h θ| ≤ 2 * B := by
      filter_upwards [hae_supp] with θ hθ
      exact (abs_sub _ _).trans (by
        linarith [(abs_neuronEval_relu_le_cost_of_abs_le_one (hX x hx) θ).trans (hB θ hθ),
          hgμ_bd x hx])
    have hh_mean : ∫ θ, h θ ∂μ₀ = 0 := by
      rw [integral_sub (integrable_neuronEval_relu μ x) (integrable_const (gμ x)),
        integral_const, probReal_univ, one_smul]
      exact sub_self _
    have hdiff : ∀ Θ : Fin M → ParamSpace d,
        scaledTwoLayerNet Real.relu (fun m ↦ paramW (Θ m)) (fun m ↦ paramB (Θ m))
          (fun m ↦ paramC (Θ m)) x - gμ x = (M : ℝ)⁻¹ * ∑ m : Fin M, h (Θ m) := by
      intro Θ
      rw [scaledTwoLayerNet_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hMne]
      rfl
    have hF_eq : ∀ Θ : Fin M → ParamSpace d,
        F x Θ = ((M : ℝ)⁻¹ * ∑ m : Fin M, h (Θ m)) ^ 2 := fun Θ ↦ by
      dsimp only [F]; rw [← neg_sub, neg_sq, hdiff]
    simp_rw [hF_eq]
    rw [integral_pi_avg_sub_sq hM hh_meas (by positivity) hh_bd hh_mean, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg M))
    have hu_int : Integrable (fun θ : ParamSpace d ↦ neuronEval Real.relu θ x) μ₀ :=
      integrable_neuronEval_relu μ x
    have hu2_int : Integrable (fun θ : ParamSpace d ↦ neuronEval Real.relu θ x ^ 2) μ₀ :=
      Integrable.of_bound
        ((continuous_neuronEval_param Real.continuous_relu x).pow 2).aestronglyMeasurable
        (B ^ 2) (hae_supp.mono fun θ hθ ↦ by
          rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_neuronEval_relu_le_cost_of_abs_le_one (hX x hx) θ).trans (hB θ hθ)) 2)
    have hsq_exp : ∀ θ : ParamSpace d,
        h θ ^ 2 = (neuronEval Real.relu θ x ^ 2 - 2 * gμ x * neuronEval Real.relu θ x) +
          gμ x ^ 2 := fun θ ↦ by dsimp only [h]; ring
    simp_rw [hsq_exp]
    have h12_int : Integrable
        (fun θ : ParamSpace d ↦
          neuronEval Real.relu θ x ^ 2 - 2 * gμ x * neuronEval Real.relu θ x) μ₀ :=
      hu2_int.sub (hu_int.const_mul (2 * gμ x))
    rw [integral_add h12_int (integrable_const _),
      integral_sub hu2_int (hu_int.const_mul (2 * gμ x)), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    have hg_eq : gμ x = g x := hrep x hx
    have hmean_u : ∫ θ, neuronEval Real.relu θ x ∂μ₀ = g x := hg_eq
    have hu2_le : ∫ θ, neuronEval Real.relu θ x ^ 2 ∂μ₀ ≤ B ^ 2 := by
      calc ∫ θ, neuronEval Real.relu θ x ^ 2 ∂μ₀
          ≤ ∫ _, B ^ 2 ∂μ₀ := by
            refine integral_mono_ae hu2_int (integrable_const _) ?_
            filter_upwards [hae_supp] with θ hθ
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((abs_neuronEval_relu_le_cost_of_abs_le_one (hX x hx) θ).trans (hB θ hθ)) 2
        _ = B ^ 2 := by rw [integral_const, probReal_univ, one_smul]
    rw [hmean_u, hg_eq]
    linarith
  have hg2_int : Integrable (fun x ↦ g x ^ 2) P := by
    refine Integrable.of_bound ((hgμ_cont.pow 2).aestronglyMeasurable.congr
      (hPX.mono fun x hx ↦ by simp only [Pi.pow_apply, gμ, hrep x hx])) (B ^ 2) ?_
    filter_upwards [hPX] with x hx
    rw [Real.norm_eq_abs, abs_sq, ← hrep x hx, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hgμ_bd x hx) 2
  let G : (Fin M → ParamSpace d) → EuclideanSpace ℝ (Fin d) → ℝ := fun Θ x ↦ F x Θ
  have hG_int : Integrable (Function.uncurry G) (μM.prod P) := hF_int.swap
  have havg_le : ∫ Θ, (∫ x, G Θ x ∂P) ∂μM ≤ (B ^ 2 - ∫ x, g x ^ 2 ∂P) / (M : ℝ) := by
    rw [integral_integral_swap hG_int]
    calc ∫ x, (∫ Θ, G Θ x ∂μM) ∂P
        ≤ ∫ x, (B ^ 2 - g x ^ 2) / (M : ℝ) ∂P := by
          refine integral_mono_ae hG_int.integral_prod_right
            (((integrable_const (B ^ 2)).sub hg2_int).div_const _) ?_
          filter_upwards [hPX] with x hx
          exact hpoint x hx
      _ = (B ^ 2 - ∫ x, g x ^ 2 ∂P) / (M : ℝ) := by
          rw [integral_div, integral_sub (integrable_const _) hg2_int,
            integral_const, probReal_univ, one_smul]
  obtain ⟨Θ, hΘ⟩ := exists_le_of_integral_le hG_int.integral_prod_left havg_le
  refine ⟨fun m ↦ paramW (Θ m), fun m ↦ paramB (Θ m), fun m ↦ paramC (Θ m), ?_⟩
  have hcongr : (fun x ↦ (g x - scaledTwoLayerNet Real.relu (fun m ↦ paramW (Θ m))
      (fun m ↦ paramB (Θ m)) (fun m ↦ paramC (Θ m)) x) ^ 2) =ᵐ[P] fun x ↦ G Θ x := by
    filter_upwards [hPX] with x hx
    dsimp only [G, F, gμ]; rw [hrep x hx]
  rwa [integral_congr_ae hcongr]

/-- **Quantitative $O(M^{-1/2})$ Barron approximation bound** (`\eqref{intro:approx_bound}`):
for every `g ∈ MemBarronOn X` on a domain `X ⊆ [-1, 1]^d`, any probability measure `P` supported
on `X`, and every width `M ≥ 1`, there exists a width-`M` scaled ReLU network achieving squared
$L^2(P)$ error at most `3 * barronNormOn X g ^ 2 / M`. -/
theorem exists_scaledTwoLayerNet_integral_sq_le_three_barronNorm_sq_div {d M : ℕ} (hM : 0 < M)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : ∀ x ∈ X, ∀ j : Fin d, |x.ofLp j| ≤ 1)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] (hPX : ∀ᵐ x ∂P, x ∈ X)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemBarronOn X g) :
    ∃ (w : Fin M → EuclideanSpace ℝ (Fin d)) (b c : Fin M → ℝ),
      ∫ x, (g x - scaledTwoLayerNet Real.relu w b c x) ^ 2 ∂P ≤
        3 * barronNormOn X g ^ 2 / (M : ℝ) := by
  have hg0 : 0 ≤ barronNormOn X g := barronNormOn_nonneg X g
  rcases eq_or_lt_of_le hg0 with hgz | hgpos
  · refine ⟨0, 0, 0, ?_⟩
    have hzero := eqOn_zero_of_barronNormOn_eq_zero hg hgz.symm
    have hae : (fun x ↦ (g x - scaledTwoLayerNet (M := M) Real.relu 0 0 0 x) ^ 2) =ᵐ[P] 0 := by
      filter_upwards [hPX] with x hx
      simp [hzero hx]
    rw [integral_congr_ae hae]; simp [← hgz]
  · set r : ℝ := Real.sqrt 3 * barronNormOn X g
    have hsqrt_gt : 1 < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hr_gt : barronNormOn X g < r := by
      dsimp only [r]; nlinarith
    have hr0 : 0 ≤ r := by positivity
    have hlt_enn : barronENormOn X g < ENNReal.ofReal r :=
      (ENNReal.lt_ofReal_iff_toReal_lt hg).mpr hr_gt
    rw [barronENormOn_def] at hlt_enn
    rcases sInf_lt_iff.mp hlt_enn with ⟨_, ⟨μ, hrep, rfl⟩, hμlt⟩
    have hμfin : barronMeasureCostENN μ ≠ ⊤ := (hμlt.trans ENNReal.ofReal_lt_top).ne
    have hB : ∀ θ ∈ ((μ : ProbabilityMeasure (ParamSpace d)) : Measure (ParamSpace d)).support,
        neuronBarronCost θ ≤ r := fun θ hθ ↦
      (neuronBarronCost_le_barronMeasureCost hμfin hθ).trans
        (ENNReal.toReal_le_of_le_ofReal hr0 hμlt.le)
    obtain ⟨w, b, c, hbd⟩ := exists_scaledTwoLayerNet_integral_sq_le_of_representsOn
      hM hX hPX hrep hr0 hB
    refine ⟨w, b, c, hbd.trans ?_⟩
    have hr_sq : r ^ 2 = 3 * barronNormOn X g ^ 2 := by
      dsimp only [r]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hg2_nonneg : 0 ≤ ∫ x, g x ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    rw [hr_sq]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg M)

/-- Bridge to `MeasureTheory.exists_avg_dist_sq_le_of_mem_convexHull_L2`: any `f : Lp ℝ 2 P` in
the convex hull of bounded single-neuron functions (`neuronBarronCost θ ≤ B`) is approximated in
$L^2(P)$ by a width-`M` scaled ReLU network with error `≤ (B ^ 2 - ∫ x, (f x) ^ 2 ∂P) / M`. -/
theorem exists_scaledTwoLayerNet_integral_sq_le_of_mem_convexHull_L2 {d M : ℕ} (hM : 0 < M)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : ∀ x ∈ X, ∀ j : Fin d, |x.ofLp j| ≤ 1)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] (hPX : ∀ᵐ x ∂P, x ∈ X)
    {B : ℝ} {f : Lp ℝ 2 P}
    (hf : f ∈ convexHull ℝ
      {u : Lp ℝ 2 P | ∃ θ : ParamSpace d, neuronBarronCost θ ≤ B ∧
        ∀ᵐ x ∂P, u x = neuronEval Real.relu θ x}) :
    ∃ (w : Fin M → EuclideanSpace ℝ (Fin d)) (b c : Fin M → ℝ),
      ∫ x, (f x - scaledTwoLayerNet Real.relu w b c x) ^ 2 ∂P ≤
        (B ^ 2 - ∫ x, (f x) ^ 2 ∂P) / (M : ℝ) := by
  let G := {u : Lp ℝ 2 P | ∃ θ : ParamSpace d, neuronBarronCost θ ≤ B ∧
    ∀ᵐ x ∂P, u x = neuronEval Real.relu θ x}
  have hb : ∀ u ∈ G, ‖u‖ ≤ B := by
    rintro u ⟨θ, hθB, hu⟩
    have hsq : ‖u‖ ^ 2 ≤ B ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      calc ∫ x, inner ℝ (u x) (u x) ∂P
          ≤ ∫ _, B ^ 2 ∂P := by
            refine integral_mono_ae (Integrable.congr ((Lp.memLp u).integrable_sq)
              (ae_of_all _ fun x ↦ by simp [sq])) (integrable_const _) ?_
            filter_upwards [hPX, hu] with x hx hux
            simp only [RCLike.inner_apply, conj_trivial, hux, ← sq]
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((abs_neuronEval_relu_le_cost_of_abs_le_one (hX x hx) θ).trans hθB) 2
        _ = B ^ 2 := by rw [integral_const, probReal_univ, one_smul]
    nlinarith [norm_nonneg u, (neuronBarronCost_nonneg θ).trans hθB]
  obtain ⟨g, hgG, _, hbd⟩ :=
    MeasureTheory.exists_avg_dist_sq_le_of_mem_convexHull_L2 hb hf hM
  choose θ hθB hθ_ae using fun m : Fin M ↦ hgG m
  refine ⟨fun m ↦ paramW (θ m), fun m ↦ paramB (θ m), fun m ↦ paramC (θ m), ?_⟩
  have hsum_ae : ∀ᵐ x ∂P,
      ((M : ℝ)⁻¹ • ∑ m : Fin M, g m) x =
        scaledTwoLayerNet Real.relu (fun m ↦ paramW (θ m)) (fun m ↦ paramB (θ m))
          (fun m ↦ paramC (θ m)) x := by
    have hfin_ae : ∀ᵐ x ∂P, ∀ m : Fin M, g m x = neuronEval Real.relu (θ m) x :=
      ae_all_iff.mpr hθ_ae
    have hsmul_ae : ∀ᵐ x ∂P,
        ((M : ℝ)⁻¹ • ∑ m : Fin M, g m) x = (M : ℝ)⁻¹ * (∑ m : Fin M, g m) x :=
      Lp.coeFn_smul _ _
    have hsum_fn : ∀ᵐ x ∂P, (∑ m : Fin M, g m) x = ∑ m : Fin M, g m x := by
      induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
      | empty =>
          filter_upwards [Lp.coeFn_zero ℝ 2 P] with x hx
          rw [Finset.sum_empty, hx, Finset.sum_empty]; rfl
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (g a) (∑ m ∈ s, g m), ih] with x hx1 hx2
          rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]
    filter_upwards [hfin_ae, hsmul_ae, hsum_fn] with x h1 h2 h3
    rw [h2, h3, scaledTwoLayerNet_def]
    congr 1
    exact Finset.sum_congr rfl fun m _ ↦ h1 m
  have hcongr : (fun x ↦ (f x - scaledTwoLayerNet Real.relu (fun m ↦ paramW (θ m))
      (fun m ↦ paramB (θ m)) (fun m ↦ paramC (θ m)) x) ^ 2) =ᵐ[P]
      fun x ↦ ((f - (M : ℝ)⁻¹ • ∑ m : Fin M, g m) x) ^ 2 := by
    filter_upwards [Lp.coeFn_sub f ((M : ℝ)⁻¹ • ∑ m : Fin M, g m), hsum_ae] with x hsub hsum
    rw [hsub, Pi.sub_apply, hsum]
  rw [integral_congr_ae hcongr]
  exact hbd

end BarronApprox

/-! ### 2. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness for the Barron norm** (`\eqref{intro:barron_norm}`): on $[0, 1]^1$, the
single ReLU neuron $g(x) = \mathrm{ReLU}(x_0)$ belongs to `MemBarronOn (unitCube 1)` and has
exact Barron norm `barronNormOn (unitCube 1) g = 1`. -/
theorem barronNormOn_single_neuron_witness :
    let w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.relu (⟪w, x⟫ + 0)
    MemBarronOn (unitCube 1) g ∧ barronNormOn (unitCube 1) g = 1 := by
  intro w g
  have hmem : MemBarronOn (unitCube 1) g := by
    simpa [g] using memBarronOn_single_neuron (unitCube 1) w 0 1
  have hle : barronNormOn (unitCube 1) g ≤ 1 := by
    simpa [g, w] using barronNormOn_single_neuron_le (unitCube 1) w 0 1
  have hw_mem : w ∈ unitCube 1 := fun j ↦ by fin_cases j; simp [w]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ unitCube 1 := zero_mem_unitCube 1
  have hg_w : g w = 1 := by simp [g, w, Real.relu_of_nonneg zero_le_one]
  have hg_0 : g 0 = 0 := by simp [g]
  have henn : ENNReal.ofReal 1 ≤ barronENormOn (unitCube 1) g := by
    rw [barronENormOn_def]
    refine le_sInf ?_
    rintro _ ⟨μ, hrep, rfl⟩
    by_cases hμfin : barronMeasureCostENN μ = ⊤
    · rw [hμfin]; exact le_top
    · rw [← ENNReal.ofReal_toReal hμfin, ← barronMeasureCost_def]
      refine ENNReal.ofReal_le_ofReal ?_
      let μ₀ : Measure (ParamSpace 1) := (μ : ProbabilityMeasure (ParamSpace 1))
      have h1 : (1 : ℝ) = ∫ θ, (neuronEval Real.relu θ w - neuronEval Real.relu θ 0) ∂μ₀ := by
        rw [integral_sub (integrable_neuronEval_relu μ w) (integrable_neuronEval_relu μ 0)]
        have hmean : meanFieldNet Real.relu μ w - meanFieldNet Real.relu μ 0 = 1 := by
          rw [hrep w hw_mem, hrep 0 h0_mem, hg_w, hg_0, sub_zero]
        simpa only [meanFieldNet_def] using hmean.symm
      calc (1 : ℝ)
          = ∫ θ, (neuronEval Real.relu θ w - neuronEval Real.relu θ 0) ∂μ₀ := h1
        _ ≤ ∫ θ, |neuronEval Real.relu θ w - neuronEval Real.relu θ 0| ∂μ₀ :=
            integral_mono ((integrable_neuronEval_relu μ w).sub (integrable_neuronEval_relu μ 0))
              ((integrable_neuronEval_relu μ w).sub (integrable_neuronEval_relu μ 0)).abs
              (fun _ ↦ le_abs_self _)
        _ ≤ ∫ _, barronMeasureCost μ ∂μ₀ := by
            refine integral_mono_ae
              ((integrable_neuronEval_relu μ w).sub (integrable_neuronEval_relu μ 0)).abs
              (integrable_const _) ?_
            filter_upwards [Measure.support_mem_ae] with θ hθ
            have hlip : |neuronEval Real.relu θ w - neuronEval Real.relu θ 0| ≤
                neuronBarronCost θ := by
              rw [neuronEval_def, neuronEval_def, ← mul_sub, abs_mul, neuronBarronCost_def]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              calc |Real.relu (⟪paramW θ, w⟫ + paramB θ) - Real.relu (⟪paramW θ, 0⟫ + paramB θ)|
                  ≤ |(⟪paramW θ, w⟫ + paramB θ) - (⟪paramW θ, 0⟫ + paramB θ)| :=
                    Real.abs_relu_sub_relu_le _ _
                _ = |(paramW θ).ofLp 0| := by
                    simp [w, EuclideanSpace.inner_eq_star_dotProduct]
                _ ≤ (∑ j : Fin 1, |(paramW θ).ofLp j|) + |paramB θ| := by
                    simp [abs_nonneg (paramB θ)]
            exact hlip.trans (neuronBarronCost_le_barronMeasureCost hμfin hθ)
        _ = barronMeasureCost μ := by rw [integral_const, probReal_univ, one_smul]
  have hge : 1 ≤ barronNormOn (unitCube 1) g := by
    have htr := ENNReal.toReal_mono hmem henn
    simpa [barronNormOn_def] using htr
  exact ⟨hmem, le_antisymm hle hge⟩

/-- **Sharpness witness for the $O(M^{-1})$ squared-$L^2$ approximation rate**
(`\eqref{intro:approx_bound}`): on $[0, 1]^2$ with the two-point uniform probability measure
$P = \frac{1}{2} \delta_{e_0} + \frac{1}{2} \delta_{e_1}$, the antisymmetric two-neuron function
$g(x) = \frac{1}{2} \mathrm{ReLU}(x_0) - \frac{1}{2} \mathrm{ReLU}(x_1)$ has
`barronNormOn (unitCube 2) g = 1`, every width-$1$ scaled ReLU network incurs squared $L^2(P)$
error at least `1 / 8 = barronNormOn (unitCube 2) g ^ 2 / (8 * 1)`, while width $M = 2$ achieves
exact zero error. -/
theorem exists_two_neuron_exact_approx_rate_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ (1 / 2 : ℝ) * Real.relu (⟪e₀, x⟫ + 0) + (-1 / 2 : ℝ) * Real.relu (⟪e₁, x⟫ + 0)
    let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac e₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac e₁
    IsProbabilityMeasure P ∧ (∀ᵐ x ∂P, x ∈ unitCube 2) ∧
      MemBarronOn (unitCube 2) g ∧ barronNormOn (unitCube 2) g = 1 ∧
      (∀ (w : Fin 1 → EuclideanSpace ℝ (Fin 2)) (b c : Fin 1 → ℝ),
        1 / 8 ≤ ∫ x, (g x - scaledTwoLayerNet Real.relu w b c x) ^ 2 ∂P) ∧
      (∃ (w : Fin 2 → EuclideanSpace ℝ (Fin 2)) (b c : Fin 2 → ℝ),
        ∫ x, (g x - scaledTwoLayerNet Real.relu w b c x) ^ 2 ∂P = 0) := by
  intro e₀ e₁ g P
  have hprob : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  have he₀_mem : e₀ ∈ unitCube 2 := fun j ↦ by fin_cases j <;> simp [e₀]
  have he₁_mem : e₁ ∈ unitCube 2 := fun j ↦ by fin_cases j <;> simp [e₁]
  have hae : ∀ᵐ x ∂P, x ∈ unitCube 2 := by
    rw [ae_iff]
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply, Set.indicator_of_notMem (show e₀ ∉ {a | a ∉ unitCube 2} from
        not_not.mpr he₀_mem),
      Set.indicator_of_notMem (show e₁ ∉ {a | a ∉ unitCube 2} from not_not.mpr he₁_mem),
      mul_zero, add_zero]
  have hmem : MemBarronOn (unitCube 2) g :=
    memBarronOn_add (unitCube 2)
      (memBarronOn_single_neuron (unitCube 2) e₀ 0 (1 / 2))
      (memBarronOn_single_neuron (unitCube 2) e₁ 0 (-1 / 2))
  have hle : barronNormOn (unitCube 2) g ≤ 1 := by
    have hadd := barronNormOn_add_le (unitCube 2)
      (memBarronOn_single_neuron (unitCube 2) e₀ 0 (1 / 2))
      (memBarronOn_single_neuron (unitCube 2) e₁ 0 (-1 / 2))
    have h1 : barronNormOn (unitCube 2)
        (fun x ↦ (1 / 2 : ℝ) * Real.relu (⟪e₀, x⟫ + 0)) ≤ 1 / 2 :=
      (barronNormOn_single_neuron_le (unitCube 2) e₀ 0 (1 / 2)).trans_eq (by simp [e₀])
    have h2 : barronNormOn (unitCube 2)
        (fun x ↦ (-1 / 2 : ℝ) * Real.relu (⟪e₁, x⟫ + 0)) ≤ 1 / 2 :=
      (barronNormOn_single_neuron_le (unitCube 2) e₁ 0 (-1 / 2)).trans_eq (by simp [e₁]; norm_num)
    exact hadd.trans (by linarith)
  have hge₀ : g e₀ = 1 / 2 := by
    simp [g, e₀, e₁, EuclideanSpace.inner_eq_star_dotProduct, Real.relu_of_nonneg zero_le_one]
  have hge₁ : g e₁ = -1 / 2 := by
    simp [g, e₀, e₁, EuclideanSpace.inner_eq_star_dotProduct, Real.relu_of_nonneg zero_le_one]
  have henn : ENNReal.ofReal 1 ≤ barronENormOn (unitCube 2) g := by
    rw [barronENormOn_def]
    refine le_sInf ?_
    rintro _ ⟨μ, hrep, rfl⟩
    by_cases hμfin : barronMeasureCostENN μ = ⊤
    · rw [hμfin]; exact le_top
    · rw [← ENNReal.ofReal_toReal hμfin, ← barronMeasureCost_def]
      refine ENNReal.ofReal_le_ofReal ?_
      let μ₀ : Measure (ParamSpace 2) := (μ : ProbabilityMeasure (ParamSpace 2))
      have h1 : (1 : ℝ) = ∫ θ, (neuronEval Real.relu θ e₀ - neuronEval Real.relu θ e₁) ∂μ₀ := by
        rw [integral_sub (integrable_neuronEval_relu μ e₀) (integrable_neuronEval_relu μ e₁),
          ← meanFieldNet_def, ← meanFieldNet_def, hrep e₀ he₀_mem, hrep e₁ he₁_mem, hge₀, hge₁]
        norm_num
      calc (1 : ℝ)
          = ∫ θ, (neuronEval Real.relu θ e₀ - neuronEval Real.relu θ e₁) ∂μ₀ := h1
        _ ≤ ∫ θ, |neuronEval Real.relu θ e₀ - neuronEval Real.relu θ e₁| ∂μ₀ :=
            integral_mono ((integrable_neuronEval_relu μ e₀).sub (integrable_neuronEval_relu μ e₁))
              ((integrable_neuronEval_relu μ e₀).sub (integrable_neuronEval_relu μ e₁)).abs
              (fun _ ↦ le_abs_self _)
        _ ≤ ∫ _, barronMeasureCost μ ∂μ₀ := by
            refine integral_mono_ae
              ((integrable_neuronEval_relu μ e₀).sub (integrable_neuronEval_relu μ e₁)).abs
              (integrable_const _) ?_
            filter_upwards [Measure.support_mem_ae] with θ hθ
            have hlip : |neuronEval Real.relu θ e₀ - neuronEval Real.relu θ e₁| ≤
                neuronBarronCost θ := by
              rw [neuronEval_def, neuronEval_def, ← mul_sub, abs_mul, neuronBarronCost_def]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              calc |Real.relu (⟪paramW θ, e₀⟫ + paramB θ) - Real.relu (⟪paramW θ, e₁⟫ + paramB θ)|
                  ≤ |(⟪paramW θ, e₀⟫ + paramB θ) - (⟪paramW θ, e₁⟫ + paramB θ)| :=
                    Real.abs_relu_sub_relu_le _ _
                _ = |(paramW θ).ofLp 0 - (paramW θ).ofLp 1| := by
                    simp [e₀, e₁, EuclideanSpace.inner_eq_star_dotProduct]
                _ ≤ (∑ j : Fin 2, |(paramW θ).ofLp j|) + |paramB θ| := by
                    rw [Fin.sum_univ_two]
                    linarith [abs_sub ((paramW θ).ofLp 0) ((paramW θ).ofLp 1),
                      abs_nonneg (paramB θ)]
            exact hlip.trans (neuronBarronCost_le_barronMeasureCost hμfin hθ)
        _ = barronMeasureCost μ := by rw [integral_const, probReal_univ, one_smul]
  have hge : 1 ≤ barronNormOn (unitCube 2) g := by
    have htr := ENNReal.toReal_mono hmem henn
    simpa [barronNormOn_def] using htr
  have hint_P : ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      ∫ x, f x ∂P = (1 / 2 : ℝ) * f e₀ + (1 / 2 : ℝ) * f e₁ := fun f ↦ by
    have h0 : Integrable f (Measure.dirac e₀) := integrable_dirac (by simp)
    have h1 : Integrable f (Measure.dirac e₁) := integrable_dirac (by simp)
    rw [integral_add_measure (h0.smul_measure (by simp)) (h1.smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [ENNReal.toReal_inv]
  have hwidth1 : ∀ (w : Fin 1 → EuclideanSpace ℝ (Fin 2)) (b c : Fin 1 → ℝ),
      1 / 8 ≤ ∫ x, (g x - scaledTwoLayerNet Real.relu w b c x) ^ 2 ∂P := by
    intro w b c
    rw [hint_P, hge₀, hge₁]
    have hf₀ : scaledTwoLayerNet Real.relu w b c e₀ = c 0 * Real.relu (⟪w 0, e₀⟫ + b 0) := by
      simp [scaledTwoLayerNet_def]
    have hf₁ : scaledTwoLayerNet Real.relu w b c e₁ = c 0 * Real.relu (⟪w 0, e₁⟫ + b 0) := by
      simp [scaledTwoLayerNet_def]
    rw [hf₀, hf₁]
    have hr₀ : 0 ≤ Real.relu (⟪w 0, e₀⟫ + b 0) := Real.relu_nonneg _
    have hr₁ : 0 ≤ Real.relu (⟪w 0, e₁⟫ + b 0) := Real.relu_nonneg _
    rcases le_or_gt 0 (c 0) with hc | hc
    · have hprod : 0 ≤ c 0 * Real.relu (⟪w 0, e₁⟫ + b 0) := mul_nonneg hc hr₁
      nlinarith [sq_nonneg (1 / 2 - c 0 * Real.relu (⟪w 0, e₀⟫ + b 0))]
    · have hprod : c 0 * Real.relu (⟪w 0, e₀⟫ + b 0) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc.le hr₀
      nlinarith [sq_nonneg (-1 / 2 - c 0 * Real.relu (⟪w 0, e₁⟫ + b 0))]
  have hwidth2 : ∃ (w : Fin 2 → EuclideanSpace ℝ (Fin 2)) (b c : Fin 2 → ℝ),
      ∫ x, (g x - scaledTwoLayerNet Real.relu w b c x) ^ 2 ∂P = 0 := by
    refine ⟨![e₀, e₁], ![0, 0], ![1, -1], ?_⟩
    have heq : ∀ x, g x = scaledTwoLayerNet Real.relu ![e₀, e₁] ![0, 0] ![1, -1] x := fun x ↦ by
      simp only [g, scaledTwoLayerNet_def, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    simp [heq]
  exact ⟨hprob, hae, hmem, le_antisymm hle hge, hwidth1, hwidth2⟩

end Witnesses

end Papers.arxiv_2511_21466
