module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Mourrat, "Operator
   $\ell^\infty \to \ell^\infty$ norm of products of random matrices", arXiv:2502.06711v2,
   https://arxiv.org/abs/2502.06711v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2502_06711.Defs

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.CharacteristicFunction
import Papers.arxiv_2502_06711.GaussianApprox
import Papers.arxiv_2502_06711.ProductColRowConcentration

/-!
# Central Limit Theorem for All-Ones Sandwiched Random Matrix Products

This module establishes the asymptotic Gaussian law for the normalized total entry sum of a product
of independent random matrices with independent and identically distributed centered unit-variance
entries having finite moment of order $2\alpha$ ($\alpha > 1$), together with its sequential
specialization and the resulting half-normal limit law for the $\ell^\infty \to \ell^\infty$
operator norm of products starting and ending with all-ones matrices $\mathbf{1} P \mathbf{1}$.

All results are proved in Lean under standard Lean axioms.

## Main declarations

* `tendstoInDistribution_sum_randomMatrixProd`,
  `tendstoInDistribution_sum_randomMatrixProd_gaussianReal`: convergence in distribution of
  $(n_0 \cdots n_p)^{-1/2} \sum_{i, j} P_{ij}$ along `Filter.atTop : Filter (Fin (p + 1) → ℕ)` to a
  standard Gaussian law (`gaussianReal 0 1`).
* `tendstoInDistribution_sum_randomMatrixProd_seq`,
  `tendstoInDistribution_sum_randomMatrixProd_seq_gaussianReal`: sequential specialization along
  `Filter.atTop : Filter ℕ` for any dimension sequence `dims : ℕ → Fin (p + 1) → ℕ` with all
  coordinates tending to `∞`.
* `tendstoInDistribution_ones_mul_randomMatrixProd_mul_ones_opNorm_fun`,
  `tendstoInDistribution_ones_mul_randomMatrixProd_mul_ones_opNorm_fun_gaussianReal`,
  `tendstoInDistribution_ones_mul_randomMatrixProd_mul_ones_opNorm`,
  `tendstoInDistribution_ones_mul_randomMatrixProd_mul_ones_opNorm_gaussianReal`: convergence in
  distribution of
  $m_1^{-1} (n_0 \cdots n_p)^{-1/2} \|\mathbf{1}_{m_0, n_0} P \mathbf{1}_{n_p, m_1}\|$ to $|Z|$
  for standard Gaussian $Z$.

## Source correspondence

In `matrix_norms.tex` (`\label{s.sum}`):
* `\label{t.sum}` (lines 299--312, 1140--1159):
  `tendstoInDistribution_sum_randomMatrixProd`,
  `tendstoInDistribution_sum_randomMatrixProd_gaussianReal`,
  `tendstoInDistribution_sum_randomMatrixProd_seq`,
  `tendstoInDistribution_sum_randomMatrixProd_seq_gaussianReal`.
* All-ones sandwich norm asymptotic corollary (lines 290--312):
  `tendstoInDistribution_ones_mul_randomMatrixProd_mul_ones_opNorm_fun`,
  `tendstoInDistribution_ones_mul_randomMatrixProd_mul_ones_opNorm_fun_gaussianReal`,
  `tendstoInDistribution_ones_mul_randomMatrixProd_mul_ones_opNorm`,
  `tendstoInDistribution_ones_mul_randomMatrixProd_mul_ones_opNorm_gaussianReal`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2502_06711

/-! ### 1. Multi-Index Filter, Lipschitz Portmanteau, and Conditional Integral Helpers -/

section Helpers

private lemma tendsto_eval_atTop {k : ℕ} (q : Fin k) :
    Tendsto (fun dims : Fin k → ℕ ↦ dims q) atTop atTop :=
  tendsto_atTop_atTop.mpr fun N ↦ ⟨fun _ ↦ N, fun _ hdims ↦ hdims q⟩

private lemma eventually_forall_ge_atTop {k : ℕ} (N : ℕ) :
    ∀ᶠ dims : Fin k → ℕ in atTop, ∀ q, N ≤ dims q :=
  eventually_atTop.mpr ⟨fun _ ↦ N, fun _ h ↦ h⟩

private lemma tendsto_rpow_neg_eval_atTop {k : ℕ} (q : Fin k) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun dims : Fin k → ℕ ↦ (dims q : ℝ) ^ (-γ)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hγ).comp (tendsto_natCast_atTop_atTop.comp (tendsto_eval_atTop q))

private lemma tendsto_sum_zero {α ι : Type*} {l : Filter α} {s : Finset ι} {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i₀ t hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]
    simpa only [add_zero] using (hf i₀ (Finset.mem_insert_self i₀ t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma abs_integral_le_integral_abs_local {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g : α → ℝ) : |∫ x, g x ∂μ| ≤ ∫ x, |g x| ∂μ :=
  (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm g).trans_eq
    (integral_congr_ae (ae_of_all _ fun x ↦ Real.norm_eq_abs (g x)))

private lemma abs_integral_le_of_abs_le_const {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x, |f x| ≤ C) : |∫ x, f x ∂μ| ≤ C := by
  by_cases hint : Integrable f μ
  · calc |∫ x, f x ∂μ|
        ≤ ∫ x, |f x| ∂μ := abs_integral_le_integral_abs_local μ f
      _ ≤ ∫ _x, C ∂μ := integral_mono hint.norm (integrable_const C) hf
      _ = C := by rw [integral_const, probReal_univ, one_smul]
  · rw [integral_undef hint, abs_zero]
    exact hC

private lemma tendsto_probabilityMeasure_of_lipschitzWith_one_bounded {γ : Type*}
    {F : Filter γ} [F.IsCountablyGenerated]
    {μs : γ → ProbabilityMeasure ℝ} {μ₀ : ProbabilityMeasure ℝ}
    (h : ∀ g : ℝ → ℝ, LipschitzWith 1 g → g 0 = 0 →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ x, |g x| ≤ M) →
        Tendsto (fun i ↦ ∫ x, g x ∂(μs i : Measure ℝ)) F
          (𝓝 (∫ x, g x ∂(μ₀ : Measure ℝ)))) :
    Tendsto μs F (𝓝 μ₀) := by
  rw [MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  let s : ℝ := (L : ℝ) + 1
  have hs_pos : 0 < s := by positivity
  have hs_ge1 : 1 ≤ s := by dsimp only [s]; linarith [NNReal.coe_nonneg L]
  let M : ℝ := max C 0
  have hM_nn : 0 ≤ M := le_max_right C 0
  let g : ℝ → ℝ := fun x ↦ s⁻¹ * (f x - f 0)
  have hg_lip : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have hsub : g x - g y = s⁻¹ * (f x - f y) := by dsimp only [g]; ring
    have hfl : |f x - f y| ≤ (L : ℝ) * dist x y := by
      simpa only [Real.dist_eq] using hL.dist_le_mul x y
    have hcs : s⁻¹ * (L : ℝ) ≤ 1 := by
      rw [inv_mul_le_iff₀ hs_pos, mul_one]; dsimp only [s]; linarith
    rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
    calc s⁻¹ * |f x - f y|
        ≤ s⁻¹ * ((L : ℝ) * dist x y) := mul_le_mul_of_nonneg_left hfl (inv_nonneg.mpr hs_pos.le)
      _ = (s⁻¹ * (L : ℝ)) * dist x y := by ring
      _ ≤ 1 * dist x y := mul_le_mul_of_nonneg_right hcs dist_nonneg
      _ = dist x y := one_mul _
  have hg_bdd : ∀ x, |g x| ≤ M := fun x ↦ by
    dsimp only [g]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
    have hfx : |f x - f 0| ≤ M :=
      (by simpa only [Real.dist_eq] using hC x 0 : |f x - f 0| ≤ C).trans (le_max_left C 0)
    calc s⁻¹ * |f x - f 0| ≤ 1 * M :=
          mul_le_mul (inv_le_one_of_one_le₀ hs_ge1) hfx (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  have hg_tendsto := h g hg_lip (by simp [g]) ⟨M, hM_nn, hg_bdd⟩
  have hf_int_eq : ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      ∫ x, f x ∂ν = s * (∫ x, g x ∂ν) + f 0 := fun ν _ ↦ by
    have hg_int : Integrable g ν :=
      Integrable.of_bound hg_lip.continuous.aestronglyMeasurable M
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hg_bdd x)
    have hf_pt : f = fun x ↦ s * g x + f 0 := by
      ext x; dsimp only [g]; rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul, sub_add_cancel]
    conv_lhs => rw [hf_pt]
    rw [integral_add (hg_int.const_mul s) (integrable_const (f 0)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  simpa only [hf_int_eq _ inferInstance] using (hg_tendsto.const_mul s).add_const (f 0)

private lemma tendstoInDistribution_of_lipschitzWith_one_bounded
    {γ Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {F : Filter γ} [F.IsCountablyGenerated]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : γ → Ω → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) (hZ : AEMeasurable Z μ')
    (h : ∀ g : ℝ → ℝ, LipschitzWith 1 g → g 0 = 0 →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ x, |g x| ≤ M) →
        Tendsto (fun i ↦ ∫ ω, g (X i ω) ∂μ) F
          (𝓝 (∫ x, g x ∂(μ'.map Z)))) :
    TendstoInDistribution X F Z (fun _ ↦ μ) μ' := by
  have hprobX : ∀ i, IsProbabilityMeasure (μ.map (X i)) :=
    fun i ↦ (Measure.isProbabilityMeasure_map_iff (hX i)).mpr ‹_›
  have hprobZ : IsProbabilityMeasure (μ'.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ).mpr ‹_›
  have htend : Tendsto
      (fun i ↦ (μ.map (X i)).toProbabilityMeasure) F
      (𝓝 (μ'.map Z).toProbabilityMeasure) := by
    refine tendsto_probabilityMeasure_of_lipschitzWith_one_bounded fun g hg_lip hg0 hM ↦ ?_
    simpa only [Measure.coe_toProbabilityMeasure,
      fun i ↦ integral_map (hX i) hg_lip.continuous.aestronglyMeasurable] using h g hg_lip hg0 hM
  exact ⟨hX, hZ, htend⟩

private lemma abs_integral_indepFun_sub_const_le
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hind : IndepFun X Y μ)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    {Φ : α × β → ℝ} (hΦ_meas : Measurable Φ)
    {B : ℝ} (hΦ_bdd : ∀ x y, |Φ (x, y)| ≤ B) (c : ℝ) :
    Integrable (fun ω₁ ↦ |(∫ ω₂, Φ (X ω₁, Y ω₂) ∂μ) - c|) μ ∧
      |(∫ ω, Φ (X ω, Y ω) ∂μ) - c| ≤
        ∫ ω₁, |(∫ ω₂, Φ (X ω₁, Y ω₂) ∂μ) - c| ∂μ := by
  let νX : Measure α := μ.map X
  let νY : Measure β := μ.map Y
  have hνX_prob : IsProbabilityMeasure νX := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hνY_prob : IsProbabilityMeasure νY := (Measure.isProbabilityMeasure_map_iff hY).mpr ‹_›
  have hprod_eq : μ.map (fun ω ↦ (X ω, Y ω)) = νX.prod νY :=
    hind.map_prod_eq_prod_map_map hX hY
  let Ψ : α × β → ℝ := fun z ↦ Φ z - c
  have hΨ_meas : Measurable Ψ := hΦ_meas.sub measurable_const
  have hΨ_bdd : ∀ z, ‖Ψ z‖ ≤ B + |c| := fun z ↦ by
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (hΦ_bdd z.1 z.2) le_rfl)
  have hΨ_int_prod : Integrable Ψ (νX.prod νY) :=
    Integrable.of_bound hΨ_meas.aestronglyMeasurable (B + |c|) (ae_of_all _ hΨ_bdd)
  have hΦ_int_μ : Integrable (fun ω ↦ Φ (X ω, Y ω)) μ :=
    Integrable.of_bound (hΦ_meas.comp_aemeasurable (hX.prodMk hY)).aestronglyMeasurable B
      (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hΦ_bdd _ _)
  have hlhs : (∫ ω, Φ (X ω, Y ω) ∂μ) - c = ∫ x, (∫ y, Ψ (x, y) ∂νY) ∂νX := by
    calc (∫ ω, Φ (X ω, Y ω) ∂μ) - c
        = ∫ ω, Ψ (X ω, Y ω) ∂μ := by
          dsimp only [Ψ]
          rw [integral_sub hΦ_int_μ (integrable_const c), integral_const, probReal_univ, one_smul]
      _ = ∫ z, Ψ z ∂(μ.map (fun ω ↦ (X ω, Y ω))) :=
          (integral_map (hX.prodMk hY) hΨ_meas.aestronglyMeasurable).symm
      _ = ∫ z, Ψ z ∂(νX.prod νY) := by rw [hprod_eq]
      _ = ∫ x, (∫ y, Ψ (x, y) ∂νY) ∂νX := integral_prod Ψ hΨ_int_prod
  have hslice : ∀ x, ∫ y, Ψ (x, y) ∂νY = (∫ ω₂, Φ (x, Y ω₂) ∂μ) - c := fun x ↦ by
    have hΦx_meas : Measurable (fun y ↦ Φ (x, y)) :=
      hΦ_meas.comp (measurable_const.prodMk measurable_id)
    have hΨx_meas : Measurable (fun y ↦ Ψ (x, y)) :=
      hΨ_meas.comp (measurable_const.prodMk measurable_id)
    have hΦx_int : Integrable (fun ω₂ ↦ Φ (x, Y ω₂)) μ :=
      Integrable.of_bound (hΦx_meas.comp_aemeasurable hY).aestronglyMeasurable B
        (ae_of_all _ fun ω₂ ↦ by rw [Real.norm_eq_abs]; exact hΦ_bdd x (Y ω₂))
    calc ∫ y, Ψ (x, y) ∂νY
        = ∫ ω₂, Ψ (x, Y ω₂) ∂μ := integral_map hY hΨx_meas.aestronglyMeasurable
      _ = (∫ ω₂, Φ (x, Y ω₂) ∂μ) - c := by
          dsimp only [Ψ]
          rw [integral_sub hΦx_int (integrable_const c), integral_const, probReal_univ, one_smul]
  have hslice_meas : Measurable (fun x ↦ |∫ y, Ψ (x, y) ∂νY|) :=
    continuous_abs.measurable.comp hΨ_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hcond_sm : AEStronglyMeasurable
      (fun ω₁ ↦ |(∫ ω₂, Φ (X ω₁, Y ω₂) ∂μ) - c|) μ := by
    have heq : (fun ω₁ ↦ |(∫ ω₂, Φ (X ω₁, Y ω₂) ∂μ) - c|) =
        fun ω₁ ↦ |∫ y, Ψ (X ω₁, y) ∂νY| := funext fun ω₁ ↦ by rw [hslice]
    rw [heq]
    exact (hslice_meas.comp_aemeasurable hX).aestronglyMeasurable
  have hcond_int : Integrable (fun ω₁ ↦ |(∫ ω₂, Φ (X ω₁, Y ω₂) ∂μ) - c|) μ :=
    Integrable.of_bound hcond_sm (B + |c|) (ae_of_all _ fun ω₁ ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _), ← hslice (X ω₁)]
      calc |∫ y, Ψ (X ω₁, y) ∂νY|
          ≤ ∫ y, |Ψ (X ω₁, y)| ∂νY := abs_integral_le_integral_abs_local νY _
        _ ≤ ∫ _y, (B + |c|) ∂νY := by
            have hΨ1_meas : Measurable (fun y ↦ |Ψ (X ω₁, y)|) :=
              continuous_abs.measurable.comp (hΨ_meas.comp (measurable_const.prodMk measurable_id))
            refine integral_mono
              (Integrable.of_bound hΨ1_meas.aestronglyMeasurable (B + |c|)
                (ae_of_all _ fun y ↦ by
                  rw [Real.norm_of_nonneg (abs_nonneg _), ← Real.norm_eq_abs]
                  exact hΨ_bdd (X ω₁, y)))
              (integrable_const _) fun y ↦ by
                rw [← Real.norm_eq_abs]; exact hΨ_bdd (X ω₁, y)
        _ = B + |c| := by rw [integral_const, probReal_univ, one_smul])
  refine ⟨hcond_int, ?_⟩
  rw [hlhs]
  calc |∫ x, (∫ y, Ψ (x, y) ∂νY) ∂νX|
      ≤ ∫ x, |∫ y, Ψ (x, y) ∂νY| ∂νX := abs_integral_le_integral_abs_local νX _
    _ = ∫ ω₁, |∫ y, Ψ (X ω₁, y) ∂νY| ∂μ :=
        integral_map hX hslice_meas.aestronglyMeasurable
    _ = ∫ ω₁, |(∫ ω₂, Φ (X ω₁, Y ω₂) ∂μ) - c| ∂μ := by simp_rw [hslice]

end Helpers

/-! ### 2. Single-Matrix Case (`p = 1`) via the Central Limit Theorem -/

section SingleMatrixCLT

private lemma tendstoInDistribution_sum_single
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {B : ℕ → ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) μ')
    (hindep : iIndepFun (Function.uncurry B) μ)
    (hiid : ∀ i j, IdentDistrib (B i j) (B 0 0) μ μ)
    (hmean : ∫ ω, B 0 0 ω ∂μ = 0)
    (hvar : ∫ ω, (B 0 0 ω) ^ 2 ∂μ = 1) :
    TendstoInDistribution
      (fun (dims : Fin 2 → ℕ) ω ↦
        ((dims 0 : ℝ) * (dims 1 : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ∑ i : Fin (dims 0), ∑ j : Fin (dims 1), B i.1 j.1 ω)
      Filter.atTop Z (fun _ ↦ μ) μ' := by
  let X : ℕ → Ω → ℝ := fun m ↦ B (Nat.unpair m).1 (Nat.unpair m).2
  have hX0 : X 0 = B 0 0 := by simp [X]
  have hX_indep : iIndepFun X μ :=
    hindep.precomp (g := Nat.unpair) fun m₁ m₂ h ↦ by
      have hp := congrArg (fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2) h
      simpa only [Nat.pair_unpair] using hp
  have hX_iid : ∀ m : ℕ, IdentDistrib (X m) (X 0) μ μ := fun m ↦ by
    rw [hX0]; exact hiid (Nat.unpair m).1 (Nat.unpair m).2
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum hZ
    (by rwa [hX0]) (by rwa [hX0]) hX_indep hX_iid
  have hB_ae : ∀ i j, AEMeasurable (B i j) μ := fun i j ↦ (hiid i j).aemeasurable_fst
  have hmeas_sum : ∀ dims : Fin 2 → ℕ, AEMeasurable
      (fun ω ↦ ((dims 0 : ℝ) * (dims 1 : ℝ)) ^ (-(1 / 2 : ℝ)) *
        ∑ i : Fin (dims 0), ∑ j : Fin (dims 1), B i.1 j.1 ω) μ := fun dims ↦
    (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ hB_ae i.1 j.1).const_mul _
  have hmap_eq : ∀ dims : Fin 2 → ℕ,
      μ.map (fun ω ↦ ((dims 0 : ℝ) * (dims 1 : ℝ)) ^ (-(1 / 2 : ℝ)) *
        ∑ i : Fin (dims 0), ∑ j : Fin (dims 1), B i.1 j.1 ω) =
      μ.map (fun ω ↦ (√((dims 0 * dims 1 : ℕ) : ℝ))⁻¹ *
        ∑ k ∈ Finset.range (dims 0 * dims 1), X k ω) := fun dims ↦ by
    let M : ℕ := dims 0 * dims 1
    have hscale : ((dims 0 : ℝ) * (dims 1 : ℝ)) ^ (-(1 / 2 : ℝ)) = (√(M : ℝ))⁻¹ := by
      have hcast : (dims 0 : ℝ) * (dims 1 : ℝ) = (M : ℝ) := (Nat.cast_mul _ _).symm
      rw [hcast, Real.rpow_neg (Nat.cast_nonneg M), Real.sqrt_eq_rpow]
    let Y_prod : Fin (dims 0) × Fin (dims 1) → Ω → ℝ := fun q ↦ B q.1.1 q.2.1
    have hY_indep : iIndepFun Y_prod μ :=
      hindep.precomp (g := fun q : Fin (dims 0) × Fin (dims 1) ↦ (q.1.1, q.2.1))
        fun q₁ q₂ h ↦ by
          rcases q₁ with ⟨i₁, j₁⟩; rcases q₂ with ⟨i₂, j₂⟩
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    have hsum_prod : (fun ω ↦ ((dims 0 : ℝ) * (dims 1 : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ∑ i : Fin (dims 0), ∑ j : Fin (dims 1), B i.1 j.1 ω) =
        fun ω ↦ (√(M : ℝ))⁻¹ * ∑ q : Fin (dims 0) × Fin (dims 1), Y_prod q ω := by
      ext ω; rw [hscale, ← Fintype.sum_prod_type']
    rw [hsum_prod]
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [ProbabilityTheory.charFun_inv_sqrt_mul_sum hX_indep hX_iid, hX0,
      charFun_map_mul_comp,
      hY_indep.charFun_map_fun_sum_eq_prod
        (fun q ↦ hB_ae q.1.1 q.2.1 : ∀ q, AEMeasurable (Y_prod q) μ)]
    · simp [M, fun i j ↦ (hiid i j).map_eq]
    · exact Finset.aemeasurable_fun_sum Finset.univ fun q _ ↦ hB_ae q.1.1 q.2.1
  have htend_mul : Tendsto (fun dims : Fin 2 → ℕ ↦ dims 0 * dims 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦
      ⟨fun _ ↦ max N 1, fun dims hdims ↦ by
        have h0 : N ≤ dims 0 := (le_max_left N 1).trans (hdims 0)
        have h1 : 1 ≤ dims 1 := (le_max_right N 1).trans (hdims 1)
        exact (Nat.mul_one N).symm.trans_le (Nat.mul_le_mul h0 h1)⟩
  refine ⟨hmeas_sum, hZ.aemeasurable, ?_⟩
  exact (hclt.tendsto.comp htend_mul).congr fun dims ↦ Subtype.ext (hmap_eq dims).symm

end SingleMatrixCLT

/-! ### 3. Multi-Factor Case (`p ≥ 2`) via Conditional Stein Approximation and Slutsky -/

section MultiFactorCLT

private lemma tendstoInMeasure_colSum_sq_div
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p' : ℕ} (hp' : 1 ≤ p') {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β ≤ 2)
    {A : Fin (p' + 1) → ℕ → ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun q : Fin (p' + 1) × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ)
    (hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ)
    (hmean : ∀ r, ∫ ω, A r 0 0 ω ∂μ = 0)
    (hvar : ∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1)
    (hmom : ∀ r, MemLp (A r 0 0) (ENNReal.ofReal (2 * β)) μ) :
    TendstoInMeasure μ
      (fun (dims : Fin (p' + 2) → ℕ) ω ↦
        (∑ j : Fin (dims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩),
          (∑ i : Fin (dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩),
            randomMatrixProd (prefixArray A) (prefixDims dims) ω i j) ^ 2) /
        ∏ s : Fin (p' + 1), (prefixDims dims s : ℝ))
      Filter.atTop (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨C_sq, _, hC_sq⟩ := exists_const_colSum_sq_concentration_randomMatrixProd hp'
    hβ₁.le hβ₂
  have hβ_pos : 0 < β := by linarith
  have hγ_pos : 0 < β - 1 := sub_pos.mpr hβ₁
  let A' := prefixArray A
  have hindep' := iIndepFun_init_of_succ hindep
  let prodM : ℝ := ∏ r : Fin p', ∫ ω, |A' r 0 0 ω| ^ (2 * β) ∂μ
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hεβ_pos : 0 < ε ^ β := Real.rpow_pos_of_pos hε β
  have hsum_tendsto : Tendsto
      (fun dims : Fin (p' + 2) → ℕ ↦
        (C_sq * prodM / ε ^ β) *
          ∑ r : Fin p', (dims ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ r.2)⟩ : ℝ) ^ (1 - β))
      atTop (𝓝 0) := by
    have hterm : ∀ r : Fin p', Tendsto
        (fun dims : Fin (p' + 2) → ℕ ↦
          (dims ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ r.2)⟩ : ℝ) ^ (1 - β))
        atTop (𝓝 0) := fun r ↦ by
      simpa only [show -(β - 1) = 1 - β by ring] using
        tendsto_rpow_neg_eval_atTop (k := p' + 2)
          ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ r.2)⟩ hγ_pos
    simpa only [mul_zero] using
      (tendsto_sum_zero fun r _ ↦ hterm r).const_mul (C_sq * prodM / ε ^ β)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_tendsto
  filter_upwards [eventually_forall_ge_atTop (k := p' + 2) 1] with dims hdims
  let dims' := prefixDims dims
  let P' := randomMatrixProd A' dims'
  let d_prod' : ℝ := ∏ s : Fin (p' + 1), (dims' s : ℝ)
  have hd_pos : 0 < d_prod' :=
    Finset.prod_pos fun s _ ↦ Nat.cast_pos.mpr (hdims ⟨s.1, Nat.lt_succ_of_lt s.2⟩)
  let S' : Ω → ℝ := fun ω ↦
    ∑ j : Fin (dims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩),
      (∑ i : Fin (dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩), P' ω i j) ^ 2
  have hS'_Lp : MemLp (fun ω ↦ S' ω - d_prod') (ENNReal.ofReal β) μ := by
    have hsum_Lp : MemLp S' (ENNReal.ofReal β) μ :=
      memLp_finsetSum Finset.univ fun j _ ↦ by
        have hcol := memLp_colSum_randomMatrixProd hp' (by linarith) A' dims' hindep'
          (fun r a b ↦ hiid _ a b) (fun r ↦ hmean _) (fun r ↦ hmom _) j
        have hsq := (memLp_rpow_of_memLp_abs two_pos (by linarith) hcol).ae_eq
          (ae_of_all _ fun ω ↦ by
            change |∑ i, P' ω i j| ^ (2 : ℝ) = (∑ i, P' ω i j) ^ 2
            rw [Real.rpow_two, sq_abs])
        rwa [show (2 * β) / 2 = β by ring] at hsq
    exact hsum_Lp.sub (memLp_const d_prod')
  have hint_S' : Integrable (fun ω ↦ |S' ω - d_prod'| ^ β) μ :=
    integrable_abs_rpow_of_memLp hβ_pos hS'_Lp
  have hset : {ω : Ω | ε ≤ ‖S' ω / d_prod' - 1‖} =
      {ω : Ω | (ε * d_prod') ^ β ≤ |S' ω - d_prod'| ^ β} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs]
    have hdiv : S' ω / d_prod' - 1 = (S' ω - d_prod') / d_prod' := by field_simp [hd_pos.ne']
    rw [hdiv, abs_div, abs_of_pos hd_pos, le_div_iff₀ hd_pos,
      Real.rpow_le_rpow_iff (mul_nonneg hε.le hd_pos.le) (abs_nonneg _) hβ_pos]
  have hmarkov : (ε * d_prod') ^ β * μ.real {ω | (ε * d_prod') ^ β ≤ |S' ω - d_prod'| ^ β} ≤
      ∫ ω, |S' ω - d_prod'| ^ β ∂μ :=
    mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) β) hint_S' _
  have hconc := hC_sq A' dims' (fun s ↦ hdims _) hindep' (fun r a b ↦ hiid _ a b)
    (fun r ↦ hmean _) (fun r ↦ hvar _) (fun r ↦ hmom _)
  have hed_pos : 0 < (ε * d_prod') ^ β := Real.rpow_pos_of_pos (mul_pos hε hd_pos) β
  rw [hset]
  refine ((le_div_iff₀' hed_pos).mpr (hmarkov.trans hconc)).trans_eq ?_
  rw [Real.mul_rpow hε.le hd_pos.le]
  have hdβ_ne : d_prod' ^ β ≠ 0 := (Real.rpow_pos_of_pos hd_pos β).ne'
  set S_dims : ℝ :=
    ∑ r : Fin p', (dims ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ r.2)⟩ : ℝ) ^ (1 - β)
  change (C_sq * d_prod' ^ β * S_dims) * prodM / (ε ^ β * d_prod' ^ β) =
    (C_sq * prodM / ε ^ β) * S_dims
  field_simp [hεβ_pos.ne', hdβ_ne]

private def selfNormDet {m₀ d n_last : ℕ}
    (M : Matrix (Fin m₀) (Fin d) ℝ) (b : Matrix (Fin d) (Fin n_last) ℝ) : ℝ :=
  let S := ∑ j : Fin d, (∑ i : Fin m₀, M i j) ^ 2
  if 0 < S ∧ 1 ≤ n_last then
    ((n_last : ℝ) * S) ^ (-(1 / 2 : ℝ)) *
      ∑ j : Fin d, ∑ k : Fin n_last, (∑ i : Fin m₀, M i j) * b j k
  else 0

private lemma measurable_selfNormDet (m₀ d n_last : ℕ) :
    Measurable (fun p : Matrix (Fin m₀) (Fin d) ℝ × Matrix (Fin d) (Fin n_last) ℝ ↦
      selfNormDet p.1 p.2) := by
  by_cases hn : 1 ≤ n_last
  · have heq : (fun p : Matrix (Fin m₀) (Fin d) ℝ × Matrix (Fin d) (Fin n_last) ℝ ↦
          selfNormDet p.1 p.2) =
        fun p ↦
          if 0 < ∑ j : Fin d, (∑ i : Fin m₀, p.1 i j) ^ 2 then
            ((n_last : ℝ) * ∑ j : Fin d, (∑ i : Fin m₀, p.1 i j) ^ 2) ^ (-(1 / 2 : ℝ)) *
              ∑ j : Fin d, ∑ k : Fin n_last, (∑ i : Fin m₀, p.1 i j) * p.2 j k
          else 0 := by
      ext ⟨M, b⟩; simp [selfNormDet, hn]
    rw [heq]
    have hcol : ∀ j : Fin d,
        Measurable (fun p : Matrix (Fin m₀) (Fin d) ℝ × Matrix (Fin d) (Fin n_last) ℝ ↦
          ∑ i : Fin m₀, p.1 i j) :=
      fun _ ↦ Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_fst.eval_matrix
    have hS : Measurable (fun p : Matrix (Fin m₀) (Fin d) ℝ × Matrix (Fin d) (Fin n_last) ℝ ↦
        ∑ j : Fin d, (∑ i : Fin m₀, p.1 i j) ^ 2) :=
      Finset.measurable_sum Finset.univ fun j _ ↦ (hcol j).pow_const 2
    refine Measurable.ite (measurableSet_lt measurable_const hS) ?_ measurable_const
    exact ((hS.const_mul (n_last : ℝ)).pow_const (-(1 / 2 : ℝ))).mul
      (Finset.measurable_sum Finset.univ fun j _ ↦
        Finset.measurable_sum Finset.univ fun _ _ ↦
          (hcol j).mul measurable_snd.eval_matrix)
  · have heq : (fun p : Matrix (Fin m₀) (Fin d) ℝ × Matrix (Fin d) (Fin n_last) ℝ ↦
          selfNormDet p.1 p.2) = fun _ ↦ 0 := by
      ext ⟨M, b⟩; simp [selfNormDet, hn]
    rw [heq]
    exact measurable_const

private lemma aemeasurable_comp₂
    {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure Ω}
    {g : α → β → γ} (hg : Measurable (fun p : α × β ↦ g p.1 p.2))
    {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    AEMeasurable (fun ω ↦ g (X ω) (Y ω)) μ :=
  hg.comp_aemeasurable' (hX.prodMk hY)

private lemma aemeasurable_selfNormDet_comp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m₀ d n_last : ℕ}
    {P' : Ω → Matrix (Fin m₀) (Fin d) ℝ} {B' : Ω → Matrix (Fin d) (Fin n_last) ℝ}
    (hP' : AEMeasurable P' μ) (hB' : AEMeasurable B' μ) :
    AEMeasurable (fun ω ↦ selfNormDet (P' ω) (B' ω)) μ :=
  aemeasurable_comp₂ (measurable_selfNormDet m₀ d n_last) hP' hB'

private lemma abs_integral_selfNormDet_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m₀ d n_last : ℕ} (hn_last : 1 ≤ n_last)
    {β d_prod' M_g : ℝ} (hβ₁ : 1 ≤ β) (hβ₂ : β ≤ 3 / 2)
    (hd_pos : 0 < d_prod') (hMg_nn : 0 ≤ M_g)
    {g : ℝ → ℝ} (hg_lip : LipschitzWith 1 g) (hg_bdd : ∀ x, |g x| ≤ M_g)
    {B : ℕ → ℕ → Ω → ℝ}
    (hB_indep : iIndepFun (fun u : Fin d × Fin n_last ↦ B u.1.1 u.2.1) μ)
    (hiid : ∀ i j, IdentDistrib (B i j) (B 0 0) μ μ)
    (hmean : ∫ ω, B 0 0 ω ∂μ = 0)
    (hvar : ∫ ω, (B 0 0 ω) ^ 2 ∂μ = 1)
    (hmom : MemLp (B 0 0) (ENNReal.ofReal (2 * β)) μ)
    (M : Matrix (Fin m₀) (Fin d) ℝ) :
    let b_mat : Ω → Matrix (Fin d) (Fin n_last) ℝ :=
      fun ω ↦ Matrix.of fun j k ↦ B j.1 k.1 ω
    let R_M : ℝ := ∑ j : Fin d, |∑ i : Fin m₀, M i j| ^ (2 * β)
    let M_last : ℝ := ∫ ω, |B 0 0 ω| ^ (2 * β) ∂μ
    |(∫ ω, g (selfNormDet M (b_mat ω)) ∂μ) - ∫ z, g z ∂gaussianReal 0 1| ≤
      ({M' : Matrix (Fin m₀) (Fin d) ℝ |
          (∑ j : Fin d, (∑ i : Fin m₀, M' i j) ^ 2) < d_prod' / 2}.indicator
        (fun _ ↦ 2 * M_g) M) +
      (4 * 2 ^ β * (n_last : ℝ) ^ (1 - β) * d_prod' ^ (-β) * M_last) * R_M := by
  intro b_mat R_M M_last
  let S_M : ℝ := ∑ j : Fin d, (∑ i : Fin m₀, M i j) ^ 2
  have hn_pos : (0 : ℝ) < n_last := Nat.cast_pos.mpr hn_last
  have hM_last_nn : 0 ≤ M_last := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hKR_nn : 0 ≤ (4 * 2 ^ β * (n_last : ℝ) ^ (1 - β) * d_prod' ^ (-β) * M_last) * R_M :=
    mul_nonneg (mul_nonneg (by positivity) hM_last_nn)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  by_cases hlt : S_M < d_prod' / 2
  · rw [Set.indicator_of_mem hlt]
    have hint1 : |∫ ω, g (selfNormDet M (b_mat ω)) ∂μ| ≤ M_g :=
      abs_integral_le_of_abs_le_const μ hMg_nn fun _ ↦ hg_bdd _
    have hint2 : |∫ z, g z ∂gaussianReal 0 1| ≤ M_g :=
      abs_integral_le_of_abs_le_const _ hMg_nn hg_bdd
    have h2 : |(∫ ω, g (selfNormDet M (b_mat ω)) ∂μ) - ∫ z, g z ∂gaussianReal 0 1| ≤ 2 * M_g :=
      (abs_sub _ _).trans (by linarith)
    linarith
  · rw [Set.indicator_of_notMem hlt, zero_add]
    push Not at hlt
    have hSM_pos : 0 < S_M := lt_of_lt_of_le (half_pos hd_pos) hlt
    let a_wt : Fin d × Fin n_last → ℝ := fun u ↦ ∑ i : Fin m₀, M i u.1
    have ha_sq : (∑ u : Fin d × Fin n_last, (a_wt u) ^ 2) = (n_last : ℝ) * S_M := by
      rw [Fintype.sum_prod_type]
      simp only [a_wt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    have ha_rpow : (∑ u : Fin d × Fin n_last, |a_wt u| ^ (2 * β)) = (n_last : ℝ) * R_M := by
      rw [Fintype.sum_prod_type]
      simp only [a_wt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    have ha_pos : 0 < ∑ u : Fin d × Fin n_last, (a_wt u) ^ 2 := by
      rw [ha_sq]; exact mul_pos hn_pos hSM_pos
    have hfun_eq : (fun ω ↦ g (selfNormDet M (b_mat ω))) = fun ω ↦
        g ((∑ u : Fin d × Fin n_last, (a_wt u) ^ 2) ^ (-(1 / 2 : ℝ)) *
          ∑ u : Fin d × Fin n_last, a_wt u * B u.1.1 u.2.1 ω) := by
      ext ω
      dsimp only [selfNormDet, a_wt, b_mat]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hSM_pos, hn_last⟩ h, ha_sq, Fintype.sum_prod_type]
      rfl
    rw [hfun_eq]
    simp_rw [ha_sq]
    have hstein := abs_integral_lipschitz_weighted_sum_sub_gaussianReal_le hβ₁ hβ₂
      hB_indep
      (fun u ↦ (hiid u.1.1 u.2.1).integral_eq.trans hmean)
      (fun u ↦ (hiid u.1.1 u.2.1).sq.integral_eq.trans hvar)
      (fun u ↦ (hiid u.1.1 u.2.1).symm.memLp_snd hmom)
      ha_pos hg_lip
    have hmom_u : ∀ u : Fin d × Fin n_last, ∫ ω, |B u.1.1 u.2.1 ω| ^ (2 * β) ∂μ = M_last :=
      fun u ↦ identDistrib_integral_abs_rpow (hiid u.1.1 u.2.1) (2 * β)
    simp_rw [hmom_u, ← Finset.sum_mul, ha_sq, ha_rpow] at hstein
    refine hstein.trans ?_
    have hnS_ge : (n_last : ℝ) * (d_prod' / 2) ≤ (n_last : ℝ) * S_M :=
      mul_le_mul_of_nonneg_left hlt hn_pos.le
    have hrpow_le : ((n_last : ℝ) * S_M) ^ (-β) ≤
        (n_last : ℝ) ^ (-β) * (2 ^ β * d_prod' ^ (-β)) := by
      have hpos_half : 0 < (n_last : ℝ) * (d_prod' / 2) := mul_pos hn_pos (half_pos hd_pos)
      have h1 : ((n_last : ℝ) * S_M) ^ (-β) ≤ ((n_last : ℝ) * (d_prod' / 2)) ^ (-β) := by
        rw [Real.rpow_neg (mul_nonneg hn_pos.le hSM_pos.le), Real.rpow_neg hpos_half.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hpos_half β)
          (Real.rpow_le_rpow hpos_half.le hnS_ge (by linarith))
      refine h1.trans_eq ?_
      rw [Real.mul_rpow hn_pos.le (half_pos hd_pos).le, div_eq_mul_inv,
        Real.mul_rpow hd_pos.le (by norm_num), Real.inv_rpow (by norm_num),
        Real.rpow_neg zero_le_two, inv_inv]
      ring
    have hn_exp : (n_last : ℝ) ^ (-β) * (n_last : ℝ) = (n_last : ℝ) ^ (1 - β) := by
      rw [← Real.rpow_add_one hn_pos.ne']; congr 1; ring
    have hRM_nn : 0 ≤ R_M := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    calc 4 * ((n_last : ℝ) * S_M) ^ (-β) * (((n_last : ℝ) * R_M) * M_last)
        ≤ 4 * ((n_last : ℝ) ^ (-β) * (2 ^ β * d_prod' ^ (-β))) *
            (((n_last : ℝ) * R_M) * M_last) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrpow_le (by norm_num))
            (mul_nonneg (mul_nonneg hn_pos.le hRM_nn) hM_last_nn)
      _ = (4 * 2 ^ β * ((n_last : ℝ) ^ (-β) * (n_last : ℝ)) * d_prod' ^ (-β) * M_last) *
            R_M := by ring
      _ = (4 * 2 ^ β * (n_last : ℝ) ^ (1 - β) * d_prod' ^ (-β) * M_last) * R_M := by
          rw [hn_exp]

private lemma abs_integral_selfNormDet_indep_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m₀ d n_last : ℕ} (hn_last1 : 1 ≤ n_last)
    {β d_prod' M_g : ℝ} (hβ₁ : 1 ≤ β) (hβ₂ : β ≤ 3 / 2)
    (hd_prod'_pos : 0 < d_prod') (hMg_nn : 0 ≤ M_g)
    {g : ℝ → ℝ} (hg_lip : LipschitzWith 1 g) (hg_bdd : ∀ x, |g x| ≤ M_g)
    {P' : Ω → Matrix (Fin m₀) (Fin d) ℝ}
    {B : ℕ → ℕ → Ω → ℝ}
    (hP'_ae : AEMeasurable P' μ)
    (hind_split :
      IndepFun P' (fun ω ↦ Matrix.of fun (j : Fin d) (k : Fin n_last) ↦ B j.1 k.1 ω) μ)
    (hB_indep : iIndepFun (fun u : Fin d × Fin n_last ↦ B u.1.1 u.2.1) μ)
    (hiid : ∀ i j, IdentDistrib (B i j) (B 0 0) μ μ)
    (hmean : ∫ ω, B 0 0 ω ∂μ = 0)
    (hvar : ∫ ω, (B 0 0 ω) ^ 2 ∂μ = 1)
    (hmom : MemLp (B 0 0) (ENNReal.ofReal (2 * β)) μ)
    (hR_int : Integrable (fun ω₁ ↦ ∑ j : Fin d, |∑ i : Fin m₀, P' ω₁ i j| ^ (2 * β)) μ) :
    |(∫ ω, g (selfNormDet (P' ω)
          (Matrix.of fun (j : Fin d) (k : Fin n_last) ↦ B j.1 k.1 ω)) ∂μ) -
        ∫ z, g z ∂gaussianReal 0 1| ≤
      2 * M_g * μ.real {ω | (∑ j : Fin d, (∑ i : Fin m₀, P' ω i j) ^ 2) < d_prod' / 2} +
      (4 * 2 ^ β * (n_last : ℝ) ^ (1 - β) * d_prod' ^ (-β) *
          ∫ ω, |B 0 0 ω| ^ (2 * β) ∂μ) *
        ∫ ω₁, (∑ j : Fin d, |∑ i : Fin m₀, P' ω₁ i j| ^ (2 * β)) ∂μ := by
  have hB_ae : AEMeasurable (fun ω ↦ Matrix.of fun (j : Fin d) (k : Fin n_last) ↦ B j.1 k.1 ω) μ :=
    aemeasurable_matrix_of fun i j ↦ (hiid i j).aemeasurable_fst
  let Φ : Matrix (Fin m₀) (Fin d) ℝ × Matrix (Fin d) (Fin n_last) ℝ → ℝ :=
    fun z ↦ g (selfNormDet z.1 z.2)
  have hΦ_meas : Measurable Φ :=
    hg_lip.continuous.measurable.comp (measurable_selfNormDet m₀ d n_last)
  let c_g : ℝ := ∫ z, g z ∂gaussianReal 0 1
  obtain ⟨hlhs_int, hfub⟩ := abs_integral_indepFun_sub_const_le hind_split hP'_ae hB_ae hΦ_meas
    (fun _ _ ↦ hg_bdd _) c_g
  let M_last : ℝ := ∫ ω, |B 0 0 ω| ^ (2 * β) ∂μ
  let K_stein : ℝ := 4 * 2 ^ β * (n_last : ℝ) ^ (1 - β) * d_prod' ^ (-β) * M_last
  let badSet : Set (Matrix (Fin m₀) (Fin d) ℝ) :=
    {M | (∑ j : Fin d, (∑ i : Fin m₀, M i j) ^ 2) < d_prod' / 2}
  have hbad_meas_mat : MeasurableSet badSet :=
    measurableSet_lt
      (Finset.measurable_sum Finset.univ fun _ _ ↦
        (Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_id.eval_matrix).pow_const 2)
      measurable_const
  have hind_int : Integrable (fun ω₁ ↦ badSet.indicator (fun _ ↦ 2 * M_g) (P' ω₁)) μ :=
    Integrable.of_bound
      ((measurable_const.indicator hbad_meas_mat).comp_aemeasurable hP'_ae).aestronglyMeasurable
      (2 * M_g) (ae_of_all _ fun ω₁ ↦ by
        by_cases hω : P' ω₁ ∈ badSet
        · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (by positivity)]
        · rw [Set.indicator_of_notMem hω, norm_zero]; positivity)
  have hsum_int : Integrable (fun ω₁ ↦
      badSet.indicator (fun _ ↦ 2 * M_g) (P' ω₁) +
        K_stein * ∑ j : Fin d, |∑ i : Fin m₀, P' ω₁ i j| ^ (2 * β)) μ :=
    hind_int.add (hR_int.const_mul K_stein)
  have hint_mono := integral_mono hlhs_int hsum_int
    fun ω₁ ↦ abs_integral_selfNormDet_sub_le hn_last1 hβ₁ hβ₂ hd_prod'_pos hMg_nn
      hg_lip hg_bdd hB_indep hiid hmean hvar hmom (P' ω₁)
  rw [integral_add hind_int (hR_int.const_mul K_stein), integral_const_mul] at hint_mono
  have hind_eval : ∫ ω₁, badSet.indicator (fun _ ↦ 2 * M_g) (P' ω₁) ∂μ =
      2 * M_g * μ.real (P' ⁻¹' badSet) := by
    have heq : (fun ω₁ ↦ badSet.indicator (fun _ ↦ 2 * M_g) (P' ω₁)) =
        (P' ⁻¹' badSet).indicator (fun _ ↦ 2 * M_g) := rfl
    have hnm : NullMeasurableSet (P' ⁻¹' badSet) μ := hP'_ae.nullMeasurable hbad_meas_mat
    rw [heq, integral_indicator₀ hnm, integral_const,
      measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]
  rw [hind_eval] at hint_mono
  exact hfub.trans hint_mono

private lemma tendstoInDistribution_selfNorm_multi
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {p' : ℕ} (hp' : 1 ≤ p') {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β ≤ 3 / 2)
    {A : Fin (p' + 1) → ℕ → ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) μ')
    (hindep : iIndepFun (fun q : Fin (p' + 1) × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ)
    (hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ)
    (hmean : ∀ r, ∫ ω, A r 0 0 ω ∂μ = 0)
    (hvar : ∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1)
    (hmom : ∀ r, MemLp (A r 0 0) (ENNReal.ofReal (2 * β)) μ)
    (hbad : Tendsto (fun (dims : Fin (p' + 2) → ℕ) ↦
      μ.real {ω |
        (∑ j : Fin (dims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩),
          (∑ i : Fin (dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩),
            randomMatrixProd (prefixArray A) (prefixDims dims) ω i j) ^ 2) <
        (∏ s : Fin (p' + 1), (prefixDims dims s : ℝ)) / 2}) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (dims : Fin (p' + 2) → ℕ) ω ↦
        selfNormDet (randomMatrixProd (prefixArray A) (prefixDims dims) ω)
          (lastSliceMat A dims ω))
      Filter.atTop Z (fun _ ↦ μ) μ' := by
  obtain ⟨C_col, _, hC_col⟩ := exists_const_colSum_rpow_randomMatrixProd hp' hβ₁.le
  have h2β0 : 0 < 2 * β := by linarith
  have hγ_pos : 0 < β - 1 := sub_pos.mpr hβ₁
  have hA_ae : ∀ r a b, AEMeasurable (A r a b) μ :=
    fun r a b ↦ (hiid r a b).aemeasurable_fst
  let A' := prefixArray A
  let r_last : Fin (p' + 1) := ⟨p', Nat.lt_succ_self p'⟩
  have hindep' := iIndepFun_init_of_succ hindep
  let prodM : ℝ := ∏ r : Fin p', ∫ ω, |A' r 0 0 ω| ^ (2 * β) ∂μ
  let M_last : ℝ := ∫ ω, |A r_last 0 0 ω| ^ (2 * β) ∂μ
  have hM_last_nn : 0 ≤ M_last := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  let W : (Fin (p' + 2) → ℕ) → Ω → ℝ := fun dims ω ↦
    selfNormDet (randomMatrixProd A' (prefixDims dims) ω) (lastSliceMat A dims ω)
  have hW_ae : ∀ dims, AEMeasurable (W dims) μ := fun dims ↦
    aemeasurable_selfNormDet_comp
      (aemeasurable_randomMatrixProd (prefixDims dims) fun _ a b ↦ hA_ae _ a b)
      (aemeasurable_matrix_of (hA_ae r_last))
  refine tendstoInDistribution_of_lipschitzWith_one_bounded hW_ae hZ.aemeasurable ?_
  rintro g hg_lip _ ⟨M_g, hMg_nn, hg_bdd⟩
  rw [hZ.map_eq, tendsto_iff_norm_sub_tendsto_zero]
  have hrhs_tendsto : Tendsto
      (fun dims : Fin (p' + 2) → ℕ ↦
        2 * M_g * μ.real {ω |
          (∑ j : Fin (dims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩),
            (∑ i : Fin (dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩),
              randomMatrixProd A' (prefixDims dims) ω i j) ^ 2) <
          (∏ s : Fin (p' + 1), (prefixDims dims s : ℝ)) / 2} +
        (4 * 2 ^ β * C_col * prodM * M_last) *
          (dims ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩ : ℝ) ^ (1 - β) *
          (dims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩ : ℝ) ^ (1 - β))
      atTop (𝓝 0) := by
    have ht1 : Tendsto
        (fun dims : Fin (p' + 2) → ℕ ↦
          (dims ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩ : ℝ) ^ (1 - β)) atTop (𝓝 0) := by
      simpa only [show -(β - 1) = 1 - β by ring] using
        tendsto_rpow_neg_eval_atTop (k := p' + 2) ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩ hγ_pos
    have ht2 : Tendsto
        (fun dims : Fin (p' + 2) → ℕ ↦
          (dims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩ : ℝ) ^ (1 - β)) atTop (𝓝 0) := by
      simpa only [show -(β - 1) = 1 - β by ring] using
        tendsto_rpow_neg_eval_atTop (k := p' + 2)
          ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩ hγ_pos
    simpa only [mul_zero, add_zero] using
      (hbad.const_mul (2 * M_g)).add ((ht1.const_mul _).mul ht2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs_tendsto
  filter_upwards [eventually_forall_ge_atTop (k := p' + 2) 1] with dims hdims
  let dims' := prefixDims dims
  let m₀ : ℕ := dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩
  let d : ℕ := dims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩
  let n_last : ℕ := dims ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩
  have hn_last1 : 1 ≤ n_last := hdims ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩
  have hd_pos : (0 : ℝ) < d :=
    Nat.cast_pos.mpr (hdims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩)
  let d_prod' : ℝ := ∏ s : Fin (p' + 1), (dims' s : ℝ)
  have hd_prod'_pos : 0 < d_prod' :=
    Finset.prod_pos fun s _ ↦ Nat.cast_pos.mpr (hdims ⟨s.1, Nat.lt_succ_of_lt s.2⟩)
  have hP'_ae : AEMeasurable (randomMatrixProd A' dims') μ :=
    aemeasurable_randomMatrixProd dims' fun _ a b ↦ hA_ae _ a b
  have hind_split := indepFun_randomMatrixProd_init_last dims hindep hA_ae
  have hB_prod_indep := iIndepFun_slice_uncurry (d := d) (m_last := n_last) hindep r_last
  have hR_int : Integrable
      (fun ω₁ ↦ ∑ j : Fin d, |∑ i : Fin m₀, randomMatrixProd A' dims' ω₁ i j| ^ (2 * β)) μ :=
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_abs_rpow_of_memLp h2β0
        (memLp_colSum_randomMatrixProd hp' (by linarith) A' dims' hindep'
          (fun r a b ↦ hiid _ a b) (fun r ↦ hmean _) (fun r ↦ hmom _) j)
  rw [Real.norm_eq_abs]
  have hstep := abs_integral_selfNormDet_indep_le hn_last1 hβ₁.le hβ₂ hd_prod'_pos hMg_nn
    hg_lip hg_bdd hP'_ae hind_split hB_prod_indep
    (hiid r_last) (hmean r_last) (hvar r_last) (hmom r_last) hR_int
  let K_stein : ℝ := 4 * 2 ^ β * (n_last : ℝ) ^ (1 - β) * d_prod' ^ (-β) * M_last
  have hK_nn : 0 ≤ K_stein := mul_nonneg (by positivity) hM_last_nn
  have hR_bound :
      ∫ ω₁, (∑ j : Fin d, |∑ i : Fin m₀, randomMatrixProd A' dims' ω₁ i j| ^ (2 * β)) ∂μ ≤
        C_col * (d : ℝ) * (∏ r : Fin p', (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)) ^ β *
          prodM := by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_abs_rpow_of_memLp h2β0
        (memLp_colSum_randomMatrixProd hp' (by linarith) A' dims' hindep'
          (fun r a b ↦ hiid _ a b) (fun r ↦ hmean _) (fun r ↦ hmom _) j)]
    calc ∑ j : Fin d, ∫ ω₁, |∑ i : Fin m₀, randomMatrixProd A' dims' ω₁ i j| ^ (2 * β) ∂μ
        ≤ (Finset.univ : Finset (Fin d)).card •
            (C_col * (∏ r : Fin p', (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)) ^ β * prodM) :=
          Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ ↦
            hC_col A' dims' (fun s ↦ hdims _) hindep' (fun r a b ↦ hiid _ a b)
              (fun r ↦ hmean _) (fun r ↦ hmom _) j
      _ = C_col * (d : ℝ) * (∏ r : Fin p', (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)) ^ β *
            prodM := by simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  let P_init : ℝ := ∏ r : Fin p', (dims' ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ)
  have hP_pos : 0 < P_init := Finset.prod_pos fun r _ ↦
    Nat.cast_pos.mpr (hdims ⟨r.1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt r.2)⟩)
  have hd_rpow : d_prod' ^ (-β) = P_init ^ (-β) * (d : ℝ) ^ (-β) := by
    have hsplit : d_prod' = P_init * (d : ℝ) := by
      dsimp only [d_prod', dims', P_init, d]; rw [Fin.prod_univ_castSucc]; rfl
    rw [hsplit, Real.mul_rpow hP_pos.le hd_pos.le]
  have hP_cancel : P_init ^ (-β) * P_init ^ β = 1 := by
    rw [← Real.rpow_add hP_pos, neg_add_cancel, Real.rpow_zero]
  have hd_exp : (d : ℝ) ^ (-β) * (d : ℝ) = (d : ℝ) ^ (1 - β) := by
    rw [← Real.rpow_add_one hd_pos.ne']; congr 1; ring
  have hKR_eval : K_stein * (C_col * (d : ℝ) * P_init ^ β * prodM) =
      (4 * 2 ^ β * C_col * prodM * M_last) *
        (n_last : ℝ) ^ (1 - β) * (d : ℝ) ^ (1 - β) := by
    dsimp only [K_stein]
    rw [hd_rpow]
    calc 4 * 2 ^ β * (n_last : ℝ) ^ (1 - β) * (P_init ^ (-β) * (d : ℝ) ^ (-β)) * M_last *
          (C_col * (d : ℝ) * P_init ^ β * prodM)
        = (4 * 2 ^ β * C_col * prodM * M_last) * (n_last : ℝ) ^ (1 - β) *
            (P_init ^ (-β) * P_init ^ β) * ((d : ℝ) ^ (-β) * (d : ℝ)) := by ring
      _ = (4 * 2 ^ β * C_col * prodM * M_last) *
            (n_last : ℝ) ^ (1 - β) * (d : ℝ) ^ (1 - β) := by rw [hP_cancel, hd_exp, mul_one]
  refine hstep.trans ?_
  refine add_le_add le_rfl ?_
  exact (mul_le_mul_of_nonneg_left hR_bound hK_nn).trans_eq hKR_eval

end MultiFactorCLT

/-! ### 4. Main Theorems on Normalized Entry Sums and All-Ones Sandwiched Operator Norms -/

section MainTheorems

/-- **Central Limit Theorem for Total Entry Sums of Random Matrix Products**:
for `p ≥ 1`, `α > 1`, and independent families `A` of i.i.d. centered unit-variance random
variables with finite moment of order `2 * α`, the normalized entry sum
`(∏ q, dims q) ^ (-1 / 2) * ∑ i, ∑ j, randomMatrixProd A dims ω i j` converges in distribution
along `Filter.atTop` to a standard Gaussian random variable `Z`. -/
theorem tendstoInDistribution_sum_randomMatrixProd
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα : 1 < α)
    {A : Fin p → ℕ → ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) μ')
    (hindep : iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ)
    (hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ)
    (hmean : ∀ r, ∫ ω, A r 0 0 ω ∂μ = 0)
    (hvar : ∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1)
    (hmom : ∀ r, MemLp (A r 0 0) (ENNReal.ofReal (2 * α)) μ) :
    TendstoInDistribution
      (fun (dims : Fin (p + 1) → ℕ) ω ↦
        (∏ q : Fin (p + 1), (dims q : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ∑ i : Fin (dims ⟨0, Nat.zero_lt_succ p⟩),
            ∑ j : Fin (dims ⟨p, Nat.lt_succ_self p⟩),
              randomMatrixProd A dims ω i j)
      Filter.atTop Z (fun _ ↦ μ) μ' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  cases k with
  | zero =>
    have hind0 : iIndepFun (Function.uncurry (A 0)) μ :=
      hindep.precomp (g := fun u : ℕ × ℕ ↦ (0, u.1, u.2)) fun u₁ u₂ h ↦ by
        rcases u₁ with ⟨i₁, j₁⟩; rcases u₂ with ⟨i₂, j₂⟩
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.2.2
    have hbase := tendstoInDistribution_sum_single hZ hind0 (hiid 0) (hmean 0) (hvar 0)
    refine hbase.congr (fun dims ↦ ae_of_all _ fun ω ↦ ?_) EventuallyEq.rfl
    rw [Fin.prod_univ_two]
    simp [randomMatrixProd_one]
  | succ k =>
    let p' : ℕ := k + 1
    have hp' : 1 ≤ p' := Nat.succ_pos k
    let β : ℝ := min α (3 / 2)
    have hβ₁ : 1 < β := lt_min hα (by norm_num)
    have hβ_32 : β ≤ 3 / 2 := min_le_right α (3 / 2)
    have hβ₂ : β ≤ 2 := by linarith
    have hmom_β : ∀ r, MemLp (A r 0 0) (ENNReal.ofReal (2 * β)) μ := fun r ↦
      (hmom r).mono_exponent (ENNReal.ofReal_le_ofReal (by linarith [min_le_left α (3 / 2)]))
    have hA_ae : ∀ r a b, AEMeasurable (A r a b) μ :=
      fun r a b ↦ (hiid r a b).aemeasurable_fst
    let S : (Fin (p' + 2) → ℕ) → Ω → ℝ := fun dims ω ↦
      ∑ j : Fin (dims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩),
        (∑ i : Fin (dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩),
          randomMatrixProd (prefixArray A) (prefixDims dims) ω i j) ^ 2
    let d_prod' : (Fin (p' + 2) → ℕ) → ℝ := fun dims ↦
      ∏ s : Fin (p' + 1), (prefixDims dims s : ℝ)
    have hY_in_meas : TendstoInMeasure μ (fun dims ω ↦ S dims ω / d_prod' dims)
        Filter.atTop (fun _ ↦ (1 : ℝ)) :=
      tendstoInMeasure_colSum_sq_div hp' hβ₁ hβ₂ hindep hiid hmean hvar hmom_β
    have hbad : Tendsto (fun dims : Fin (p' + 2) → ℕ ↦
        μ.real {ω | S dims ω < d_prod' dims / 2}) atTop (𝓝 0) := by
      have hhalf := (tendstoInMeasure_iff_measureReal_norm.mp hY_in_meas)
        (1 / 2 : ℝ) (by norm_num)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hhalf
      filter_upwards [eventually_forall_ge_atTop (k := p' + 2) 1] with dims hdims
      have hd_pos : 0 < d_prod' dims :=
        Finset.prod_pos fun s _ ↦ Nat.cast_pos.mpr (hdims ⟨s.1, Nat.lt_succ_of_lt s.2⟩)
      refine measureReal_mono fun ω (hω : S dims ω < d_prod' dims / 2) ↦ ?_
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs]
      have hdiv : S dims ω / d_prod' dims < 1 / 2 := (div_lt_iff₀ hd_pos).mpr (by linarith)
      linarith [le_abs_self (1 - S dims ω / d_prod' dims), abs_sub_comm (S dims ω / d_prod' dims) 1]
    have hW_clt := tendstoInDistribution_selfNorm_multi hp' hβ₁ hβ_32 hZ hindep hiid hmean hvar
      hmom_β hbad
    have hY_ae : ∀ dims : Fin (p' + 2) → ℕ,
        AEMeasurable (fun ω ↦ S dims ω / d_prod' dims) μ := fun dims ↦
      (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
          aemeasurable_randomMatrixProd_apply (prefixDims dims)
            (fun _ a b ↦ hA_ae _ a b) i j).pow_const 2).div_const _
    have hslutsky := hW_clt.continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun u : ℝ × ℝ ↦ √u.2 * u.1)
      ((Real.continuous_sqrt.comp continuous_snd).mul continuous_fst)
      hY_in_meas hY_ae
    have hV_clt : TendstoInDistribution
        (fun (dims : Fin (p' + 2) → ℕ) ω ↦
          √(S dims ω / d_prod' dims) *
            selfNormDet (randomMatrixProd (prefixArray A) (prefixDims dims) ω)
              (lastSliceMat A dims ω))
        Filter.atTop Z (fun _ ↦ μ) μ' :=
      hslutsky.congr (fun _ ↦ EventuallyEq.rfl) (ae_of_all _ fun _ ↦ by simp)
    let U : (Fin (p' + 2) → ℕ) → Ω → ℝ := fun dims ω ↦
      (∏ q : Fin (p' + 2), (dims q : ℝ)) ^ (-(1 / 2 : ℝ)) *
        ∑ i : Fin (dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩),
          ∑ j : Fin (dims ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩),
            randomMatrixProd A dims ω i j
    have hU_ae : ∀ dims, AEMeasurable (U dims) μ := fun dims ↦
      (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
          aemeasurable_randomMatrixProd_apply dims hA_ae i j).const_mul _
    refine tendstoInDistribution_of_tendstoInMeasure_sub U Z hV_clt ?_ hU_ae
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε _
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbad
    filter_upwards [eventually_forall_ge_atTop (k := p' + 2) 1] with dims hdims
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
    by_contra! hge
    have hd'_pos : 0 < d_prod' dims :=
      Finset.prod_pos fun s _ ↦ Nat.cast_pos.mpr (hdims ⟨s.1, Nat.lt_succ_of_lt s.2⟩)
    have hS_pos : 0 < S dims ω := lt_of_lt_of_le (half_pos hd'_pos) hge
    let n_last : ℕ := dims ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩
    have hn_last1 : 1 ≤ n_last := hdims ⟨p' + 1, Nat.lt_succ_self (p' + 1)⟩
    have hn_last_pos : (0 : ℝ) < n_last := Nat.cast_pos.mpr hn_last1
    have hsum_split :
        (∑ i : Fin (dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩),
          ∑ k : Fin n_last, randomMatrixProd A dims ω i k) =
        ∑ j : Fin (dims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩),
          ∑ k : Fin n_last,
            (∑ i : Fin (dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩),
              randomMatrixProd (prefixArray A) (prefixDims dims) ω i j) *
            lastSliceMat A dims ω j k := by
      calc (∑ i : Fin (dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩),
              ∑ k : Fin n_last, randomMatrixProd A dims ω i k)
          = ∑ k : Fin n_last, ∑ i : Fin (dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩),
              ∑ j : Fin (dims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩),
                randomMatrixProd (prefixArray A) (prefixDims dims) ω i j *
                  lastSliceMat A dims ω j k := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
              rw [randomMatrixProd_succ, Matrix.mul_apply]
        _ = ∑ k : Fin n_last,
              ∑ j : Fin (dims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩),
                (∑ i : Fin (dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩),
                  randomMatrixProd (prefixArray A) (prefixDims dims) ω i j) *
                lastSliceMat A dims ω j k :=
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm.trans
              (Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm)
        _ = ∑ j : Fin (dims ⟨p', Nat.lt_succ_of_lt (Nat.lt_succ_self p')⟩),
              ∑ k : Fin n_last,
                (∑ i : Fin (dims ⟨0, Nat.zero_lt_succ (p' + 1)⟩),
                  randomMatrixProd (prefixArray A) (prefixDims dims) ω i j) *
                lastSliceMat A dims ω j k := Finset.sum_comm
    have hprod_dims : (∏ q : Fin (p' + 2), (dims q : ℝ)) = d_prod' dims * (n_last : ℝ) := by
      dsimp only [d_prod', n_last]; rw [Fin.prod_univ_castSucc]; rfl
    have hscale_eq : √(S dims ω / d_prod' dims) *
          ((n_last : ℝ) * S dims ω) ^ (-(1 / 2 : ℝ)) =
        (∏ q : Fin (p' + 2), (dims q : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.div_rpow hS_pos.le hd'_pos.le,
        Real.mul_rpow hn_last_pos.le hS_pos.le, hprod_dims,
        Real.mul_rpow hd'_pos.le hn_last_pos.le]
      have hS_cancel : S dims ω ^ ((1 : ℝ) / 2) * S dims ω ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add hS_pos]; norm_num
      have hd_inv : (d_prod' dims ^ ((1 : ℝ) / 2))⁻¹ = d_prod' dims ^ (-(1 / 2 : ℝ)) :=
        (Real.rpow_neg hd'_pos.le (1 / 2)).symm
      rw [div_eq_mul_inv, hd_inv]
      calc S dims ω ^ ((1 : ℝ) / 2) * d_prod' dims ^ (-(1 / 2 : ℝ)) *
            ((n_last : ℝ) ^ (-(1 / 2 : ℝ)) * S dims ω ^ (-(1 / 2 : ℝ)))
          = (S dims ω ^ ((1 : ℝ) / 2) * S dims ω ^ (-(1 / 2 : ℝ))) *
              (d_prod' dims ^ (-(1 / 2 : ℝ)) * (n_last : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
        _ = d_prod' dims ^ (-(1 / 2 : ℝ)) * (n_last : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [hS_cancel, one_mul]
    have hUV_eq : U dims ω = √(S dims ω / d_prod' dims) *
        selfNormDet (randomMatrixProd (prefixArray A) (prefixDims dims) ω)
          (lastSliceMat A dims ω) := by
      dsimp only [U, selfNormDet]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hS_pos, hn_last1⟩ h,
        ← mul_assoc, hscale_eq, hsum_split]
    rw [hUV_eq, sub_self, abs_zero] at hω
    linarith

/-- Canonical standard Gaussian specialization of
`tendstoInDistribution_sum_randomMatrixProd` with target `(id : ℝ → ℝ)` under
`gaussianReal 0 1`. -/
theorem tendstoInDistribution_sum_randomMatrixProd_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα : 1 < α)
    {A : Fin p → ℕ → ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ)
    (hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ)
    (hmean : ∀ r, ∫ ω, A r 0 0 ω ∂μ = 0)
    (hvar : ∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1)
    (hmom : ∀ r, MemLp (A r 0 0) (ENNReal.ofReal (2 * α)) μ) :
    TendstoInDistribution
      (fun (dims : Fin (p + 1) → ℕ) ω ↦
        (∏ q : Fin (p + 1), (dims q : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ∑ i : Fin (dims ⟨0, Nat.zero_lt_succ p⟩),
            ∑ j : Fin (dims ⟨p, Nat.lt_succ_self p⟩),
              randomMatrixProd A dims ω i j)
      Filter.atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 1) :=
  tendstoInDistribution_sum_randomMatrixProd hp hα ⟨aemeasurable_id, Measure.map_id⟩
    hindep hiid hmean hvar hmom

/-- Sequential specialization of `tendstoInDistribution_sum_randomMatrixProd` along
`Filter.atTop : Filter ℕ` for any dimension sequence `dims : ℕ → Fin (p + 1) → ℕ` whose
coordinates all tend to infinity. -/
theorem tendstoInDistribution_sum_randomMatrixProd_seq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα : 1 < α)
    {A : Fin p → ℕ → ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    {dims : ℕ → Fin (p + 1) → ℕ}
    (hdims : ∀ q, Tendsto (fun k ↦ dims k q) atTop atTop)
    (hZ : HasLaw Z (gaussianReal 0 1) μ')
    (hindep : iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ)
    (hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ)
    (hmean : ∀ r, ∫ ω, A r 0 0 ω ∂μ = 0)
    (hvar : ∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1)
    (hmom : ∀ r, MemLp (A r 0 0) (ENNReal.ofReal (2 * α)) μ) :
    TendstoInDistribution
      (fun (k : ℕ) ω ↦
        (∏ q : Fin (p + 1), (dims k q : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ∑ i : Fin (dims k ⟨0, Nat.zero_lt_succ p⟩),
            ∑ j : Fin (dims k ⟨p, Nat.lt_succ_self p⟩),
              randomMatrixProd A (dims k) ω i j)
      Filter.atTop Z (fun _ ↦ μ) μ' := by
  have hmain := tendstoInDistribution_sum_randomMatrixProd hp hα hZ hindep hiid hmean hvar hmom
  have htend_dims : Tendsto dims atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_all.mpr fun q ↦
      (hdims q).eventually (eventually_ge_atTop (b q))
  exact ⟨fun k ↦ hmain.forall_aemeasurable (dims k), hmain.aemeasurable_limit,
    hmain.tendsto.comp htend_dims⟩

/-- Canonical standard Gaussian sequential specialization of
`tendstoInDistribution_sum_randomMatrixProd_seq` with target `(id : ℝ → ℝ)` under
`gaussianReal 0 1`. -/
theorem tendstoInDistribution_sum_randomMatrixProd_seq_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα : 1 < α)
    {A : Fin p → ℕ → ℕ → Ω → ℝ}
    {dims : ℕ → Fin (p + 1) → ℕ}
    (hdims : ∀ q, Tendsto (fun k ↦ dims k q) atTop atTop)
    (hindep : iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ)
    (hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ)
    (hmean : ∀ r, ∫ ω, A r 0 0 ω ∂μ = 0)
    (hvar : ∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1)
    (hmom : ∀ r, MemLp (A r 0 0) (ENNReal.ofReal (2 * α)) μ) :
    TendstoInDistribution
      (fun (k : ℕ) ω ↦
        (∏ q : Fin (p + 1), (dims k q : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ∑ i : Fin (dims k ⟨0, Nat.zero_lt_succ p⟩),
            ∑ j : Fin (dims k ⟨p, Nat.lt_succ_self p⟩),
              randomMatrixProd A (dims k) ω i j)
      Filter.atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 1) :=
  tendstoInDistribution_sum_randomMatrixProd_seq hp hα hdims
    ⟨aemeasurable_id, Measure.map_id⟩ hindep hiid hmean hvar hmom

/-- Convergence in distribution of the normalized $\ell^\infty \to \ell^\infty$ operator norm of
the all-ones sandwiched product `ones (m₀ dims) (dims 0) * P * ones (dims p) (m₁ dims)` to `|Z|`
for arbitrary positive outer dimensions `m₀ dims, m₁ dims ≥ 1`. -/
theorem tendstoInDistribution_ones_mul_randomMatrixProd_mul_ones_opNorm_fun
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα : 1 < α)
    {A : Fin p → ℕ → ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    {m₀ m₁ : (Fin (p + 1) → ℕ) → ℕ}
    (hm₀ : ∀ dims, 1 ≤ m₀ dims) (hm₁ : ∀ dims, 1 ≤ m₁ dims)
    (hZ : HasLaw Z (gaussianReal 0 1) μ')
    (hindep : iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ)
    (hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ)
    (hmean : ∀ r, ∫ ω, A r 0 0 ω ∂μ = 0)
    (hvar : ∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1)
    (hmom : ∀ r, MemLp (A r 0 0) (ENNReal.ofReal (2 * α)) μ) :
    TendstoInDistribution
      (fun (dims : Fin (p + 1) → ℕ) ω ↦
        (m₁ dims : ℝ)⁻¹ * (∏ q : Fin (p + 1), (dims q : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ‖ones (m₀ dims) (dims ⟨0, Nat.zero_lt_succ p⟩) * randomMatrixProd A dims ω *
            ones (dims ⟨p, Nat.lt_succ_self p⟩) (m₁ dims)‖)
      Filter.atTop (fun ω' ↦ |Z ω'|) (fun _ ↦ μ) μ' := by
  have hsum := (tendstoInDistribution_sum_randomMatrixProd hp hα hZ hindep hiid hmean hvar
    hmom).continuous_comp continuous_abs
  refine hsum.congr (fun dims ↦ ae_of_all _ fun ω ↦ ?_) EventuallyEq.rfl
  dsimp only [Function.comp_apply]
  have hm₁_ne : (m₁ dims : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm₁ dims; omega)
  have hscale_nn : 0 ≤ (∏ q : Fin (p + 1), (dims q : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) _
  rw [linfty_opNorm_ones_mul_mul_ones (hm₀ dims), abs_mul, abs_of_nonneg hscale_nn]
  field_simp [hm₁_ne]

/-- Canonical standard Gaussian specialization of
`tendstoInDistribution_ones_mul_randomMatrixProd_mul_ones_opNorm_fun` with half-normal limit
`fun z : ℝ ↦ |z|` under `gaussianReal 0 1`. -/
theorem tendstoInDistribution_ones_mul_randomMatrixProd_mul_ones_opNorm_fun_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα : 1 < α)
    {A : Fin p → ℕ → ℕ → Ω → ℝ}
    {m₀ m₁ : (Fin (p + 1) → ℕ) → ℕ}
    (hm₀ : ∀ dims, 1 ≤ m₀ dims) (hm₁ : ∀ dims, 1 ≤ m₁ dims)
    (hindep : iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ)
    (hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ)
    (hmean : ∀ r, ∫ ω, A r 0 0 ω ∂μ = 0)
    (hvar : ∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1)
    (hmom : ∀ r, MemLp (A r 0 0) (ENNReal.ofReal (2 * α)) μ) :
    TendstoInDistribution
      (fun (dims : Fin (p + 1) → ℕ) ω ↦
        (m₁ dims : ℝ)⁻¹ * (∏ q : Fin (p + 1), (dims q : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ‖ones (m₀ dims) (dims ⟨0, Nat.zero_lt_succ p⟩) * randomMatrixProd A dims ω *
            ones (dims ⟨p, Nat.lt_succ_self p⟩) (m₁ dims)‖)
      Filter.atTop (fun z : ℝ ↦ |z|) (fun _ ↦ μ) (gaussianReal 0 1) :=
  tendstoInDistribution_ones_mul_randomMatrixProd_mul_ones_opNorm_fun hp hα hm₀ hm₁
    ⟨aemeasurable_id, Measure.map_id⟩ hindep hiid hmean hvar hmom

/-- Convergence in distribution of the normalized $\ell^\infty \to \ell^\infty$ operator norm
`m₁⁻¹ * (∏ q, dims q) ^ (-1 / 2) * ‖ones m₀ (dims 0) * P * ones (dims p) m₁‖` to `|Z|` for fixed
positive outer dimensions `1 ≤ m₀` and `1 ≤ m₁`. -/
theorem tendstoInDistribution_ones_mul_randomMatrixProd_mul_ones_opNorm
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα : 1 < α)
    {A : Fin p → ℕ → ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    {m₀ m₁ : ℕ} (hm₀ : 1 ≤ m₀) (hm₁ : 1 ≤ m₁)
    (hZ : HasLaw Z (gaussianReal 0 1) μ')
    (hindep : iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ)
    (hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ)
    (hmean : ∀ r, ∫ ω, A r 0 0 ω ∂μ = 0)
    (hvar : ∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1)
    (hmom : ∀ r, MemLp (A r 0 0) (ENNReal.ofReal (2 * α)) μ) :
    TendstoInDistribution
      (fun (dims : Fin (p + 1) → ℕ) ω ↦
        (m₁ : ℝ)⁻¹ * (∏ q : Fin (p + 1), (dims q : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ‖ones m₀ (dims ⟨0, Nat.zero_lt_succ p⟩) * randomMatrixProd A dims ω *
            ones (dims ⟨p, Nat.lt_succ_self p⟩) m₁‖)
      Filter.atTop (fun ω' ↦ |Z ω'|) (fun _ ↦ μ) μ' :=
  tendstoInDistribution_ones_mul_randomMatrixProd_mul_ones_opNorm_fun hp hα
    (fun _ ↦ hm₀) (fun _ ↦ hm₁) hZ hindep hiid hmean hvar hmom

/-- Canonical standard Gaussian specialization of
`tendstoInDistribution_ones_mul_randomMatrixProd_mul_ones_opNorm` with half-normal limit
`fun z : ℝ ↦ |z|` under `gaussianReal 0 1`. -/
theorem tendstoInDistribution_ones_mul_randomMatrixProd_mul_ones_opNorm_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα : 1 < α)
    {A : Fin p → ℕ → ℕ → Ω → ℝ}
    {m₀ m₁ : ℕ} (hm₀ : 1 ≤ m₀) (hm₁ : 1 ≤ m₁)
    (hindep : iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ)
    (hiid : ∀ r i j, IdentDistrib (A r i j) (A r 0 0) μ μ)
    (hmean : ∀ r, ∫ ω, A r 0 0 ω ∂μ = 0)
    (hvar : ∀ r, ∫ ω, (A r 0 0 ω) ^ 2 ∂μ = 1)
    (hmom : ∀ r, MemLp (A r 0 0) (ENNReal.ofReal (2 * α)) μ) :
    TendstoInDistribution
      (fun (dims : Fin (p + 1) → ℕ) ω ↦
        (m₁ : ℝ)⁻¹ * (∏ q : Fin (p + 1), (dims q : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ‖ones m₀ (dims ⟨0, Nat.zero_lt_succ p⟩) * randomMatrixProd A dims ω *
            ones (dims ⟨p, Nat.lt_succ_self p⟩) m₁‖)
      Filter.atTop (fun z : ℝ ↦ |z|) (fun _ ↦ μ) (gaussianReal 0 1) :=
  tendstoInDistribution_ones_mul_randomMatrixProd_mul_ones_opNorm hp hα hm₀ hm₁
    ⟨aemeasurable_id, Measure.map_id⟩ hindep hiid hmean hvar hmom

end MainTheorems

end Papers.arxiv_2502_06711
