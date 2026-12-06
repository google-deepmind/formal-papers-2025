module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Biswas, Mark Dras, Pedro Faustini,
   Natasha Fernandes, Annabelle McIver, Catuscia Palamidessi, Parastoo Sadeghi, "Comparing
   privacy notions for protection against reconstruction attacks in machine learning",
   arXiv:2502.04045 (v1), https://arxiv.org/abs/2502.04045. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.AdvancedComposition
public import PaperLib.InformationTheory.DifferentialPrivacy.AdaptiveAdvancedComposition

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Kernel.RadonNikodym

/-!
# Interactive Adaptive Kairouz--Oh--Viswanath Composition

Auxiliary measure-theoretic proof of the interactive adaptive Kairouz--Oh--Viswanath (2017,
Theorem 3.3) $N$-fold composition theorem on arbitrary countably generated measurable spaces,
built on `PaperLib.InformationTheory.adaptiveKernelCompose`,
`InformationTheory.IsApproxIndistinguishable.mgf_llr_le`, and
`InformationTheory.kernel_approxIndistinguishable_pure_decomposition`. Used by
`Papers.arxiv_2502_04045.PrivacyAccounting` to establish `firstApproach_kovComposition_adaptive`
and `firstApproach_kovComposition_adaptiveKernel`.

## Main declarations

- `Papers.arxiv_2502_04045.adaptiveKernelCompose_kov_indistinguishable`
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2502_04045

private lemma countablyGenerated_of_measurableEquiv {α β : Type*}
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated α] (e : α ≃ᵐ β) :
    MeasurableSpace.CountablyGenerated β := by
  have hm : mβ = mα.comap e.symm := le_antisymm
    (fun s hs ↦ ⟨e ⁻¹' s, e.measurable hs, by simp⟩) e.symm.measurable.comap_le
  rw [hm]; exact MeasurableSpace.CountablyGenerated.comap e.symm

private lemma countablyGenerated_finFun {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace.CountablyGenerated Θ] :
    ∀ k : ℕ, MeasurableSpace.CountablyGenerated (Fin k → Θ)
  | 0 => by have : Countable (Fin 0 → Θ) := inferInstance; infer_instance
  | k + 1 =>
    have : MeasurableSpace.CountablyGenerated (Fin k → Θ) := countablyGenerated_finFun k
    countablyGenerated_of_measurableEquiv (PaperLib.InformationTheory.finSnocMeasurableEquiv Θ k)

private lemma llr_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (e : α ≃ᵐ β) :
    (fun x ↦ MeasureTheory.llr (μ.map e) (ν.map e) (e x)) =ᵐ[μ]
      MeasureTheory.llr μ ν := by
  have hrn := hμν.ae_le (e.measurableEmbedding.rnDeriv_map μ ν)
  filter_upwards [hrn] with x hx
  simp only [MeasureTheory.llr_def, hx]

private lemma ae_compProd_rnDeriv_pos {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} (κ : Kernel α β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) : ∀ᵐ p ∂(μ ⊗ₘ κ), 0 < (μ.rnDeriv ν p.1).toReal := by
  refine Measure.ae_compProd_of_ae_fst (μ := μ)
    (p := fun a ↦ 0 < (μ.rnDeriv ν a).toReal) κ
    (measurableSet_lt measurable_const (Measure.measurable_rnDeriv μ ν).ennreal_toReal) ?_
  filter_upwards [Measure.rnDeriv_pos hμν, hμν.ae_le (Measure.rnDeriv_lt_top μ ν)] with a h1 h2
  exact ENNReal.toReal_pos h1.ne' h2.ne

private lemma ae_compProd_kernel_rnDeriv_mem_Icc {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace.CountablyGenerated β] {ε₀ : ℝ}
    (μ : Measure α) (κ₀ η₀ : Kernel α β) [IsMarkovKernel κ₀] [IsMarkovKernel η₀]
    (hInd : ∀ a, InformationTheory.IsApproxIndistinguishable ε₀ 0 (κ₀ a) (η₀ a)) :
    ∀ᵐ p ∂(μ ⊗ₘ κ₀),
      (κ₀.rnDeriv η₀ p.1 p.2).toReal ∈ Set.Icc (Real.exp (-ε₀)) (Real.exp ε₀) := by
  refine Measure.ae_compProd_of_ae_ae
    (((Kernel.measurable_rnDeriv κ₀ η₀).ennreal_toReal) measurableSet_Icc)
    (Filter.Eventually.of_forall fun a ↦ ?_)
  filter_upwards [(hInd a).ae_toReal_rnDeriv_mem_Icc,
    (hInd a).absolutelyContinuous.ae_le
      (Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ₀) (η := η₀) (a := a))] with b hb heq
  rwa [heq]

private lemma abs_log_le_of_mem_Icc {ε₀ x : ℝ}
    (hx : x ∈ Set.Icc (Real.exp (-ε₀)) (Real.exp ε₀)) : |Real.log x| ≤ ε₀ :=
  abs_le.mpr ⟨(Real.log_exp (-ε₀)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hx.1),
    (Real.log_le_log ((Real.exp_pos (-ε₀)).trans_le hx.1) hx.2).trans_eq (Real.log_exp ε₀)⟩

private lemma adaptiveKernelCompose_ac_and_llr_bound {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace.CountablyGenerated Θ] {ε₀ : ℝ} :
    ∀ (k : ℕ) (κ η : (i : Fin k) → Kernel (Fin i → Θ) Θ)
      [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (η i)],
      (∀ i h, InformationTheory.IsApproxIndistinguishable ε₀ 0 (κ i h) (η i h)) →
      PaperLib.InformationTheory.adaptiveKernelCompose k κ ≪
          PaperLib.InformationTheory.adaptiveKernelCompose k η ∧
        PaperLib.InformationTheory.adaptiveKernelCompose k η ≪
          PaperLib.InformationTheory.adaptiveKernelCompose k κ ∧
        ∀ᵐ p ∂PaperLib.InformationTheory.adaptiveKernelCompose k κ,
          |MeasureTheory.llr
            (PaperLib.InformationTheory.adaptiveKernelCompose k κ)
            (PaperLib.InformationTheory.adaptiveKernelCompose k η) p| ≤ k * ε₀
  | 0, κ, η, _, _, _ => by
    rw [PaperLib.InformationTheory.adaptiveKernelCompose_zero,
      PaperLib.InformationTheory.adaptiveKernelCompose_zero]
    refine ⟨Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl, ?_⟩
    filter_upwards [MeasureTheory.llr_self (Measure.dirac (Fin.elim0 : Fin 0 → Θ))] with p hp
    simp [hp]
  | k + 1, κ, η, hκ, hη, hInd => by
    have : MeasurableSpace.CountablyGenerated (Fin k → Θ) := countablyGenerated_finFun k
    let κ_pre : (i : Fin k) → Kernel (Fin i → Θ) Θ := fun i ↦ κ i.castSucc
    let η_pre : (i : Fin k) → Kernel (Fin i → Θ) Θ := fun i ↦ η i.castSucc
    have _ : ∀ i, IsMarkovKernel (κ_pre i) := fun i ↦ hκ i.castSucc
    have _ : ∀ i, IsMarkovKernel (η_pre i) := fun i ↦ hη i.castSucc
    obtain ⟨ih_acL, ih_acR, ih_bd⟩ := adaptiveKernelCompose_ac_and_llr_bound k κ_pre η_pre
      fun i h ↦ hInd i.castSucc h
    let μ := PaperLib.InformationTheory.adaptiveKernelCompose k κ_pre
    let ν := PaperLib.InformationTheory.adaptiveKernelCompose k η_pre
    let κ₀ : Kernel (Fin k → Θ) Θ := κ (Fin.last k)
    let η₀ : Kernel (Fin k → Θ) Θ := η (Fin.last k)
    have h_acL_pre : μ ⊗ₘ κ₀ ≪ ν ⊗ₘ η₀ := Measure.AbsolutelyContinuous.compProd ih_acL
      (Filter.Eventually.of_forall fun h ↦ (hInd (Fin.last k) h).absolutelyContinuous)
    have h_acR_pre : ν ⊗ₘ η₀ ≪ μ ⊗ₘ κ₀ := Measure.AbsolutelyContinuous.compProd ih_acR
      (Filter.Eventually.of_forall fun h ↦ (hInd (Fin.last k) h).symm.absolutelyContinuous)
    let e := PaperLib.InformationTheory.finSnocMeasurableEquiv Θ k
    rw [PaperLib.InformationTheory.adaptiveKernelCompose_succ,
      PaperLib.InformationTheory.adaptiveKernelCompose_succ]
    refine ⟨h_acL_pre.map e.measurable, h_acR_pre.map e.measurable, ?_⟩
    have h_rn := h_acL_pre.ae_le (rnDeriv_measure_compProd μ ν κ₀ η₀)
    have h_fst_bd : ∀ᵐ p ∂(μ ⊗ₘ κ₀), |MeasureTheory.llr μ ν p.1| ≤ k * ε₀ :=
      Measure.ae_compProd_of_ae_fst κ₀
        (measurableSet_le
          (continuous_abs.measurable.comp (MeasureTheory.measurable_llr μ ν)) measurable_const)
        ih_bd
    have h_pre_bd : ∀ᵐ p ∂(μ ⊗ₘ κ₀),
        |MeasureTheory.llr (μ ⊗ₘ κ₀) (ν ⊗ₘ η₀) p| ≤ ((k + 1 : ℕ) : ℝ) * ε₀ := by
      filter_upwards [h_rn, h_fst_bd, ae_compProd_rnDeriv_pos κ₀ ih_acL,
        ae_compProd_kernel_rnDeriv_mem_Icc μ κ₀ η₀ (hInd (Fin.last k))]
        with p hrn hbd1 hpos1 hk_Icc
      have hpos2 : 0 < (κ₀.rnDeriv η₀ p.1 p.2).toReal := (Real.exp_pos (-ε₀)).trans_le hk_Icc.1
      rw [MeasureTheory.llr, hrn, ENNReal.toReal_mul,
        Real.log_mul hpos1.ne' hpos2.ne', ← MeasureTheory.llr,
        show ((k + 1 : ℕ) : ℝ) * ε₀ = k * ε₀ + ε₀ by push_cast; ring]
      exact (abs_add_le _ _).trans (add_le_add hbd1 (abs_log_le_of_mem_Icc hk_Icc))
    rw [e.measurableEmbedding.ae_map_iff]
    filter_upwards [llr_map_measurableEquiv h_acL_pre e, h_pre_bd] with p hp_llr hp_bd
    rwa [hp_llr]

private lemma integral_exp_mul_llr_adaptiveKernelCompose_kov_le {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace.CountablyGenerated Θ] {ε₀ lam : ℝ} (hε₀ : 0 ≤ ε₀) :
    ∀ (k : ℕ) (κ η : (i : Fin k) → Kernel (Fin i → Θ) Θ)
      [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (η i)],
      0 ≤ lam →
      (∀ i h, InformationTheory.IsApproxIndistinguishable ε₀ 0 (κ i h) (η i h)) →
      ∫ p, Real.exp (lam * MeasureTheory.llr
            (PaperLib.InformationTheory.adaptiveKernelCompose k κ)
            (PaperLib.InformationTheory.adaptiveKernelCompose k η) p)
          ∂(PaperLib.InformationTheory.adaptiveKernelCompose k κ) ≤
        Real.exp (k * (lam * ε₀ * ((Real.exp ε₀ - 1) / (Real.exp ε₀ + 1)) +
          ε₀ ^ 2 * lam ^ 2 / 2))
  | 0, κ, η, _, _, _, _ => by
    rw [PaperLib.InformationTheory.adaptiveKernelCompose_zero,
      PaperLib.InformationTheory.adaptiveKernelCompose_zero]
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero]
    have heq :
        (fun p ↦ Real.exp (lam * MeasureTheory.llr
          (Measure.dirac Fin.elim0) (Measure.dirac Fin.elim0) p))
          =ᵐ[Measure.dirac (Fin.elim0 : Fin 0 → Θ)] fun _ ↦ 1 := by
      filter_upwards [MeasureTheory.llr_self (Measure.dirac (Fin.elim0 : Fin 0 → Θ))]
        with p hp
      simp [hp]
    rw [integral_congr_ae heq]; simp
  | k + 1, κ, η, hκ, hη, hlam, hInd => by
    have : MeasurableSpace.CountablyGenerated (Fin k → Θ) := countablyGenerated_finFun k
    let κ_pre : (i : Fin k) → Kernel (Fin i → Θ) Θ := fun i ↦ κ i.castSucc
    let η_pre : (i : Fin k) → Kernel (Fin i → Θ) Θ := fun i ↦ η i.castSucc
    have _ : ∀ i, IsMarkovKernel (κ_pre i) := fun i ↦ hκ i.castSucc
    have _ : ∀ i, IsMarkovKernel (η_pre i) := fun i ↦ hη i.castSucc
    let μ := PaperLib.InformationTheory.adaptiveKernelCompose k κ_pre
    let ν := PaperLib.InformationTheory.adaptiveKernelCompose k η_pre
    let κ₀ : Kernel (Fin k → Θ) Θ := κ (Fin.last k)
    let η₀ : Kernel (Fin k → Θ) Θ := η (Fin.last k)
    have hInd_pre : ∀ i h, InformationTheory.IsApproxIndistinguishable ε₀ 0
        (κ_pre i h) (η_pre i h) := fun i h ↦ hInd i.castSucc h
    have ih := integral_exp_mul_llr_adaptiveKernelCompose_kov_le hε₀ k κ_pre η_pre hlam hInd_pre
    obtain ⟨ih_acL, _, ih_bd⟩ := adaptiveKernelCompose_ac_and_llr_bound k κ_pre η_pre hInd_pre
    have h_acL : μ ⊗ₘ κ₀ ≪ ν ⊗ₘ η₀ := Measure.AbsolutelyContinuous.compProd ih_acL
      (Filter.Eventually.of_forall fun h ↦ (hInd (Fin.last k) h).absolutelyContinuous)
    have h_rn := h_acL.ae_le (rnDeriv_measure_compProd μ ν κ₀ η₀)
    have h_fst_bd : ∀ᵐ p ∂(μ ⊗ₘ κ₀), |MeasureTheory.llr μ ν p.1| ≤ k * ε₀ :=
      Measure.ae_compProd_of_ae_fst κ₀
        (measurableSet_le
          (continuous_abs.measurable.comp (MeasureTheory.measurable_llr μ ν)) measurable_const)
        ih_bd
    have h_fst_pos := ae_compProd_rnDeriv_pos κ₀ ih_acL
    have h_ker_Icc := ae_compProd_kernel_rnDeriv_mem_Icc μ κ₀ η₀ (hInd (Fin.last k))
    let f : (Fin k → Θ) × Θ → ℝ := fun p ↦
      Real.exp (lam * MeasureTheory.llr μ ν p.1) *
        Real.exp (lam * Real.log (κ₀.rnDeriv η₀ p.1 p.2).toReal)
    have hf_meas : Measurable f :=
      (Measurable.exp (measurable_const.mul ((MeasureTheory.measurable_llr μ ν).comp
        measurable_fst))).mul
        (Measurable.exp (measurable_const.mul
          ((Kernel.measurable_rnDeriv κ₀ η₀).ennreal_toReal.log)))
    have hf_ae : (fun p ↦ Real.exp (lam * MeasureTheory.llr (μ ⊗ₘ κ₀) (ν ⊗ₘ η₀) p))
        =ᵐ[μ ⊗ₘ κ₀] f := by
      filter_upwards [h_rn, h_fst_pos, h_ker_Icc] with p hrn hpos1 ⟨hlow2, _⟩
      have hpos2 : 0 < (κ₀.rnDeriv η₀ p.1 p.2).toReal := (Real.exp_pos (-ε₀)).trans_le hlow2
      rw [MeasureTheory.llr, hrn, ENNReal.toReal_mul, Real.log_mul hpos1.ne' hpos2.ne',
        ← MeasureTheory.llr]
      dsimp only [f]; rw [← Real.exp_add]; congr 1; ring
    have hf_int : Integrable f (μ ⊗ₘ κ₀) := by
      refine (integrable_const (Real.exp (lam * ((k + 1 : ℕ) * ε₀)))).mono'
        hf_meas.aestronglyMeasurable ?_
      filter_upwards [h_fst_bd, h_ker_Icc] with p hbd1 hk_Icc
      have hsum_le : MeasureTheory.llr μ ν p.1 +
          Real.log (κ₀.rnDeriv η₀ p.1 p.2).toReal ≤ ((k + 1 : ℕ) : ℝ) * ε₀ := by
        rw [show ((k + 1 : ℕ) : ℝ) * ε₀ = k * ε₀ + ε₀ by push_cast; ring]
        exact add_le_add ((le_abs_self _).trans hbd1)
          ((le_abs_self _).trans (abs_log_le_of_mem_Icc hk_Icc))
      dsimp only [f]
      rw [← Real.exp_add, show lam * MeasureTheory.llr μ ν p.1 +
          lam * Real.log (κ₀.rnDeriv η₀ p.1 p.2).toReal =
        lam * (MeasureTheory.llr μ ν p.1 + Real.log (κ₀.rnDeriv η₀ p.1 p.2).toReal) by ring,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left hsum_le hlam
    set C : ℝ :=
      Real.exp (lam * ε₀ * ((Real.exp ε₀ - 1) / (Real.exp ε₀ + 1)) + ε₀ ^ 2 * lam ^ 2 / 2)
    have h_step_bound : ∀ a : Fin k → Θ,
        ∫ b, Real.exp (lam * Real.log (κ₀.rnDeriv η₀ a b).toReal) ∂(κ₀ a) ≤ C := fun a ↦ by
      have hae : (fun b ↦ Real.exp (lam * Real.log (κ₀.rnDeriv η₀ a b).toReal)) =ᵐ[κ₀ a]
          fun b ↦ Real.exp (lam * MeasureTheory.llr (κ₀ a) (η₀ a) b) := by
        filter_upwards [(hInd (Fin.last k) a).absolutelyContinuous.ae_le
          (Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ₀) (η := η₀) (a := a))] with b hb
        simp [MeasureTheory.llr, hb]
      rw [integral_congr_ae hae]
      dsimp only [C]
      exact ((hInd (Fin.last k) a).mgf_llr_le hε₀ hlam).trans_eq (by congr 1; ring)
    have h_int_pre :
        Integrable (fun a ↦ Real.exp (lam * MeasureTheory.llr μ ν a)) μ := by
      refine (integrable_const (Real.exp (lam * (k * ε₀)))).mono'
        (Measurable.exp
          (measurable_const.mul (MeasureTheory.measurable_llr μ ν))).aestronglyMeasurable ?_
      filter_upwards [ih_bd] with a ha
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) ha) hlam
    let e := PaperLib.InformationTheory.finSnocMeasurableEquiv Θ k
    have he_map :
        ∫ q, Real.exp (lam * MeasureTheory.llr ((μ ⊗ₘ κ₀).map e) ((ν ⊗ₘ η₀).map e) q)
            ∂((μ ⊗ₘ κ₀).map e) =
          ∫ p, Real.exp (lam * MeasureTheory.llr (μ ⊗ₘ κ₀) (ν ⊗ₘ η₀) p) ∂(μ ⊗ₘ κ₀) := by
      refine (MeasureTheory.integral_map (μ := μ ⊗ₘ κ₀)
        (f := fun q ↦ Real.exp (lam * MeasureTheory.llr
          ((μ ⊗ₘ κ₀).map e) ((ν ⊗ₘ η₀).map e) q))
        e.measurable.aemeasurable
        (Measurable.exp (measurable_const.mul
          (MeasureTheory.measurable_llr _ _))).aestronglyMeasurable).trans
        (integral_congr_ae ?_)
      filter_upwards [llr_map_measurableEquiv h_acL e] with p hp; rw [hp]
    rw [PaperLib.InformationTheory.adaptiveKernelCompose_succ,
      PaperLib.InformationTheory.adaptiveKernelCompose_succ, he_map]
    calc
      ∫ p, Real.exp (lam * MeasureTheory.llr (μ ⊗ₘ κ₀) (ν ⊗ₘ η₀) p) ∂(μ ⊗ₘ κ₀)
          = ∫ p, f p ∂(μ ⊗ₘ κ₀) := integral_congr_ae hf_ae
      _ = ∫ a, ∫ b, Real.exp (lam * MeasureTheory.llr μ ν a) *
            Real.exp (lam * Real.log (κ₀.rnDeriv η₀ a b).toReal) ∂(κ₀ a) ∂μ :=
          Measure.integral_compProd hf_int
      _ = ∫ a, Real.exp (lam * MeasureTheory.llr μ ν a) *
            (∫ b, Real.exp (lam * Real.log (κ₀.rnDeriv η₀ a b).toReal) ∂(κ₀ a)) ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ integral_const_mul _ _)
      _ ≤ ∫ a, Real.exp (lam * MeasureTheory.llr μ ν a) * C ∂μ := integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦
            mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
          (h_int_pre.mul_const C)
          (Filter.Eventually.of_forall fun a ↦
            mul_le_mul_of_nonneg_left (h_step_bound a) (Real.exp_pos _).le)
      _ = (∫ a, Real.exp (lam * MeasureTheory.llr μ ν a) ∂μ) * C := integral_mul_const _ _
      _ ≤ Real.exp (k * (lam * ε₀ * ((Real.exp ε₀ - 1) / (Real.exp ε₀ + 1)) +
            ε₀ ^ 2 * lam ^ 2 / 2)) * C :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = Real.exp (((k + 1 : ℕ) : ℝ) *
            (lam * ε₀ * ((Real.exp ε₀ - 1) / (Real.exp ε₀ + 1)) +
              ε₀ ^ 2 * lam ^ 2 / 2)) := by
          dsimp only [C]; rw [← Real.exp_add]; congr 1; push_cast; ring

private lemma integral_exp_neg_mul_Ioi_local {c : ℝ} (hc : 0 < c) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c * t))) = c⁻¹ := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t ↦ -(c⁻¹ * Real.exp (-(c * t)))) (Real.exp (-(c * x))) x := by
    intro x _
    have hd : HasDerivAt (fun t ↦ -(c⁻¹ * Real.exp (-(c * t))))
        (-(c⁻¹ * (Real.exp (-(c * id x)) * -(c * 1)))) x :=
      (((((hasDerivAt_id x).const_mul c).neg).exp).const_mul c⁻¹).neg
    refine hd.congr_deriv ?_; simp only [id_eq]; field_simp [hc.ne']
  have hlim : Filter.Tendsto (fun t ↦ -(c⁻¹ * Real.exp (-(c * t)))) Filter.atTop (nhds 0) := by
    have h1 := Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul c⁻¹).neg
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun _ _ ↦ Real.exp_nonneg _) hlim

private lemma pure_adaptiveKernelCompose_hockey_and_tail {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace.CountablyGenerated Θ] {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    {κ η : (i : Fin k) → Kernel (Fin i → Θ) Θ}
    [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (η i)]
    (h : ∀ i h, InformationTheory.IsApproxIndistinguishable ε 0 (κ i h) (η i h)) :
    let Pbar := PaperLib.InformationTheory.adaptiveKernelCompose k κ
    let Qbar := PaperLib.InformationTheory.adaptiveKernelCompose k η
    let L : (Fin k → Θ) → ℝ := MeasureTheory.llr Pbar Qbar
    let μ₀ := (k : ℝ) * ε * ((Real.exp ε - 1) / (Real.exp ε + 1))
    let σ := Real.sqrt ((k : ℝ) * ε ^ 2)
    Measurable L ∧ Integrable L Pbar ∧
      (∀ ε' : ℝ, Integrable (fun y ↦ 1 - Real.exp (ε' - L y)) Pbar) ∧
      (∀ (ε' : ℝ) {S : Set (Fin k → Θ)}, MeasurableSet S →
        Pbar.real S - Real.exp ε' * Qbar.real S ≤
          ∫ y, ({y | ε' < L y}.indicator fun y ↦ 1 - Real.exp (ε' - L y)) y ∂Pbar) ∧
      (∀ {s : ℝ}, 0 ≤ s →
        Pbar.real {y | μ₀ + s < L y} ≤ Real.exp (-s ^ 2 / (2 * σ ^ 2))) := by
  intro Pbar Qbar L μ₀ σ
  have hL_meas : Measurable L := MeasureTheory.measurable_llr Pbar Qbar
  obtain ⟨h_acL, h_acR, hL_bdd⟩ := adaptiveKernelCompose_ac_and_llr_bound k κ η h
  have hL_int : Integrable L Pbar := by
    refine Integrable.mono' (integrable_const ((k : ℝ) * ε)) hL_meas.aestronglyMeasurable ?_
    filter_upwards [hL_bdd] with y hy using by rwa [Real.norm_eq_abs]
  have hQbar_eq : Qbar = Pbar.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (-L y))) := by
    have hwd := Measure.withDensity_rnDeriv_eq Qbar Pbar h_acR
    rw [← hwd]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_pos h_acL, h_acL.ae_le (Measure.rnDeriv_lt_top Pbar Qbar),
      Measure.inv_rnDeriv' h_acL] with y hpos hlt hinv
    have hr_pos : 0 < (Pbar.rnDeriv Qbar y).toReal := ENNReal.toReal_pos hpos.ne' hlt.ne
    rw [Pi.inv_apply] at hinv
    rw [← inv_inv (Qbar.rnDeriv Pbar y), hinv]
    dsimp only [L]
    rw [MeasureTheory.llr_def, Real.exp_neg,
      Real.exp_log hr_pos, ENNReal.ofReal_inv_of_pos hr_pos, ENNReal.ofReal_toReal hlt.ne]
  have hexp_negL_int : Integrable (fun y ↦ Real.exp (-L y)) Pbar := by
    refine Integrable.mono' (integrable_const (Real.exp ((k : ℝ) * ε)))
      (hL_meas.neg.exp).aestronglyMeasurable ?_
    filter_upwards [hL_bdd] with y hy
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (by linarith [abs_le.mp hy])
  have hbase_int : ∀ ε' : ℝ, Integrable (fun y ↦ 1 - Real.exp (ε' - L y)) Pbar := fun ε' ↦ by
    refine (integrable_const 1).sub ((hexp_negL_int.const_mul (Real.exp ε')).congr ?_)
    exact Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [← Real.exp_add]; ring_nf
  have hhockey : ∀ (ε' : ℝ) {S : Set (Fin k → Θ)}, MeasurableSet S →
      Pbar.real S - Real.exp ε' * Qbar.real S ≤
        ∫ y, ({y | ε' < L y}.indicator fun y ↦ 1 - Real.exp (ε' - L y)) y ∂Pbar := by
    intro ε' S hS
    have hQ_S : Qbar.real S = ∫ y in S, Real.exp (-L y) ∂Pbar := by
      rw [hQbar_eq, measureReal_def, withDensity_apply _ hS,
        ← ofReal_integral_eq_lintegral_ofReal hexp_negL_int.integrableOn
          (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _),
        ENNReal.toReal_ofReal (setIntegral_nonneg hS fun _ _ ↦ Real.exp_nonneg _)]
    have hP_S : Pbar.real S = ∫ _y in S, (1 : ℝ) ∂Pbar := by simp
    have hLHS : Pbar.real S - Real.exp ε' * Qbar.real S =
        ∫ y, (S.indicator fun y ↦ 1 - Real.exp (ε' - L y)) y ∂Pbar := by
      rw [hP_S, hQ_S, ← integral_const_mul,
        ← integral_sub (integrable_const (1 : ℝ)).integrableOn
          (hexp_negL_int.const_mul _).integrableOn, ← integral_indicator hS]
      exact congrArg (fun f ↦ ∫ y, S.indicator f y ∂Pbar)
        (funext fun y ↦ by rw [← Real.exp_add]; ring_nf)
    rw [hLHS]
    refine integral_mono ((hbase_int ε').indicator hS)
      ((hbase_int ε').indicator (measurableSet_lt measurable_const hL_meas)) fun y ↦ ?_
    by_cases hyE : y ∈ {y | ε' < L y}
    · have hlt : ε' < L y := hyE
      have hnn : 0 ≤ 1 - Real.exp (ε' - L y) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      rw [Set.indicator_of_mem hyE]
      by_cases hyS : y ∈ S
      · rw [Set.indicator_of_mem hyS]
      · rw [Set.indicator_of_notMem hyS]; exact hnn
    · have hle : L y ≤ ε' := not_lt.mp hyE
      rw [Set.indicator_of_notMem hyE]
      by_cases hyS : y ∈ S
      · rw [Set.indicator_of_mem hyS]
        linarith [Real.one_le_exp (show 0 ≤ ε' - L y by linarith)]
      · rw [Set.indicator_of_notMem hyS]
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hσ_sq : σ ^ 2 = (k : ℝ) * ε ^ 2 := Real.sq_sqrt (by positivity)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hmgf_prod : ∀ {t : ℝ}, 0 ≤ t →
      (∫ y, Real.exp (t * (L y - μ₀)) ∂Pbar) ≤ Real.exp (t ^ 2 * σ ^ 2 / 2) := by
    intro t ht
    have hsplit : (fun y ↦ Real.exp (t * (L y - μ₀))) =
        fun y ↦ Real.exp (-(t * μ₀)) * Real.exp (t * L y) := by
      ext y; rw [← Real.exp_add]; ring_nf
    rw [hsplit, integral_const_mul]
    have hmgf := integral_exp_mul_llr_adaptiveKernelCompose_kov_le hε.le k κ η ht h
    refine (mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_add, hσ_sq]; congr 1; dsimp [μ₀]; ring
  have htail : ∀ {s : ℝ}, 0 ≤ s →
      Pbar.real {y | μ₀ + s < L y} ≤ Real.exp (-s ^ 2 / (2 * σ ^ 2)) := by
    intro s hs
    set t : ℝ := s / σ ^ 2
    have ht : 0 ≤ t := div_nonneg hs (sq_nonneg σ)
    let E_tail : Set (Fin k → Θ) := {y | μ₀ + s < L y}
    have hE_meas : MeasurableSet E_tail := measurableSet_lt measurable_const hL_meas
    have hexp_int : Integrable (fun y ↦ Real.exp (t * (L y - μ₀))) Pbar := by
      refine Integrable.mono' (integrable_const (Real.exp (t * ((k : ℝ) * ε + |μ₀|))))
        (((hL_meas.sub measurable_const).const_mul t).exp).aestronglyMeasurable ?_
      filter_upwards [hL_bdd] with y hy
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by linarith [abs_le.mp hy, le_abs_self μ₀, neg_le_abs μ₀]) ht)
    have hmarkov : Real.exp (t * s) * Pbar.real E_tail ≤
        ∫ y, Real.exp (t * (L y - μ₀)) ∂Pbar :=
      calc Real.exp (t * s) * Pbar.real E_tail = ∫ _y in E_tail, Real.exp (t * s) ∂Pbar := by
            simp [mul_comm]
        _ ≤ ∫ y in E_tail, Real.exp (t * (L y - μ₀)) ∂Pbar :=
            setIntegral_mono_on (integrable_const _).integrableOn hexp_int.integrableOn hE_meas
              fun y (hy : μ₀ + s < L y) ↦
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ht)
        _ ≤ ∫ y, Real.exp (t * (L y - μ₀)) ∂Pbar :=
            setIntegral_le_integral hexp_int (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left (hmarkov.trans (hmgf_prod ht))
      (Real.exp_nonneg (-(t * s)))
    calc Pbar.real E_tail = Real.exp (-(t * s)) * (Real.exp (t * s) * Pbar.real E_tail) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-(t * s)) * Real.exp (t ^ 2 * σ ^ 2 / 2) := hmul
      _ = Real.exp (-s ^ 2 / (2 * σ ^ 2)) := by
          rw [← Real.exp_add]; congr 1; dsimp [t]
          field_simp [(sq_pos_of_pos hσ_pos).ne']; ring
  exact ⟨hL_meas, hL_int, hbase_int, hhockey, htail⟩

private lemma pure_adaptiveKernelCompose_le_branch2_and_branch3 {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace.CountablyGenerated Θ] {k : ℕ} (hk : 0 < k) {ε δTilde : ℝ}
    (hε : 0 < ε) (hδT₀ : 0 < δTilde) (hδT₁ : δTilde < 1)
    {κ η : (i : Fin k) → Kernel (Fin i → Θ) Θ}
    [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (η i)]
    (h : ∀ i h, InformationTheory.IsApproxIndistinguishable ε 0 (κ i h) (η i h)) :
    let Pbar := PaperLib.InformationTheory.adaptiveKernelCompose k κ
    let Qbar := PaperLib.InformationTheory.adaptiveKernelCompose k η
    let μ₀ := (k : ℝ) * ε * ((Real.exp ε - 1) / (Real.exp ε + 1))
    let ε₂ := μ₀ + ε * Real.sqrt (2 * (k : ℝ) *
      Real.log (Real.exp 1 + Real.sqrt ((k : ℝ) * ε ^ 2) / δTilde))
    let ε₃ := μ₀ + ε * Real.sqrt (2 * (k : ℝ) * Real.log (1 / δTilde))
    ∀ S : Set (Fin k → Θ), MeasurableSet S →
      Pbar.real S ≤ Real.exp ε₂ * Qbar.real S + δTilde ∧
      Pbar.real S ≤ Real.exp ε₃ * Qbar.real S + δTilde := by
  intro Pbar Qbar μ₀ ε₂ ε₃
  obtain ⟨hL_meas, hL_int, hbase_int, hhockey, htail⟩ :=
    pure_adaptiveKernelCompose_hockey_and_tail hk hε h
  let L : (Fin k → Θ) → ℝ := MeasureTheory.llr Pbar Qbar
  let σ : ℝ := Real.sqrt ((k : ℝ) * ε ^ 2)
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ2_ne : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ_pos).ne'
  have hsqrt_rewrite : ∀ {B : ℝ}, 0 ≤ B →
      ε * Real.sqrt (2 * (k : ℝ) * B) = σ * Real.sqrt (2 * B) := fun {B} _ ↦ by
    dsimp [σ]
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hε.le, ← Real.sqrt_mul (sq_nonneg ε),
      Real.sq_sqrt (sq_nonneg ε), show ε ^ 2 * (2 * ↑k * B) = ↑k * ε ^ 2 * (2 * B) by ring]
  intro S hS; refine ⟨?_, ?_⟩
  · have hlog2_gt_one : 1 < Real.log (Real.exp 1 + σ / δTilde) := by
      have hexp_lt : Real.exp 1 < Real.exp 1 + σ / δTilde := by linarith [div_pos hσ_pos hδT₀]
      simpa using Real.log_lt_log (Real.exp_pos 1) hexp_lt
    set B₂ : ℝ := 2 * Real.log (Real.exp 1 + σ / δTilde)
    have hB₂_nn : 0 ≤ B₂ := by dsimp [B₂]; linarith
    set s₂ : ℝ := σ * Real.sqrt B₂
    have hε₂_eq : ε₂ = μ₀ + s₂ := by dsimp [ε₂, s₂, B₂, σ]; rw [hsqrt_rewrite (by linarith)]
    have hs₂_gt_σ : σ < s₂ := by
      have hsqrt_gt : 1 < Real.sqrt B₂ := by rw [Real.lt_sqrt zero_le_one]; dsimp [B₂]; linarith
      simpa using mul_lt_mul_of_pos_left hsqrt_gt hσ_pos
    have hs₂_pos : 0 < s₂ := hσ_pos.trans hs₂_gt_σ
    let f₂ : (Fin k → Θ) → ℝ := fun y ↦ max 0 (L y - ε₂)
    have hf₂_int : Integrable f₂ Pbar := (integrable_const 0).sup (hL_int.sub (integrable_const ε₂))
    have h_ind_le : ∀ y,
        ({y | ε₂ < L y}.indicator fun y ↦ 1 - Real.exp (ε₂ - L y)) y ≤ f₂ y := fun y ↦ by
      by_cases hy : y ∈ {y | ε₂ < L y}
      · rw [Set.indicator_of_mem hy]
        exact le_max_of_le_right (by linarith [Real.add_one_le_exp (ε₂ - L y)])
      · rw [Set.indicator_of_notMem hy]; exact le_max_left 0 _
    have hlayer : ∫ y, f₂ y ∂Pbar =
        ∫ t in Set.Ioi (0 : ℝ), Pbar.real {y | μ₀ + (s₂ + t) < L y} := by
      rw [hf₂_int.integral_eq_integral_meas_lt
        (Filter.Eventually.of_forall fun _ ↦ le_max_left _ _)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      congr 1; ext y; simp only [Set.mem_ofPred_eq, f₂, lt_max_iff, hε₂_eq]
      exact ⟨fun h ↦ by rcases h with h0 | hlt <;> linarith, fun hlt ↦ Or.inr (by linarith)⟩
    have hrate_pos : 0 < s₂ / σ ^ 2 := div_pos hs₂_pos (sq_pos_of_pos hσ_pos)
    have htail_dom : ∀ {t : ℝ}, 0 < t → Pbar.real {y | μ₀ + (s₂ + t) < L y} ≤
        Real.exp (-s₂ ^ 2 / (2 * σ ^ 2)) * Real.exp (-(s₂ / σ ^ 2 * t)) := fun {t} ht ↦ by
      refine (htail (by linarith)).trans ?_; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h2σ : 0 < 2 * σ ^ 2 := by positivity
      refine (div_le_div_of_nonneg_right (show -(s₂ + t) ^ 2 ≤ -(s₂ ^ 2 + 2 * s₂ * t)
        by nlinarith [sq_nonneg t]) h2σ.le).trans_eq ?_; field_simp [hσ2_ne]; ring
    have hdom_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s₂ ^ 2 / (2 * σ ^ 2)) *
        Real.exp (-(s₂ / σ ^ 2 * t))) (Set.Ioi 0) volume := by
      have hval := integral_exp_neg_mul_Ioi_local hrate_pos
      have hint_base : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s₂ / σ ^ 2 * t)))
          (Set.Ioi 0) volume := by
        by_contra hnot; rw [integral_undef hnot] at hval
        exact inv_ne_zero hrate_pos.ne' hval.symm
      exact hint_base.const_mul _
    have hanti : Antitone (fun t : ℝ ↦ Pbar {y | μ₀ + (s₂ + t) < L y}) :=
      fun a b hab ↦ measure_mono fun y (hy : μ₀ + (s₂ + b) < L y) ↦
        (show μ₀ + (s₂ + a) < L y by linarith)
    have hmeas_tail : IntegrableOn (fun t : ℝ ↦ Pbar.real {y | μ₀ + (s₂ + t) < L y})
        (Set.Ioi 0) volume := by
      refine hdom_int.mono' hanti.measurable.ennreal_toReal.aestronglyMeasurable ?_
      exact (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact htail_dom ht
    have hmono := setIntegral_mono_on hmeas_tail hdom_int measurableSet_Ioi fun _ ht ↦ htail_dom ht
    rw [integral_const_mul, integral_exp_neg_mul_Ioi_local hrate_pos, inv_div] at hmono
    have hexp_s₂ : Real.exp (-s₂ ^ 2 / (2 * σ ^ 2)) = (Real.exp 1 + σ / δTilde)⁻¹ := by
      have hs₂_sq : s₂ ^ 2 / (2 * σ ^ 2) = Real.log (Real.exp 1 + σ / δTilde) := by
        calc (σ * Real.sqrt B₂) ^ 2 / (2 * σ ^ 2) = σ ^ 2 * B₂ / (2 * σ ^ 2) := by
              rw [mul_pow, Real.sq_sqrt hB₂_nn]
          _ = B₂ / 2 := by field_simp [hσ2_ne]
          _ = Real.log (Real.exp 1 + σ / δTilde) := by dsimp [B₂]; ring
      rw [neg_div, hs₂_sq, Real.exp_neg, Real.exp_log (by positivity)]
    rw [hexp_s₂] at hmono
    have hint_bound : (∫ t in Set.Ioi (0 : ℝ), Pbar.real {y | μ₀ + (s₂ + t) < L y}) ≤ δTilde := by
      refine hmono.trans ?_
      have h1 : (Real.exp 1 + σ / δTilde)⁻¹ ≤ (σ / δTilde)⁻¹ :=
        inv_anti₀ (div_pos hσ_pos hδT₀) (by linarith [Real.exp_pos 1])
      have h2 : σ ^ 2 / s₂ ≤ σ := by
        rw [div_le_iff₀ hs₂_pos, sq]; exact mul_le_mul_of_nonneg_left hs₂_gt_σ.le hσ_pos.le
      calc (Real.exp 1 + σ / δTilde)⁻¹ * (σ ^ 2 / s₂) ≤ (σ / δTilde)⁻¹ * σ :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = δTilde := by rw [inv_div, div_mul_cancel₀ _ hσ_pos.ne']
    have hstep := (hhockey ε₂ hS).trans
      (integral_mono ((hbase_int ε₂).indicator (measurableSet_lt measurable_const hL_meas))
        hf₂_int h_ind_le)
    rw [hlayer] at hstep; linarith [hstep.trans hint_bound]
  · have hlog3_pos : 0 < Real.log (1 / δTilde) := Real.log_pos ((one_lt_div hδT₀).mpr hδT₁)
    set B₃ : ℝ := 2 * Real.log (1 / δTilde)
    have hB₃_nn : 0 ≤ B₃ := by dsimp [B₃]; linarith
    set s₃ : ℝ := σ * Real.sqrt B₃
    have hε₃_eq : ε₃ = μ₀ + s₃ := by dsimp [ε₃, s₃, B₃, σ]; rw [hsqrt_rewrite hlog3_pos.le]
    have hs₃_nn : 0 ≤ s₃ := by positivity
    have h_ind_le_one : ∀ y,
        ({y | ε₃ < L y}.indicator fun y ↦ 1 - Real.exp (ε₃ - L y)) y ≤
          ({y | ε₃ < L y}.indicator fun _ ↦ (1 : ℝ)) y := fun y ↦ by
      by_cases hy : y ∈ {y | ε₃ < L y}
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; linarith [Real.exp_pos (ε₃ - L y)]
      · simp [hy]
    have hE₃_meas : MeasurableSet {y | ε₃ < L y} := measurableSet_lt measurable_const hL_meas
    have hstep := (hhockey ε₃ hS).trans
      (integral_mono ((hbase_int ε₃).indicator hE₃_meas)
        ((integrable_const (1 : ℝ)).indicator hE₃_meas) h_ind_le_one)
    have hind_eval : (∫ y, ({y | ε₃ < L y}.indicator fun _ ↦ (1 : ℝ)) y ∂Pbar) =
        Pbar.real {y | μ₀ + s₃ < L y} := by
      rw [integral_indicator_const _ hE₃_meas, smul_eq_mul, mul_one, hε₃_eq]
    rw [hind_eval] at hstep
    have hexp_s₃ : Real.exp (-s₃ ^ 2 / (2 * σ ^ 2)) = δTilde := by
      have hs₃_sq : s₃ ^ 2 / (2 * σ ^ 2) = Real.log (1 / δTilde) := by
        calc (σ * Real.sqrt B₃) ^ 2 / (2 * σ ^ 2) = σ ^ 2 * B₃ / (2 * σ ^ 2) := by
              rw [mul_pow, Real.sq_sqrt hB₃_nn]
          _ = B₃ / 2 := by field_simp [hσ2_ne]
          _ = Real.log (1 / δTilde) := by dsimp [B₃]; ring
      rw [neg_div, hs₃_sq, Real.exp_neg, Real.exp_log (div_pos one_pos hδT₀), one_div, inv_inv]
    linarith [hstep.trans ((htail hs₃_nn).trans_eq hexp_s₃)]

private lemma pure_adaptiveKernelCompose_kov {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace.CountablyGenerated Θ] {k : ℕ} {ε δTilde : ℝ}
    (hε : 0 ≤ ε) (hδT₀ : 0 < δTilde) (hδT₁ : δTilde < 1)
    {κ η : (i : Fin k) → Kernel (Fin i → Θ) Θ}
    [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (η i)]
    (h : ∀ i h, InformationTheory.IsApproxIndistinguishable ε 0 (κ i h) (η i h)) :
    InformationTheory.IsApproxIndistinguishable
      (InformationTheory.kovCompositionEps k ε δTilde) δTilde
      (PaperLib.InformationTheory.adaptiveKernelCompose k κ)
      (PaperLib.InformationTheory.adaptiveKernelCompose k η) := by
  by_cases hk : 0 < k
  · rcases eq_or_lt_of_le hε with rfl | hε_pos
    · have hzero : InformationTheory.kovCompositionEps k 0 δTilde = 0 := by
        simp [InformationTheory.kovCompositionEps_apply]
      rw [hzero]
      have hlin := InformationTheory.IsApproxIndistinguishable.adaptiveKernelCompose_linear
        k 0 0 κ η h
      rw [mul_zero] at hlin
      exact hlin.mono le_rfl hδT₀.le
    · have hbranch1 : InformationTheory.IsApproxIndistinguishable ((k : ℝ) * ε) δTilde
          (PaperLib.InformationTheory.adaptiveKernelCompose k κ)
          (PaperLib.InformationTheory.adaptiveKernelCompose k η) := by
        have hlin := InformationTheory.IsApproxIndistinguishable.adaptiveKernelCompose_linear
          k ε 0 κ η h
        rw [mul_zero] at hlin
        exact hlin.mono le_rfl hδT₀.le
      have hfwd := pure_adaptiveKernelCompose_le_branch2_and_branch3 hk hε_pos hδT₀ hδT₁ h
      have hbwd := pure_adaptiveKernelCompose_le_branch2_and_branch3 hk hε_pos hδT₀ hδT₁
        fun i h' ↦ (h i h').symm
      have hbranch2 : InformationTheory.IsApproxIndistinguishable
          ((k : ℝ) * ε * ((Real.exp ε - 1) / (Real.exp ε + 1)) +
            ε * Real.sqrt (2 * (k : ℝ) *
              Real.log (Real.exp 1 + Real.sqrt ((k : ℝ) * ε ^ 2) / δTilde)))
          δTilde
          (PaperLib.InformationTheory.adaptiveKernelCompose k κ)
          (PaperLib.InformationTheory.adaptiveKernelCompose k η) := by
        rw [InformationTheory.isApproxIndistinguishable_iff_forall]
        exact fun S hS ↦
          (InformationTheory.approxIndistinguishableReal_iff _ _ _ _).mpr
            ⟨(hfwd S hS).1, (hbwd S hS).1⟩
      have hbranch3 : InformationTheory.IsApproxIndistinguishable
          ((k : ℝ) * ε * ((Real.exp ε - 1) / (Real.exp ε + 1)) +
            ε * Real.sqrt (2 * (k : ℝ) * Real.log (1 / δTilde)))
          δTilde
          (PaperLib.InformationTheory.adaptiveKernelCompose k κ)
          (PaperLib.InformationTheory.adaptiveKernelCompose k η) := by
        rw [InformationTheory.isApproxIndistinguishable_iff_forall]
        exact fun S hS ↦
          (InformationTheory.approxIndistinguishableReal_iff _ _ _ _).mpr
            ⟨(hfwd S hS).2, (hbwd S hS).2⟩
      rw [InformationTheory.kovCompositionEps_apply]
      set e2 : ℝ := (k : ℝ) * ε * ((Real.exp ε - 1) / (Real.exp ε + 1)) +
        ε * Real.sqrt (2 * (k : ℝ) *
          Real.log (Real.exp 1 + Real.sqrt ((k : ℝ) * ε ^ 2) / δTilde))
      set e3 : ℝ := (k : ℝ) * ε * ((Real.exp ε - 1) / (Real.exp ε + 1)) +
        ε * Real.sqrt (2 * (k : ℝ) * Real.log (1 / δTilde))
      rcases min_choice ((k : ℝ) * ε) (min e2 e3) with hmin1 | hmin1
      · rwa [hmin1]
      · rw [hmin1]
        rcases min_choice e2 e3 with hmin2 | hmin2
        · rwa [hmin2]
        · rwa [hmin2]
  · obtain rfl : k = 0 := by omega
    rw [InformationTheory.kovCompositionEps_zero_left]
    have hlin := InformationTheory.IsApproxIndistinguishable.adaptiveKernelCompose_linear
      0 ε 0 κ η h
    rw [Nat.cast_zero, zero_mul, zero_mul] at hlin
    exact hlin.mono le_rfl hδT₀.le

private lemma compProd_of_forall_eq_smul_add_smul {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (K K₁ K₂ : Kernel α β)
    [IsSFiniteKernel K] [IsSFiniteKernel K₁] [IsSFiniteKernel K₂]
    {a b : ℝ≥0∞} (hK : ∀ x, K x = a • K₁ x + b • K₂ x) :
    μ ⊗ₘ K = a • (μ ⊗ₘ K₁) + b • (μ ⊗ₘ K₂) := by
  ext s hs
  rw [Measure.compProd_apply hs, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    Measure.compProd_apply hs, Measure.compProd_apply hs, smul_eq_mul, smul_eq_mul,
    ← lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hs),
    ← lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hs),
    ← lintegral_add_left ((Kernel.measurable_kernel_prodMk_left hs).const_mul a)]
  refine lintegral_congr fun x ↦ ?_
  simp [hK x, smul_eq_mul]

private lemma adaptiveKernelCompose_mixture_decomp {Θ : Type*} [MeasurableSpace Θ] {δ₀ : ℝ}
    (hδ₀ : 0 ≤ δ₀) (hδ₁ : δ₀ ≤ 1) :
    ∀ (k : ℕ) (κ κ' κ_rem : (i : Fin k) → Kernel (Fin i → Θ) Θ)
      [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (κ' i)] [∀ i, IsMarkovKernel (κ_rem i)],
      (∀ i h, κ i h = ENNReal.ofReal (1 - δ₀) • κ' i h + ENNReal.ofReal δ₀ • κ_rem i h) →
      ∃ R : Measure (Fin k → Θ), IsProbabilityMeasure R ∧
        PaperLib.InformationTheory.adaptiveKernelCompose k κ =
          ENNReal.ofReal ((1 - δ₀) ^ k) •
            PaperLib.InformationTheory.adaptiveKernelCompose k κ' +
            ENNReal.ofReal (1 - (1 - δ₀) ^ k) • R
  | 0, κ, κ', _, _, _, _, _ => by
    rw [PaperLib.InformationTheory.adaptiveKernelCompose_zero,
      PaperLib.InformationTheory.adaptiveKernelCompose_zero]
    exact ⟨Measure.dirac Fin.elim0, inferInstance, by simp⟩
  | k + 1, κ, κ', κ_rem, hκ, hκ', hκ_rem, hdecomp => by
    let κ_pre : (i : Fin k) → Kernel (Fin i → Θ) Θ := fun i ↦ κ i.castSucc
    let κ'_pre : (i : Fin k) → Kernel (Fin i → Θ) Θ := fun i ↦ κ' i.castSucc
    let κr_pre : (i : Fin k) → Kernel (Fin i → Θ) Θ := fun i ↦ κ_rem i.castSucc
    have _ : ∀ i, IsMarkovKernel (κ_pre i) := fun i ↦ hκ i.castSucc
    have _ : ∀ i, IsMarkovKernel (κ'_pre i) := fun i ↦ hκ' i.castSucc
    have _ : ∀ i, IsMarkovKernel (κr_pre i) := fun i ↦ hκ_rem i.castSucc
    obtain ⟨R_pre, _, h_ih⟩ :=
      adaptiveKernelCompose_mixture_decomp hδ₀ hδ₁ k κ_pre κ'_pre κr_pre
        fun i h ↦ hdecomp i.castSucc h
    let P'_pre := PaperLib.InformationTheory.adaptiveKernelCompose k κ'_pre
    let κ₀ := κ (Fin.last k); let κ'₀ := κ' (Fin.last k); let κr₀ := κ_rem (Fin.last k)
    let e := PaperLib.InformationTheory.finSnocMeasurableEquiv Θ k
    have h1m_nn : 0 ≤ 1 - δ₀ := sub_nonneg.mpr hδ₁
    have hpow_nn : 0 ≤ (1 - δ₀) ^ k := pow_nonneg h1m_nn k
    have h1mpow_nn : 0 ≤ 1 - (1 - δ₀) ^ k :=
      sub_nonneg.mpr (pow_le_one₀ h1m_nn (sub_le_self 1 hδ₀))
    have hrem_mass_nn : 0 ≤ 1 - (1 - δ₀) ^ (k + 1) :=
      sub_nonneg.mpr (pow_le_one₀ h1m_nn (sub_le_self 1 hδ₀))
    have h_expand_prod :
        (PaperLib.InformationTheory.adaptiveKernelCompose k κ_pre) ⊗ₘ κ₀ =
          ENNReal.ofReal ((1 - δ₀) ^ (k + 1)) • (P'_pre ⊗ₘ κ'₀) +
            (ENNReal.ofReal ((1 - δ₀) ^ k * δ₀) • (P'_pre ⊗ₘ κr₀) +
              ENNReal.ofReal (1 - (1 - δ₀) ^ k) • (R_pre ⊗ₘ κ₀)) := by
      rw [h_ih]
      change (ENNReal.ofReal ((1 - δ₀) ^ k) • P'_pre +
          ENNReal.ofReal (1 - (1 - δ₀) ^ k) • R_pre) ⊗ₘ κ₀ = _
      rw [Measure.compProd_add_left, Measure.compProd_smul_left, Measure.compProd_smul_left,
        compProd_of_forall_eq_smul_add_smul P'_pre κ₀ κ'₀ κr₀ (hdecomp (Fin.last k)),
        smul_add, smul_smul, smul_smul, ← ENNReal.ofReal_mul hpow_nn,
        ← ENNReal.ofReal_mul hpow_nn, pow_succ, add_assoc]
    have h_expand : PaperLib.InformationTheory.adaptiveKernelCompose (k + 1) κ =
        ENNReal.ofReal ((1 - δ₀) ^ (k + 1)) •
          PaperLib.InformationTheory.adaptiveKernelCompose (k + 1) κ' +
          (ENNReal.ofReal ((1 - δ₀) ^ k * δ₀) • (P'_pre ⊗ₘ κr₀).map e +
            ENNReal.ofReal (1 - (1 - δ₀) ^ k) • (R_pre ⊗ₘ κ₀).map e) := by
      rw [PaperLib.InformationTheory.adaptiveKernelCompose_succ,
        PaperLib.InformationTheory.adaptiveKernelCompose_succ, h_expand_prod,
        Measure.map_add _ _ e.measurable, Measure.map_add _ _ e.measurable,
        Measure.map_smul _ e.measurable.aemeasurable,
        Measure.map_smul _ e.measurable.aemeasurable,
        Measure.map_smul _ e.measurable.aemeasurable]
    by_cases hrem0 : 1 - (1 - δ₀) ^ (k + 1) = 0
    · have hδ_zero : δ₀ = 0 := by
        have hp1 : (1 - δ₀) ^ (k + 1) = 1 := by linarith
        by_contra hcon
        have hlt : (1 - δ₀) ^ (k + 1) < 1 :=
          pow_lt_one₀ h1m_nn (by linarith [lt_of_le_of_ne hδ₀ (Ne.symm hcon)]) (by omega)
        linarith
      subst hδ_zero
      refine ⟨(P'_pre ⊗ₘ κr₀).map e,
        (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance, ?_⟩
      rw [h_expand, hrem0]; simp
    have hrem_pos : 0 < 1 - (1 - δ₀) ^ (k + 1) := lt_of_le_of_ne hrem_mass_nn (Ne.symm hrem0)
    let M_rem : Measure (Fin (k + 1) → Θ) :=
      ENNReal.ofReal ((1 - δ₀) ^ k * δ₀) • (P'_pre ⊗ₘ κr₀).map e +
        ENNReal.ofReal (1 - (1 - δ₀) ^ k) • (R_pre ⊗ₘ κ₀).map e
    have hM_mass : M_rem Set.univ = ENNReal.ofReal (1 - (1 - δ₀) ^ (k + 1)) := by
      have hp1 : IsProbabilityMeasure ((P'_pre ⊗ₘ κr₀).map e) :=
        (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
      have hp2 : IsProbabilityMeasure ((R_pre ⊗ₘ κ₀).map e) :=
        (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
      simp only [M_rem, _root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one,
        ← ENNReal.ofReal_add (mul_nonneg hpow_nn hδ₀) h1mpow_nn]
      congr 1; ring
    let R : Measure (Fin (k + 1) → Θ) := ENNReal.ofReal ((1 - (1 - δ₀) ^ (k + 1))⁻¹) • M_rem
    have hR_prob' : IsProbabilityMeasure R := ⟨by
      rw [_root_.smul_apply, hM_mass, smul_eq_mul,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hrem_pos.le),
        inv_mul_cancel₀ hrem_pos.ne', ENNReal.ofReal_one]⟩
    refine ⟨R, hR_prob', ?_⟩
    rw [h_expand]; congr 1
    dsimp only [R]
    rw [smul_smul, ← ENNReal.ofReal_mul hrem_pos.le, mul_inv_cancel₀ hrem_pos.ne',
      ENNReal.ofReal_one, one_smul]

/-- **Interactive adaptive KOV indistinguishability**: if two $k$-step adaptive Markov-kernel
sequences $\kappa_i, \eta_i$ on a countably generated space $\Theta$ are
$(\varepsilon_0, \delta_0)$-indistinguishable at every prefix $h : \mathrm{Fin}\,i \to \Theta$,
then their adaptive transcripts `adaptiveKernelCompose k κ` and `adaptiveKernelCompose k η` are
$(\varepsilon_{\mathrm{KOV}}(k, \varepsilon_0, \tilde\delta),
\delta_{\mathrm{KOV}}(k, \delta_0, \tilde\delta))$-indistinguishable for every
$\tilde\delta \in (0, 1)$. -/
theorem adaptiveKernelCompose_kov_indistinguishable {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace.CountablyGenerated Θ] {k : ℕ} {ε₀ δ₀ δTilde : ℝ}
    {κ η : (i : Fin k) → Kernel (Fin i → Θ) Θ}
    [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (η i)]
    (hε₀ : 0 ≤ ε₀) (hδ₀ : 0 ≤ δ₀) (hδ₁ : δ₀ < 1) (hδT₀ : 0 < δTilde) (hδT₁ : δTilde < 1)
    (hInd : ∀ i h, InformationTheory.IsApproxIndistinguishable ε₀ δ₀ (κ i h) (η i h)) :
    InformationTheory.IsApproxIndistinguishable
      (InformationTheory.kovCompositionEps k ε₀ δTilde)
      (InformationTheory.kovCompositionDelta k δ₀ δTilde)
      (PaperLib.InformationTheory.adaptiveKernelCompose k κ)
      (PaperLib.InformationTheory.adaptiveKernelCompose k η) := by
  have : MeasurableSpace.CountablyGenerated (Fin k → Θ) := countablyGenerated_finFun k
  choose κ' η' κ_rem η_rem hκ' hη' hκr hηr hInd' hκ_eq hη_eq using
    fun i ↦ InformationTheory.kernel_approxIndistinguishable_pure_decomposition
      (κ i) (η i) hε₀ hδ₀ hδ₁.le (hInd i)
  obtain ⟨RP, _, hP_eq⟩ := adaptiveKernelCompose_mixture_decomp hδ₀ hδ₁.le k κ κ' κ_rem hκ_eq
  obtain ⟨RQ, _, hQ_eq⟩ := adaptiveKernelCompose_mixture_decomp hδ₀ hδ₁.le k η η' η_rem hη_eq
  have hpure := pure_adaptiveKernelCompose_kov hε₀ hδT₀ hδT₁ hInd'
  set ε : ℝ := InformationTheory.kovCompositionEps k ε₀ δTilde
  set p : ℝ := (1 - δ₀) ^ k
  have h1m_nn : 0 ≤ 1 - δ₀ := sub_nonneg.mpr hδ₁.le
  have hp_nn : 0 ≤ p := pow_nonneg h1m_nn k
  have hp_le : p ≤ 1 := pow_le_one₀ h1m_nn (sub_le_self 1 hδ₀)
  have h1mp_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp_le
  have h_real_mix : ∀ (M M' R : Measure (Fin k → Θ)) [IsProbabilityMeasure M']
      [IsProbabilityMeasure R],
      M = ENNReal.ofReal p • M' + ENNReal.ofReal (1 - p) • R →
      ∀ E : Set (Fin k → Θ), M.real E = p * M'.real E + (1 - p) * R.real E := by
    intro M M' R _ _ hM E
    rw [hM, measureReal_def, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
      smul_eq_mul, ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top M' E))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top R E)), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hp_nn, ENNReal.toReal_ofReal h1mp_nn,
      measureReal_def, measureReal_def]
  have h_side : ∀ {M M' N N' RM RN : Measure (Fin k → Θ)}
      [IsProbabilityMeasure M'] [IsProbabilityMeasure N']
      [IsProbabilityMeasure RM] [IsProbabilityMeasure RN],
      M = ENNReal.ofReal p • M' + ENNReal.ofReal (1 - p) • RM →
      N = ENNReal.ofReal p • N' + ENNReal.ofReal (1 - p) • RN →
      InformationTheory.IsApproxIndistinguishable ε δTilde M' N' →
      ∀ E : Set (Fin k → Θ), MeasurableSet E →
        M.real E ≤ Real.exp ε * N.real E +
          InformationTheory.kovCompositionDelta k δ₀ δTilde := by
    intro M M' N N' RM RN _ _ _ _ hM hN hM'N' E hE
    rw [h_real_mix M M' RM hM E, h_real_mix N N' RN hN E]
    have h1 := (hM'N'.approxIndistinguishableReal hE).1
    have hRM1 : RM.real E ≤ 1 := (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
    have hdelta_eq : p * δTilde + (1 - p) =
        InformationTheory.kovCompositionDelta k δ₀ δTilde := by
      rw [InformationTheory.kovCompositionDelta_apply]; dsimp only [p]; ring
    calc
      p * M'.real E + (1 - p) * RM.real E
          ≤ p * (Real.exp ε * N'.real E + δTilde) + (1 - p) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hp_nn)
              (mul_le_mul_of_nonneg_left hRM1 h1mp_nn)
      _ = Real.exp ε * (p * N'.real E) + (p * δTilde + (1 - p)) := by ring
      _ ≤ Real.exp ε * (p * N'.real E + (1 - p) * RN.real E) +
            InformationTheory.kovCompositionDelta k δ₀ δTilde :=
            add_le_add (mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_right (mul_nonneg h1mp_nn measureReal_nonneg)) (Real.exp_pos ε).le)
              (by linarith [hdelta_eq])
  rw [InformationTheory.isApproxIndistinguishable_iff_forall]
  intro E hE
  exact ⟨h_side hP_eq hQ_eq hpure E hE, h_side hQ_eq hP_eq hpure.symm E hE⟩

end Papers.arxiv_2502_04045
