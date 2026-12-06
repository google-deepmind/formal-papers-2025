module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Elie Attal, Dimitri
   Sotnikov, "Efficient Simulation of Hawkes Processes using their Affine Volterra Structure",
   arXiv:2511.13554, https://arxiv.org/abs/2511.13554. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.Analysis.IntegralEquation.MeasureResolvent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Volterra Convolution, Resolvents, and Resolvent Intensity Representation

Core Volterra kernel/resolvent calculus and discrete grid weights for Abi Jaber, Attal, and
Sotnikov (`arXiv:2511.13554`).

## Main declarations

* `Papers.«arxiv-2511.13554».kernelConv`, `Papers.«arxiv-2511.13554».integratedKernel`,
  `Papers.«arxiv-2511.13554».IsVolterraResolventOn`,
  `Papers.«arxiv-2511.13554».exists_resolvent_of_integrableOn`,
  `Papers.«arxiv-2511.13554».volterra_linear_eq_iff`
* `Papers.«arxiv-2511.13554».resolventG0`,
  `Papers.«arxiv-2511.13554».integratedIntensity_resolvent_iff`
* `Papers.«arxiv-2511.13554».stepGridPt`, `Papers.«arxiv-2511.13554».stepWeight`,
  `Papers.«arxiv-2511.13554».quadAlphaFun`

## Source correspondence

* Appendix A: Section 1.
* Subsection 4.3 (Proposition 4.2 / Equation (4.2)): Section 2.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_13554

/-! ### 1. Causal Volterra Convolution, Resolvents, and Finite-Horizon Existence -/

section VolterraConvolution

/-- Causal Volterra convolution `(R * K)(t) = ∫ s in 0..t, R (t - s) * K s`. -/
@[nolint defsWithUnderscore]
def kernelConv (R K : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, R (t - s) * K s

theorem kernelConv_def (R K : ℝ → ℝ) (t : ℝ) :
    kernelConv R K t = ∫ s in (0 : ℝ)..t, R (t - s) * K s := by
  unfold kernelConv; rfl

@[simp, grind =]
theorem kernelConv_zero (R K : ℝ → ℝ) : kernelConv R K 0 = 0 := by
  simp [kernelConv_def]

@[simp, grind =]
theorem kernelConv_zero_left (K : ℝ → ℝ) (t : ℝ) : kernelConv 0 K t = 0 := by
  simp [kernelConv_def]

@[simp, grind =]
theorem kernelConv_zero_right (R : ℝ → ℝ) (t : ℝ) : kernelConv R 0 t = 0 := by
  simp [kernelConv_def]

/-- Integrated kernel `K̄(t) = ∫ s in 0..t, K s`. -/
@[nolint defsWithUnderscore]
def integratedKernel (K : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, K s

theorem integratedKernel_def (K : ℝ → ℝ) (t : ℝ) :
    integratedKernel K t = ∫ s in (0 : ℝ)..t, K s := by
  unfold integratedKernel; rfl

@[simp, grind =]
theorem integratedKernel_zero (K : ℝ → ℝ) : integratedKernel K 0 = 0 := by
  simp [integratedKernel_def]

/-- Commutativity of `kernelConv` by change of variables `s ↦ t - s`. -/
theorem kernelConv_comm (R K : ℝ → ℝ) (t : ℝ) :
    kernelConv R K t = kernelConv K R t := by
  rw [kernelConv_def, kernelConv_def]
  have h := intervalIntegral.integral_comp_sub_left (fun x ↦ R x * K (t - x)) t (a := 0) (b := t)
  simp only [sub_self, sub_zero, sub_sub_cancel] at h
  rw [h]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [mul_comm]

theorem kernelConv_congr_Ioo {R₁ R₂ K₁ K₂ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hR : EqOn R₁ R₂ (Ioo 0 t)) (hK : EqOn K₁ K₂ (Ioo 0 t)) :
    kernelConv R₁ K₁ t = kernelConv R₂ K₂ t := by
  rw [kernelConv_def, kernelConv_def, intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le ht, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [hR ⟨sub_pos.mpr hs.2, sub_lt_self t hs.1⟩, hK hs]

/-- `R` is a finite-horizon Volterra resolvent of the second kind for `K` on `[0, T]` when both
`K` and `R` are Lebesgue integrable on `(0, T]` and `R * K = R - K` a.e. on `(0, T]`. -/
@[expose, nolint defsWithUnderscore] def IsVolterraResolventOn (T : ℝ) (K R : ℝ → ℝ) : Prop :=
  IntegrableOn K (Ioc 0 T) ∧ IntegrableOn R (Ioc 0 T) ∧
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), kernelConv R K t = R t - K t

theorem isVolterraResolventOn_def (T : ℝ) (K R : ℝ → ℝ) :
    IsVolterraResolventOn T K R =
      (IntegrableOn K (Ioc 0 T) ∧ IntegrableOn R (Ioc 0 T) ∧
        ∀ᵐ t ∂volume.restrict (Ioc 0 T), kernelConv R K t = R t - K t) := by
  unfold IsVolterraResolventOn; rfl

private lemma integrable_kernelConv_and_integral_Ioc {R K : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hR : IntegrableOn R (Ioc 0 T)) (hK : IntegrableOn K (Ioc 0 T)) :
    IntegrableOn (kernelConv R K) (Ioc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∫ w in Ioc 0 t, kernelConv R K w =
        ∫ s in Ioc 0 t, (∫ u in Ioc 0 (t - s), R u) * K s := by
  let R₀ : ℝ → ℝ := (Ioc 0 T).indicator R
  let K₀ : ℝ → ℝ := (Ioc 0 T).indicator K
  have hprod : Integrable (fun p : ℝ × ℝ ↦ R₀ p.1 * K₀ p.2) (volume.prod volume) :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr hR).mul_prod
      ((integrable_indicator_iff measurableSet_Ioc).mpr hK)
  let Δ (t : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 ≤ t}
  have hΔ_meas (t : ℝ) : MeasurableSet (Δ t) :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))
  let F (t : ℝ) (p : ℝ × ℝ) : ℝ := (Δ t).indicator (fun q ↦ R₀ q.1 * K₀ q.2) p
  have hF_int (t : ℝ) : Integrable (F t) (volume.prod volume) := hprod.indicator (hΔ_meas t)
  let Φ : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    { toFun := fun p ↦ (p.1 + p.2, p.2), invFun := fun q ↦ (q.1 - q.2, q.2)
      left_inv := fun p ↦ by ext <;> simp, right_inv := fun q ↦ by ext <;> simp
      measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_snd
      measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd }
  have hmp : MeasurePreserving Φ (volume.prod volume) (volume.prod volume) := by
    refine ⟨Φ.measurable, Measure.ext_of_lintegral _ fun g hg ↦ ?_⟩
    rw [lintegral_map hg Φ.measurable]
    change ∫⁻ p : ℝ × ℝ, (g ∘ Φ) p ∂volume.prod volume = ∫⁻ q : ℝ × ℝ, g q ∂volume.prod volume
    rw [lintegral_prod_symm _ (hg.comp Φ.measurable).aemeasurable,
      lintegral_prod_symm _ hg.aemeasurable]
    exact lintegral_congr fun y ↦ by
      simpa [Φ] using MeasureTheory.lintegral_add_right_eq_self (μ := volume) (fun x ↦ g (x, y)) y
  have hshear (t : ℝ) (ht : t ∈ Icc 0 T) :
      IntegrableOn (kernelConv R K) (Ioc 0 t) ∧
        (∫ p : ℝ × ℝ, F t p ∂volume.prod volume) = ∫ w in Ioc 0 t, kernelConv R K w := by
    let G : ℝ × ℝ → ℝ := fun q ↦ F t (q.1 - q.2, q.2)
    have hG_int : Integrable G (volume.prod volume) :=
      (hmp.symm.integrable_comp_emb Φ.symm.measurableEmbedding).mpr (hF_int t)
    have hG_eq : ∀ q : ℝ × ℝ, G q = (Ioc 0 t).indicator
        (fun w ↦ (Ioo 0 w).indicator (fun s ↦ R (w - s) * K s) q.2) q.1 := by
      rintro ⟨w, s⟩; dsimp only [G, F, Δ, R₀, K₀]
      by_cases hw : w ∈ Ioc 0 t
      · rw [indicator_of_mem hw]
        by_cases hs : s ∈ Ioo 0 w
        · have hsT : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans (hw.2.trans ht.2)⟩
          have hwsT : w - s ∈ Ioc 0 T :=
            ⟨sub_pos.mpr hs.2, (sub_le_self w hs.1.le).trans (hw.2.trans ht.2)⟩
          rw [indicator_of_mem hs, indicator_of_mem (⟨sub_pos.mpr hs.2, hs.1, by linarith [hw.2]⟩ :
            (w - s, s) ∈ Δ t), indicator_of_mem hwsT, indicator_of_mem hsT]
        · have hnot : (w - s, s) ∉ Δ t := fun ⟨h1, h2, _⟩ ↦ hs ⟨h2, sub_pos.mp h1⟩
          rw [indicator_of_notMem hs, indicator_of_notMem hnot]
      · have hnot : (w - s, s) ∉ Δ t := fun ⟨h1, h2, h3⟩ ↦ hw ⟨by linarith, by linarith⟩
        rw [indicator_of_notMem hw, indicator_of_notMem hnot]
    have hG_swap : Integrable (fun q : ℝ × ℝ ↦ (Ioc 0 t).indicator
        (fun w ↦ (Ioo 0 w).indicator (fun s ↦ R (w - s) * K s) q.2) q.1) (volume.prod volume) :=
      hG_int.congr (ae_of_all _ hG_eq)
    have h_inner : (fun w ↦ ∫ y, (Ioc 0 t).indicator
        (fun w ↦ (Ioo 0 w).indicator (fun s ↦ R (w - s) * K s) y) w) =
        (Ioc 0 t).indicator (kernelConv R K) := by
      funext w; by_cases hw : w ∈ Ioc 0 t
      · simp only [indicator_of_mem hw, integral_indicator measurableSet_Ioo]
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hw.1.le]; rfl
      · simp [indicator_of_notMem hw]
    refine ⟨(integrable_indicator_iff measurableSet_Ioc).mp
      (h_inner ▸ hG_swap.integral_prod_left), ?_⟩
    rw [← hmp.symm.integral_comp' (g := F t)]
    change ∫ q : ℝ × ℝ, G q ∂volume.prod volume = _
    rw [integral_congr_ae (ae_of_all _ hG_eq), integral_prod _ hG_swap]
    exact (congrArg (fun f : ℝ → ℝ ↦ ∫ w, f w) h_inner).trans (integral_indicator measurableSet_Ioc)
  refine ⟨(hshear T ⟨hT, le_rfl⟩).1, fun t ht ↦ ?_⟩
  rw [← (hshear t ht).2, integral_prod_symm _ (hF_int t), ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  by_cases hs : s ∈ Ioc 0 t
  · simp only [indicator_of_mem hs]
    rw [← integral_mul_const, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only [F, Δ, R₀, K₀]
    by_cases hu : u ∈ Ioc 0 (t - s)
    · have huT : u ∈ Ioc 0 T := ⟨hu.1, (hu.2.trans (sub_le_self t hs.1.le)).trans ht.2⟩
      have hsT : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      rw [indicator_of_mem hu, indicator_of_mem (⟨hu.1, hs.1, by linarith [hu.2]⟩ : (u, s) ∈ Δ t),
        indicator_of_mem huT, indicator_of_mem hsT]
    · have hnot : (u, s) ∉ Δ t := fun ⟨h1, _, h3⟩ ↦ hu ⟨h1, by linarith⟩
      rw [indicator_of_notMem hu, indicator_of_notMem hnot]
  · rw [indicator_of_notMem hs]
    refine integral_eq_zero_of_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only [F, Δ]
    rw [indicator_of_notMem (fun (h : (u, s) ∈ Δ t) ↦ hs ⟨h.2.1, by linarith [h.1, h.2.2]⟩)]
    simp

private lemma signedMeasure_eq_of_Ioc_eq {T : ℝ} (hT : 0 ≤ T) {ν₁ ν₂ : SignedMeasure ℝ}
    (h1 : ν₁.restrict (Ioc 0 T) = ν₁) (h2 : ν₂.restrict (Ioc 0 T) = ν₂)
    (heq : ∀ t ∈ Icc 0 T, ν₁ (Ioc 0 t) = ν₂ (Ioc 0 t)) : ν₁ = ν₂ := by
  let A : Measure ℝ := ν₁.toJordanDecomposition.posPart + ν₂.toJordanDecomposition.negPart
  let B : Measure ℝ := ν₂.toJordanDecomposition.posPart + ν₁.toJordanDecomposition.negPart
  have hres (ν : SignedMeasure ℝ) (hν : ν.restrict (Ioc 0 T) = ν) :
      ν.toJordanDecomposition.posPart (Ioc 0 T)ᶜ = 0 ∧
        ν.toJordanDecomposition.negPart (Ioc 0 T)ᶜ = 0 := by
    have htv : ν.totalVariation (Ioc 0 T)ᶜ = 0 := by
      rw [SignedMeasure.totalVariation_eq_variation, ← hν,
        VectorMeasure.variation_restrict measurableSet_Ioc,
        Measure.restrict_apply measurableSet_Ioc.compl, compl_inter_self, measure_empty]
    exact ⟨le_antisymm ((Measure.le_add_right le_rfl _).trans htv.le) bot_le,
      le_antisymm ((Measure.le_add_left le_rfl _).trans htv.le) bot_le⟩
  have hA_c : A (Ioc 0 T)ᶜ = 0 := by simp [A, (hres ν₁ h1).1, (hres ν₂ h2).2]
  have hB_c : B (Ioc 0 T)ᶜ = 0 := by simp [B, (hres ν₂ h2).1, (hres ν₁ h1).2]
  have hAB : A = B := by
    refine Measure.ext_of_Iic A B fun t ↦ ?_
    have hsplit (M : Measure ℝ) (hM : M (Ioc 0 T)ᶜ = 0) : M (Iic t) = M (Iic t ∩ Ioc 0 T) := by
      rw [← measure_inter_add_sdiff (Iic t) (measurableSet_Ioc (a := 0) (b := T)),
        measure_mono_null (s := Iic t \ Ioc 0 T) (t := (Ioc 0 T)ᶜ) (fun _ hx ↦ hx.2) hM, add_zero]
    rw [hsplit A hA_c, hsplit B hB_c]
    have hcap {s : ℝ} : A (Ioc 0 s) = B (Ioc 0 s) ↔ ν₁ (Ioc 0 s) = ν₂ (Ioc 0 s) := by
      have he (ν : SignedMeasure ℝ) : ν (Ioc 0 s) = ν.toJordanDecomposition.posPart.real (Ioc 0 s) -
          ν.toJordanDecomposition.negPart.real (Ioc 0 s) :=
        ν.apply_eq_posPart_real_sub_negPart_real measurableSet_Ioc
      have hAr : A.real (Ioc 0 s) = ν₁.toJordanDecomposition.posPart.real (Ioc 0 s) +
          ν₂.toJordanDecomposition.negPart.real (Ioc 0 s) := by
        simp [A, measureReal_def, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      have hBr : B.real (Ioc 0 s) = ν₂.toJordanDecomposition.posPart.real (Ioc 0 s) +
          ν₁.toJordanDecomposition.negPart.real (Ioc 0 s) := by
        simp [B, measureReal_def, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      rw [← measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _),
        hAr, hBr, he ν₁, he ν₂]
      constructor <;> intro h <;> linarith
    rcases le_or_gt t 0 with ht0 | ht0
    · have hem : Iic t ∩ Ioc 0 T = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
        intro ⟨_, h2, _⟩; linarith
      simp [hem]
    · rcases le_or_gt t T with htT | htT
      · have he : Iic t ∩ Ioc 0 T = Ioc 0 t := by
          ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans htT⟩⟩
        rw [he]; exact hcap.mpr (heq t ⟨ht0.le, htT⟩)
      · have he : Iic t ∩ Ioc 0 T = Ioc 0 T := by
          ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.2.trans htT.le, h⟩⟩
        rw [he]; exact hcap.mpr (heq T ⟨hT, le_rfl⟩)
  ext E hE
  have hE' := congrArg (fun m : Measure ℝ ↦ m.real E) hAB
  simp only [A, B, measureReal_def, FunLike.coe_add, Pi.add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hE'
  rw [ν₁.apply_eq_posPart_real_sub_negPart_real hE,
    ν₂.apply_eq_posPart_real_sub_negPart_real hE]
  simp only [measureReal_def] at *; linarith

private lemma withDensityᵥ_restrict_of_subset {T : ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 T))
    {S : Set ℝ} (hS : MeasurableSet S) (hsub : Ioc 0 T ⊆ S) :
    ((volume.restrict (Ioc 0 T)).withDensityᵥ f).restrict S =
      (volume.restrict (Ioc 0 T)).withDensityᵥ f := by
  ext E hE; simp only [VectorMeasure.restrict_apply _ hS hE,
    withDensityᵥ_apply hf (hE.inter hS), withDensityᵥ_apply hf hE,
    Measure.restrict_restrict (hE.inter hS), Measure.restrict_restrict hE,
    Set.inter_assoc, Set.inter_eq_self_of_subset_right hsub]

private lemma withDensityᵥ_Ioc_eval {T t : ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 T))
    (ht : t ≤ T) :
    ((volume.restrict (Ioc 0 T)).withDensityᵥ f) (Ioc 0 t) = ∫ w in Ioc 0 t, f w := by
  rw [withDensityᵥ_apply hf measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc_right ht)]

private lemma withDensityᵥ_neg_eq {T : ℝ} {K : ℝ → ℝ} (hK : IntegrableOn K (Ioc 0 T)) :
    (volume.restrict (Ioc 0 T)).withDensityᵥ (-K) =
      -((volume.restrict (Ioc 0 T)).withDensityᵥ K) := by
  ext E hE; rw [neg_apply, withDensityᵥ_apply hK.neg hE, withDensityᵥ_apply hK hE]
  simp [integral_neg]

private lemma withDensityᵥ_signedConvMeasure_Ioc {R K : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hR : IntegrableOn R (Ioc 0 T)) (hK : IntegrableOn K (Ioc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    signedConvMeasure ((volume.restrict (Ioc 0 T)).withDensityᵥ R)
        ((volume.restrict (Ioc 0 T)).withDensityᵥ K) (Ioc 0 t) =
      ∫ w in Ioc 0 t, kernelConv R K w := by
  let r : SignedMeasure ℝ := (volume.restrict (Ioc 0 T)).withDensityᵥ R
  let μ : SignedMeasure ℝ := (volume.restrict (Ioc 0 T)).withDensityᵥ K
  have h1_m : Measurable ((Icc 0 T).domRestrict (fun _ : ℝ ↦ (1 : ℝ))) := measurable_const
  have h1_b : ∀ s ∈ Icc 0 T, |(1 : ℝ)| ≤ 1 := fun _ _ ↦ by norm_num
  have hlhs : signedConvFun (fun _ ↦ 1) (signedConvMeasure r μ) t =
      (signedConvMeasure r μ) (Ioc 0 t) := by
    rw [signedConvFun_apply, setIntegral_const, setIntegral_const, smul_eq_mul, mul_one,
      smul_eq_mul, mul_one, (signedConvMeasure r μ).apply_eq_posPart_real_sub_negPart_real
        measurableSet_Ioc]
  have hr_eval (s : ℝ) (hs : s ∈ Icc 0 T) :
      signedConvFun (fun _ ↦ 1) r s = ∫ u in Ioc 0 s, R u := by
    rw [signedConvFun_withDensityᵥ_Ioc h1_m h1_b hR hs]; simp
  have hF_m : Measurable ((Icc 0 T).domRestrict (signedConvFun (fun _ ↦ 1) r)) := by
    have hfun : signedConvFun (fun _ ↦ 1) r = fun s ↦
        r.toJordanDecomposition.posPart.real (Ioc 0 s) -
          r.toJordanDecomposition.negPart.real (Ioc 0 s) := by
      ext s; rw [signedConvFun_apply, setIntegral_const, setIntegral_const, smul_eq_mul, mul_one,
        smul_eq_mul, mul_one]
    have hm_mono (ν : Measure ℝ) [IsFiniteMeasure ν] :
        Measurable (fun s : ℝ ↦ ν.real (Ioc 0 s)) := Monotone.measurable fun _ _ hab ↦
      measureReal_mono (Ioc_subset_Ioc_right hab) (measure_ne_top _ _)
    exact (by rw [hfun]; exact (hm_mono _).sub (hm_mono _) :
      Measurable (signedConvFun (fun _ ↦ 1) r)).comp measurable_subtype_coe
  have hF_b : ∀ s ∈ Icc 0 T, |signedConvFun (fun _ ↦ 1) r s| ≤ ∫ u in Ioc 0 T, ‖R u‖ :=
    fun s hs ↦ by
      rw [hr_eval s hs, ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set hR.norm
        (ae_of_all _ fun _ ↦ norm_nonneg _) (Ioc_subset_Ioc_right hs.2).eventuallySubset)
  rw [← hlhs, ← signedConvFun_signedConvFun h1_m h1_b
      (withDensityᵥ_restrict_of_subset hR measurableSet_Ioi Ioc_subset_Ioi_self)
      (withDensityᵥ_restrict_of_subset hK measurableSet_Ioi Ioc_subset_Ioi_self) ht,
    signedConvFun_withDensityᵥ_Ioc hF_m hF_b hK ht]
  have hcongr : ∫ s in Ioc 0 t, signedConvFun (fun _ ↦ 1) r (t - s) * K s =
      ∫ s in Ioc 0 t, (∫ u in Ioc 0 (t - s), R u) * K s :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [hr_eval (t - s) ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1.le).trans ht.2⟩]
  rw [hcongr, (integrable_kernelConv_and_integral_Ioc hT hR hK).2 t ht]

private lemma ae_eq_of_withDensityᵥ_eq {T : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc 0 T)) (hg : IntegrableOn g (Ioc 0 T))
    (h : (volume.restrict (Ioc 0 T)).withDensityᵥ f =
      (volume.restrict (Ioc 0 T)).withDensityᵥ g) :
    f =ᵐ[volume.restrict (Ioc 0 T)] g := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := volume.restrict (Ioc 0 T))
    (fun _ _ _ ↦ hf.integrable.integrableOn) (fun _ _ _ ↦ hg.integrable.integrableOn)
    fun s hs _ ↦ ?_
  have hE := congrArg (fun ν : SignedMeasure ℝ ↦ ν s) h
  rwa [withDensityᵥ_apply hf hs, withDensityᵥ_apply hg hs] at hE

private lemma withDensityᵥ_eq_volterraMeasureResolvent {T : ℝ} (hT : 0 ≤ T) {K R : ℝ → ℝ}
    (hR : IsVolterraResolventOn T K R) :
    (volume.restrict (Ioc 0 T)).withDensityᵥ R =
      volterraMeasureResolvent ((volume.restrict (Ioc 0 T)).withDensityᵥ (-K)) T := by
  let μ : SignedMeasure ℝ := (volume.restrict (Ioc 0 T)).withDensityᵥ (-K)
  let r : SignedMeasure ℝ := (volume.restrict (Ioc 0 T)).withDensityᵥ R
  rw [eq_volterraMeasureResolvent_iff μ r T, isVolterraMeasureResolventOn_iff]
  have hr_res := withDensityᵥ_restrict_of_subset hR.2.1 measurableSet_Ioc subset_rfl
  have hμ_res := withDensityᵥ_restrict_of_subset hR.1.neg measurableSet_Ioc subset_rfl
  have hadd_res : (r + (signedConvMeasure r (μ.restrict (Ioc 0 T))).restrict (Ioc 0 T)).restrict
      (Ioc 0 T) = r + (signedConvMeasure r (μ.restrict (Ioc 0 T))).restrict (Ioc 0 T) := by
    rw [VectorMeasure.restrict_add, hr_res,
      VectorMeasure.restrict_restrict _ measurableSet_Ioc measurableSet_Ioc, inter_self]
  refine ⟨hr_res, signedMeasure_eq_of_Ioc_eq hT hadd_res
    (by rw [VectorMeasure.restrict_neg, VectorMeasure.restrict_restrict _ measurableSet_Ioc
      measurableSet_Ioc, inter_self]) fun t ht ↦ ?_⟩
  rw [add_apply, neg_apply, VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc_right ht.2),
    VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc_right ht.2), hμ_res,
    withDensityᵥ_Ioc_eval hR.2.1 ht.2]
  dsimp only [μ]
  rw [withDensityᵥ_neg_eq hR.1, signedConvMeasure_neg_right, neg_apply,
    withDensityᵥ_signedConvMeasure_Ioc hT hR.2.1 hR.1 ht, neg_apply, neg_neg,
    withDensityᵥ_Ioc_eval hR.1 ht.2, ← sub_eq_add_neg,
    ← integral_sub (hR.2.1.mono_set (Ioc_subset_Ioc_right ht.2))
      ((integrable_kernelConv_and_integral_Ioc hT hR.2.1 hR.1).1.mono_set
        (Ioc_subset_Ioc_right ht.2))]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  rw [← ae_restrict_iff' measurableSet_Ioc]
  exact (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hR.2.2).mono
    fun w hw ↦ by linarith

/-- **Existence of finite-horizon Volterra resolvent**: any `K ∈ L¹((0, T])` (`0 ≤ T`) admits a
resolvent `R ∈ L¹((0, T])` satisfying `IsVolterraResolventOn T K R`; if `K ≥ 0` on `(0, T]`,
then `R ≥ 0` on `(0, T]`. -/
theorem exists_resolvent_of_integrableOn {T : ℝ} (hT : 0 ≤ T) {K : ℝ → ℝ}
    (hK : IntegrableOn K (Ioc 0 T)) :
    ∃ R : ℝ → ℝ, IsVolterraResolventOn T K R ∧
      ((∀ s ∈ Ioc 0 T, 0 ≤ K s) → ∀ s, 0 ≤ R s) := by
  let μ : SignedMeasure ℝ := (volume.restrict (Ioc 0 T)).withDensityᵥ (-K)
  have hμ_ac : μ.restrict (Ioc 0 T) ≪ᵥ volume.toENNRealVectorMeasure :=
    VectorMeasure.AbsolutelyContinuous.mk fun E hE hvol ↦ by
      rw [Measure.toENNRealVectorMeasure_apply_measurable hE] at hvol
      rw [VectorMeasure.restrict_apply _ measurableSet_Ioc hE,
        withDensityᵥ_apply hK.neg (hE.inter measurableSet_Ioc)]
      exact setIntegral_measure_zero _ (measure_mono_null inter_subset_left
        (le_antisymm ((Measure.restrict_le_self E).trans hvol.le) bot_le))
  obtain ⟨R₀, hR₀_int, hr₀_eq⟩ := exists_withDensityᵥ_volterraMeasureResolvent hμ_ac
  let R : ℝ → ℝ := fun s ↦ max (R₀ s) 0
  have hR_int : IntegrableOn R (Ioc 0 T) := hR₀_int.sup (integrableOn_const measure_Ioc_lt_top.ne)
  have h_eq : ∀ t ∈ Icc 0 T,
      ∫ w in Ioc 0 t, (R₀ w - kernelConv R₀ K w) = ∫ w in Ioc 0 t, K w := fun t ht ↦ by
    have hres := congrArg (fun ν : SignedMeasure ℝ ↦ ν (Ioc 0 t))
      (isVolterraMeasureResolventOn_volterraMeasureResolvent μ T).2
    rw [add_apply, neg_apply, hr₀_eq, VectorMeasure.restrict_apply _ measurableSet_Ioc
        measurableSet_Ioc, inter_eq_self_of_subset_left (Ioc_subset_Ioc_right ht.2),
      VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc_right ht.2),
      withDensityᵥ_restrict_of_subset hK.neg measurableSet_Ioc subset_rfl,
      withDensityᵥ_Ioc_eval hR₀_int ht.2] at hres
    dsimp only [μ] at hres
    rw [withDensityᵥ_neg_eq hK, signedConvMeasure_neg_right, neg_apply,
      withDensityᵥ_signedConvMeasure_Ioc hT hR₀_int hK ht, neg_apply, neg_neg,
      withDensityᵥ_Ioc_eval hK ht.2] at hres
    rwa [← sub_eq_add_neg, ← integral_sub (hR₀_int.mono_set (Ioc_subset_Ioc_right ht.2))
      ((integrable_kernelConv_and_integral_Ioc hT hR₀_int hK).1.mono_set
        (Ioc_subset_Ioc_right ht.2))] at hres
  have h_ae : ∀ᵐ t ∂volume.restrict (Ioc 0 T), kernelConv R₀ K t = R₀ t - K t := by
    have hsub_int : IntegrableOn (R₀ - kernelConv R₀ K) (Ioc 0 T) :=
      hR₀_int.sub (integrable_kernelConv_and_integral_Ioc hT hR₀_int hK).1
    have hwd := ae_eq_of_withDensityᵥ_eq hsub_int hK
      (signedMeasure_eq_of_Ioc_eq hT
        (withDensityᵥ_restrict_of_subset hsub_int measurableSet_Ioc subset_rfl)
        (withDensityᵥ_restrict_of_subset hK measurableSet_Ioc subset_rfl)
        fun t ht ↦ by simp only [withDensityᵥ_Ioc_eval hsub_int ht.2,
          withDensityᵥ_Ioc_eval hK ht.2]; exact h_eq t ht)
    exact hwd.mono fun t ht ↦ by dsimp only [Pi.sub_apply] at ht; linarith
  by_cases hK_nn : ∀ s ∈ Ioc 0 T, 0 ≤ K s
  · have hμ_nonpos : ∀ E, MeasurableSet E → E ⊆ Ioc 0 T → μ E ≤ 0 := fun E hE hsub ↦ by
      rw [withDensityᵥ_apply hK.neg hE, Measure.restrict_restrict hE,
        inter_eq_self_of_subset_left hsub]
      change ∫ s in E, -K s ≤ 0
      rw [integral_neg, neg_nonpos]; exact setIntegral_nonneg hE fun s hs ↦ hK_nn s (hsub hs)
    have hR₀_nn : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] R₀ := by
      have _ := isFiniteMeasure_sum_posPart (-μ) T
      refine ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
        (fun _ _ _ ↦ hR₀_int.integrable.integrableOn) fun E hE _ ↦ ?_
      rw [← withDensityᵥ_apply hR₀_int hE, ← hr₀_eq,
        volterraMeasureResolvent_eq_toSignedMeasure_sum_of_neg hμ_nonpos,
        Measure.toSignedMeasure_apply_measurable hE]; exact ENNReal.toReal_nonneg
    have hR_ae : R =ᵐ[volume.restrict (Ioc 0 T)] R₀ := hR₀_nn.mono fun s hs ↦ max_eq_left hs
    have hkc_ae : ∀ t ∈ Ioc 0 T, kernelConv R K t = kernelConv R₀ K t := fun t ht ↦ by
      rw [kernelConv_def, kernelConv_def, intervalIntegral.integral_of_le ht.1.le,
        intervalIntegral.integral_of_le ht.1.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      have hsub := (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae
        ((ae_restrict_iff' measurableSet_Ioc).mp hR_ae)
      rw [← ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae (s := Ioo 0 t) hsub] with s hs_mem hs
      rw [hs ⟨sub_pos.mpr hs_mem.2, (sub_le_self t hs_mem.1.le).trans ht.2⟩]
    refine ⟨R, ⟨hK, hR_int, ?_⟩, fun _ s ↦ le_max_right _ _⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hR_ae, h_ae] with t ht h2 h3
    rw [hkc_ae t ht, h2, h3]
  · exact ⟨R₀, ⟨hK, hR₀_int, h_ae⟩, fun h ↦ absurd h hK_nn⟩

/-- **Uniqueness of the finite-horizon Volterra resolvent**: any two solutions of
`IsVolterraResolventOn T K ·` agree Lebesgue-a.e. on `(0, T]`. -/
theorem IsVolterraResolventOn.eq_ae {T : ℝ} (hT : 0 ≤ T) {K R₁ R₂ : ℝ → ℝ}
    (h1 : IsVolterraResolventOn T K R₁) (h2 : IsVolterraResolventOn T K R₂) :
    R₁ =ᵐ[volume.restrict (Ioc 0 T)] R₂ :=
  ae_eq_of_withDensityᵥ_eq h1.2.1 h2.2.1 <|
    (withDensityᵥ_eq_volterraMeasureResolvent hT h1).trans
      (withDensityᵥ_eq_volterraMeasureResolvent hT h2).symm

/-- **Two-sided linear Volterra equivalence**: for `0 ≤ T`, a resolvent pair `(K, R)` on `[0, T]`,
and bounded Borel functions `f, g` on `[0, T]`, `f = g + K * f` on `[0, T]` if and only if
`f = g + R * g` on `[0, T]`. -/
theorem volterra_linear_eq_iff {T Cf Cg : ℝ} (hT : 0 ≤ T) {K R f g : ℝ → ℝ}
    (hR : IsVolterraResolventOn T K R)
    (hf_meas : Measurable ((Icc 0 T).domRestrict f)) (hf_bdd : ∀ s ∈ Icc 0 T, |f s| ≤ Cf)
    (hg_meas : Measurable ((Icc 0 T).domRestrict g)) (hg_bdd : ∀ s ∈ Icc 0 T, |g s| ≤ Cg) :
    EqOn f (fun t ↦ g t + kernelConv K f t) (Icc 0 T) ↔
      EqOn f (fun t ↦ g t + kernelConv R g t) (Icc 0 T) := by
  let μ : SignedMeasure ℝ := (volume.restrict (Ioc 0 T)).withDensityᵥ (-K)
  have hr_eq := withDensityᵥ_eq_volterraMeasureResolvent hT hR
  have hconvK (t : ℝ) (ht : t ∈ Icc 0 T) : signedConvFun f μ t = -kernelConv K f t := by
    rw [show μ = -((volume.restrict (Ioc 0 T)).withDensityᵥ K) from withDensityᵥ_neg_eq hR.1,
      signedConvFun_neg_right, signedConvFun_withDensityᵥ_Ioc hf_meas hf_bdd hR.1 ht,
      kernelConv_comm, kernelConv_def, intervalIntegral.integral_of_le ht.1]
  have hconvR (t : ℝ) (ht : t ∈ Icc 0 T) :
      signedConvFun g (volterraMeasureResolvent μ T) t = kernelConv R g t := by
    rw [← hr_eq, signedConvFun_withDensityᵥ_Ioc hg_meas hg_bdd hR.2.1 ht, kernelConv_comm,
      kernelConv_def, intervalIntegral.integral_of_le ht.1]
  have hiff := signedConvFun_volterraMeasureResolvent_inv_iff hf_meas hf_bdd hg_meas hg_bdd μ
  constructor <;> intro h
  · have h1 : EqOn g (fun t ↦ f t + signedConvFun f μ t) (Icc 0 T) := fun t ht ↦ by
      dsimp only; rw [hconvK t ht]; linarith [h ht]
    intro t ht; dsimp only; linarith [hiff.mp h1 ht, hconvR t ht]
  · have h1 : EqOn f (fun t ↦ g t + signedConvFun g (volterraMeasureResolvent μ T) t) (Icc 0 T) :=
      fun t ht ↦ by dsimp only; rw [hconvR t ht]; exact h ht
    intro t ht; dsimp only; linarith [hiff.mpr h1 ht, hconvK t ht]

end VolterraConvolution

/-! ### 3. Resolvent Intensity Representation (Proposition 4.2 / Equation (4.2)) -/

section ResolventIntensity

/-- Resolvent baseline integrated intensity `G_0^R(t) = G_0(t) + (R * G_0)(t)`. -/
@[nolint defsWithUnderscore]
def resolventG0 (G₀ R : ℝ → ℝ) (t : ℝ) : ℝ :=
  G₀ t + kernelConv R G₀ t

theorem resolventG0_def (G₀ R : ℝ → ℝ) (t : ℝ) :
    resolventG0 G₀ R t = G₀ t + kernelConv R G₀ t := by
  unfold resolventG0; rfl

private lemma measurable_extend_Icc {T : ℝ} {f : ℝ → ℝ}
    (hf_meas : Measurable ((Icc 0 T).domRestrict f)) :
    Measurable ((Icc 0 T).indicator fun s ↦ if _ : s ∈ Icc 0 T then f s else 0) := by
  classical
  have hf' : Measurable (fun s ↦ if _ : s ∈ Icc 0 T then f s else 0) := fun E hE ↦ by
    have hpre : (fun s ↦ if _ : s ∈ Icc 0 T then f s else 0) ⁻¹' E =
        Subtype.val '' ((Icc 0 T).domRestrict f ⁻¹' E) ∪ (if 0 ∈ E then (Icc 0 T)ᶜ else ∅) := by
      ext s; simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists, Set.mem_Icc]
      by_cases hs : s ∈ Icc 0 T
      · by_cases h0 : 0 ∈ E <;> simp [hs, hs.1, hs.2, h0]
      · have hns : ¬(0 ≤ s ∧ s ≤ T) := hs
        by_cases h0 : 0 ∈ E <;> simp [hs, hns, h0]
    rw [hpre]
    refine ((MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr
      (hf_meas hE)).union (by split_ifs <;> simp [measurableSet_Icc.compl])
  exact hf'.indicator measurableSet_Icc

private lemma integrableOn_kernelConv_mul {T C : ℝ} {K f : ℝ → ℝ}
    (hK : IntegrableOn K (Ioc 0 T))
    (hf_meas : Measurable ((Icc 0 T).domRestrict f)) (hf_bdd : ∀ s ∈ Icc 0 T, |f s| ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s ↦ K (t - s)) (Ioc 0 t) ∧
      IntegrableOn (fun s ↦ K (t - s) * f s) (Ioc 0 t) := by
  have hsub_int : IntegrableOn (fun s ↦ K (t - s)) (Ioc 0 t) := by
    have hcomp := ((Measure.measurePreserving_sub_left volume t).integrable_comp_emb
      (MeasurableEquiv.subLeft t).measurableEmbedding).mpr
      ((integrable_indicator_iff measurableSet_Ioc).mpr (hK.mono_set (Ioc_subset_Ioc_right ht.2)))
    refine (integrable_indicator_iff measurableSet_Ioc).mp (hcomp.congr ?_)
    have h0 : ({0, t} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact (Set.toFinite ({0, t} : Set ℝ)).measure_zero volume
    filter_upwards [h0] with s hs
    have hst : s ≠ t := fun h ↦ hs (by simp [h])
    have hs0 : s ≠ 0 := fun h ↦ hs (by simp [h])
    by_cases h1 : s ∈ Ioc 0 t
    · have h2 : t - s ∈ Ioc 0 t := ⟨sub_pos.mpr (lt_of_le_of_ne h1.2 hst), sub_le_self t h1.1.le⟩
      simp [indicator_of_mem h1, indicator_of_mem h2]
    · have h2 : t - s ∉ Ioc 0 t := fun h2 ↦
        h1 ⟨lt_of_le_of_ne (by linarith [h2.2]) hs0.symm, by linarith [h2.1]⟩
      simp [indicator_of_notMem h1, indicator_of_notMem h2]
  let fm : ℝ → ℝ := (Icc 0 T).indicator fun s ↦ if _ : s ∈ Icc 0 T then f s else 0
  have hfm_bdd : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ‖fm s‖ ≤ max C 0 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      have hm : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      simp only [fm, indicator_of_mem hm, hm, ↓reduceDIte, Real.norm_eq_abs]
      exact (hf_bdd s hm).trans (le_max_left C 0)
  have hmul' : IntegrableOn (fun s ↦ fm s * K (t - s)) (Ioc 0 t) :=
    hsub_int.bdd_mul (measurable_extend_Icc hf_meas).aestronglyMeasurable hfm_bdd
  refine ⟨hsub_int, hmul'.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc⟩
  have hm : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
  simp only [fm, indicator_of_mem hm, hm, ↓reduceDIte]; ring

private lemma measurable_and_bdd_kernelConv {T C : ℝ} {K f : ℝ → ℝ}
    (hK : IntegrableOn K (Ioc 0 T))
    (hf_meas : Measurable ((Icc 0 T).domRestrict f)) (hf_bdd : ∀ s ∈ Icc 0 T, |f s| ≤ C) :
    Measurable ((Icc 0 T).domRestrict (kernelConv K f)) ∧
      ∀ t ∈ Icc 0 T, |kernelConv K f t| ≤ max C 0 * ∫ s in Ioc 0 T, ‖K s‖ := by
  let Km : ℝ → ℝ := (Ioc 0 T).indicator (hK.aestronglyMeasurable.mk K)
  have hKm_ae : Km =ᵐ[volume.restrict (Ioc 0 T)] K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hK.aestronglyMeasurable.ae_eq_mk]
      with s hs hmk; simpa [Km, indicator_of_mem hs] using hmk.symm
  let fm : ℝ → ℝ := (Icc 0 T).indicator fun s ↦ if _ : s ∈ Icc 0 T then f s else 0
  have hconv_eq : ∀ t ∈ Icc 0 T, kernelConv K f t =
      ∫ s : ℝ, if 0 < s ∧ s < t then Km (t - s) * fm s else 0 := fun t ht ↦ by
    rw [kernelConv_def, intervalIntegral.integral_of_le ht.1,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [(Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Ioc).mp hKm_ae)] with s hs
    by_cases hmem : s ∈ Ioo 0 t
    · have hs_mem : s ∈ Icc 0 T := ⟨hmem.1.le, hmem.2.le.trans ht.2⟩
      have hts_mem : t - s ∈ Ioc 0 T :=
        ⟨sub_pos.mpr hmem.2, (sub_le_self t hmem.1.le).trans ht.2⟩
      rw [indicator_of_mem hmem]
      simp only [hmem.1, hmem.2, and_self, ↓reduceIte, fm, indicator_of_mem hs_mem, hs_mem,
        ↓reduceDIte, hs hts_mem]
    · rw [indicator_of_notMem hmem]; split_ifs with h1 <;> [exact False.elim (hmem h1); rfl]
  have hH_sm : StronglyMeasurable fun p : ℝ × ℝ ↦
      if 0 < p.2 ∧ p.2 < p.1 then Km (p.1 - p.2) * fm p.2 else 0 :=
    StronglyMeasurable.ite
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst))
      (((hK.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator measurableSet_Ioc).comp
        (measurable_fst.sub measurable_snd)).mul
        ((measurable_extend_Icc hf_meas).comp measurable_snd)).stronglyMeasurable
      stronglyMeasurable_const
  have hm : Measurable ((Icc 0 T).domRestrict (kernelConv K f)) := by
    rw [show (Icc 0 T).domRestrict (kernelConv K f) = (Icc 0 T).domRestrict
        (fun t ↦ ∫ s : ℝ, if 0 < s ∧ s < t then Km (t - s) * fm s else 0) by
      ext t; exact hconv_eq t.1 t.2]
    exact hH_sm.integral_prod_right'.measurable.comp measurable_subtype_coe
  refine ⟨hm, fun t ht ↦ ?_⟩
  rw [kernelConv_def, intervalIntegral.integral_of_le ht.1, ← Real.norm_eq_abs]
  obtain ⟨hsub_int, hmul_int⟩ := integrableOn_kernelConv_mul hK hf_meas hf_bdd ht
  have h2 : ∫ s in Ioc 0 t, ‖K (t - s) * f s‖ ≤ ∫ s in Ioc 0 t, max C 0 * ‖K (t - s)‖ :=
    setIntegral_mono_on hmul_int.norm (hsub_int.norm.const_mul _) measurableSet_Ioc fun s hs ↦ by
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right
        ((Real.norm_eq_abs _).le.trans ((hf_bdd s ⟨hs.1.le, hs.2.trans ht.2⟩).trans
          (le_max_left C 0))) (norm_nonneg _)
  have h4 : ∫ s in Ioc 0 t, ‖K (t - s)‖ = ∫ u in Ioc 0 t, ‖K u‖ := by
    have hcs := intervalIntegral.integral_comp_sub_left (fun u ↦ ‖K u‖) t (a := 0) (b := t)
    simp only [sub_self, sub_zero] at hcs
    rw [← intervalIntegral.integral_of_le ht.1, ← intervalIntegral.integral_of_le ht.1, hcs]
  calc ‖∫ s in Ioc 0 t, K (t - s) * f s‖
    _ ≤ ∫ s in Ioc 0 t, ‖K (t - s) * f s‖ := norm_integral_le_integral_norm _
    _ ≤ max C 0 * ∫ u in Ioc 0 t, ‖K u‖ := h2.trans_eq (by rw [integral_const_mul, h4])
    _ ≤ max C 0 * ∫ u in Ioc 0 T, ‖K u‖ := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hK.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
          (Ioc_subset_Ioc_right ht.2).eventuallySubset) (le_max_right C 0)

/-- **Proposition 4.2 (Equation (4.2))**: for `0 ≤ T`, a resolvent pair `(K, R)`
on `[0, T]`, and bounded Borel paths `N, Λ, G₀` on `[0, T]`,
`Λ = G₀ + K * N` on `[0, T]` if and only if `Λ = G₀^R + R * (N - Λ)` on `[0, T]`. -/
theorem integratedIntensity_resolvent_iff {T CN CΛ CG : ℝ} (hT : 0 ≤ T)
    {K R N L G₀ : ℝ → ℝ} (hR : IsVolterraResolventOn T K R)
    (hN_meas : Measurable ((Icc 0 T).domRestrict N)) (hN_bdd : ∀ s ∈ Icc 0 T, |N s| ≤ CN)
    (hL_meas : Measurable ((Icc 0 T).domRestrict L)) (hL_bdd : ∀ s ∈ Icc 0 T, |L s| ≤ CΛ)
    (hG_meas : Measurable ((Icc 0 T).domRestrict G₀)) (hG_bdd : ∀ s ∈ Icc 0 T, |G₀ s| ≤ CG) :
    EqOn L (fun t ↦ G₀ t + kernelConv K N t) (Icc 0 T) ↔
      EqOn L (fun t ↦ resolventG0 G₀ R t + kernelConv R (fun s ↦ N s - L s) t) (Icc 0 T) := by
  have hR_neg : IsVolterraResolventOn T (-R) (-K) := by
    refine ⟨hR.2.1.neg, hR.1.neg, hR.2.2.mono fun t ht ↦ ?_⟩
    have hkc : kernelConv (-K) (-R) t = kernelConv R K t := by
      rw [kernelConv_comm (-K) (-R), kernelConv_def, kernelConv_def]
      exact intervalIntegral.integral_congr fun s _ ↦ by simp only [Pi.neg_apply]; ring
    rw [hkc, ht]; simp only [Pi.neg_apply]; ring
  let g : ℝ → ℝ := fun t ↦ G₀ t + kernelConv R G₀ t + kernelConv R N t
  obtain ⟨hRG_m, hRG_b⟩ := measurable_and_bdd_kernelConv hR.2.1 hG_meas hG_bdd
  obtain ⟨hRN_m, hRN_b⟩ := measurable_and_bdd_kernelConv hR.2.1 hN_meas hN_bdd
  have hg_meas : Measurable ((Icc 0 T).domRestrict g) := (hG_meas.add hRG_m).add hRN_m
  have hg_bdd : ∀ s ∈ Icc 0 T, |g s| ≤
      CG + max CG 0 * (∫ s in Ioc 0 T, ‖R s‖) + max CN 0 * (∫ s in Ioc 0 T, ‖R s‖) :=
    fun s hs ↦ (abs_add_le (G₀ s + kernelConv R G₀ s) (kernelConv R N s)).trans
      (add_le_add ((abs_add_le (G₀ s) (kernelConv R G₀ s)).trans
        (add_le_add (hG_bdd s hs) (hRG_b s hs))) (hRN_b s hs))
  have hsplit_R (t : ℝ) (ht : t ∈ Icc 0 T) :
      resolventG0 G₀ R t + kernelConv R (fun s ↦ N s - L s) t = g t + kernelConv (-R) L t := by
    have hi1 : IntervalIntegrable (fun s ↦ R (t - s) * N s) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (integrableOn_kernelConv_mul hR.2.1 hN_meas hN_bdd ht).2
    have hi2 : IntervalIntegrable (fun s ↦ R (t - s) * L s) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (integrableOn_kernelConv_mul hR.2.1 hL_meas hL_bdd ht).2
    simp only [resolventG0, g, kernelConv_def, Pi.neg_apply, neg_mul]
    rw [show (fun s ↦ R (t - s) * (N s - L s)) = fun s ↦ R (t - s) * N s - R (t - s) * L s
        from funext fun _ ↦ by ring,
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_neg]; ring
  have hvol := volterra_linear_eq_iff hT hR_neg hL_meas hL_bdd hg_meas hg_bdd
  have h_g_eq (t : ℝ) (ht : t ∈ Icc 0 T) : g t + kernelConv (-K) g t = G₀ t + kernelConv K N t := by
    let μK : SignedMeasure ℝ := (volume.restrict (Ioc 0 T)).withDensityᵥ K
    let r : SignedMeasure ℝ := (volume.restrict (Ioc 0 T)).withDensityᵥ R
    have hconv_rel : (signedConvMeasure r μK).restrict (Ioc 0 T) =
        r.restrict (Ioc 0 T) - μK.restrict (Ioc 0 T) := by
      refine signedMeasure_eq_of_Ioc_eq hT
        (by rw [VectorMeasure.restrict_restrict _ measurableSet_Ioc measurableSet_Ioc, inter_self])
        (by simp only [VectorMeasure.restrict_sub,
            VectorMeasure.restrict_restrict _ measurableSet_Ioc measurableSet_Ioc, inter_self])
        fun s hs ↦ ?_
      rw [VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Ioc,
        inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hs.2),
        withDensityᵥ_signedConvMeasure_Ioc hT hR.2.1 hR.1 hs, sub_apply,
        VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Ioc,
        inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hs.2),
        VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Ioc,
        inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hs.2),
        withDensityᵥ_Ioc_eval hR.2.1 hs.2, withDensityᵥ_Ioc_eval hR.1 hs.2,
        ← integral_sub (hR.2.1.mono_set (Ioc_subset_Ioc_right hs.2))
          (hR.1.mono_set (Ioc_subset_Ioc_right hs.2))]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      rw [← ae_restrict_iff' measurableSet_Ioc]
      exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hs.2) hR.2.2
    have h_assoc {f : ℝ → ℝ} {Cf : ℝ} (hf_m : Measurable ((Icc 0 T).domRestrict f))
        (hf_b : ∀ s ∈ Icc 0 T, |f s| ≤ Cf) :
        kernelConv K (kernelConv R f) t = kernelConv R f t - kernelConv K f t := by
      obtain ⟨hRf_m, hRf_b⟩ := measurable_and_bdd_kernelConv hR.2.1 hf_m hf_b
      have h1 : kernelConv K (kernelConv R f) t = signedConvFun (signedConvFun f r) μK t := by
        rw [kernelConv_comm K, kernelConv_def, intervalIntegral.integral_of_le ht.1,
          ← signedConvFun_withDensityᵥ_Ioc hRf_m hRf_b hR.1 ht]
        exact signedConvFun_congr fun s hs ↦ by
          rw [kernelConv_comm R f s, signedConvFun_withDensityᵥ_Ioc hf_m hf_b hR.2.1
            ⟨hs.1, hs.2.le.trans ht.2⟩, kernelConv_def, intervalIntegral.integral_of_le hs.1]
      rw [h1, signedConvFun_signedConvFun hf_m hf_b
          (withDensityᵥ_restrict_of_subset hR.2.1 measurableSet_Ioi Ioc_subset_Ioi_self)
          (withDensityᵥ_restrict_of_subset hR.1 measurableSet_Ioi Ioc_subset_Ioi_self) ht,
        ← signedConvFun_restrict_Ioc f (signedConvMeasure r μK) ht.2, hconv_rel,
        signedConvFun_sub_right hf_m hf_b _ _ ht, signedConvFun_restrict_Ioc f r ht.2,
        signedConvFun_restrict_Ioc f μK ht.2, signedConvFun_withDensityᵥ_Ioc hf_m hf_b hR.2.1 ht,
        signedConvFun_withDensityᵥ_Ioc hf_m hf_b hR.1 ht, kernelConv_comm R f t,
        kernelConv_comm K f t, kernelConv_def, kernelConv_def, intervalIntegral.integral_of_le ht.1,
        intervalIntegral.integral_of_le ht.1]
    have hconv_K {f : ℝ → ℝ} {Cf : ℝ} (hf_m : Measurable ((Icc 0 T).domRestrict f))
        (hf_b : ∀ s ∈ Icc 0 T, |f s| ≤ Cf) : kernelConv K f t = signedConvFun f μK t := by
      rw [kernelConv_comm K f t, kernelConv_def, intervalIntegral.integral_of_le ht.1,
        signedConvFun_withDensityᵥ_Ioc hf_m hf_b hR.1 ht]
    have hg_split : kernelConv (-K) g t =
        -(kernelConv K G₀ t + kernelConv K (kernelConv R G₀) t +
          kernelConv K (kernelConv R N) t) := by
      have hk1 : kernelConv (-K) g t = -signedConvFun g μK t := by
        rw [← hconv_K hg_meas hg_bdd, kernelConv_comm (-K) g t, kernelConv_comm K g t,
          kernelConv_def, kernelConv_def]
        simp only [Pi.neg_apply, mul_neg, intervalIntegral.integral_neg]
      have hk2 : signedConvFun g μK t =
          signedConvFun (fun s ↦ G₀ s + kernelConv R G₀ s) μK t +
            signedConvFun (kernelConv R N) μK t :=
        signedConvFun_add_left (hG_meas.add hRG_m)
          (fun s hs ↦ (abs_add_le _ _).trans (add_le_add (hG_bdd s hs) (hRG_b s hs)))
          hRN_m hRN_b μK ht
      have hk3 : signedConvFun (fun s ↦ G₀ s + kernelConv R G₀ s) μK t =
          signedConvFun G₀ μK t + signedConvFun (kernelConv R G₀) μK t :=
        signedConvFun_add_left hG_meas hG_bdd hRG_m hRG_b μK ht
      rw [hk1, hk2, hk3, ← hconv_K hG_meas hG_bdd, ← hconv_K hRG_m hRG_b, ← hconv_K hRN_m hRN_b]
    have ha1 := h_assoc hG_meas hG_bdd; have ha2 := h_assoc hN_meas hN_bdd; linarith
  constructor <;> intro h t ht
  · dsimp only; rw [hsplit_R t ht]
    refine hvol.mpr (fun s hs ↦ ?_) ht; dsimp only; rw [h_g_eq s hs]; exact h hs
  · have h' : EqOn L (fun s ↦ g s + kernelConv (-R) L s) (Icc 0 T) := fun s hs ↦ by
      dsimp only; rw [← hsplit_R s hs]; exact h hs
    have h'' := hvol.mp h' ht; dsimp only at h''; dsimp only; rwa [h_g_eq t ht] at h''

end ResolventIntensity

/-! ### 3. Discrete Uniform Grid Weights -/

section DiscreteGrid

/-- Uniform grid point `t_i^n = i * T / n`. -/
@[nolint defsWithUnderscore]
def stepGridPt (T : ℝ) (n i : ℕ) : ℝ := (i : ℝ) * T / (n : ℝ)

theorem stepGridPt_def (T : ℝ) (n i : ℕ) : stepGridPt T n i = (i : ℝ) * T / (n : ℝ) := by
  unfold stepGridPt; rfl

/-- Step-interval integral `∫_{t_i^n}^{t_{i+1}^n} f(s) ds`. -/
@[nolint defsWithUnderscore]
def stepWeight (f : ℝ → ℝ) (T : ℝ) (n i : ℕ) : ℝ :=
  ∫ s in stepGridPt T n i..stepGridPt T n (i + 1), f s

theorem stepWeight_def (f : ℝ → ℝ) (T : ℝ) (n i : ℕ) :
    stepWeight f T n i = ∫ s in stepGridPt T n i..stepGridPt T n (i + 1), f s := by
  unfold stepWeight; rfl

/-- Quadratic Volterra pre-intensity sum `∫_{t_i^n}^{t_{i+1}^n} g₀ + ∑_{j<i} w_{i-j}^n X_j`. -/
@[nolint defsWithUnderscore]
def quadAlphaFun {Ω : Type*} (g₀ K : ℝ → ℝ) (T : ℝ) (n : ℕ) (X : ℕ → Ω → ℝ)
    (i : ℕ) (ω : Ω) : ℝ :=
  stepWeight g₀ T n i + ∑ j ∈ Finset.range i, stepWeight K T n (i - j) * X j ω

theorem quadAlphaFun_def {Ω : Type*} (g₀ K : ℝ → ℝ) (T : ℝ) (n : ℕ) (X : ℕ → Ω → ℝ)
    (i : ℕ) (ω : Ω) :
    quadAlphaFun g₀ K T n X i ω =
      stepWeight g₀ T n i + ∑ j ∈ Finset.range i, stepWeight K T n (i - j) * X j ω := by
  unfold quadAlphaFun; rfl

end DiscreteGrid

end Papers.arxiv_2511_13554
