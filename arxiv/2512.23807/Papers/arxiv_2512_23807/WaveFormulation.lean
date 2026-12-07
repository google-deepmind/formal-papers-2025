module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Zank, "A note on the space-time
variational formulation for the wave equation with source term in $L^2(Q)$", arXiv:2512.23807
(arXiv:2512.23807v2), https://arxiv.org/abs/2512.23807. Original paper copyright (c) 2026 Marco
Zank, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2512_23807.FunctionSpaces

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Modal Tensor-Product and Test-Function Embeddings into $H^1(Q)$

This module constructs smooth test-function and tensor-product modal elements inside the space-time
Sobolev space $H^1(Q) = W^{1,2}(Q)$ on $Q = \Omega \times (0, T)$ for `arXiv:2512.23807v2`:

1. **Test-function embedding (`ofTestFunctionCylinder`)**: maps $\Phi \in \mathcal{D}(Q)$ into
   $H^1(Q)$ with value $\Phi$, spatial gradient $\nabla_x \Phi$, and time derivative
   $\partial_t \Phi$.
2. **Modal tensor-product embedding (`ofSpatialTemporal`)**: maps
   $(x, t) \mapsto \varphi(x)\zeta(t)$ for $\varphi \in H^1_0(\Omega)$ and
   $\zeta \in C^1(\mathbb{R})$ into $H^1(Q)$ with value $\varphi(x)\zeta(t)$, spatial gradient
   $\zeta(t)\nabla_x\varphi(x)$, and time derivative $\varphi(x)\zeta'(t)$.

## Main declarations

* `Papers.«arxiv-2512.23807».ofTestFunctionCylinder`: embedding $\mathcal{D}(Q) \to H^1(Q)$.
* `Papers.«arxiv-2512.23807».ofSpatialTemporal`: modal tensor-product element
  $(x, t) \mapsto \varphi(x)\zeta(t)$ in $H^1(Q)$.

## Source correspondence

Corresponds to `zank.tex` (`arXiv:2512.23807v2`):
* Section 2, `zank:sec:FS` (lines 106–117): $\mathcal{D}(Q) \subset H^1(Q)$ and modal elements
  $\varphi(x)\zeta(t)$ in $H^{1,1}_{0;0,}(Q)$ and $H^{1,1}_{0;,0}(Q)$.

-/

public section

noncomputable section

namespace Papers.arxiv_2512_23807

open Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Interval Topology

section ModalEmbeddings

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}

/-- Embeds a test function $\Phi \in \mathcal{D}(Q)$ into $H^1(Q) = W^{1,2}(Q)$. -/
def ofTestFunctionCylinder (φ : 𝓓(spaceTimeCylinder Omega T, ℝ)) : H1Cylinder Omega T :=
  W1p.ofTestFunctionₗ volume (spaceTimeCylinder Omega T) 2 φ

theorem cylVal_ofTestFunctionCylinder_ae (φ : 𝓓(spaceTimeCylinder Omega T, ℝ)) :
    (cylVal (ofTestFunctionCylinder φ) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))] φ := by
  rw [cylVal_def, ofTestFunctionCylinder]
  exact W1p.value_ofTestFunctionₗ_ae φ

theorem cylGradX_ofTestFunctionCylinder_ae (φ : 𝓓(spaceTimeCylinder Omega T, ℝ)) :
    (cylGradX (ofTestFunctionCylinder φ) :
      EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun p ↦ cylSpacePart (gradient (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) p) := by
  have h1 := cylGradX_apply_ae (ofTestFunctionCylinder φ)
  have h2 : (W1p.gradient (ofTestFunctionCylinder φ) :
      EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      gradient (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) := by
    rw [ofTestFunctionCylinder, W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae 2 φ
  filter_upwards [h1, h2] with p hp1 hp2
  rw [hp1, hp2]

theorem cylDt_ofTestFunctionCylinder_ae (φ : 𝓓(spaceTimeCylinder Omega T, ℝ)) :
    (cylDt (ofTestFunctionCylinder φ) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun p ↦ cylTimePart (gradient (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) p) := by
  have h1 := cylDt_apply_ae (ofTestFunctionCylinder φ)
  have h2 : (W1p.gradient (ofTestFunctionCylinder φ) :
      EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      gradient (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) := by
    rw [ofTestFunctionCylinder, W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae 2 φ
  filter_upwards [h1, h2] with p hp1 hp2
  rw [hp1, hp2]

private def cylCoordLinearEquiv (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun q := cylCoord q.1 q.2
  invFun p := (cylSpacePart p, cylTimePart p)
  left_inv q := by ext <;> simp
  right_inv p := cylCoord_cylSpacePart_cylTimePart p
  map_add' q₁ q₂ := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [cylCoord_ofLp_last, Prod.snd_add, PiLp.add_apply]
    · simp only [cylCoord_ofLp_castSucc, Prod.fst_add, PiLp.add_apply]
  map_smul' c q := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [cylCoord_ofLp_last, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
        RingHom.id_apply]
    · simp only [cylCoord_ofLp_castSucc, Prod.smul_fst, PiLp.smul_apply, smul_eq_mul,
        RingHom.id_apply]

private lemma measurePreserving_cylCoord_symm_restrict :
    MeasurePreserving (cylCoordMeasurableEquiv d).symm
      (volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))))
      (parabolicCylinderMeasure (Omega : Set (EuclideanSpace ℝ (Fin d))) T) := by
  have hpre : (cylCoordMeasurableEquiv d) ⁻¹'
      (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
      (Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Ioo 0 T := by
    ext ⟨x, t⟩; simp [cylCoordMeasurableEquiv_apply]
  have h1 := ((measurePreserving_cylCoordMeasurableEquiv d).symm).restrict_preimage_emb
    (cylCoordMeasurableEquiv d).symm.measurableEmbedding
    ((Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Ioo 0 T)
  have hpre2 : (cylCoordMeasurableEquiv d).symm ⁻¹'
      ((Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Ioo 0 T) =
      (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    ext p; simp only [Set.mem_preimage]
    rw [← hpre, Set.mem_preimage, MeasurableEquiv.apply_symm_apply]
  rw [hpre2] at h1; rw [parabolicCylinderMeasure_def, Measure.prod_restrict]; exact h1

private lemma cylCoordMeasurableEquiv_symm_eq (p : EuclideanSpace ℝ (Fin (d + 1))) :
    (cylCoordMeasurableEquiv d).symm p = (cylSpacePart p, cylTimePart p) := by
  apply (cylCoordMeasurableEquiv d).injective
  rw [MeasurableEquiv.apply_symm_apply, cylCoordMeasurableEquiv_apply,
    cylCoord_cylSpacePart_cylTimePart]

private lemma pull_cylSpacePart_ae {F : Type*}
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → F}
    (hf : f₁ =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))] f₂) :
    (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦ f₁ (cylSpacePart p)) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun p ↦ f₂ (cylSpacePart p) := by
  have hae_s : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ f₁ q.1) =ᵐ[
      parabolicCylinderMeasure (Omega : Set (EuclideanSpace ℝ (Fin d))) T]
      fun q ↦ f₂ q.1 := by
    rw [parabolicCylinderMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae_eq_comp hf
  have hmp_cyl := measurePreserving_cylCoord_symm_restrict (Omega := Omega) (T := T)
  filter_upwards [hmp_cyl.quasiMeasurePreserving.ae_eq_comp hae_s] with p hp
  simp only [Function.comp_apply, cylCoordMeasurableEquiv_symm_eq] at hp
  exact hp

private lemma memLp_cylTimePart_mul_spatial {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ψ : Lp F 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (ζ : ℝ → ℝ) (hζ : Continuous ζ) :
    MemLp (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦ ζ (cylTimePart p) • ψ (cylSpacePart p)) 2
      (volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  let μ := volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let M : ℝ := sSup ((fun t ↦ ‖ζ t‖) '' Icc (min 0 T) (max 0 T))
  have hbase : MemLp (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦ ψ (cylSpacePart p)) 2 μ := by
    have hcomp : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦ ψ (cylSpacePart p)) =
        (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ψ q.1) ∘ (cylCoordMeasurableEquiv d).symm := by
      ext p; simp [cylCoordMeasurableEquiv_symm_eq]
    rw [hcomp]
    have hae_m : AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ψ q.1)
        (parabolicCylinderMeasure (Omega : Set (EuclideanSpace ℝ (Fin d))) T) := by
      rw [parabolicCylinderMeasure_def]
      exact (Lp.aestronglyMeasurable ψ).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    have hmp_cyl := measurePreserving_cylCoord_symm_restrict (Omega := Omega) (T := T)
    have hψ_prod : MemLp (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ψ q.1) 2
        (parabolicCylinderMeasure (Omega : Set (EuclideanSpace ℝ (Fin d))) T) := by
      rw [memLp_two_iff_integrable_sq_norm hae_m, parabolicCylinderMeasure_def]
      have h1d : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioo 0 T)) :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      simpa only [mul_one] using Integrable.mul_prod (Lp.memLp ψ).norm.integrable_sq h1d
    exact hψ_prod.comp_measurePreserving hmp_cyl
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦ ζ (cylTimePart p) • ψ (cylSpacePart p)) μ := by
    have h0 : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
          ζ (temporalDerivProjCLM d p) • ψ (cylSpacePart p)) μ :=
      (hζ.comp (temporalDerivProjCLM d).continuous).aestronglyMeasurable.smul
        (MemLp.aestronglyMeasurable hbase)
    simpa only [temporalDerivProjCLM_apply] using h0
  change MemLp (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦ ζ (cylTimePart p) • ψ (cylSpacePart p)) 2 μ
  refine MemLp.of_le_mul (c := M) hbase hmeas ?_
  filter_upwards [ae_restrict_mem (spaceTimeCylinder Omega T).isOpen.measurableSet] with p hp
  have hp' := (mem_spaceTimeCylinder_iff Omega T p).1 hp
  have ht : cylTimePart p ∈ Icc (min 0 T) (max 0 T) :=
    ⟨(min_le_left 0 T).trans hp'.2.1.le, hp'.2.2.le.trans (le_max_right 0 T)⟩
  have hζle : ‖ζ (cylTimePart p)‖ ≤ M :=
    le_csSup (isCompact_Icc.bddAbove_image hζ.norm.continuousOn) (mem_image_of_mem _ ht)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hζle (norm_nonneg _)

private lemma memLp_clm_comp_cyl {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (L : E' →L[ℝ] F')
    {f : EuclideanSpace ℝ (Fin (d + 1)) → E'}
    (hf : MemLp f 2
      (volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    MemLp (fun p ↦ L (f p)) 2
      (volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
  MemLp.of_le_mul (c := ‖L‖) hf
    (L.continuous.comp_aestronglyMeasurable (MemLp.aestronglyMeasurable hf))
    (Eventually.of_forall fun p ↦ L.le_opNorm (f p))

private lemma memLp_cylCoord_pair {f : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf : MemLp f 2
      (volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hg : MemLp g 2
      (volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    MemLp (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦ cylCoord (f p) (g p)) 2
      (volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  have hpair : MemLp (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦ (f p, g p)) 2
      (volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
    refine MemLp.of_le_mul (c := 1) (MemLp.add (MemLp.norm hf) (MemLp.norm hg))
      ((MemLp.aestronglyMeasurable hf).prodMk (MemLp.aestronglyMeasurable hg)) ?_
    refine Eventually.of_forall fun p ↦ ?_
    dsimp only [Pi.add_apply]
    rw [one_mul, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (Prod.norm_def (f p, g p)).le.trans
      (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))
  exact memLp_clm_comp_cyl (cylCoordLinearEquiv d).toContinuousLinearEquiv.toContinuousLinearMap
    hpair

private def supNormOnIcc (ζ : ℝ → ℝ) (T : ℝ) : ℝ :=
  sSup ((fun t ↦ ‖ζ t‖) '' Icc (min 0 T) (max 0 T))

private lemma norm_le_supNormOnIcc {ζ : ℝ → ℝ} (hζ : Continuous ζ) {T t : ℝ}
    (ht : t ∈ Icc (min 0 T) (max 0 T)) : ‖ζ t‖ ≤ supNormOnIcc ζ T :=
  le_csSup (isCompact_Icc.bddAbove_image hζ.norm.continuousOn) (mem_image_of_mem _ ht)

private lemma norm_toLp_cylTimePart_mul_spatial_sq {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    (ψ : Lp F 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (ζ : ℝ → ℝ) (hζ : Continuous ζ) :
    ‖(memLp_cylTimePart_mul_spatial (T := T) ψ ζ hζ).toLp _‖ ^ 2 ≤
      (supNormOnIcc ζ T) ^ 2 * max T 0 * ‖ψ‖ ^ 2 := by
  have hmem := memLp_cylTimePart_mul_spatial (T := T) ψ ζ hζ
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  have h1 : ∫ p in (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      ‖hmem.toLp _ p‖ ^ 2 =
      ∫ p in (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        ‖ζ (cylTimePart p) • ψ (cylSpacePart p)‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with p hp
    rw [hp]
  rw [h1, setIntegral_spaceTimeCylinder_eq_prod]
  simp only [cylSpacePart_cylCoord, cylTimePart_cylCoord]
  have h1d : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioo 0 T)) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hψ_sq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖ψ x‖ ^ 2)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp ψ).norm.integrable_sq
  have hdom : Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (supNormOnIcc ζ T) ^ 2 * ‖ψ q.1‖ ^ 2)
      (parabolicCylinderMeasure (Omega : Set (EuclideanSpace ℝ (Fin d))) T) := by
    rw [parabolicCylinderMeasure_def]
    simpa only [mul_one] using
      Integrable.mul_prod (Integrable.const_mul hψ_sq ((supNormOnIcc ζ T) ^ 2)) h1d
  have hle_ae : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖ζ q.2 • ψ q.1‖ ^ 2) ≤ᵐ[
      parabolicCylinderMeasure (Omega : Set (EuclideanSpace ℝ (Fin d))) T]
      fun q ↦ (supNormOnIcc ζ T) ^ 2 * ‖ψ q.1‖ ^ 2 := by
    rw [parabolicCylinderMeasure_def, Measure.prod_restrict]
    refine (ae_restrict_iff' (Omega.isOpen.measurableSet.prod measurableSet_Ioo)).2
      (Eventually.of_forall fun ⟨x, t⟩ hxt ↦ ?_)
    dsimp only
    have ht : t ∈ Icc (min 0 T) (max 0 T) :=
      ⟨(min_le_left 0 T).trans hxt.2.1.le, hxt.2.2.le.trans (le_max_right 0 T)⟩
    have hζle : ‖ζ t‖ ≤ supNormOnIcc ζ T := norm_le_supNormOnIcc hζ ht
    rw [norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hζle 2) (sq_nonneg _)
  have hint_lhs : Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖ζ q.2 • ψ q.1‖ ^ 2)
      (parabolicCylinderMeasure (Omega : Set (EuclideanSpace ℝ (Fin d))) T) := by
    have hcomp := (hmem.comp_measurePreserving
      (measurePreserving_cylCoord_symm_restrict (Omega := Omega) (T := T)).symm).norm.integrable_sq
    refine hcomp.congr (Eventually.of_forall fun ⟨x, t⟩ ↦ ?_)
    simp [Function.comp_apply, cylCoordMeasurableEquiv_apply, cylSpacePart_cylCoord]
  refine (integral_mono_ae hint_lhs hdom hle_ae).trans_eq ?_
  rw [parabolicCylinderMeasure_def, integral_prod _ (by rwa [← parabolicCylinderMeasure_def])]
  simp only [integral_const_mul, integral_const, Measure.real, Measure.restrict_apply_univ,
    Real.volume_Ioo, sub_zero, smul_eq_mul, Lp.integral_norm_sq_eq_norm_sq]
  rcases le_or_gt T 0 with hT0 | hT
  · simp [ENNReal.ofReal_of_nonpos hT0, max_eq_right hT0]
  · simp only [ENNReal.toReal_ofReal hT.le, max_eq_left hT.le]
    ring

private lemma gradient_spatialTemporal_test (φ₀ : 𝓓(Omega, ℝ)) (ζ : ℝ → ℝ)
    (hζ : ContDiff ℝ 1 ζ) (p : EuclideanSpace ℝ (Fin (d + 1))) :
    gradient (fun q : EuclideanSpace ℝ (Fin (d + 1)) ↦
        (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (cylSpacePart q) * ζ (cylTimePart q)) p =
      cylCoord (ζ (cylTimePart p) • gradient (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (cylSpacePart p))
        ((φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (cylSpacePart p) * deriv ζ (cylTimePart p)) := by
  have hd_sp : HasFDerivAt cylSpacePart (spatialGradProjCLM d) p :=
    (spatialGradProjCLM d).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp [spatialGradProjCLM_apply])
  have hd_tm : HasFDerivAt cylTimePart (temporalDerivProjCLM d) p :=
    (temporalDerivProjCLM d).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp [temporalDerivProjCLM_apply])
  have hd1 : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin (d + 1)) ↦
        (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (cylSpacePart q))
      ((fderiv ℝ (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (cylSpacePart p)).comp
        (spatialGradProjCLM d)) p :=
    (φ₀.contDiff.differentiable (by simp) (cylSpacePart p)).hasFDerivAt.comp p hd_sp
  have hd2 : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin (d + 1)) ↦ ζ (cylTimePart q))
      ((deriv ζ (cylTimePart p)) • (temporalDerivProjCLM d)) p := by
    have h := ((hζ.differentiable one_ne_zero (cylTimePart p)).hasDerivAt).hasFDerivAt.comp p hd_tm
    have hsm : (ContinuousLinearMap.toSpanSingleton ℝ (deriv ζ (cylTimePart p))).comp
        (temporalDerivProjCLM d) =
        (deriv ζ (cylTimePart p)) • (temporalDerivProjCLM d) := by
      ext w; simp [smul_eq_mul, mul_comm]
    rwa [hsm] at h
  have hd := hd1.mul hd2
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).injective
  rw [toDual_gradient]
  have hprod_fn : (fun q : EuclideanSpace ℝ (Fin (d + 1)) ↦
      (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (cylSpacePart q) * ζ (cylTimePart q)) =
      (fun q ↦ (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (cylSpacePart q)) *
        fun q ↦ ζ (cylTimePart q) := rfl
  rw [hprod_fn, hd.fderiv]
  ext w
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, spatialGradProjCLM_apply,
    temporalDerivProjCLM_apply, smul_eq_mul, cylCoord_ofLp_last, cylCoord_ofLp_castSucc,
    PiLp.smul_apply]
  have hφ_grad : (fderiv ℝ (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (cylSpacePart p))
      (cylSpacePart w) =
      ∑ j : Fin d, (cylSpacePart w).ofLp j *
        (gradient (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (cylSpacePart p)).ofLp j := by
    have hdual : (fderiv ℝ (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (cylSpacePart p))
        (cylSpacePart w) =
        ⟪gradient (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (cylSpacePart p), cylSpacePart w⟫_ℝ := by
      simp
    rw [hdual, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
  rw [hφ_grad, Finset.mul_sum, add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) ?_
  · simp only [RCLike.inner_apply, conj_trivial, cylSpacePart_ofLp]
    ring
  · simp only [RCLike.inner_apply, conj_trivial, cylTimePart_eq]
    ring

private lemma exists_spatialTemporal_test (φ₀ : 𝓓(Omega, ℝ)) (ζ : ℝ → ℝ)
    (hζ : ContDiff ℝ 1 ζ) :
    ∃ v : H1Cylinder Omega T,
      (cylVal v : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
        volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
        (fun p ↦ W1p.value (W1p.ofTestFunctionₗ volume Omega 2 φ₀) (cylSpacePart p) *
          ζ (cylTimePart p)) ∧
      (cylGradX v : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d)) =ᵐ[
        volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
        (fun p ↦ ζ (cylTimePart p) •
          W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 φ₀) (cylSpacePart p)) ∧
      (cylDt v : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
        volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
        (fun p ↦ W1p.value (W1p.ofTestFunctionₗ volume Omega 2 φ₀) (cylSpacePart p) *
          deriv ζ (cylTimePart p)) := by
  let μ := volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let u_fn : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun p ↦
    (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (cylSpacePart p) * ζ (cylTimePart p)
  have hu_cd : ContDiff ℝ 1 u_fn := by
    have hφ0 : ContDiff ℝ 1 (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) := φ₀.contDiff.of_le (by simp)
    have h1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
        (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (cylSpacePart p)) := by
      have hfn : ((φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) ∘ spatialGradProjCLM d) =
          fun p ↦ (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (cylSpacePart p) :=
        funext fun p ↦ by simp [spatialGradProjCLM_apply]
      rw [← hfn]; exact hφ0.comp (spatialGradProjCLM d).contDiff
    have h2 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦ ζ (cylTimePart p)) := by
      have hfn : (ζ ∘ temporalDerivProjCLM d) = fun p ↦ ζ (cylTimePart p) :=
        funext fun p ↦ by simp [temporalDerivProjCLM_apply]
      rw [← hfn]; exact hζ.comp (temporalDerivProjCLM d).contDiff
    exact h1.mul h2
  have hu_ae : (fun p ↦ ζ (cylTimePart p) •
      W1p.value (W1p.ofTestFunctionₗ volume Omega 2 φ₀) (cylSpacePart p)) =ᵐ[μ] u_fn := by
    filter_upwards [pull_cylSpacePart_ae (T := T)
      (W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ₀)] with p hp
    simp only [u_fn, hp, smul_eq_mul, mul_comm]
  have hg1_ae : (fun p ↦ ζ (cylTimePart p) •
      W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 φ₀) (cylSpacePart p)) =ᵐ[μ]
      fun p ↦ ζ (cylTimePart p) •
        gradient (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (cylSpacePart p) := by
    have hga : (W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 φ₀) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
        volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
        gradient (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) := by
      rw [W1p.gradient_ofTestFunctionₗ]
      exact gradientTestFunctionLp_apply_ae 2 φ₀
    filter_upwards [pull_cylSpacePart_ae (T := T) hga] with p hp
    rw [hp]
  have hg2_ae : (fun p ↦ deriv ζ (cylTimePart p) •
      W1p.value (W1p.ofTestFunctionₗ volume Omega 2 φ₀) (cylSpacePart p)) =ᵐ[μ]
      fun p ↦ (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (cylSpacePart p) * deriv ζ (cylTimePart p) := by
    filter_upwards [pull_cylSpacePart_ae (T := T)
      (W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ₀)] with p hp
    simp only [hp, smul_eq_mul, mul_comm]
  have hu_mem : MemLp u_fn 2 μ :=
    (memLp_cylTimePart_mul_spatial (T := T)
      (W1p.value (W1p.ofTestFunctionₗ volume Omega 2 φ₀)) ζ hζ.continuous).ae_eq hu_ae
  have hg_mem : MemLp (gradient u_fn) 2 μ := by
    rw [funext (gradient_spatialTemporal_test φ₀ ζ hζ)]
    exact memLp_cylCoord_pair
      ((memLp_cylTimePart_mul_spatial (T := T)
        (W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 φ₀)) ζ hζ.continuous).ae_eq hg1_ae)
      ((memLp_cylTimePart_mul_spatial (T := T)
        (W1p.value (W1p.ofTestFunctionₗ volume Omega 2 φ₀)) (deriv ζ)
        (hζ.continuous_deriv le_rfl)).ae_eq hg2_ae)
  have hD_mem : MemLp (fun p ↦ innerSL ℝ (gradient u_fn p)) 2 μ :=
    memLp_clm_comp_cyl (innerSL ℝ (E := EuclideanSpace ℝ (Fin (d + 1)))) hg_mem
  obtain ⟨v, hv_val, hv_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu_mem hD_mem
      (hasWeakFDerivOn_gradient_of_contDiffOn hu_cd.contDiffOn)
  have hsymm_grad (p : EuclideanSpace ℝ (Fin (d + 1))) :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm
        (innerSL ℝ (gradient u_fn p)) = gradient u_fn p :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm_apply_apply _
  refine ⟨v, ?_, ?_, ?_⟩
  · filter_upwards [hv_val, hu_ae] with p hp1 hp2
    rw [cylVal_def, hp1, ← hp2, smul_eq_mul, mul_comm]
  · filter_upwards [cylGradX_apply_ae v, hv_grad, hg1_ae] with p hp1 hp2 hp3
    rw [hp1, hp2, hsymm_grad, gradient_spatialTemporal_test φ₀ ζ hζ, cylSpacePart_cylCoord, ← hp3]
  · filter_upwards [cylDt_apply_ae v, hv_grad, hg2_ae] with p hp1 hp2 hp3
    rw [hp1, hp2, hsymm_grad, gradient_spatialTemporal_test φ₀ ζ hζ, cylTimePart_cylCoord, ← hp3,
      smul_eq_mul, mul_comm]

theorem norm_sq_h1Cylinder_eq (v : H1Cylinder Omega T) :
    ‖v‖ ^ 2 = ‖cylVal v‖ ^ 2 + ‖cylGradX v‖ ^ 2 + ‖cylDt v‖ ^ 2 := by
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, ← cylVal_def]
  have hgrad : ‖W1p.gradient v‖ ^ 2 = ‖cylGradX v‖ ^ 2 + ‖cylDt v‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
      ← Lp.integral_norm_sq_eq_norm_sq,
      ← integral_add (Lp.memLp (cylGradX v)).norm.integrable_sq
        (Lp.memLp (cylDt v)).norm.integrable_sq]
    refine integral_congr_ae ?_
    filter_upwards [cylGradX_apply_ae v, cylDt_apply_ae v] with p hp1 hp2
    rw [hp1, hp2, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, cylTimePart_eq, cylSpacePart_ofLp]
    rw [← Fin.sum_univ_castSucc (fun i : Fin (d + 1) ↦ ((W1p.gradient v p).ofLp i) ^ 2)]
  rw [hgrad, add_assoc]

private lemma norm_sub_spatialTemporal_sq {u₁ u₂ : W1p volume Omega 2}
    {v₁ v₂ : H1Cylinder Omega T} {ζ : ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (hv₁_val : (cylVal v₁ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[volume.restrict
        (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
        fun p ↦ W1p.value u₁ (cylSpacePart p) * ζ (cylTimePart p))
    (hv₁_gx : (cylGradX v₁ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
        fun p ↦ ζ (cylTimePart p) • W1p.gradient u₁ (cylSpacePart p))
    (hv₁_dt : (cylDt v₁ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[volume.restrict
        (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
        fun p ↦ W1p.value u₁ (cylSpacePart p) * deriv ζ (cylTimePart p))
    (hv₂_val : (cylVal v₂ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[volume.restrict
        (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
        fun p ↦ W1p.value u₂ (cylSpacePart p) * ζ (cylTimePart p))
    (hv₂_gx : (cylGradX v₂ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
        fun p ↦ ζ (cylTimePart p) • W1p.gradient u₂ (cylSpacePart p))
    (hv₂_dt : (cylDt v₂ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[volume.restrict
        (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
        fun p ↦ W1p.value u₂ (cylSpacePart p) * deriv ζ (cylTimePart p)) :
    ‖v₁ - v₂‖ ^ 2 ≤
      ((supNormOnIcc ζ T) ^ 2 + (supNormOnIcc (deriv ζ) T) ^ 2) *
        max T 0 * ‖u₁ - u₂‖ ^ 2 := by
  rw [norm_sq_h1Cylinder_eq (v₁ - v₂)]
  have hv_sub : W1p.value (u₁ - u₂) = W1p.value u₁ - W1p.value u₂ := by
    simp only [← W1p.valueL_apply, map_sub]
  have hval_eq : cylVal (v₁ - v₂) =
      (memLp_cylTimePart_mul_spatial (T := T) (W1p.value (u₁ - u₂)) ζ hζ.continuous).toLp _ := by
    apply Lp.ext
    rw [cylVal_sub]
    filter_upwards [Lp.coeFn_sub (cylVal v₁) (cylVal v₂), hv₁_val, hv₂_val,
      (memLp_cylTimePart_mul_spatial (T := T) (W1p.value (u₁ - u₂)) ζ hζ.continuous).coeFn_toLp,
      pull_cylSpacePart_ae (T := T) (Lp.coeFn_sub (W1p.value u₁) (W1p.value u₂))]
      with p h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, h3, h4, hv_sub, h5, Pi.sub_apply, smul_eq_mul]
    ring
  have hgx_eq : cylGradX (v₁ - v₂) =
      (memLp_cylTimePart_mul_spatial (T := T) (W1p.gradient (u₁ - u₂)) ζ hζ.continuous).toLp _ := by
    apply Lp.ext
    rw [cylGradX_sub]
    filter_upwards [Lp.coeFn_sub (cylGradX v₁) (cylGradX v₂), hv₁_gx, hv₂_gx,
      (memLp_cylTimePart_mul_spatial (T := T) (W1p.gradient (u₁ - u₂)) ζ hζ.continuous).coeFn_toLp,
      pull_cylSpacePart_ae (T := T) (Lp.coeFn_sub (W1p.gradient u₁) (W1p.gradient u₂))]
      with p h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, h3, h4, W1p.gradient_sub, h5, Pi.sub_apply, smul_sub]
  have hdt_eq : cylDt (v₁ - v₂) =
      (memLp_cylTimePart_mul_spatial (T := T) (W1p.value (u₁ - u₂)) (deriv ζ)
        (hζ.continuous_deriv le_rfl)).toLp _ := by
    apply Lp.ext
    rw [cylDt_sub]
    filter_upwards [Lp.coeFn_sub (cylDt v₁) (cylDt v₂), hv₁_dt, hv₂_dt,
      (memLp_cylTimePart_mul_spatial (T := T) (W1p.value (u₁ - u₂)) (deriv ζ)
        (hζ.continuous_deriv le_rfl)).coeFn_toLp,
      pull_cylSpacePart_ae (T := T) (Lp.coeFn_sub (W1p.value u₁) (W1p.value u₂))]
      with p h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, h3, h4, hv_sub, h5, Pi.sub_apply, smul_eq_mul]
    ring
  have b1 : ‖cylVal (v₁ - v₂)‖ ^ 2 ≤
      (supNormOnIcc ζ T) ^ 2 * max T 0 * ‖W1p.value (u₁ - u₂)‖ ^ 2 :=
    (congrArg (fun x : L2Cylinder Omega T ↦ ‖x‖ ^ 2) hval_eq).trans_le
      (norm_toLp_cylTimePart_mul_spatial_sq (W1p.value (u₁ - u₂)) ζ hζ.continuous)
  have b2 : ‖cylGradX (v₁ - v₂)‖ ^ 2 ≤
      (supNormOnIcc ζ T) ^ 2 * max T 0 * ‖W1p.gradient (u₁ - u₂)‖ ^ 2 :=
    (congrArg (fun x : L2VecCylinder Omega T ↦ ‖x‖ ^ 2) hgx_eq).trans_le
      (norm_toLp_cylTimePart_mul_spatial_sq (W1p.gradient (u₁ - u₂)) ζ hζ.continuous)
  have b3 : ‖cylDt (v₁ - v₂)‖ ^ 2 ≤
      (supNormOnIcc (deriv ζ) T) ^ 2 * max T 0 * ‖W1p.value (u₁ - u₂)‖ ^ 2 :=
    (congrArg (fun x : L2Cylinder Omega T ↦ ‖x‖ ^ 2) hdt_eq).trans_le
      (norm_toLp_cylTimePart_mul_spatial_sq (W1p.value (u₁ - u₂)) (deriv ζ)
        (hζ.continuous_deriv le_rfl))
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  have hnonneg :
      0 ≤ (supNormOnIcc (deriv ζ) T) ^ 2 * max T 0 * ‖W1p.gradient (u₁ - u₂)‖ ^ 2 := by
    positivity
  calc ‖cylVal (v₁ - v₂)‖ ^ 2 + ‖cylGradX (v₁ - v₂)‖ ^ 2 + ‖cylDt (v₁ - v₂)‖ ^ 2
      ≤ ((supNormOnIcc ζ T) ^ 2 * max T 0 * ‖W1p.value (u₁ - u₂)‖ ^ 2) +
        ((supNormOnIcc ζ T) ^ 2 * max T 0 * ‖W1p.gradient (u₁ - u₂)‖ ^ 2) +
        ((supNormOnIcc (deriv ζ) T) ^ 2 * max T 0 * ‖W1p.value (u₁ - u₂)‖ ^ 2) :=
          add_le_add (add_le_add b1 b2) b3
    _ ≤ ((supNormOnIcc ζ T) ^ 2 * max T 0 * ‖W1p.value (u₁ - u₂)‖ ^ 2) +
        ((supNormOnIcc ζ T) ^ 2 * max T 0 * ‖W1p.gradient (u₁ - u₂)‖ ^ 2) +
        ((supNormOnIcc (deriv ζ) T) ^ 2 * max T 0 * ‖W1p.value (u₁ - u₂)‖ ^ 2) +
        ((supNormOnIcc (deriv ζ) T) ^ 2 * max T 0 * ‖W1p.gradient (u₁ - u₂)‖ ^ 2) :=
          le_add_of_nonneg_right hnonneg
    _ = ((supNormOnIcc ζ T) ^ 2 + (supNormOnIcc (deriv ζ) T) ^ 2) *
          max T 0 * (‖W1p.value (u₁ - u₂)‖ ^ 2 + ‖W1p.gradient (u₁ - u₂)‖ ^ 2) := by ring

private lemma tendsto_toLp_cylTimePart_mul_spatial {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    {ψ_seq : ℕ → Lp F 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    {ψ : Lp F 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : Tendsto ψ_seq atTop (nhds ψ)) (ζ : ℝ → ℝ) (hζ : Continuous ζ) :
    Tendsto (fun n ↦ (memLp_cylTimePart_mul_spatial (T := T) (ψ_seq n) ζ hζ).toLp _)
      atTop (nhds ((memLp_cylTimePart_mul_spatial (T := T) ψ ζ hζ).toLp _)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun n ↦ Real.sqrt ((supNormOnIcc ζ T) ^ 2 * max T 0 * ‖ψ_seq n - ψ‖ ^ 2))
    (fun n ↦ ?_) ?_
  · have heq :
        (memLp_cylTimePart_mul_spatial (T := T) (ψ_seq n) ζ hζ).toLp _ -
          (memLp_cylTimePart_mul_spatial (T := T) ψ ζ hζ).toLp _ =
          (memLp_cylTimePart_mul_spatial (T := T) (ψ_seq n - ψ) ζ hζ).toLp _ := by
      apply Lp.ext
      filter_upwards [
        Lp.coeFn_sub ((memLp_cylTimePart_mul_spatial (T := T) (ψ_seq n) ζ hζ).toLp _)
          ((memLp_cylTimePart_mul_spatial (T := T) ψ ζ hζ).toLp _),
        (memLp_cylTimePart_mul_spatial (T := T) (ψ_seq n) ζ hζ).coeFn_toLp,
        (memLp_cylTimePart_mul_spatial (T := T) ψ ζ hζ).coeFn_toLp,
        (memLp_cylTimePart_mul_spatial (T := T) (ψ_seq n - ψ) ζ hζ).coeFn_toLp,
        pull_cylSpacePart_ae (T := T) (Lp.coeFn_sub (ψ_seq n) ψ)]
        with p h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, h3, h4, h5, Pi.sub_apply, smul_sub]
    rw [heq, ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (norm_toLp_cylTimePart_mul_spatial_sq (ψ_seq n - ψ) ζ hζ)
  · rw [tendsto_iff_norm_sub_tendsto_zero] at hψ
    have h0 : Tendsto (fun n ↦ (supNormOnIcc ζ T) ^ 2 * max T 0 * ‖ψ_seq n - ψ‖ ^ 2)
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul (hψ.pow 2))
    have h1 := (Real.continuous_sqrt.tendsto 0).comp h0
    rwa [Real.sqrt_zero] at h1

private lemma exists_spatialTemporal_cauchy
    (φ : H10Spatial Omega) (ζ : ℝ → ℝ) (hζ : ContDiff ℝ 1 ζ) :
    ∃ (u_seq : ℕ → W1p volume Omega 2) (v_seq : ℕ → H1Cylinder Omega T) (v : H1Cylinder Omega T),
      Tendsto u_seq atTop (nhds (φ : W1p volume Omega 2)) ∧
      Tendsto v_seq atTop (nhds v) ∧
      ∀ n,
        (cylVal (v_seq n) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[volume.restrict
          (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
          (fun p ↦ W1p.value (u_seq n) (cylSpacePart p) * ζ (cylTimePart p)) ∧
        (cylGradX (v_seq n) : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d)) =ᵐ[
          volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
          (fun p ↦ ζ (cylTimePart p) • W1p.gradient (u_seq n) (cylSpacePart p)) ∧
        (cylDt (v_seq n) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[volume.restrict
          (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
          (fun p ↦ W1p.value (u_seq n) (cylSpacePart p) * deriv ζ (cylTimePart p)) := by
  have hmem_cl :
      (φ : W1p volume Omega 2) ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Omega 2)) := by
    rw [← coe_w1p0Submodule]
    exact φ.2
  obtain ⟨u_seq, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.1 hmem_cl
  choose φ_seq hφ_seq using hu_mem
  choose v_seq hv_spec using fun n ↦ exists_spatialTemporal_test (T := T) (φ_seq n) ζ hζ
  let C : ℝ := ((supNormOnIcc ζ T) ^ 2 + (supNormOnIcc (deriv ζ) T) ^ 2) * max T 0
  have hC0 : 0 ≤ C := by positivity
  have hcauchy : CauchySeq v_seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hcauchy_u := hu_tend.cauchySeq
    rw [Metric.cauchySeq_iff] at hcauchy_u
    obtain ⟨N, hN⟩ := hcauchy_u (ε / (Real.sqrt C + 1)) (div_pos hε (by positivity))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    simp only [dist_eq_norm] at hN ⊢
    have h1 : ‖v_seq m - v_seq n‖ ^ 2 ≤ C * ‖u_seq m - u_seq n‖ ^ 2 := by
      have hm1 := (hv_spec m).1; have hm2 := (hv_spec m).2.1; have hm3 := (hv_spec m).2.2
      have hn1 := (hv_spec n).1; have hn2 := (hv_spec n).2.1; have hn3 := (hv_spec n).2.2
      rw [hφ_seq m] at hm1 hm2 hm3
      rw [hφ_seq n] at hn1 hn2 hn3
      exact norm_sub_spatialTemporal_sq hζ hm1 hm2 hm3 hn1 hn2 hn3
    have h2 : ‖v_seq m - v_seq n‖ ≤ Real.sqrt C * ‖u_seq m - u_seq n‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
        mul_pow, Real.sq_sqrt hC0]
      exact h1
    calc ‖v_seq m - v_seq n‖ ≤ Real.sqrt C * ‖u_seq m - u_seq n‖ := h2
      _ ≤ (Real.sqrt C + 1) * ‖u_seq m - u_seq n‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (Real.sqrt C + 1) * (ε / (Real.sqrt C + 1)) :=
          mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨v, hv_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨u_seq, v_seq, v, hu_tend, hv_lim, fun n ↦ ?_⟩
  have h1 := (hv_spec n).1; have h2 := (hv_spec n).2.1; have h3 := (hv_spec n).2.2
  rw [hφ_seq n] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

private lemma exists_spatialTemporal_limit
    (φ : H10Spatial Omega) (ζ : ℝ → ℝ) (hζ : ContDiff ℝ 1 ζ) :
    ∃ v : H1Cylinder Omega T,
      cylVal v = (memLp_cylTimePart_mul_spatial (T := T)
        (W1p.value (φ : W1p volume Omega 2)) ζ hζ.continuous).toLp _ ∧
      cylGradX v = (memLp_cylTimePart_mul_spatial (T := T)
        (W1p.gradient (φ : W1p volume Omega 2)) ζ hζ.continuous).toLp _ ∧
      cylDt v = (memLp_cylTimePart_mul_spatial (T := T)
        (W1p.value (φ : W1p volume Omega 2)) (deriv ζ) (hζ.continuous_deriv le_rfl)).toLp _ := by
  obtain ⟨u_seq, v_seq, v, hu_tend, hv_lim, hv_spec⟩ :=
    exists_spatialTemporal_cauchy (T := T) φ ζ hζ
  have m_val := memLp_cylTimePart_mul_spatial (T := T) (W1p.value (φ : W1p volume Omega 2)) ζ
    hζ.continuous
  have m_gx := memLp_cylTimePart_mul_spatial (T := T) (W1p.gradient (φ : W1p volume Omega 2)) ζ
    hζ.continuous
  have m_dt := memLp_cylTimePart_mul_spatial (T := T) (W1p.value (φ : W1p volume Omega 2))
    (deriv ζ) (hζ.continuous_deriv le_rfl)
  have hval_seq : ∀ n, cylVal (v_seq n) =
      (memLp_cylTimePart_mul_spatial (T := T) (W1p.value (u_seq n)) ζ hζ.continuous).toLp _ := by
    intro n
    apply Lp.ext
    filter_upwards [(hv_spec n).1, (memLp_cylTimePart_mul_spatial (T := T) (W1p.value (u_seq n)) ζ
      hζ.continuous).coeFn_toLp] with p hp1 hp2
    rw [hp1, hp2, smul_eq_mul, mul_comm]
  have hgx_seq : ∀ n, cylGradX (v_seq n) =
      (memLp_cylTimePart_mul_spatial (T := T) (W1p.gradient (u_seq n)) ζ hζ.continuous).toLp _ := by
    intro n
    apply Lp.ext
    filter_upwards [(hv_spec n).2.1,
      (memLp_cylTimePart_mul_spatial (T := T) (W1p.gradient (u_seq n)) ζ
        hζ.continuous).coeFn_toLp] with p hp1 hp2
    rw [hp1, hp2]
  have hdt_seq : ∀ n, cylDt (v_seq n) =
      (memLp_cylTimePart_mul_spatial (T := T) (W1p.value (u_seq n)) (deriv ζ)
        (hζ.continuous_deriv le_rfl)).toLp _ := by
    intro n
    apply Lp.ext
    filter_upwards [(hv_spec n).2.2,
      (memLp_cylTimePart_mul_spatial (T := T) (W1p.value (u_seq n)) (deriv ζ)
        (hζ.continuous_deriv le_rfl)).coeFn_toLp] with p hp1 hp2
    rw [hp1, hp2, smul_eq_mul, mul_comm]
  have hval_lim : Tendsto (fun n ↦ cylVal (v_seq n)) atTop (nhds (m_val.toLp _)) := by
    have h := tendsto_toLp_cylTimePart_mul_spatial (T := T)
      ((W1p.valueL.continuous.tendsto (φ : W1p volume Omega 2)).comp hu_tend) ζ hζ.continuous
    simpa only [Function.comp_def, W1p.valueL_apply, ← hval_seq] using h
  have hgx_lim : Tendsto (fun n ↦ cylGradX (v_seq n)) atTop (nhds (m_gx.toLp _)) := by
    have h := tendsto_toLp_cylTimePart_mul_spatial (T := T)
      ((W1p.gradientL.continuous.tendsto (φ : W1p volume Omega 2)).comp hu_tend) ζ hζ.continuous
    simpa only [Function.comp_def, W1p.gradientL_apply, ← hgx_seq] using h
  have hdt_lim : Tendsto (fun n ↦ cylDt (v_seq n)) atTop (nhds (m_dt.toLp _)) := by
    have h := tendsto_toLp_cylTimePart_mul_spatial (T := T)
      ((W1p.valueL.continuous.tendsto (φ : W1p volume Omega 2)).comp hu_tend) (deriv ζ)
      (hζ.continuous_deriv le_rfl)
    simpa only [Function.comp_def, W1p.valueL_apply, ← hdt_seq] using h
  have hval_tend : Tendsto (fun n ↦ cylVal (v_seq n)) atTop (nhds (cylVal v)) := by
    have h := (W1p.valueL.continuous.tendsto v).comp hv_lim
    simpa only [Function.comp_def, cylVal_def, W1p.valueL_apply] using h
  have hgx_tend : Tendsto (fun n ↦ cylGradX (v_seq n)) atTop (nhds (cylGradX v)) := by
    have h :=
      (((spatialGradProjCLM d).compLpL 2 _ |>.continuous.comp
        W1p.gradientL.continuous).tendsto v).comp hv_lim
    simpa only [Function.comp_def, cylGradX_def, W1p.gradientL_apply] using h
  have hdt_tend : Tendsto (fun n ↦ cylDt (v_seq n)) atTop (nhds (cylDt v)) := by
    have h :=
      (((temporalDerivProjCLM d).compLpL 2 _ |>.continuous.comp
        W1p.gradientL.continuous).tendsto v).comp hv_lim
    simpa only [Function.comp_def, cylDt_def, W1p.gradientL_apply] using h
  exact ⟨v, tendsto_nhds_unique hval_tend hval_lim, tendsto_nhds_unique hgx_tend hgx_lim,
    tendsto_nhds_unique hdt_tend hdt_lim⟩

private lemma exists_spatialTemporal (φ : H10Spatial Omega) (ζ : ℝ → ℝ) (hζ : ContDiff ℝ 1 ζ) :
    ∃ v : H1Cylinder Omega T,
      (cylVal v : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[volume.restrict
        (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
        (fun p ↦ W1p.value (φ : W1p volume Omega 2) (cylSpacePart p) * ζ (cylTimePart p)) ∧
      (cylGradX v : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict
        (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
        (fun p ↦ ζ (cylTimePart p) • W1p.gradient (φ : W1p volume Omega 2) (cylSpacePart p)) ∧
      (cylDt v : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[volume.restrict
        (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
        (fun p ↦
          W1p.value (φ : W1p volume Omega 2) (cylSpacePart p) * deriv ζ (cylTimePart p)) := by
  obtain ⟨v, hval_eq, hgx_eq, hdt_eq⟩ := exists_spatialTemporal_limit (T := T) φ ζ hζ
  have m_val := memLp_cylTimePart_mul_spatial (T := T) (W1p.value (φ : W1p volume Omega 2)) ζ
    hζ.continuous
  have m_gx := memLp_cylTimePart_mul_spatial (T := T) (W1p.gradient (φ : W1p volume Omega 2)) ζ
    hζ.continuous
  have m_dt := memLp_cylTimePart_mul_spatial (T := T) (W1p.value (φ : W1p volume Omega 2))
    (deriv ζ) (hζ.continuous_deriv le_rfl)
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [hval_eq]
    filter_upwards [m_val.coeFn_toLp] with p hp
    rw [hp, smul_eq_mul, mul_comm]
  · rw [hgx_eq]
    exact m_gx.coeFn_toLp
  · rw [hdt_eq]
    filter_upwards [m_dt.coeFn_toLp] with p hp
    rw [hp, smul_eq_mul, mul_comm]

/-- Tensor-product modal element $(x, t) \mapsto \varphi(x) \zeta(t)$ in $H^1(Q)$ for
$\varphi \in H^1_0(\Omega)$ and $\zeta \in C^1(\mathbb{R})$. -/
def ofSpatialTemporal (φ : H10Spatial Omega) (ζ : ℝ → ℝ) (hζ : ContDiff ℝ 1 ζ) :
    H1Cylinder Omega T :=
  Classical.choose (exists_spatialTemporal φ ζ hζ)

theorem cylVal_ofSpatialTemporal_ae (φ : H10Spatial Omega) (ζ : ℝ → ℝ) (hζ : ContDiff ℝ 1 ζ) :
    (cylVal (ofSpatialTemporal (T := T) φ ζ hζ) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun p ↦ W1p.value (φ : W1p volume Omega 2) (cylSpacePart p) * ζ (cylTimePart p) :=
  (Classical.choose_spec (exists_spatialTemporal φ ζ hζ)).1

theorem cylGradX_ofSpatialTemporal_ae (φ : H10Spatial Omega) (ζ : ℝ → ℝ) (hζ : ContDiff ℝ 1 ζ) :
    (cylGradX (ofSpatialTemporal (T := T) φ ζ hζ) :
      EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun p ↦ ζ (cylTimePart p) • W1p.gradient (φ : W1p volume Omega 2) (cylSpacePart p) :=
  (Classical.choose_spec (exists_spatialTemporal φ ζ hζ)).2.1

theorem cylDt_ofSpatialTemporal_ae (φ : H10Spatial Omega) (ζ : ℝ → ℝ) (hζ : ContDiff ℝ 1 ζ) :
    (cylDt (ofSpatialTemporal (T := T) φ ζ hζ) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun p ↦ W1p.value (φ : W1p volume Omega 2) (cylSpacePart p) * deriv ζ (cylTimePart p) :=
  (Classical.choose_spec (exists_spatialTemporal φ ζ hζ)).2.2

end ModalEmbeddings

end Papers.arxiv_2512_23807

end
