module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.TensorSlotDerivatives
public import Papers.arxiv_2504_05850.GraphicalFunctions
public import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Spin Effective Laplacian `boxalpha` and Append-Edge PDE `eqF1fromf`

Completes Section 8.1 (`gft2.tex:930--1027`) of `arXiv:2504.05850v2`:

* `euclidLaplacianC_invPair_frame` and `euclidLaplacianC_tensorAnsatz_eq_spinBox`: proof of
  `\label{boxalpha}` (`\frac{1}{4}\Delta_{z_2} \to \Box_\lambda^\alpha`, `gft2.tex:1023`).
* `eq_of_sum_pairTensor2C_eq`, `spinBox_tensorAnsatz_of_pde`, `graphicalFunctionCoeff_conj`,
  `invPairToComplexPos`, and `spinBox_graphicalFunction_appendWeightOneEdgeGraph`: proof of
  `\label{eqF1fromf}` (`\Box_\lambda^\alpha f_{G_1}^\alpha = -\Gamma(\lambda)^{-1} f_G^\alpha`,
  `gft2.tex:938`) directly from the distributional Green's identity `\label{Qdelta}`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 8.1
(`\label{eqF1fromf}`, `\label{boxalpha}`, lines 930--1027).

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05850

open InnerProductSpace Laplacian MeasureTheory Metric Set Complex
open scoped RealInnerProductSpace Topology BigOperators ContDiff Distributions

/-! ### 1. Effective Laplace correspondence (`\label{boxalpha}`, `gft2.tex:1023`) -/

private lemma hasFDerivAt_finset_sum_bridge {E F ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {f : ι → E → F}
    {f' : ι → E →L[ℝ] F} {x : E} (h : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun w ↦ ∑ i ∈ s, f i w) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (0 : F) x
  | insert a t ha ih =>
    have ha' := h a (Finset.mem_insert_self a t)
    have ht' := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have hsum : (fun w ↦ ∑ i ∈ insert a t, f i w) = fun w ↦ f a w + ∑ i ∈ t, f i w :=
      funext fun w ↦ Finset.sum_insert ha
    rw [hsum, Finset.sum_insert ha]; exact ha'.add ht'

private lemma fixedSlot_eq_of_slot_bridge {I : Type*} (π : PairPartition2 I) {x : I} {s : Fin 2}
    (hx : π.slot x = some s) :
    fixedSlot π ⟨x, π.pair_eq_self_of_slot_eq_some hx⟩ = s := by
  rw [fixedSlot_def]; simp [hx]

private lemma contDiff_invPair : ContDiff ℝ ∞ invPair := by
  rw [funext invPair_eq_sq]
  exact ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).prodMk
    (((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add (Complex.imCLM.contDiff.pow 2))

private lemma fderiv_comp_euclidInvPair_z2 {D : ℕ} (hD : 2 ≤ D) (G : ℝ × ℝ → ℂ)
    {u : EuclideanSpace ℝ (Fin D)} (hu : DifferentiableAt ℝ G (euclidInvPair (frameZ1 D hD) u))
    (β : Fin D) :
    let v₁ := frameZ1 D hD
    fderiv ℝ (fun w ↦ G (euclidInvPair v₁ w)) u (EuclideanSpace.single β (1 : ℝ)) =
      (2 * (u β : ℂ)) * partialInv0 G (euclidInvPair v₁ u) +
        (2 * ((u β : ℂ) - (v₁ β : ℂ))) * partialInv1 G (euclidInvPair v₁ u) := by
  intro v₁
  have hfd := hu.hasFDerivAt.comp u (hasFDerivAt_euclidInvPair_z2 v₁ u)
  rw [show (fun w ↦ G (euclidInvPair v₁ w)) = G ∘ euclidInvPair v₁ from rfl, hfd.fderiv]
  have h1 : (innerSL ℝ u) (EuclideanSpace.single β (1 : ℝ)) = u β := by
    change ⟪u, EuclideanSpace.single β (1 : ℝ)⟫ = _
    rw [EuclideanSpace.inner_single_right]; simp
  have h2 : (innerSL ℝ (u - v₁)) (EuclideanSpace.single β (1 : ℝ)) = u β - v₁ β := by
    change ⟪u - v₁, EuclideanSpace.single β (1 : ℝ)⟫ = _
    rw [EuclideanSpace.inner_single_right]; simp
  simp only [ContinuousLinearMap.comp_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, v₁, norm_frameZ1, one_pow, div_one, smul_smul]
  rw [h1, h2, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul,
    ← partialInv0_def, ← partialInv1_def]
  push_cast; ring

private lemma hasFDerivAt_euclidInvPair_first_term {D : ℕ} (hD : 2 ≤ D) {G : ℝ × ℝ → ℂ} {z : ℂ}
    (hG : ContDiffAt ℝ 2 G (invPair z)) (β : Fin D) :
    let v₁ := frameZ1 D hD
    let v₂ := frameZ2 D hD z
    let H₀₀ := fderiv ℝ (partialInv0 G) (invPair z) (1, 0)
    let H₀₁ := fderiv ℝ (partialInv0 G) (invPair z) (0, 1)
    let H₁₀ := fderiv ℝ (partialInv1 G) (invPair z) (1, 0)
    let H₁₁ := fderiv ℝ (partialInv1 G) (invPair z) (0, 1)
    fderiv ℝ (fun u ↦ (2 * (u β : ℂ)) * partialInv0 G (euclidInvPair v₁ u) +
        (2 * ((u β : ℂ) - (v₁ β : ℂ))) * partialInv1 G (euclidInvPair v₁ u)) v₂
        (EuclideanSpace.single β (1 : ℝ)) =
      2 * partialInv0 G (invPair z) + 2 * partialInv1 G (invPair z) +
        4 * ((v₂ β : ℂ) ^ 2) * H₀₀ +
        4 * ((v₂ β : ℂ) * ((v₂ β : ℂ) - (v₁ β : ℂ))) * (H₀₁ + H₁₀) +
        4 * (((v₂ β : ℂ) - (v₁ β : ℂ)) ^ 2) * H₁₁ := by
  intro v₁ v₂ H₀₀ H₀₁ H₁₀ H₁₁
  have hDF_d : DifferentiableAt ℝ (fderiv ℝ G) (invPair z) :=
    (hG.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hu_fd : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin D) ↦ (2 * (u β : ℂ)))
      (Complex.ofRealCLM.comp ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) β)) v₂ :=
    (Complex.ofRealCLM.hasFDerivAt.comp v₂
      ((EuclideanSpace.proj (𝕜 := ℝ) β).hasFDerivAt.const_mul (2 : ℝ))).congr_of_eventuallyEq
      (.of_forall fun u ↦ by simp [EuclideanSpace.proj])
  have huv_fd : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin D) ↦ (2 * ((u β : ℂ) - (v₁ β : ℂ))))
      (Complex.ofRealCLM.comp ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) β)) v₂ :=
    (Complex.ofRealCLM.hasFDerivAt.comp v₂
      (((EuclideanSpace.proj (𝕜 := ℝ) β).hasFDerivAt.sub_const (v₁ β)).const_mul
        (2 : ℝ))).congr_of_eventuallyEq (.of_forall fun u ↦ by simp [EuclideanSpace.proj])
  have hp0_eq : partialInv0 G = fun y ↦ fderiv ℝ G y (1, 0) :=
    funext fun y ↦ partialInv0_def G y
  have hp1_eq : partialInv1 G = fun y ↦ fderiv ℝ G y (0, 1) :=
    funext fun y ↦ partialInv1_def G y
  have hp0_fd : HasFDerivAt (fun u ↦ partialInv0 G (euclidInvPair v₁ u))
      ((fderiv ℝ (partialInv0 G) (invPair z)).comp
        ((2 / ‖v₁‖ ^ 2) • (innerSL ℝ v₂).smulRight ((1, 0) : ℝ × ℝ) +
          (2 / ‖v₁‖ ^ 2) • (innerSL ℝ (v₂ - v₁)).smulRight ((0, 1) : ℝ × ℝ))) v₂ := by
    have h0 : HasFDerivAt (partialInv0 G) (fderiv ℝ (partialInv0 G) (invPair z)) (invPair z) := by
      rw [hp0_eq]; exact (hDF_d.clm_apply (differentiableAt_const ((1, 0) : ℝ × ℝ))).hasFDerivAt
    rw [show invPair z = euclidInvPair v₁ v₂ by simp [v₁, v₂]] at h0 ⊢
    exact h0.comp v₂ (hasFDerivAt_euclidInvPair_z2 v₁ v₂)
  have hp1_fd : HasFDerivAt (fun u ↦ partialInv1 G (euclidInvPair v₁ u))
      ((fderiv ℝ (partialInv1 G) (invPair z)).comp
        ((2 / ‖v₁‖ ^ 2) • (innerSL ℝ v₂).smulRight ((1, 0) : ℝ × ℝ) +
          (2 / ‖v₁‖ ^ 2) • (innerSL ℝ (v₂ - v₁)).smulRight ((0, 1) : ℝ × ℝ))) v₂ := by
    have h1 : HasFDerivAt (partialInv1 G) (fderiv ℝ (partialInv1 G) (invPair z)) (invPair z) := by
      rw [hp1_eq]; exact (hDF_d.clm_apply (differentiableAt_const ((0, 1) : ℝ × ℝ))).hasFDerivAt
    rw [show invPair z = euclidInvPair v₁ v₂ by simp [v₁, v₂]] at h1 ⊢
    exact h1.comp v₂ (hasFDerivAt_euclidInvPair_z2 v₁ v₂)
  have hsum := (hu_fd.mul hp0_fd).add (huv_fd.mul hp1_fd)
  have heq_f : (fun u : EuclideanSpace ℝ (Fin D) ↦
      (2 * (u β : ℂ)) * partialInv0 G (euclidInvPair v₁ u) +
        (2 * ((u β : ℂ) - (v₁ β : ℂ))) * partialInv1 G (euclidInvPair v₁ u)) =
      ((fun u : EuclideanSpace ℝ (Fin D) ↦ 2 * (u β : ℂ)) *
        fun u ↦ partialInv0 G (euclidInvPair v₁ u)) +
      ((fun u : EuclideanSpace ℝ (Fin D) ↦ 2 * ((u β : ℂ) - (v₁ β : ℂ))) *
        fun u ↦ partialInv1 G (euclidInvPair v₁ u)) := rfl
  rw [heq_f, hsum.fderiv]
  have h_dot1 : (innerSL ℝ v₂) (EuclideanSpace.single β (1 : ℝ)) = v₂ β := by
    change ⟪v₂, EuclideanSpace.single β (1 : ℝ)⟫ = _
    rw [EuclideanSpace.inner_single_right]; simp
  have h_dot2 : (innerSL ℝ (v₂ - v₁)) (EuclideanSpace.single β (1 : ℝ)) = v₂ β - v₁ β := by
    change ⟪v₂ - v₁, EuclideanSpace.single β (1 : ℝ)⟫ = _
    rw [EuclideanSpace.inner_single_right]; simp
  have hproj : (EuclideanSpace.proj (𝕜 := ℝ) β) (EuclideanSpace.single β (1 : ℝ)) = 1 := by
    simp [EuclideanSpace.proj]
  have hinv_z : euclidInvPair v₁ v₂ = invPair z := by simp [v₁, v₂]
  simp only [add_apply, ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply, v₁, norm_frameZ1, one_pow,
    div_one, smul_eq_mul, smul_smul, hproj, mul_one, h_dot1, h_dot2, hinv_z]
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, Complex.real_smul,
    Complex.real_smul, Complex.real_smul, Complex.real_smul]
  dsimp only [H₀₀, H₀₁, H₁₀, H₁₁]; push_cast; ring

/-- The scalar effective Laplacian correspondence: `(4 : ℂ)⁻¹ * euclidLaplacianC` on
`G ∘ euclidInvPair (frameZ1 D hD)` at `frameZ2 D hD z` equals `scalarBox (lambdaDim D)` on
`G ∘ invPair` at `z`. -/
theorem euclidLaplacianC_invPair_frame {D : ℕ} (hD : 2 ≤ D) {G : ℝ × ℝ → ℂ} {z : ℂ}
    (hz : z.im ≠ 0) (hG : ContDiffAt ℝ 2 G (invPair z)) :
    (4 : ℂ)⁻¹ * euclidLaplacianC D (fun w ↦ G (euclidInvPair (frameZ1 D hD) w))
        (frameZ2 D hD z) =
      scalarBox (lambdaDim D) (fun w ↦ G (invPair w)) z := by
  let v₁ := frameZ1 D hD
  let v₂ := frameZ2 D hD z
  have hev_G : ∀ᶠ p in 𝓝 (invPair z), ContDiffAt ℝ 2 G p := hG.eventually (by norm_num)
  have hcont_inv : Continuous (fun w ↦ euclidInvPair v₁ w) := by
    have heq : (fun w ↦ euclidInvPair v₁ w) =
        fun w ↦ (‖w‖ ^ 2 / ‖v₁‖ ^ 2, ‖w - v₁‖ ^ 2 / ‖v₁‖ ^ 2) :=
      funext fun w ↦ euclidInvPair_def v₁ w
    rw [heq]
    exact ((continuous_norm.pow 2).div_const _).prodMk
      (((continuous_id.sub continuous_const).norm.pow 2).div_const _)
  have hev_w : ∀ᶠ w in 𝓝 v₂, ContDiffAt ℝ 2 G (euclidInvPair v₁ w) := by
    have htend : Filter.Tendsto (fun w ↦ euclidInvPair v₁ w) (𝓝 v₂) (𝓝 (invPair z)) := by
      simpa [v₁, v₂] using hcont_inv.continuousAt (x := v₂) |>.tendsto
    exact hev_G.filter_mono htend
  have hfst : ∀ β : Fin D, ∀ᶠ u in 𝓝 v₂,
      fderiv ℝ (fun w ↦ G (euclidInvPair v₁ w)) u (EuclideanSpace.single β (1 : ℝ)) =
        (2 * (u β : ℂ)) * partialInv0 G (euclidInvPair v₁ u) +
          (2 * ((u β : ℂ) - (v₁ β : ℂ))) * partialInv1 G (euclidInvPair v₁ u) := fun β ↦ by
    filter_upwards [hev_w] with u hu
    exact fderiv_comp_euclidInvPair_z2 hD G (hu.differentiableAt (by norm_num)) β
  have hDF_d : DifferentiableAt ℝ (fderiv ℝ G) (invPair z) :=
    (hG.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let H₀₀ := fderiv ℝ (partialInv0 G) (invPair z) (1, 0)
  let H₀₁ := fderiv ℝ (partialInv0 G) (invPair z) (0, 1)
  let H₁₀ := fderiv ℝ (partialInv1 G) (invPair z) (1, 0)
  let H₁₁ := fderiv ℝ (partialInv1 G) (invPair z) (0, 1)
  have hsymm : H₀₁ = H₁₀ := by
    have hs := hG.isSymmSndFDerivAt (by simp) (0, 1) (1, 0)
    have hp0_eq : partialInv0 G = fun y ↦ fderiv ℝ G y (1, 0) :=
      funext fun y ↦ partialInv0_def G y
    have hp1_eq : partialInv1 G = fun y ↦ fderiv ℝ G y (0, 1) :=
      funext fun y ↦ partialInv1_def G y
    have hp0 : fderiv ℝ (partialInv0 G) (invPair z) (0, 1) =
        fderiv ℝ (fderiv ℝ G) (invPair z) (0, 1) (1, 0) := by
      have h' :=
        (hDF_d.hasFDerivAt.clm_apply (hasFDerivAt_const ((1, 0) : ℝ × ℝ) (invPair z))).fderiv
      rw [hp0_eq]; change fderiv ℝ (fun p ↦ fderiv ℝ G p (1, 0)) (invPair z) (0, 1) = _
      rw [h']; simp
    have hp1 : fderiv ℝ (partialInv1 G) (invPair z) (1, 0) =
        fderiv ℝ (fderiv ℝ G) (invPair z) (1, 0) (0, 1) := by
      have h' :=
        (hDF_d.hasFDerivAt.clm_apply (hasFDerivAt_const ((0, 1) : ℝ × ℝ) (invPair z))).fderiv
      rw [hp1_eq]; change fderiv ℝ (fun p ↦ fderiv ℝ G p (0, 1)) (invPair z) (1, 0) = _
      rw [h']; simp
    dsimp only [H₀₁, H₁₀]; rw [hp0, hp1, hs]
  have hs0 : (∑ β : Fin D, (v₂ β : ℂ) ^ 2) = z * starRingEnd ℂ z := by
    have h1 : (∑ β : Fin D, v₂ β ^ 2) = (z * starRingEnd ℂ z).re := by
      calc (∑ β : Fin D, v₂ β ^ 2) = ⟪v₂, v₂⟫ := by
            rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [RCLike.inner_apply, conj_trivial, sq]
        _ = (z * starRingEnd ℂ z).re := inner_frameZ2 D hD z
    have h2 := congrArg Complex.ofReal h1
    push_cast at h2
    rw [h2, Complex.conj_eq_iff_re.mp (by rw [map_mul, Complex.conj_conj, mul_comm])]
  have hs1 : (∑ β : Fin D, (v₂ β : ℂ) * ((v₂ β : ℂ) - (v₁ β : ℂ))) =
      z * starRingEnd ℂ z - (z + starRingEnd ℂ z) / 2 := by
    have h1 : (∑ β : Fin D, v₂ β * (v₂ β - v₁ β)) =
        (z * starRingEnd ℂ z).re - ((z + starRingEnd ℂ z) / 2).re := by
      calc (∑ β : Fin D, v₂ β * (v₂ β - v₁ β))
          = ⟪v₂, v₂⟫ - ⟪v₁, v₂⟫ := by
            rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [RCLike.inner_apply, conj_trivial, RCLike.inner_apply, conj_trivial]; ring
        _ = (z * starRingEnd ℂ z).re - ((z + starRingEnd ℂ z) / 2).re := by
            rw [inner_frameZ2, inner_frameZ1_frameZ2]
    have h2 := congrArg Complex.ofReal h1
    push_cast at h2; rw [h2]
    have hc1 : ((z * starRingEnd ℂ z).re : ℂ) = z * starRingEnd ℂ z :=
      Complex.conj_eq_iff_re.mp (by rw [map_mul, Complex.conj_conj, mul_comm])
    have hc2 : (((z + starRingEnd ℂ z) / 2).re : ℂ) = (z + starRingEnd ℂ z) / 2 :=
      Complex.conj_eq_iff_re.mp
        (by rw [map_div₀, map_add, Complex.conj_conj, map_ofNat]; simp [add_comm])
    rw [hc1, hc2]
  have hs2 : (∑ β : Fin D, ((v₂ β : ℂ) - (v₁ β : ℂ)) ^ 2) =
      (z - 1) * (starRingEnd ℂ z - 1) := by
    have h1 : (∑ β : Fin D, (v₂ β - v₁ β) ^ 2) =
        ((z - 1) * (starRingEnd ℂ z - 1)).re := by
      calc (∑ β : Fin D, (v₂ β - v₁ β) ^ 2) = ⟪v₂ - v₁, v₂ - v₁⟫ := by
            rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [RCLike.inner_apply, conj_trivial]; simp [sq]
        _ = ‖v₂ - v₁‖ ^ 2 := real_inner_self_eq_norm_sq _
        _ = ((z - 1) * (starRingEnd ℂ z - 1)).re := by
            simpa [v₁, v₂, norm_frameZ1] using norm_sq_frameZ2_sub_frameZ1 D hD z
    have h2 := congrArg Complex.ofReal h1
    push_cast at h2; rw [h2]
    exact Complex.conj_eq_iff_re.mp (by simp [mul_comm])
  have hLHS : (4 : ℂ)⁻¹ * euclidLaplacianC D (fun w ↦ G (euclidInvPair v₁ w)) v₂ =
      (D : ℂ) / 2 * (partialInv0 G (invPair z) + partialInv1 G (invPair z)) +
        (z * starRingEnd ℂ z) * H₀₀ +
        (z * starRingEnd ℂ z - (z + starRingEnd ℂ z) / 2) * (H₀₁ + H₁₀) +
        ((z - 1) * (starRingEnd ℂ z - 1)) * H₁₁ := by
    rw [euclidLaplacianC_def]
    have hterm : ∀ β : Fin D,
        fderiv ℝ (fun u ↦ fderiv ℝ (fun w ↦ G (euclidInvPair v₁ w)) u
            (EuclideanSpace.single β (1 : ℝ))) v₂ (EuclideanSpace.single β (1 : ℝ)) =
          2 * partialInv0 G (invPair z) + 2 * partialInv1 G (invPair z) +
            4 * ((v₂ β : ℂ) ^ 2) * H₀₀ +
            4 * ((v₂ β : ℂ) * ((v₂ β : ℂ) - (v₁ β : ℂ))) * (H₀₁ + H₁₀) +
            4 * (((v₂ β : ℂ) - (v₁ β : ℂ)) ^ 2) * H₁₁ := fun β ↦ by
      rw [Filter.EventuallyEq.fderiv_eq (hfst β)]
      exact hasFDerivAt_euclidInvPair_first_term hD hG β
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_assoc]
    simp_rw [← Finset.mul_sum, ← mul_assoc _ _ H₀₀, ← mul_assoc _ _ (H₀₁ + H₁₀),
      ← mul_assoc _ _ H₁₁, ← Finset.sum_mul, hs0, hs1, hs2]
    ring
  have hdzBar : dzBar (fun w ↦ G (invPair w)) =ᶠ[𝓝 z]
      fun w ↦ w * partialInv0 G (invPair w) + (w - 1) * partialInv1 G (invPair w) := by
    have htend : Filter.Tendsto invPair (𝓝 z) (𝓝 (invPair z)) :=
      contDiff_invPair.continuous.continuousAt.tendsto
    filter_upwards [hev_G.filter_mono htend] with w hw
    have hw' : ContDiffAt ℝ 2 G (invPair w) := hw
    exact dzBar_comp_invPair (hw'.differentiableAt (by norm_num))
  have hinv_d : DifferentiableAt ℝ invPair z :=
    contDiff_invPair.contDiffAt.differentiableAt (by simp)
  have hp0_eq : partialInv0 G = fun y ↦ fderiv ℝ G y (1, 0) :=
    funext fun y ↦ partialInv0_def G y
  have hp1_eq : partialInv1 G = fun y ↦ fderiv ℝ G y (0, 1) :=
    funext fun y ↦ partialInv1_def G y
  have hd_p0 : DifferentiableAt ℝ (fun w ↦ partialInv0 G (invPair w)) z := by
    rw [hp0_eq]; exact (hDF_d.clm_apply (differentiableAt_const ((1, 0) : ℝ × ℝ))).comp z hinv_d
  have hd_p1 : DifferentiableAt ℝ (fun w ↦ partialInv1 G (invPair w)) z := by
    rw [hp1_eq]; exact (hDF_d.clm_apply (differentiableAt_const ((0, 1) : ℝ × ℝ))).comp z hinv_d
  have hd_id : DifferentiableAt ℝ (fun w : ℂ ↦ w) z := differentiableAt_id
  have hd_sub1 : DifferentiableAt ℝ (fun w : ℂ ↦ w - 1) z := hd_id.sub_const 1
  have h_p0 : dz (fun w ↦ partialInv0 G (invPair w)) z =
      starRingEnd ℂ z * H₀₀ + (starRingEnd ℂ z - 1) * H₀₁ := by
    rw [hp0_eq]
    have hc := dz_comp_invPair (hDF_d.clm_apply (differentiableAt_const ((1, 0) : ℝ × ℝ)))
    rw [partialInv0_def, partialInv1_def] at hc
    simpa [hp0_eq, H₀₀, H₀₁] using hc
  have h_p1 : dz (fun w ↦ partialInv1 G (invPair w)) z =
      starRingEnd ℂ z * H₁₀ + (starRingEnd ℂ z - 1) * H₁₁ := by
    rw [hp1_eq]
    have hc := dz_comp_invPair (hDF_d.clm_apply (differentiableAt_const ((0, 1) : ℝ × ℝ)))
    rw [partialInv0_def, partialInv1_def] at hc
    simpa [hp1_eq, H₁₀, H₁₁] using hc
  have hdz_id : dz (fun w : ℂ ↦ w) z = 1 := dz_id z
  have hdz_sub1 : dz (fun w : ℂ ↦ w - 1) z = 1 := by
    rw [dz_sub hd_id (differentiableAt_const 1), hdz_id, dz_const, sub_zero]
  have hdelta0 : deltaOp 0 (fun w ↦ G (invPair w)) z =
      -(partialInv0 G (invPair z) + partialInv1 G (invPair z)) := by
    rw [partialInv0_eq_deltaOp (hG.differentiableAt (by norm_num)) hz,
      partialInv1_eq_deltaOp (hG.differentiableAt (by norm_num)) hz]
    ring
  have hdz_sum : dz (fun w ↦ w * partialInv0 G (invPair w) +
      (w - 1) * partialInv1 G (invPair w)) z =
      dz (fun w ↦ w * partialInv0 G (invPair w)) z +
        dz (fun w ↦ (w - 1) * partialInv1 G (invPair w)) z :=
    dz_add (hd_id.mul hd_p0) (hd_sub1.mul hd_p1)
  have hdz_m0 : dz (fun w ↦ w * partialInv0 G (invPair w)) z =
      z * dz (fun w ↦ partialInv0 G (invPair w)) z +
        dz (fun w : ℂ ↦ w) z * partialInv0 G (invPair z) :=
    dz_mul hd_id hd_p0
  have hdz_m1 : dz (fun w ↦ (w - 1) * partialInv1 G (invPair w)) z =
      (z - 1) * dz (fun w ↦ partialInv1 G (invPair w)) z +
        dz (fun w : ℂ ↦ w - 1) z * partialInv1 G (invPair z) :=
    dz_mul hd_sub1 hd_p1
  have hRHS : scalarBox (lambdaDim D) (fun w ↦ G (invPair w)) z =
      (1 + (lambdaDim D : ℂ)) * (partialInv0 G (invPair z) + partialInv1 G (invPair z)) +
        (z * starRingEnd ℂ z) * H₀₀ + z * (starRingEnd ℂ z - 1) * H₀₁ +
        (z - 1) * starRingEnd ℂ z * H₁₀ + ((z - 1) * (starRingEnd ℂ z - 1)) * H₁₁ := by
    rw [scalarBox_def, dz_congr hdzBar, hdz_sum, hdz_m0, hdz_m1, hdz_id, hdz_sub1, h_p0, h_p1,
      hdelta0]
    ring
  have hlam_eq : (1 + (lambdaDim D : ℂ)) = (D : ℂ) / 2 := by
    rw [lambdaDim_def]; push_cast; ring
  rw [hLHS, hRHS, hsymm, hlam_eq]; ring

/-- Spin effective Laplacian correspondence `\label{boxalpha}` (`gft2.tex:1023`):
$\frac{1}{4}\Delta_{z_2} A(0, \hat z_1, \hat z_2) = \sum_\pi (\Box_\lambda^\alpha f)_\pi(z)
g^{\pi^0} \hat z_1^{\pi^1} \hat z_2^{\pi^2}$. -/
theorem euclidLaplacianC_tensorAnsatz_eq_spinBox {I : Type*} [Fintype I] [DecidableEq I]
    {D : ℕ} (hD : 2 ≤ D) (N_G : ℝ) {F : PairPartition2 I → ℝ × ℝ → ℂ} {z : ℂ}
    (hz : z.im ≠ 0) (hF : ∀ π, ContDiffAt ℝ 2 (F π) (invPair z)) (α : I → Fin D) :
    (4 : ℂ)⁻¹ * euclidLaplacianC D (fun w ↦ tensorAnsatz D N_G F (frameZ1 D hD) w α)
        (frameZ2 D hD z) =
      ∑ π : PairPartition2 I,
        spinBox (lambdaDim D) (fun σ w ↦ F σ (invPair w)) π z *
          pairTensor2C D ![frameZ1 D hD, frameZ2 D hD z] π α := by
  let v₁ := frameZ1 D hD
  let v₂ := frameZ2 D hD z
  let f : PairPartition2 I → ℂ → ℂ := fun σ w ↦ F σ (invPair w)
  have hcont_inv : Continuous (fun w ↦ euclidInvPair v₁ w) := by
    have heq : (fun w ↦ euclidInvPair v₁ w) =
        fun w ↦ (‖w‖ ^ 2 / ‖v₁‖ ^ 2, ‖w - v₁‖ ^ 2 / ‖v₁‖ ^ 2) :=
      funext fun w ↦ euclidInvPair_def v₁ w
    rw [heq]
    exact ((continuous_norm.pow 2).div_const _).prodMk
      (((continuous_id.sub continuous_const).norm.pow 2).div_const _)
  have hev_all : ∀ᶠ u in 𝓝 v₂,
      ∀ π : PairPartition2 I, ContDiffAt ℝ 2 (F π) (euclidInvPair v₁ u) := by
    rw [Filter.eventually_all]
    intro π
    have htend : Filter.Tendsto (fun w ↦ euclidInvPair v₁ w) (𝓝 v₂) (𝓝 (invPair z)) := by
      simpa [v₁, v₂] using hcont_inv.continuousAt (x := v₂) |>.tendsto
    exact ((hF π).eventually (by norm_num)).filter_mono htend
  have hfst : ∀ β : Fin D, ∀ᶠ u in 𝓝 v₂,
      fderiv ℝ (fun w ↦ tensorAnsatz D N_G F v₁ w α) u (EuclideanSpace.single β (1 : ℝ)) =
        ∑ π : PairPartition2 I,
          (((2 * (u β : ℂ) * partialInv0 (F π) (euclidInvPair v₁ u) +
              2 * ((u β : ℂ) - (v₁ β : ℂ)) * partialInv1 (F π) (euclidInvPair v₁ u)) *
                pairTensor2C D ![v₁, u] π α) +
            F π (euclidInvPair v₁ u) * (pairTensor2SlotDeriv ![v₁, u] 1 π α β : ℂ)) := fun β ↦ by
    filter_upwards [hev_all] with u hu
    have hcomp_eq : (fun w ↦ tensorAnsatz D N_G F v₁ w α) =
        fun w ↦ ∑ π : PairPartition2 I, (pairTensor2 ℝ ![v₁, w] π α) •
          F π (euclidInvPair v₁ w) := by
      ext w; simp only [tensorAnsatz_def, v₁, norm_frameZ1, Real.one_rpow, Complex.ofReal_one,
        one_mul, inv_one, one_smul]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      rw [pairTensor2C_def, Complex.real_smul, mul_comm]
    have hterm : ∀ π : PairPartition2 I, HasFDerivAt
        (fun w ↦ (pairTensor2 ℝ ![v₁, w] π α) • F π (euclidInvPair v₁ w))
        ((pairTensor2 ℝ ![v₁, u] π α) •
            fderiv ℝ (fun w ↦ F π (euclidInvPair v₁ w)) u +
          (fderiv ℝ (fun w ↦ pairTensor2 ℝ ![v₁, w] π α) u).smulRight
            (F π (euclidInvPair v₁ u))) u := fun π ↦ by
      have hd1 : DifferentiableAt ℝ (fun w ↦ F π (euclidInvPair v₁ w)) u :=
        ((hu π).differentiableAt (by norm_num)).comp u
          (hasFDerivAt_euclidInvPair_z2 v₁ u).differentiableAt
      have hd2 : DifferentiableAt ℝ (fun w ↦ pairTensor2 ℝ ![v₁, w] π α) u :=
        differentiableAt_pairTensor2_slot1 v₁ u π α
      exact (hd2.hasFDerivAt.smul hd1.hasFDerivAt).congr_fderiv (by ext w; simp)
    rw [hcomp_eq, (hasFDerivAt_finset_sum_bridge Finset.univ fun π _ ↦ hterm π).fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply, Complex.real_smul]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [fderiv_comp_euclidInvPair_z2 hD (F π) ((hu π).differentiableAt (by norm_num)) β,
      fderiv_pairTensor2_slot1, pairTensor2C_def]
    ring
  have hsnd_β : ∀ β : Fin D,
      fderiv ℝ (fun u ↦ fderiv ℝ (fun w ↦ tensorAnsatz D N_G F v₁ w α) u
          (EuclideanSpace.single β (1 : ℝ))) v₂ (EuclideanSpace.single β (1 : ℝ)) =
        ∑ π : PairPartition2 I,
          ((fderiv ℝ (fun u ↦ (2 * (u β : ℂ)) * partialInv0 (F π) (euclidInvPair v₁ u) +
              (2 * ((u β : ℂ) - (v₁ β : ℂ))) * partialInv1 (F π) (euclidInvPair v₁ u)) v₂
                (EuclideanSpace.single β (1 : ℝ)) * pairTensor2C D ![v₁, v₂] π α) +
            2 * (2 * (v₁ β : ℂ) * deltaOp 1 (f π) z - 2 * (v₂ β : ℂ) * deltaOp 0 (f π) z) *
              (pairTensor2SlotDeriv ![v₁, v₂] 1 π α β : ℂ) +
            F π (invPair z) * (fderiv ℝ (fun w ↦ pairTensor2SlotDeriv ![v₁, w] 1 π α β) v₂
              (EuclideanSpace.single β (1 : ℝ)) : ℂ)) := fun β ↦ by
    rw [Filter.EventuallyEq.fderiv_eq (hfst β)]
    have hterm2 : ∀ π : PairPartition2 I, HasFDerivAt
        (fun u ↦ ((2 * (u β : ℂ) * partialInv0 (F π) (euclidInvPair v₁ u) +
            2 * ((u β : ℂ) - (v₁ β : ℂ)) * partialInv1 (F π) (euclidInvPair v₁ u)) *
              pairTensor2C D ![v₁, u] π α) +
          F π (euclidInvPair v₁ u) * (pairTensor2SlotDeriv ![v₁, u] 1 π α β : ℂ))
        ((pairTensor2C D ![v₁, v₂] π α •
            fderiv ℝ (fun u ↦ 2 * (u β : ℂ) * partialInv0 (F π) (euclidInvPair v₁ u) +
              2 * ((u β : ℂ) - (v₁ β : ℂ)) * partialInv1 (F π) (euclidInvPair v₁ u)) v₂ +
            (2 * (v₂ β : ℂ) * partialInv0 (F π) (invPair z) +
              2 * ((v₂ β : ℂ) - (v₁ β : ℂ)) * partialInv1 (F π) (invPair z)) •
                (Complex.ofRealCLM.comp (fderiv ℝ (fun u ↦ pairTensor2 ℝ ![v₁, u] π α) v₂))) +
          ((F π (invPair z)) • (Complex.ofRealCLM.comp
              (fderiv ℝ (fun u ↦ pairTensor2SlotDeriv ![v₁, u] 1 π α β) v₂)) +
            (pairTensor2SlotDeriv ![v₁, v₂] 1 π α β : ℂ) •
              fderiv ℝ (fun u ↦ F π (euclidInvPair v₁ u)) v₂)) v₂ := fun π ↦ by
      have hDF_d : DifferentiableAt ℝ (fderiv ℝ (F π)) (invPair z) :=
        ((hF π).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
      have hev1 : DifferentiableAt ℝ (fun u ↦
          2 * (u β : ℂ) * partialInv0 (F π) (euclidInvPair v₁ u) +
          2 * ((u β : ℂ) - (v₁ β : ℂ)) * partialInv1 (F π) (euclidInvPair v₁ u)) v₂ := by
        have h1 : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin D) ↦ (2 * (u β : ℂ))) v₂ :=
          (Complex.ofRealCLM.differentiableAt.comp v₂
            ((EuclideanSpace.proj (𝕜 := ℝ) β).differentiableAt.const_mul
              (2 : ℝ))).congr_of_eventuallyEq (.of_forall fun u ↦ by simp [EuclideanSpace.proj])
        have h2 : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin D) ↦
            (2 * ((u β : ℂ) - (v₁ β : ℂ)))) v₂ :=
          (Complex.ofRealCLM.differentiableAt.comp v₂
            (((EuclideanSpace.proj (𝕜 := ℝ) β).differentiableAt.sub_const (v₁ β)).const_mul
              (2 : ℝ))).congr_of_eventuallyEq (.of_forall fun u ↦ by simp [EuclideanSpace.proj])
        have hinv_d : DifferentiableAt ℝ (fun u ↦ euclidInvPair v₁ u) v₂ :=
          (hasFDerivAt_euclidInvPair_z2 v₁ v₂).differentiableAt
        have hp0_eq : partialInv0 (F π) = fun y ↦ fderiv ℝ (F π) y (1, 0) :=
          funext fun y ↦ partialInv0_def (F π) y
        have hp1_eq : partialInv1 (F π) = fun y ↦ fderiv ℝ (F π) y (0, 1) :=
          funext fun y ↦ partialInv1_def (F π) y
        have hp0_d : DifferentiableAt ℝ (fun u ↦ partialInv0 (F π) (euclidInvPair v₁ u)) v₂ := by
          have h0 : DifferentiableAt ℝ (partialInv0 (F π)) (euclidInvPair v₁ v₂) := by
            rw [hp0_eq]
            simpa [v₁, v₂] using hDF_d.clm_apply (differentiableAt_const ((1, 0) : ℝ × ℝ))
          exact h0.comp v₂ hinv_d
        have hp1_d : DifferentiableAt ℝ (fun u ↦ partialInv1 (F π) (euclidInvPair v₁ u)) v₂ := by
          have h0 : DifferentiableAt ℝ (partialInv1 (F π)) (euclidInvPair v₁ v₂) := by
            rw [hp1_eq]
            simpa [v₁, v₂] using hDF_d.clm_apply (differentiableAt_const ((0, 1) : ℝ × ℝ))
          exact h0.comp v₂ hinv_d
        exact (h1.mul hp0_d).add (h2.mul hp1_d)
      have hev2 : HasFDerivAt (fun u ↦ pairTensor2C D ![v₁, u] π α)
          (Complex.ofRealCLM.comp (fderiv ℝ (fun u ↦ pairTensor2 ℝ ![v₁, u] π α) v₂)) v₂ := by
        have heq : (fun u ↦ pairTensor2C D ![v₁, u] π α) =
            Complex.ofRealCLM ∘ (fun u ↦ pairTensor2 ℝ ![v₁, u] π α) :=
          funext fun u ↦ pairTensor2C_def D ![v₁, u] π α
        rw [heq]
        exact Complex.ofRealCLM.hasFDerivAt.comp v₂
          (differentiableAt_pairTensor2_slot1 v₁ v₂ π α).hasFDerivAt
      have hmA := hev1.hasFDerivAt.mul hev2
      have hF_d' : DifferentiableAt ℝ (F π) (euclidInvPair v₁ v₂) := by
        simpa [v₁, v₂] using (hF π).differentiableAt (by norm_num)
      have hdF : DifferentiableAt ℝ (fun u ↦ F π (euclidInvPair v₁ u)) v₂ :=
        hF_d'.comp v₂ (hasFDerivAt_euclidInvPair_z2 v₁ v₂).differentiableAt
      have hd_slot : DifferentiableAt ℝ (fun u ↦ pairTensor2SlotDeriv ![v₁, u] 1 π α β) v₂ := by
        let Fset := Finset.univ.filter fun u : I ↦ π.pair u = u
        let S₁ := Finset.univ.filter fun u : I ↦ π.slot u = some 1
        let g : I → EuclideanSpace ℝ (Fin D) → ℝ := fun y u ↦
          if hy : π.pair y = y then (![v₁, u] (fixedSlot π ⟨y, hy⟩)) (α y) else 1
        have hg_d : ∀ y ∈ Fset, DifferentiableAt ℝ (g y) v₂ := fun y hy ↦ by
          have hy' := (Finset.mem_filter.mp hy).2
          by_cases hs : π.slot y = some 1
          · have heq : g y = fun u ↦ u (α y) := funext fun u ↦ by
              simp [g, hy', fixedSlot_eq_of_slot_bridge π hs]
            rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) (α y)).differentiableAt
          · rcases π.slot_eq_some_zero_or_one hy' with hs0 | hs1
            · have heq : g y = fun _ ↦ v₁ (α y) := funext fun u ↦ by
                simp [g, hy', fixedSlot_eq_of_slot_bridge π hs0]
              rw [heq]; exact differentiableAt_const _
            · exact False.elim (hs hs1)
        have heq_s : (fun u ↦ pairTensor2SlotDeriv ![v₁, u] 1 π α β) = fun u ↦
            pairTensor ℝ π.pair π.involutive D α * ∑ x ∈ S₁,
              (if α x = β then (1 : ℝ) else 0) * ∏ y ∈ Fset.erase x, g y u :=
          funext fun u ↦ pairTensor2SlotDeriv_def ![v₁, u] 1 π α β
        rw [heq_s]
        have hprod_d : ∀ x : I, DifferentiableAt ℝ
            (fun u ↦ (if α x = β then (1 : ℝ) else 0) * ∏ y ∈ Fset.erase x, g y u) v₂ := by
          intro x
          have hp : ∀ s : Finset I, (∀ y ∈ s, DifferentiableAt ℝ (g y) v₂) →
              DifferentiableAt ℝ (fun u ↦ ∏ y ∈ s, g y u) v₂ := fun s hs ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | insert a t ha ih =>
              have heq : (fun u ↦ ∏ y ∈ insert a t, g y u) = fun u ↦ g a u * ∏ y ∈ t, g y u :=
                funext fun u ↦ Finset.prod_insert ha
              rw [heq]
              exact (hs a (Finset.mem_insert_self a t)).mul
                (ih fun y hy ↦ hs y (Finset.mem_insert_of_mem hy))
          exact (hp (Fset.erase x) fun y hy ↦ hg_d y (Finset.mem_of_mem_erase hy)).const_mul _
        have hsum_d : DifferentiableAt ℝ (fun u ↦ ∑ x ∈ S₁,
            (if α x = β then (1 : ℝ) else 0) * ∏ y ∈ Fset.erase x, g y u) v₂ := by
          induction S₁ using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            have heq : (fun u ↦ ∑ x ∈ insert a t, (if α x = β then (1 : ℝ) else 0) *
                  ∏ y ∈ Fset.erase x, g y u) =
                fun u ↦ ((if α a = β then (1 : ℝ) else 0) * ∏ y ∈ Fset.erase a, g y u) +
                  ∑ x ∈ t, (if α x = β then (1 : ℝ) else 0) * ∏ y ∈ Fset.erase x, g y u :=
              funext fun u ↦ Finset.sum_insert ha
            rw [heq]; exact (hprod_d a).add ih
        exact hsum_d.const_mul _
      have hev_slot : HasFDerivAt (fun u ↦ (pairTensor2SlotDeriv ![v₁, u] 1 π α β : ℂ))
          (Complex.ofRealCLM.comp (fderiv ℝ (fun u ↦ pairTensor2SlotDeriv ![v₁, u] 1 π α β) v₂))
          v₂ :=
        Complex.ofRealCLM.hasFDerivAt.comp v₂ hd_slot.hasFDerivAt
      have hmB := hdF.hasFDerivAt.mul hev_slot
      have hinv_z : euclidInvPair v₁ v₂ = invPair z := by simp [v₁, v₂]
      refine (hmA.add hmB).congr_fderiv ?_
      ext v; simp [hinv_z, pairTensor2C_def]; ring
    rw [(hasFDerivAt_finset_sum_bridge Finset.univ fun π _ ↦ hterm2 π).fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hF_d := (hF π).differentiableAt (by norm_num)
    have hF_slot_eval : fderiv ℝ (fun u ↦ F π (euclidInvPair v₁ u)) v₂
        (EuclideanSpace.single β (1 : ℝ)) =
        2 * (v₂ β : ℂ) * partialInv0 (F π) (invPair z) +
          2 * ((v₂ β : ℂ) - (v₁ β : ℂ)) * partialInv1 (F π) (invPair z) := by
      have h1 := fderiv_comp_euclidInvPair_z2 hD (F π) (u := v₂)
        (by simpa [v₁, v₂] using hF_d) β
      simpa [v₁, v₂] using h1
    rw [fderiv_pairTensor2_slot1, hF_slot_eval,
      partialInv0_eq_deltaOp hF_d hz, partialInv1_eq_deltaOp hF_d hz]
    ring
  change (4 : ℂ)⁻¹ * euclidLaplacianC D (fun w ↦ tensorAnsatz D N_G F v₁ w α) v₂ = _
  rw [euclidLaplacianC_def]
  have hsnd_sum : (∑ β : Fin D, fderiv ℝ (fun u ↦ fderiv ℝ
        (fun w ↦ tensorAnsatz D N_G F v₁ w α) u (EuclideanSpace.single β (1 : ℝ))) v₂
        (EuclideanSpace.single β (1 : ℝ))) =
      (∑ β : Fin D, ∑ π : PairPartition2 I,
        fderiv ℝ (fun u ↦ (2 * (u β : ℂ)) * partialInv0 (F π) (euclidInvPair v₁ u) +
            (2 * ((u β : ℂ) - (v₁ β : ℂ))) * partialInv1 (F π) (euclidInvPair v₁ u)) v₂
              (EuclideanSpace.single β (1 : ℝ)) * pairTensor2C D ![v₁, v₂] π α) +
      (∑ β : Fin D, ∑ π : PairPartition2 I,
        2 * (2 * (v₁ β : ℂ) * deltaOp 1 (f π) z - 2 * (v₂ β : ℂ) * deltaOp 0 (f π) z) *
          (pairTensor2SlotDeriv ![v₁, v₂] 1 π α β : ℂ)) +
      (∑ β : Fin D, ∑ π : PairPartition2 I,
        F π (invPair z) * (fderiv ℝ (fun w ↦ pairTensor2SlotDeriv ![v₁, w] 1 π α β) v₂
          (EuclideanSpace.single β (1 : ℝ)) : ℂ)) := by
    rw [Finset.sum_congr rfl fun β _ ↦ hsnd_β β]
    simp_rw [Finset.sum_add_distrib]
  have hpart1 : (4 : ℂ)⁻¹ * (∑ β : Fin D, ∑ π : PairPartition2 I,
      fderiv ℝ (fun u ↦ (2 * (u β : ℂ)) * partialInv0 (F π) (euclidInvPair v₁ u) +
        (2 * ((u β : ℂ) - (v₁ β : ℂ))) * partialInv1 (F π) (euclidInvPair v₁ u)) v₂
          (EuclideanSpace.single β (1 : ℝ)) * pairTensor2C D ![v₁, v₂] π α) =
      ∑ π : PairPartition2 I, scalarBox (lambdaDim D) (f π) z * pairTensor2C D ![v₁, v₂] π α := by
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [← Finset.sum_mul, ← mul_assoc]; congr 1
    have hlap := euclidLaplacianC_invPair_frame hD hz (hF π)
    rw [← hlap]; congr 1
    rw [euclidLaplacianC_def]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hev_G : ∀ᶠ p in 𝓝 (invPair z), ContDiffAt ℝ 2 (F π) p := (hF π).eventually (by norm_num)
    have htend : Filter.Tendsto (fun w ↦ euclidInvPair v₁ w) (𝓝 v₂) (𝓝 (invPair z)) := by
      simpa [v₁, v₂] using hcont_inv.continuousAt (x := v₂) |>.tendsto
    have hfst_π : ∀ᶠ u in 𝓝 v₂,
        fderiv ℝ (fun w ↦ F π (euclidInvPair v₁ w)) u (EuclideanSpace.single β (1 : ℝ)) =
          (2 * (u β : ℂ)) * partialInv0 (F π) (euclidInvPair v₁ u) +
            (2 * ((u β : ℂ) - (v₁ β : ℂ))) * partialInv1 (F π) (euclidInvPair v₁ u) := by
      filter_upwards [hev_G.filter_mono htend] with u hu
      have hu' : ContDiffAt ℝ 2 (F π) (euclidInvPair v₁ u) := hu
      exact fderiv_comp_euclidInvPair_z2 hD (F π) (hu'.differentiableAt (by norm_num)) β
    rw [Filter.EventuallyEq.fderiv_eq hfst_π]
  have hpart2 : (4 : ℂ)⁻¹ * (∑ β : Fin D, ∑ π : PairPartition2 I,
      2 * (2 * (v₁ β : ℂ) * deltaOp 1 (f π) z - 2 * (v₂ β : ℂ) * deltaOp 0 (f π) z) *
        (pairTensor2SlotDeriv ![v₁, v₂] 1 π α β : ℂ)) =
      (∑ π : PairPartition2 I, deltaOp 1 (z1ContractZ2Deriv f π) z * pairTensor2C D ![v₁, v₂] π α) -
        ∑ π : PairPartition2 I, (π.slot1Count : ℂ) * deltaOp 0 (f π) z *
          pairTensor2C D ![v₁, v₂] π α := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hswap : ∀ π : PairPartition2 I,
        (4 : ℂ)⁻¹ * (∑ β : Fin D,
          2 * (2 * (v₁ β : ℂ) * deltaOp 1 (f π) z - 2 * (v₂ β : ℂ) * deltaOp 0 (f π) z) *
            (pairTensor2SlotDeriv ![v₁, v₂] 1 π α β : ℂ)) =
        deltaOp 1 (f π) z * (∑ x ∈ Finset.univ.filter (fun x : I ↦ π.slot x = some 1),
            if hx : π.slot x = some 1 then
              pairTensor2C D ![v₁, v₂] (slot1ToSlot0 π x hx) α else 0) -
          (π.slot1Count : ℂ) * deltaOp 0 (f π) z * pairTensor2C D ![v₁, v₂] π α := fun π ↦ by
      have hsub : ∀ β : Fin D,
          2 * (2 * (v₁ β : ℂ) * deltaOp 1 (f π) z - 2 * (v₂ β : ℂ) * deltaOp 0 (f π) z) *
            (pairTensor2SlotDeriv ![v₁, v₂] 1 π α β : ℂ) =
          4 * deltaOp 1 (f π) z * ((v₁ β * pairTensor2SlotDeriv ![v₁, v₂] 1 π α β : ℝ) : ℂ) -
            4 * deltaOp 0 (f π) z * ((v₂ β * pairTensor2SlotDeriv ![v₁, v₂] 1 π α β : ℝ) : ℂ) :=
        fun β ↦ by push_cast; ring
      simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
        sum_slot0_mul_pairTensor2SlotDeriv_slot1, sum_slot1_mul_pairTensor2SlotDeriv_slot1]
      have hcast : ((∑ x ∈ Finset.univ.filter (fun x : I ↦ π.slot x = some 1),
          if hx : π.slot x = some 1 then
            pairTensor2 ℝ ![v₁, v₂] (slot1ToSlot0 π x hx) α else 0 : ℝ) : ℂ) =
          ∑ x ∈ Finset.univ.filter (fun x : I ↦ π.slot x = some 1),
            if hx : π.slot x = some 1 then
              pairTensor2C D ![v₁, v₂] (slot1ToSlot0 π x hx) α else 0 := by
        rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxs := (Finset.mem_filter.mp hx).2
        rw [dite_eq_left hxs, dite_eq_left hxs, pairTensor2C_def]
      rw [hcast, pairTensor2C_def]; push_cast; ring
    simp_rw [hswap, Finset.sum_sub_distrib]; congr 1
    have hd_z1 : ∀ ρ : PairPartition2 I,
        deltaOp 1 (z1ContractZ2Deriv f ρ) z =
          ∑ π : PairPartition2 I,
            ((Finset.univ.filter fun x : I ↦
              ∃ hx : π.slot x = some 1, slot1ToSlot0 π x hx = ρ).card : ℂ) *
              deltaOp 1 (f π) z := fun ρ ↦ by
      have heq : z1ContractZ2Deriv f ρ = fun w ↦ ∑ π : PairPartition2 I,
          ((Finset.univ.filter fun x : I ↦
            ∃ hx : π.slot x = some 1, slot1ToSlot0 π x hx = ρ).card : ℂ) * f π w :=
        funext fun w ↦ z1ContractZ2Deriv_def f ρ w
      have hdiff : ∀ π : PairPartition2 I, DifferentiableAt ℝ
          (fun w ↦ ((Finset.univ.filter fun x : I ↦
            ∃ hx : π.slot x = some 1, slot1ToSlot0 π x hx = ρ).card : ℂ) * f π w) z := fun π ↦
        (((hF π).differentiableAt (by norm_num)).comp z
          (contDiff_invPair.contDiffAt.differentiableAt (by simp))).const_mul _
      rw [heq, deltaOp_finset_sum_of_diff 1 Finset.univ _ (fun π _ ↦ hdiff π)]
      refine Finset.sum_congr rfl fun π _ ↦ deltaOp_const_mul 1 _ _ z
    simp_rw [hd_z1, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hfib : (∑ ρ : PairPartition2 I,
        ((Finset.univ.filter fun x : I ↦
          ∃ hx : π.slot x = some 1, slot1ToSlot0 π x hx = ρ).card : ℂ) *
            deltaOp 1 (f π) z * pairTensor2C D ![v₁, v₂] ρ α) =
        deltaOp 1 (f π) z * ∑ ρ : PairPartition2 I, ∑ x ∈ Finset.univ.filter (fun x : I ↦
            ∃ hx : π.slot x = some 1, slot1ToSlot0 π x hx = ρ),
          pairTensor2C D ![v₁, v₂] ρ α := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hfib]; congr 1
    have hinner : ∀ ρ : PairPartition2 I,
        (∑ x ∈ Finset.univ.filter (fun x : I ↦
            ∃ hx : π.slot x = some 1, slot1ToSlot0 π x hx = ρ),
          pairTensor2C D ![v₁, v₂] ρ α) =
        ∑ x ∈ (Finset.univ.filter (fun x : I ↦ π.slot x = some 1)).filter
            (fun x ↦ if hx : π.slot x = some 1 then slot1ToSlot0 π x hx = ρ else False),
          if hx : π.slot x = some 1 then
            pairTensor2C D ![v₁, v₂] (slot1ToSlot0 π x hx) α
          else 0 := by
      intro ρ
      have hfilt : (Finset.univ.filter (fun x : I ↦
          ∃ hx : π.slot x = some 1, slot1ToSlot0 π x hx = ρ)) =
          (Finset.univ.filter (fun x : I ↦ π.slot x = some 1)).filter
            (fun x ↦ if hx : π.slot x = some 1 then slot1ToSlot0 π x hx = ρ else False) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hx, hρ⟩; exact ⟨hx, by rw [dite_eq_left hx]; exact hρ⟩
        · rintro ⟨hx, hρ⟩; rw [dite_eq_left hx] at hρ; exact ⟨hx, hρ⟩
      rw [hfilt]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hρ := (Finset.mem_filter.mp hx).2
      rw [dite_eq_left hx'] at hρ ⊢; rw [hρ]
    simp_rw [hinner]
    symm
    rw [← Finset.sum_fiberwise (Finset.univ.filter fun x : I ↦ π.slot x = some 1)
      (fun x ↦ if hx : π.slot x = some 1 then slot1ToSlot0 π x hx else π)]
    refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx : π.slot x = some 1 <;> simp [hx]
  have hpart3 : (4 : ℂ)⁻¹ * (∑ β : Fin D, ∑ π : PairPartition2 I,
      F π (invPair z) * (fderiv ℝ (fun w ↦ pairTensor2SlotDeriv ![v₁, w] 1 π α β) v₂
        (EuclideanSpace.single β (1 : ℝ)) : ℂ)) =
      (4 : ℂ)⁻¹ * ∑ ρ : PairPartition2 I,
        z2LaplacianSlot f ρ z * pairTensor2C D ![v₁, v₂] ρ α := by
    congr 1; rw [Finset.sum_comm]
    have hlhs : (∑ π : PairPartition2 I, ∑ β : Fin D, F π (invPair z) *
          (fderiv ℝ (fun w ↦ pairTensor2SlotDeriv ![v₁, w] 1 π α β) v₂
            (EuclideanSpace.single β (1 : ℝ)) : ℂ)) =
        ∑ π : PairPartition2 I, F π (invPair z) *
          ∑ p ∈ Finset.univ.filter (fun p : I × I ↦
              p.1 ≠ p.2 ∧ π.slot p.1 = some 1 ∧ π.slot p.2 = some 1),
            if h : p.1 ≠ p.2 ∧ π.slot p.1 = some 1 ∧ π.slot p.2 = some 1 then
              pairTensor2C D ![v₁, v₂] (pairSlot1Indices π p.1 p.2 h.1 h.2.1 h.2.2) α else 0 := by
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      rw [← Finset.mul_sum, ← Complex.ofReal_sum, sum_fderiv_pairTensor2SlotDeriv_slot1]
      congr 1; rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpm := (Finset.mem_filter.mp hp).2
      rw [dite_eq_left hpm, dite_eq_left hpm, pairTensor2C_def]
    rw [hlhs]
    simp_rw [z2LaplacianSlot_def, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hrhs : (∑ ρ : PairPartition2 I, ((Finset.univ.filter fun p : I × I ↦
          ∃ (hxy : p.1 ≠ p.2) (hx : π.slot p.1 = some 1) (hy : π.slot p.2 = some 1),
            pairSlot1Indices π p.1 p.2 hxy hx hy = ρ).card : ℂ) *
          f π z * pairTensor2C D ![v₁, v₂] ρ α) =
        F π (invPair z) * ∑ ρ : PairPartition2 I, ∑ p ∈ Finset.univ.filter (fun p : I × I ↦
            ∃ (hxy : p.1 ≠ p.2) (hx : π.slot p.1 = some 1) (hy : π.slot p.2 = some 1),
              pairSlot1Indices π p.1 p.2 hxy hx hy = ρ),
          pairTensor2C D ![v₁, v₂] ρ α := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [f]; ring
    rw [hrhs]; congr 1
    let S := Finset.univ.filter (fun p : I × I ↦
      p.1 ≠ p.2 ∧ π.slot p.1 = some 1 ∧ π.slot p.2 = some 1)
    rw [← Finset.sum_fiberwise S (fun p ↦
      if h : p.1 ≠ p.2 ∧ π.slot p.1 = some 1 ∧ π.slot p.2 = some 1 then
        pairSlot1Indices π p.1 p.2 h.1 h.2.1 h.2.2 else π)]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have hfilt : (Finset.univ.filter fun p : I × I ↦
        ∃ (hxy : p.1 ≠ p.2) (hx : π.slot p.1 = some 1) (hy : π.slot p.2 = some 1),
          pairSlot1Indices π p.1 p.2 hxy hx hy = ρ) =
        S.filter (fun p ↦ (if h : p.1 ≠ p.2 ∧ π.slot p.1 = some 1 ∧ π.slot p.2 = some 1 then
          pairSlot1Indices π p.1 p.2 h.1 h.2.1 h.2.2 else π) = ρ) := by
      ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxy, hx, hy, hρ⟩
        exact ⟨⟨hxy, hx, hy⟩, by rw [dite_eq_left ⟨hxy, hx, hy⟩]; exact hρ⟩
      · rintro ⟨h, hρ⟩
        rw [dite_eq_left h] at hρ
        exact ⟨h.1, h.2.1, h.2.2, hρ⟩
    rw [hfilt]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpm := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hρ := (Finset.mem_filter.mp hp).2
    rw [dite_eq_left hpm] at hρ ⊢; rw [hρ]
  rw [hsnd_sum, mul_add, mul_add, hpart1, hpart2, hpart3]
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [spinBox_def, spinBoxDiag_def, spinBoxNilp_def, scalarBox_def, scalarBox_def]
  ring

/-! ### 2. Append-edge effective Laplace PDE (`\label{eqF1fromf}`, `gft2.tex:938`) -/

/-- Uniqueness of complex coefficients in the `pairTensor2C` frame basis for `2 + |I|/2 ≤ D` and
`z.im ≠ 0`. -/
theorem eq_of_sum_pairTensor2C_eq {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (hD : 2 + Fintype.card I / 2 ≤ D) {z : ℂ} (hz : z.im ≠ 0) (c₁ c₂ : PairPartition2 I → ℂ)
    (hc : ∀ α : I → Fin D,
      (∑ π : PairPartition2 I,
        c₁ π * pairTensor2C D ![frameZ1 D (by omega), frameZ2 D (by omega) z] π α) =
      ∑ π : PairPartition2 I,
        c₂ π * pairTensor2C D ![frameZ1 D (by omega), frameZ2 D (by omega) z] π α)
    (π : PairPartition2 I) : c₁ π = c₂ π := by
  have h2D : 2 ≤ D := by omega
  have hstep : ∀ (c : PairPartition2 I → ℂ),
      (∑ σ : PairPartition2 I, (graphicalFunctionDualReal I D z π σ : ℂ) *
        ∑ α : I → Fin D,
          (∑ τ : PairPartition2 I, c τ * pairTensor2C D ![frameZ1 D h2D, frameZ2 D h2D z] τ α) *
            pairTensor2C D ![frameZ1 D h2D, frameZ2 D h2D z] σ α) = c π := fun c ↦ by
    have hinner : ∀ σ : PairPartition2 I,
        (∑ α : I → Fin D,
          (∑ τ : PairPartition2 I, c τ * pairTensor2C D ![frameZ1 D h2D, frameZ2 D h2D z] τ α) *
            pairTensor2C D ![frameZ1 D h2D, frameZ2 D h2D z] σ α) =
          ∑ τ : PairPartition2 I, c τ * (evalPairBilinMatrix2Real I D z τ σ : ℂ) := fun σ ↦ by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum, pairTensor2C_def, ← Complex.ofReal_mul,
        ← Complex.ofReal_sum, sum_pairTensor2_frame_mul_eq_real h2D z τ σ]
    simp_rw [hinner, Finset.mul_sum]; rw [Finset.sum_comm]
    have hτ : ∀ τ : PairPartition2 I,
        (∑ σ : PairPartition2 I, (graphicalFunctionDualReal I D z π σ : ℂ) *
          (c τ * (evalPairBilinMatrix2Real I D z τ σ : ℂ))) =
          c τ * (if τ = π then (1 : ℂ) else 0) := fun τ ↦ by
      have hbi := congrArg Complex.ofReal
        (sum_evalPairBilin2Real_mul_graphicalFunctionDualReal I hD hz τ π)
      rw [Complex.ofReal_sum] at hbi
      have hbi' : (∑ σ : PairPartition2 I,
          (evalPairBilinMatrix2Real I D z τ σ : ℂ) * (graphicalFunctionDualReal I D z π σ : ℂ)) =
          if τ = π then 1 else 0 := by
        simpa [apply_ite Complex.ofReal] using hbi
      rw [← hbi', Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ by ring
    simp_rw [hτ]; simp
  rw [← hstep c₁, ← hstep c₂]
  refine Finset.sum_congr rfl fun σ _ ↦ congrArg _
    (Finset.sum_congr rfl fun α _ ↦ congrArg (· * _) (hc α))

/-- Component-wise spin effective Laplace equation from a `tensorAnsatz` Euclidean PDE. -/
theorem spinBox_tensorAnsatz_of_pde {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (hD : 2 + Fintype.card I / 2 ≤ D) (N₁ N₀ : ℝ) (c : ℂ)
    {F₁ F₀ : PairPartition2 I → ℝ × ℝ → ℂ} {z : ℂ} (hz : z.im ≠ 0)
    (hF₁ : ∀ π, ContDiffAt ℝ 2 (F₁ π) (invPair z))
    (hpde : ∀ α : I → Fin D,
      (4 : ℂ)⁻¹ * euclidLaplacianC D (fun w ↦ tensorAnsatz D N₁ F₁ (frameZ1 D (by omega)) w α)
          (frameZ2 D (by omega) z) =
        c * tensorAnsatz D N₀ F₀ (frameZ1 D (by omega)) (frameZ2 D (by omega) z) α)
    (π : PairPartition2 I) :
    spinBox (lambdaDim D) (fun σ w ↦ F₁ σ (invPair w)) π z = c * F₀ π (invPair z) := by
  have h2D : 2 ≤ D := by omega
  refine eq_of_sum_pairTensor2C_eq hD hz
    (fun π ↦ spinBox (lambdaDim D) (fun σ w ↦ F₁ σ (invPair w)) π z)
    (fun π ↦ c * F₀ π (invPair z)) (fun α ↦ ?_) π
  rw [← euclidLaplacianC_tensorAnsatz_eq_spinBox h2D N₁ hz hF₁ α, hpde α,
    tensorAnsatz_frame, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ by ring

/-- Conjugation invariance of `graphicalFunctionCoeff`: reflecting coordinate `1` fixes
`frameZ1` and conjugates `frameZ2 z`, hence leaves `graphicalFunctionCoeff` unchanged. -/
theorem graphicalFunctionCoeff_conj {Vint E I C : Type*} {D : ℕ} (hD : 2 ≤ D)
    [Fintype Vint] [Fintype E] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (hD' : 2 + Fintype.card I / 2 ≤ D) (G : SpinFeynmanGraph (Fin 3) Vint E I C)
    {z : ℂ} (hz : z.im ≠ 0)
    (hint : ∀ β : I → Fin D,
      Integrable (feynmanIntegrand D G ![0, frameZ1 D hD, frameZ2 D hD z] β))
    (π : PairPartition2 I) :
    graphicalFunctionCoeff D hD G (starRingEnd ℂ z) π = graphicalFunctionCoeff D hD G z π := by
  have h01 : (⟨0, by omega⟩ : Fin D) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by simp)
  let R : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D) :=
    { toFun := fun v ↦ WithLp.toLp 2 (fun μ ↦ if μ = ⟨1, by omega⟩ then -v μ else v μ)
      invFun := fun v ↦ WithLp.toLp 2 (fun μ ↦ if μ = ⟨1, by omega⟩ then -v μ else v μ)
      left_inv := fun v ↦ by ext μ; by_cases h : μ = ⟨1, by omega⟩ <;> simp [h]
      right_inv := fun v ↦ by ext μ; by_cases h : μ = ⟨1, by omega⟩ <;> simp [h]
      map_add' := fun u v ↦ by ext μ; by_cases h : μ = ⟨1, by omega⟩ <;> simp [h]; ring
      map_smul' := fun r u ↦ by ext μ; by_cases h : μ = ⟨1, by omega⟩ <;> simp [h]
      norm_map' := fun v ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        by_cases h : μ = ⟨1, by omega⟩ <;> simp [h] }
  have hR1 : R (frameZ1 D hD) = frameZ1 D hD := by
    ext μ; change (if μ = ⟨1, by omega⟩ then -(frameZ1 D hD μ) else frameZ1 D hD μ) = _
    by_cases h1 : μ = ⟨1, by omega⟩
    · subst h1; simp [frameZ1_apply, h01.symm]
    · simp [h1]
  have hR2 : R (frameZ2 D hD z) = frameZ2 D hD (starRingEnd ℂ z) := by
    ext μ; change (if μ = ⟨1, by omega⟩ then -(frameZ2 D hD z μ) else frameZ2 D hD z μ) = _
    by_cases h1 : μ = ⟨1, by omega⟩
    · subst h1; simp [frameZ2_apply, h01.symm]
    · simp [frameZ2_apply, h1]
  have hGF : ∀ α : I → Fin D,
      graphicalFunction D hD G (starRingEnd ℂ z) α =
        ∑ β : I → Fin D, (∏ i : I, R (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
          graphicalFunction D hD G z β := fun α ↦ by
    simp_rw [graphicalFunction_def, threePointIntegral_def]
    have hvec : (![0, frameZ1 D hD, frameZ2 D hD (starRingEnd ℂ z)] :
        Fin 3 → EuclideanSpace ℝ (Fin D)) = fun j ↦ R (![0, frameZ1 D hD, frameZ2 D hD z] j) := by
      ext j μ; fin_cases j
      · simp
      · simp [hR1]
      · simp [hR2]
    rw [hvec]; exact feynmanIntegral_comp_linearIsometryEquiv R G _ hint α
  have hPT : ∀ (σ : PairPartition2 I) (α : I → Fin D),
      pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD (starRingEnd ℂ z)] σ α =
        ∑ β : I → Fin D, (∏ i : I, R (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
          pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] σ β := fun σ α ↦ by
    have hvec : (![frameZ1 D hD, frameZ2 D hD (starRingEnd ℂ z)] :
        Fin 2 → EuclideanSpace ℝ (Fin D)) = fun j ↦ R (![frameZ1 D hD, frameZ2 D hD z] j) := by
      ext j μ; fin_cases j <;> simp [hR1, hR2]
    rw [hvec]; exact pairTensor2_linearIsometryEquiv R ![frameZ1 D hD, frameZ2 D hD z] σ α
  exact graphicalFunctionCoeff_unique (z := starRingEnd ℂ z) hD' G (by simpa using hz)
    (graphicalFunctionCoeff D hD G z) (fun α ↦ by
      have heq := funext (graphicalFunction_eq_sum_pairTensor2 hD' G hz hint)
      calc graphicalFunction D hD G (starRingEnd ℂ z) α
          = ∑ β : I → Fin D, (∏ i : I, R (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
              graphicalFunction D hD G z β := hGF α
        _ = ∑ β : I → Fin D, (∏ i : I, R (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
              ∑ σ : PairPartition2 I, graphicalFunctionCoeff D hD G z σ *
                pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] σ β := by
            refine Finset.sum_congr rfl fun β _ ↦ congrArg _ (congrFun heq β)
        _ = ∑ σ : PairPartition2 I, graphicalFunctionCoeff D hD G z σ *
              ∑ β : I → Fin D, (∏ i : I, R (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
                pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD z] σ β := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
        _ = ∑ σ : PairPartition2 I, graphicalFunctionCoeff D hD G z σ *
              pairTensor2 ℝ ![frameZ1 D hD, frameZ2 D hD (starRingEnd ℂ z)] σ α := by
            refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ (hPT σ α).symm) π

/-- Canonical inverse map from cross-ratio invariants `(a, b) = (z z̄, (z - 1)(z̄ - 1))` to the
upper half-plane. -/
def invPairToComplexPos (p : ℝ × ℝ) : ℂ :=
  ⟨(1 + p.1 - p.2) / 2, Real.sqrt (p.1 - ((1 + p.1 - p.2) / 2) ^ 2)⟩

theorem invPairToComplexPos_def (p : ℝ × ℝ) :
    invPairToComplexPos p =
      ⟨(1 + p.1 - p.2) / 2, Real.sqrt (p.1 - ((1 + p.1 - p.2) / 2) ^ 2)⟩ := by
  unfold invPairToComplexPos; rfl

theorem invPairToComplexPos_invPair (z : ℂ) :
    invPairToComplexPos (invPair z) = if 0 ≤ z.im then z else starRingEnd ℂ z := by
  have hre : (1 + (invPair z).1 - (invPair z).2) / 2 = z.re := by
    rw [invPair_eq_sq]; ring
  have him : (invPair z).1 - z.re ^ 2 = z.im ^ 2 := by
    rw [← hre, invPair_eq_sq]; ring
  rw [invPairToComplexPos_def, hre, him, Real.sqrt_sq_eq_abs]
  split_ifs with h
  · exact Complex.ext rfl (by simp [abs_of_nonneg h])
  · exact Complex.ext rfl (by simp [abs_of_neg (lt_of_not_ge h)])

/-- Full append-edge effective Laplace PDE `\label{eqF1fromf}` (`gft2.tex:938`):
for `3 ≤ D` and `2 + |I|/2 ≤ D`, if `threePointIntegral D (appendWeightOneEdgeGraph G)` is
locally $C^2$ around `frameZ2 z` (`z.im ≠ 0`), agrees with the `tensorAnsatz` built from
invariant scalar components `F₁, F₀`, and satisfies the Green's identity integrability hypotheses,
then $\Box_\lambda^\alpha f_{G_1}^\alpha(z) = -\Gamma(\lambda)^{-1} f_G^\alpha(z)$. -/
theorem spinBox_graphicalFunction_appendWeightOneEdgeGraph {Vint E I C : Type*} {D : ℕ}
    (hD : 3 ≤ D)
    [Fintype Vint] [Fintype E] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (hD_rank : 2 + Fintype.card I / 2 ≤ D)
    (G : SpinFeynmanGraph (Fin 3) Vint E I C) {z : ℂ} (hz : z.im ≠ 0)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin D)))
    (hz_mem : frameZ2 D (by omega) z ∈ Ω)
    {F₁ F₀ : PairPartition2 I → ℝ × ℝ → ℂ}
    (hF₁_cd : ∀ π, ContDiffAt ℝ 2 (F₁ π) (invPair z))
    (hA₁_cd : ∀ α : I → Fin D,
      ContDiffOn ℝ 2 (fun w ↦ threePointIntegral D (appendWeightOneEdgeGraph G) 0
        (frameZ1 D (by omega)) w α) Ω)
    (hA₀_cont : ∀ α : I → Fin D,
      ContinuousOn (fun w ↦ threePointIntegral D G 0 (frameZ1 D (by omega)) w α) Ω)
    (hA₁_eq : ∀ α : I → Fin D, ∀ᶠ w in 𝓝 (frameZ2 D (by omega) z),
      (threePointIntegral D (appendWeightOneEdgeGraph G) 0 (frameZ1 D (by omega)) w α : ℂ) =
        tensorAnsatz D (scalingWeight D (appendWeightOneEdgeGraph G)) F₁
          (frameZ1 D (by omega)) w α)
    (hA₀_eq : ∀ α : I → Fin D,
      (threePointIntegral D G 0 (frameZ1 D (by omega)) (frameZ2 D (by omega) z) α : ℂ) =
        tensorAnsatz D (scalingWeight D G) F₀ (frameZ1 D (by omega)) (frameZ2 D (by omega) z) α)
    (hint_y : ∀ (α : I → Fin D), ∀ z₂ ∈ (Ω : Set (EuclideanSpace ℝ (Fin D))),
      Integrable (fun p : EuclideanSpace ℝ (Fin D) × (Vint → EuclideanSpace ℝ (Fin D)) ↦
        numPropagator D 1 Fin.elim0 p.1 z₂ *
          feynmanIntegrand D G ![0, frameZ1 D (by omega), p.1] α p.2)
        (volume.prod volume))
    (hswap : ∀ (α : I → Fin D) (φ : 𝓓(Ω, ℝ)),
      Integrable (fun p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦
        (numPropagator D 1 Fin.elim0 p.2 p.1 *
          threePointIntegral D G 0 (frameZ1 D (by omega)) p.2 α) *
          euclidLaplacian D (φ : EuclideanSpace ℝ (Fin D) → ℝ) p.1))
    (π : PairPartition2 I) :
    spinBox (lambdaDim D) (fun σ w ↦ F₁ σ (invPair w)) π z =
      -((Real.Gamma (lambdaDim D) : ℂ)⁻¹) * F₀ π (invPair z) := by
  have h2D : 2 ≤ D := by omega
  refine spinBox_tensorAnsatz_of_pde hD_rank (scalingWeight D (appendWeightOneEdgeGraph G))
    (scalingWeight D G) (-((Real.Gamma (lambdaDim D) : ℂ)⁻¹)) hz hF₁_cd (fun α ↦ ?_) π
  have hweak : ∀ φ : 𝓓(Ω, ℝ),
      (∫ z₂ : EuclideanSpace ℝ (Fin D),
        Δ (φ : EuclideanSpace ℝ (Fin D) → ℝ) z₂ •
          threePointIntegral D (appendWeightOneEdgeGraph G) 0 (frameZ1 D h2D) z₂ α) =
      ∫ z₂ : EuclideanSpace ℝ (Fin D), (φ : EuclideanSpace ℝ (Fin D) → ℝ) z₂ •
        (-(4 / Real.Gamma (lambdaDim D)) *
          threePointIntegral D G 0 (frameZ1 D h2D) z₂ α) := by
    intro φ
    have hΔ : (fun z₂ ↦ Δ (φ : EuclideanSpace ℝ (Fin D) → ℝ) z₂ •
        threePointIntegral D (appendWeightOneEdgeGraph G) 0 (frameZ1 D h2D) z₂ α) =
        fun z₂ ↦ threePointIntegral D (appendWeightOneEdgeGraph G) 0 (frameZ1 D h2D) z₂ α *
          euclidLaplacian D (φ : EuclideanSpace ℝ (Fin D) → ℝ) z₂ := by
      ext z₂
      rw [smul_eq_mul, mul_comm,
        euclidLaplacian_eq_laplacian D (φ.contDiff.contDiffAt.of_le (by simp))]
    have hrhs : (fun z₂ ↦ (φ : EuclideanSpace ℝ (Fin D) → ℝ) z₂ •
        (-(4 / Real.Gamma (lambdaDim D)) *
          threePointIntegral D G 0 (frameZ1 D h2D) z₂ α)) =
        fun z₂ ↦ -(4 / Real.Gamma (lambdaDim D)) *
          (threePointIntegral D G 0 (frameZ1 D h2D) z₂ α *
            (φ : EuclideanSpace ℝ (Fin D) → ℝ) z₂) := by
      ext z₂; rw [smul_eq_mul]; ring
    rw [hΔ, hrhs, integral_const_mul]
    exact integral_threePointIntegral_appendWeightOneEdgeGraph_mul_laplacian hD
      G 0 (frameZ1 D h2D) α φ.contDiff φ.hasCompactSupport
      (fun z₂ hz₂ ↦ hint_y α z₂ (φ.tsupport_subset hz₂)) (hswap α φ)
  have hpde_real : euclidLaplacian D
      (fun w ↦ threePointIntegral D (appendWeightOneEdgeGraph G) 0 (frameZ1 D h2D) w α)
      (frameZ2 D h2D z) =
      -(4 / Real.Gamma (lambdaDim D)) *
        threePointIntegral D G 0 (frameZ1 D h2D) (frameZ2 D h2D z) α := by
    have heqOn := (hA₁_cd α).eqOn_laplacian_of_forall_integral_laplacian_smul_eq
      ((continuousOn_const.mul (hA₀_cont α))) hweak
    have hpt := heqOn hz_mem
    rwa [← euclidLaplacian_eq_laplacian D ((hA₁_cd α).contDiffAt (Ω.isOpen.mem_nhds hz_mem))] at hpt
  have hofReal := congrArg (fun r : ℝ ↦ (4 : ℂ)⁻¹ * (r : ℂ)) hpde_real
  rw [ofReal_euclidLaplacian ((hA₁_cd α).contDiffAt (Ω.isOpen.mem_nhds hz_mem))] at hofReal
  have hev_C : (fun w ↦ (threePointIntegral D (appendWeightOneEdgeGraph G) 0
      (frameZ1 D h2D) w α : ℂ)) =ᶠ[𝓝 (frameZ2 D h2D z)]
      fun w ↦ tensorAnsatz D (scalingWeight D (appendWeightOneEdgeGraph G)) F₁
        (frameZ1 D h2D) w α := hA₁_eq α
  have hlap_eq : euclidLaplacianC D (fun w ↦ (threePointIntegral D (appendWeightOneEdgeGraph G) 0
      (frameZ1 D h2D) w α : ℂ)) (frameZ2 D h2D z) =
      euclidLaplacianC D (fun w ↦ tensorAnsatz D (scalingWeight D (appendWeightOneEdgeGraph G))
        F₁ (frameZ1 D h2D) w α) (frameZ2 D h2D z) := by
    rw [euclidLaplacianC_def, euclidLaplacianC_def]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hfd_ev : (fun u ↦ fderiv ℝ (fun w ↦ (threePointIntegral D (appendWeightOneEdgeGraph G)
        0 (frameZ1 D h2D) w α : ℂ)) u (EuclideanSpace.single β (1 : ℝ))) =ᶠ[𝓝 (frameZ2 D h2D z)]
        fun u ↦ fderiv ℝ (fun w ↦ tensorAnsatz D (scalingWeight D (appendWeightOneEdgeGraph G))
          F₁ (frameZ1 D h2D) w α) u (EuclideanSpace.single β (1 : ℝ)) := by
      filter_upwards [hev_C.eventually_nhds] with u hu
      rw [Filter.EventuallyEq.fderiv_eq hu]
    rw [Filter.EventuallyEq.fderiv_eq hfd_ev]
  rw [hlap_eq] at hofReal
  rw [hofReal]
  push_cast
  rw [hA₀_eq α]
  ring

end Papers.arxiv_2504_05850
end
