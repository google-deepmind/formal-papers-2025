module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.AppendEdgeBridge

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Coordinate Law `pz1` and Tensor-Slot Contraction Identities

First-order `z₁` coordinate derivative law (`\label{pz1}`) and the tensor-slot contraction
identities used to prove the spin effective Laplacian correspondence `\label{boxalpha}` in
Section 8.1 (`gft2.tex:930--1027`) of `arXiv:2504.05850v2`.

## Main declarations

* `hasFDerivAt_euclidInvPair_z1` and `fderiv_z1_tensorAnsatz`: coordinate derivative
  correspondence `\label{pz1}` (`gft2.tex:999`).
* `deltaOp_finset_sum_of_diff`: finite-sum linearity of `deltaOp k`.
* `sum_slot0_mul_pairTensor2SlotDeriv_slot1`, `sum_slot1_mul_pairTensor2SlotDeriv_slot1`,
  and `sum_fderiv_pairTensor2SlotDeriv_slot1`: contraction identities linking Euclidean coordinate
  derivatives on `pairTensor2` to `slot1ToSlot0`, `slot1Count`, and `pairSlot1Indices`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 8.1
(`\label{pz1}`, lines 975--1015).

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05850

open MeasureTheory Metric Set Complex
open scoped RealInnerProductSpace Topology BigOperators ContDiff

/-! ### 1. First-order `z₁` derivative law (`\label{pz1}`, `gft2.tex:999`) -/

private lemma hasFDerivAt_finset_sum_pde {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {f : ι → E → F}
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

private lemma hasFDerivAt_finset_prod_pde {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] (s : Finset ι) {f : ι → E → ℝ} {f' : ι → E →L[ℝ] ℝ} {x : E}
    (h : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun w ↦ ∏ i ∈ s, f i w) (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) • f' i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (1 : ℝ) x
  | insert a t ha ih =>
    have ha' := h a (Finset.mem_insert_self a t)
    have ht' := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have hm := ha'.mul ht'
    have hprod : (fun w ↦ ∏ i ∈ insert a t, f i w) = fun w ↦ f a w * ∏ i ∈ t, f i w :=
      funext fun w ↦ Finset.prod_insert ha
    rw [hprod]; refine hm.congr_fderiv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.smul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : i ≠ a := fun h0 ↦ ha (h0 ▸ hi)
    have hanot : a ∉ t.erase i := fun hmem ↦ ha (Finset.mem_erase.mp hmem).2
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert hanot, mul_smul]

private lemma fixedSlot_eq_of_slot_pde {I : Type*} (π : PairPartition2 I) {x : I} {s : Fin 2}
    (hx : π.slot x = some s) :
    fixedSlot π ⟨x, π.pair_eq_self_of_slot_eq_some hx⟩ = s := by
  rw [fixedSlot_def]; simp [hx]

private lemma differentiableAt_pairTensor2_slot0 {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (v₀ v₁ : EuclideanSpace ℝ (Fin D)) (π : PairPartition2 I) (α : I → Fin D) :
    DifferentiableAt ℝ (fun w ↦ pairTensor2 ℝ ![w, v₁] π α) v₀ := by
  classical
  let F := Finset.univ.filter fun y : I ↦ π.pair y = y
  let g : I → EuclideanSpace ℝ (Fin D) → ℝ := fun y w ↦
    if hy : π.pair y = y then (![w, v₁] (fixedSlot π ⟨y, hy⟩)) (α y) else 1
  have hg_fd : ∀ y ∈ F, HasFDerivAt (g y)
      (if π.slot y = some 0 then EuclideanSpace.proj (𝕜 := ℝ) (α y) else 0) v₀ := fun y hy ↦ by
    have hy' : π.pair y = y := (Finset.mem_filter.mp hy).2
    by_cases hs : π.slot y = some 0
    · rw [ite_eq_left hs]
      have hfs := fixedSlot_eq_of_slot_pde π hs
      have heq : g y = fun w ↦ w (α y) := funext fun w ↦ by simp [g, hy', hfs]
      rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) (α y)).hasFDerivAt
    · rw [ite_eq_right hs]
      rcases π.slot_eq_some_zero_or_one hy' with hs0 | hs1
      · exact False.elim (hs hs0)
      · have hfs := fixedSlot_eq_of_slot_pde π hs1
        have heq : g y = fun _ ↦ v₁ (α y) := funext fun w ↦ by simp [g, hy', hfs]
        rw [heq]; exact hasFDerivAt_const _ _
  have heq : (fun w ↦ pairTensor2 ℝ ![w, v₁] π α) =
      fun w ↦ pairTensor ℝ π.pair π.involutive D α • ∏ y ∈ F, g y w :=
    funext fun w ↦ pairTensor2_def ℝ ![w, v₁] π α
  rw [heq]
  exact ((hasFDerivAt_finset_prod_pde F hg_fd).const_smul
    (pairTensor ℝ π.pair π.involutive D α)).differentiableAt

/-- Derivative of `fun w ↦ euclidInvPair w z₂` at `z₁ ≠ 0`. -/
theorem hasFDerivAt_euclidInvPair_z1 {D : ℕ} {z₁ : EuclideanSpace ℝ (Fin D)} (hz₁ : z₁ ≠ 0)
    (z₂ : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (fun w ↦ euclidInvPair w z₂)
      ((-(2 * ‖z₂‖ ^ 2 / ‖z₁‖ ^ 4) • innerSL ℝ z₁).smulRight ((1, 0) : ℝ × ℝ) +
        (-(2 / ‖z₁‖ ^ 2) • innerSL ℝ (z₂ - z₁) -
          (2 * ‖z₂ - z₁‖ ^ 2 / ‖z₁‖ ^ 4) • innerSL ℝ z₁).smulRight ((0, 1) : ℝ × ℝ)) z₁ := by
  have hnorm2 : ‖z₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz₁)
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin D) ↦ ‖w‖ ^ 2) (2 • innerSL ℝ z₁) z₁ :=
    (hasFDerivAt_id z₁).norm_sq
  have hinv_sq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin D) ↦ (‖w‖ ^ 2)⁻¹)
      ((-2 / ‖z₁‖ ^ 4) • innerSL ℝ z₁) z₁ := by
    have h1 := (hasDerivAt_inv hnorm2).comp_hasFDerivAt z₁ hsq
    refine h1.congr_fderiv ?_
    ext v; simp; ring
  have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin D) ↦ ‖z₂‖ ^ 2 / ‖w‖ ^ 2)
      (-(2 * ‖z₂‖ ^ 2 / ‖z₁‖ ^ 4) • innerSL ℝ z₁) z₁ := by
    have h1 := hinv_sq.const_mul (‖z₂‖ ^ 2)
    have heq : (fun w : EuclideanSpace ℝ (Fin D) ↦ ‖z₂‖ ^ 2 / ‖w‖ ^ 2) =
        fun w ↦ ‖z₂‖ ^ 2 * (‖w‖ ^ 2)⁻¹ := funext fun w ↦ div_eq_mul_inv _ _
    rw [heq]; refine h1.congr_fderiv ?_; ext v; simp; ring
  have hnum : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin D) ↦ ‖z₂ - w‖ ^ 2)
      ((-2 : ℝ) • innerSL ℝ (z₂ - z₁)) z₁ := by
    have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin D) ↦ z₂ - w)
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D))) z₁ :=
      ((hasFDerivAt_const z₂ z₁).sub (hasFDerivAt_id z₁)).congr_fderiv (by ext v; simp)
    refine hsub.norm_sq.congr_fderiv ?_
    ext v; simp; ring
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin D) ↦ ‖z₂ - w‖ ^ 2 / ‖w‖ ^ 2)
      (-(2 / ‖z₁‖ ^ 2) • innerSL ℝ (z₂ - z₁) -
        (2 * ‖z₂ - z₁‖ ^ 2 / ‖z₁‖ ^ 4) • innerSL ℝ z₁) z₁ := by
    have heq : (fun w : EuclideanSpace ℝ (Fin D) ↦ ‖z₂ - w‖ ^ 2 / ‖w‖ ^ 2) =
        fun w ↦ ‖z₂ - w‖ ^ 2 * (‖w‖ ^ 2)⁻¹ := funext fun w ↦ div_eq_mul_inv _ _
    rw [heq]; refine (hnum.mul hinv_sq).congr_fderiv ?_
    ext v; simp; ring
  have hinv : (fun w ↦ euclidInvPair w z₂) =
      fun w ↦ (‖z₂‖ ^ 2 / ‖w‖ ^ 2, ‖z₂ - w‖ ^ 2 / ‖w‖ ^ 2) :=
    funext fun w ↦ euclidInvPair_def w z₂
  rw [hinv]
  exact (h0.prodMk h1).congr_fderiv (by ext v <;> simp)

/-- Coordinate derivative correspondence `\label{pz1}` (`gft2.tex:999`):
$\partial_{z_1}^\beta A(z_0, \hat z_1, \hat z_2) \to
\big(-\hat z_1^\beta(2\lambda N_G + |\pi^1| + |\pi^2| + 2\delta_2) + 2\hat z_2^\beta \delta_1 +
\partial_{\hat z_1^\beta}\big) f^\alpha(z)$. -/
theorem fderiv_z1_tensorAnsatz {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ} (hD : 2 ≤ D)
    (N_G : ℝ) {F : PairPartition2 I → ℝ × ℝ → ℂ} {z : ℂ} (hz : z.im ≠ 0)
    (hF : ∀ π, DifferentiableAt ℝ (F π) (invPair z)) (α : I → Fin D) (β : Fin D) :
    fderiv ℝ (fun w ↦ tensorAnsatz D N_G F w (frameZ2 D hD z) α) (frameZ1 D hD)
        (EuclideanSpace.single β (1 : ℝ)) =
      ∑ π : PairPartition2 I,
        (-(frameZ1 D hD β : ℂ) *
            ((2 * (lambdaDim D : ℂ) * (N_G : ℂ) + (π.slot0Count : ℂ) + (π.slot1Count : ℂ)) *
              F π (invPair z) + 2 * deltaOp 2 (fun w ↦ F π (invPair w)) z) +
          2 * (frameZ2 D hD z β : ℂ) * deltaOp 1 (fun w ↦ F π (invPair w)) z) *
            pairTensor2C D ![frameZ1 D hD, frameZ2 D hD z] π α +
        ∑ π : PairPartition2 I, F π (invPair z) *
          (pairTensor2SlotDeriv ![frameZ1 D hD, frameZ2 D hD z] 0 π α β : ℂ) := by
  let v₁ := frameZ1 D hD
  let v₂ := frameZ2 D hD z
  have hv₁_norm : ‖v₁‖ = 1 := norm_frameZ1 D hD
  have hv₁_ne : v₁ ≠ 0 := by rw [← norm_ne_zero_iff, hv₁_norm]; exact one_ne_zero
  have hcomp_eq : (fun w ↦ tensorAnsatz D N_G F w v₂ α) =ᶠ[𝓝 v₁]
      fun w ↦ ∑ π : PairPartition2 I,
        (‖w‖ ^ (-(2 * lambdaDim D * N_G + (π.slot0Count : ℝ) + (π.slot1Count : ℝ))) *
          pairTensor2 ℝ ![w, v₂] π α) • F π (euclidInvPair w v₂) := by
    filter_upwards [isOpen_ne.mem_nhds hv₁_ne] with w (hw : w ≠ 0)
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    rw [tensorAnsatz_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hvec : (![‖w‖⁻¹ • w, ‖w‖⁻¹ • v₂] : Fin 2 → EuclideanSpace ℝ (Fin D)) =
        fun k ↦ ‖w‖⁻¹ • ![w, v₂] k := by ext k μ; fin_cases k <;> rfl
    rw [Complex.real_smul, pairTensor2C_def, hvec, pairTensor2_smul_both]
    have hrpow : ‖w‖ ^ (-(2 * lambdaDim D * N_G)) * (‖w‖⁻¹) ^ (π.slot0Count + π.slot1Count) =
        ‖w‖ ^ (-(2 * lambdaDim D * N_G + (π.slot0Count : ℝ) + (π.slot1Count : ℝ))) := by
      rw [← Real.rpow_natCast ‖w‖⁻¹ (π.slot0Count + π.slot1Count), Real.inv_rpow hpos.le,
        ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos]
      congr 1; push_cast; ring
    rw [← hrpow]; push_cast; ring
  rw [hcomp_eq.fderiv_eq]
  have hterm : ∀ π : PairPartition2 I, HasFDerivAt
      (fun w ↦ (‖w‖ ^ (-(2 * lambdaDim D * N_G + (π.slot0Count : ℝ) + (π.slot1Count : ℝ))) *
          pairTensor2 ℝ ![w, v₂] π α) • F π (euclidInvPair w v₂))
      ((pairTensor2 ℝ ![v₁, v₂] π α) •
          fderiv ℝ (fun w ↦ F π (euclidInvPair w v₂)) v₁ +
        ((-(2 * lambdaDim D * N_G + (π.slot0Count : ℝ) + (π.slot1Count : ℝ)) *
              pairTensor2 ℝ ![v₁, v₂] π α) • innerSL ℝ v₁ +
            fderiv ℝ (fun w ↦ pairTensor2 ℝ ![w, v₂] π α) v₁).smulRight (F π (invPair z))) v₁ := by
    intro π
    let q : ℝ := 2 * lambdaDim D * N_G + (π.slot0Count : ℝ) + (π.slot1Count : ℝ)
    have hrpow_fd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin D) ↦ ‖w‖ ^ (-q))
        ((-q) • innerSL ℝ v₁) v₁ := by
      have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin D) ↦ (‖w‖ ^ 2) ^ (-q / 2))
          ((-q / 2) • (2 • innerSL ℝ v₁)) v₁ := by
        have h1 := (Real.hasDerivAt_rpow_const (p := -q / 2)
          (Or.inl (by simp [hv₁_norm]))).comp_hasFDerivAt v₁ ((hasFDerivAt_id v₁).norm_sq)
        refine h1.congr_fderiv ?_
        ext v; simp [hv₁_norm]
      have heq : (fun w : EuclideanSpace ℝ (Fin D) ↦ ‖w‖ ^ (-q)) =
          fun w ↦ (‖w‖ ^ 2) ^ (-q / 2) := funext fun w ↦ by
        rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg w)]; congr 1; ring
      rw [heq]; refine hsq.congr_fderiv ?_; ext v; simp; ring
    have hpt_d : DifferentiableAt ℝ (fun w ↦ pairTensor2 ℝ ![w, v₂] π α) v₁ :=
      differentiableAt_pairTensor2_slot0 v₁ v₂ π α
    have hsc_fd : HasFDerivAt (fun w ↦ ‖w‖ ^ (-q) * pairTensor2 ℝ ![w, v₂] π α)
        ((-q * pairTensor2 ℝ ![v₁, v₂] π α) • innerSL ℝ v₁ +
          fderiv ℝ (fun w ↦ pairTensor2 ℝ ![w, v₂] π α) v₁) v₁ := by
      refine (hrpow_fd.mul hpt_d.hasFDerivAt).congr_fderiv ?_
      ext v; simp [hv₁_norm]; ring
    have hF' : DifferentiableAt ℝ (F π) (euclidInvPair v₁ v₂) := by simpa [v₁, v₂] using hF π
    have hF_d : DifferentiableAt ℝ (fun w ↦ F π (euclidInvPair w v₂)) v₁ :=
      hF'.comp v₁ (hasFDerivAt_euclidInvPair_z1 hv₁_ne v₂).differentiableAt
    have heq_f : F π (euclidInvPair v₁ v₂) = F π (invPair z) := by simp [v₁, v₂]
    refine (hsc_fd.smul hF_d.hasFDerivAt).congr_fderiv ?_
    ext v; simp [hv₁_norm, heq_f, q]
  have hsum_fd := hasFDerivAt_finset_sum_pde Finset.univ fun π _ ↦ hterm π
  rw [hsum_fd.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, Complex.real_smul, smul_eq_mul]
  have hsplit : ∀ π : PairPartition2 I,
      (pairTensor2 ℝ ![v₁, v₂] π α : ℂ) *
          (fderiv ℝ (fun w ↦ F π (euclidInvPair w v₂)) v₁) (EuclideanSpace.single β (1 : ℝ)) +
        (-(2 * lambdaDim D * N_G + (π.slot0Count : ℝ) + (π.slot1Count : ℝ)) *
              pairTensor2 ℝ ![v₁, v₂] π α *
            ((innerSL ℝ v₁) (EuclideanSpace.single β (1 : ℝ))) +
          (fderiv ℝ (fun w ↦ pairTensor2 ℝ ![w, v₂] π α) v₁)
            (EuclideanSpace.single β (1 : ℝ)) : ℝ) * F π (invPair z) =
      (((pairTensor2 ℝ ![v₁, v₂] π α : ℂ) *
          (fderiv ℝ (fun w ↦ F π (euclidInvPair w v₂)) v₁) (EuclideanSpace.single β (1 : ℝ)) -
          (v₁ β : ℂ) * (2 * (lambdaDim D : ℂ) * (N_G : ℂ) + (π.slot0Count : ℂ) +
            (π.slot1Count : ℂ)) * F π (invPair z) * pairTensor2C D ![v₁, v₂] π α) +
        F π (invPair z) * (pairTensor2SlotDeriv ![v₁, v₂] 0 π α β : ℂ)) := fun π ↦ by
    have hdot : (innerSL ℝ v₁) (EuclideanSpace.single β (1 : ℝ)) = v₁ β := by
      change ⟪v₁, EuclideanSpace.single β (1 : ℝ)⟫ = _
      rw [EuclideanSpace.inner_single_right]; simp
    rw [hdot, fderiv_pairTensor2_slot0, pairTensor2C_def]
    push_cast; ring
  calc (∑ π : PairPartition2 I, _)
      = ∑ π : PairPartition2 I,
          (((pairTensor2 ℝ ![v₁, v₂] π α : ℂ) *
              (fderiv ℝ (fun w ↦ F π (euclidInvPair w v₂)) v₁) (EuclideanSpace.single β (1 : ℝ)) -
              (v₁ β : ℂ) * (2 * (lambdaDim D : ℂ) * (N_G : ℂ) + (π.slot0Count : ℂ) +
                (π.slot1Count : ℂ)) * F π (invPair z) * pairTensor2C D ![v₁, v₂] π α) +
            F π (invPair z) * (pairTensor2SlotDeriv ![v₁, v₂] 0 π α β : ℂ)) :=
          Finset.sum_congr rfl fun π _ ↦ hsplit π
    _ = _ := by
          rw [Finset.sum_add_distrib]; congr 1
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          have hF' : DifferentiableAt ℝ (F π) (euclidInvPair v₁ v₂) := by
            simpa [v₁, v₂] using hF π
          have hinv_fd :=
            (hF'.hasFDerivAt.comp v₁ (hasFDerivAt_euclidInvPair_z1 hv₁_ne v₂)).fderiv
          rw [show (fun w ↦ F π (euclidInvPair w v₂)) =
              (fun p ↦ F π p) ∘ fun w ↦ euclidInvPair w v₂ from rfl, hinv_fd]
          have h_dot1 : (innerSL ℝ v₁) (EuclideanSpace.single β (1 : ℝ)) = v₁ β := by
            change ⟪v₁, EuclideanSpace.single β (1 : ℝ)⟫ = _
            rw [EuclideanSpace.inner_single_right]; simp
          have h_dot2 : (innerSL ℝ (v₂ - v₁)) (EuclideanSpace.single β (1 : ℝ)) =
              v₂ β - v₁ β := by
            change ⟪v₂ - v₁, EuclideanSpace.single β (1 : ℝ)⟫ = _
            rw [EuclideanSpace.inner_single_right]; simp
          simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, FunLike.coe_smul,
            Pi.smul_apply, ContinuousLinearMap.smulRight_apply, hv₁_norm, one_pow, div_one,
            smul_eq_mul]
          rw [h_dot1, h_dot2]
          have hnv₂ : ‖v₂‖ ^ 2 = (z * starRingEnd ℂ z).re := by
            dsimp only [v₂]; rw [← real_inner_self_eq_norm_sq, inner_frameZ2]
          have hn21 : ‖v₂ - v₁‖ ^ 2 = ((z - 1) * (starRingEnd ℂ z - 1)).re := by
            dsimp only [v₁, v₂]
            simpa [norm_frameZ1] using norm_sq_frameZ2_sub_frameZ1 D hD z
          have hpa : euclidInvPair v₁ v₂ = invPair z := by simp [v₁, v₂]
          have hlin : fderiv ℝ (F π) (invPair z)
              ((-(2 * ‖v₂‖ ^ 2) * v₁ β) • (1, 0) +
                (-2 * (v₂ β - v₁ β) - 2 * ‖v₂ - v₁‖ ^ 2 * v₁ β) • (0, 1)) =
              (-(2 * (z * starRingEnd ℂ z).re * v₁ β) : ℂ) * partialInv0 (F π) (invPair z) +
                (-(2 * ((v₂ β : ℂ) - (v₁ β : ℂ))) -
                  2 * (((z - 1) * (starRingEnd ℂ z - 1)).re : ℂ) * (v₁ β : ℂ)) *
                  partialInv1 (F π) (invPair z) := by
            rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul,
              partialInv0_def, partialInv1_def, hnv₂, hn21]
            push_cast; ring
          rw [hpa, hlin, partialInv0_eq_deltaOp (hF π) hz, partialInv1_eq_deltaOp (hF π) hz,
            deltaOp_two, pairTensor2C_def]
          have hre1 : ((z * starRingEnd ℂ z).re : ℂ) = z * starRingEnd ℂ z :=
            Complex.conj_eq_iff_re.mp (by rw [map_mul, Complex.conj_conj, mul_comm])
          have hre2 : (((z - 1) * (starRingEnd ℂ z - 1)).re : ℂ) =
              (z - 1) * (starRingEnd ℂ z - 1) :=
            Complex.conj_eq_iff_re.mp (by simp [mul_comm])
          rw [hre1, hre2]; ring

/-! ### 2. Tensor-slot contraction identities -/

theorem deltaOp_finset_sum_of_diff {ι : Type*} (k : ℕ) (s : Finset ι)
    (g : ι → ℂ → ℂ) {z : ℂ} (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) z) :
    deltaOp k (fun w ↦ ∑ i ∈ s, g i w) z = ∑ i ∈ s, deltaOp k (g i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [deltaOp_def]
  | insert a t ha ih =>
    have hsum_eq : (fun w ↦ ∑ i ∈ insert a t, g i w) = fun w ↦ g a w + ∑ i ∈ t, g i w :=
      funext fun w ↦ Finset.sum_insert ha
    have hsum_d : DifferentiableAt ℝ (fun w ↦ ∑ i ∈ t, g i w) z := by
      have hf' : ∀ i ∈ t, HasFDerivAt (g i) (fderiv ℝ (g i) z) z :=
        fun i hi ↦ (hg i (Finset.mem_insert_of_mem hi)).hasFDerivAt
      exact (hasFDerivAt_finset_sum_pde t hf').differentiableAt
    rw [hsum_eq, deltaOp_add (hg a (Finset.mem_insert_self a t)) hsum_d,
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Contracting `pairTensor2SlotDeriv ![v₀, v₁] 1 π α β` against `v₀ β` sums `pairTensor2` over
`slot1ToSlot0 π x hx`. -/
theorem sum_slot0_mul_pairTensor2SlotDeriv_slot1 {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (v₀ v₁ : EuclideanSpace ℝ (Fin D)) (π : PairPartition2 I) (α : I → Fin D) :
    (∑ β : Fin D, v₀ β * pairTensor2SlotDeriv ![v₀, v₁] 1 π α β) =
      ∑ x ∈ Finset.univ.filter (fun x : I ↦ π.slot x = some 1),
        if hx : π.slot x = some 1 then
          pairTensor2 ℝ ![v₀, v₁] (slot1ToSlot0 π x hx) α else 0 := by
  classical
  simp_rw [pairTensor2SlotDeriv_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxs : π.slot x = some 1 := (Finset.mem_filter.mp hx).2
  rw [dite_eq_left hxs, pairTensor2_def]
  have hsum_beta : (∑ β : Fin D, v₀ β * (if α x = β then (1 : ℝ) else 0)) = v₀ (α x) := by
    simp
  have hxF : x ∈ Finset.univ.filter (fun y : I ↦ π.pair y = y) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, π.pair_eq_self_of_slot_eq_some hxs⟩
  have h1 : (∑ β : Fin D, v₀ β * (pairTensor ℝ π.pair π.involutive D α *
      ((if α x = β then (1 : ℝ) else 0) *
        ∏ y ∈ (Finset.univ.filter fun y : I ↦ π.pair y = y).erase x,
          if hy : π.pair y = y then (![v₀, v₁] (fixedSlot π ⟨y, hy⟩)) (α y) else 1))) =
      pairTensor ℝ π.pair π.involutive D α *
        (v₀ (α x) * ∏ y ∈ (Finset.univ.filter fun y : I ↦ π.pair y = y).erase x,
          if hy : π.pair y = y then (![v₀, v₁] (fixedSlot π ⟨y, hy⟩)) (α y) else 1) := by
    rw [Finset.sum_congr rfl fun β _ ↦ (mul_left_comm (pairTensor ℝ π.pair π.involutive D α)
      (v₀ β) _).symm, ← Finset.mul_sum]
    congr 1; simp_rw [← mul_assoc, ← Finset.sum_mul, hsum_beta]
  have hpt : pairTensor ℝ π.pair π.involutive D α =
      pairTensor ℝ (slot1ToSlot0 π x hxs).pair (slot1ToSlot0 π x hxs).involutive D α := by
    rw [pairTensor_eq_ite, pairTensor_eq_ite]; simp [slot1ToSlot0_pair]
  have hF_eq : (Finset.univ.filter fun y : I ↦ π.pair y = y) =
      Finset.univ.filter fun y : I ↦ (slot1ToSlot0 π x hxs).pair y = y := by
    ext y; simp [slot1ToSlot0_pair]
  rw [h1, hpt]; congr 1
  have hprod_rhs : (∏ y ∈ Finset.univ.filter fun y : I ↦ (slot1ToSlot0 π x hxs).pair y = y,
      if hy : (slot1ToSlot0 π x hxs).pair y = y then
        (![v₀, v₁] (fixedSlot (slot1ToSlot0 π x hxs) ⟨y, hy⟩)) (α y) else 1) =
      (![v₀, v₁] (fixedSlot (slot1ToSlot0 π x hxs)
        ⟨x, (slot1ToSlot0 π x hxs).pair_eq_self_of_slot_eq_some
          (slot1ToSlot0_slot_self π x hxs)⟩)) (α x) *
      ∏ y ∈ (Finset.univ.filter fun y : I ↦ π.pair y = y).erase x,
        if hy : (slot1ToSlot0 π x hxs).pair y = y then
          (![v₀, v₁] (fixedSlot (slot1ToSlot0 π x hxs) ⟨y, hy⟩)) (α y) else 1 := by
    have hxF' : x ∈ Finset.univ.filter fun y : I ↦ (slot1ToSlot0 π x hxs).pair y = y := by
      rwa [← hF_eq]
    rw [← Finset.mul_prod_erase _ _ hxF']
    rw [dite_eq_left ((slot1ToSlot0 π x hxs).pair_eq_self_of_slot_eq_some
      (slot1ToSlot0_slot_self π x hxs)), hF_eq]
  rw [hprod_rhs]; congr 1
  · rw [fixedSlot_eq_of_slot_pde (slot1ToSlot0 π x hxs) (slot1ToSlot0_slot_self π x hxs)]; rfl
  · refine Finset.prod_congr rfl fun y hy ↦ ?_
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    have hpy : π.pair y = y := (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2
    have hpy' : (slot1ToSlot0 π x hxs).pair y = y := by rw [slot1ToSlot0_pair]; exact hpy
    rw [dite_eq_left hpy, dite_eq_left hpy']
    rcases π.slot_eq_some_zero_or_one hpy with hs0 | hs1
    · rw [fixedSlot_eq_of_slot_pde π hs0, fixedSlot_eq_of_slot_pde (slot1ToSlot0 π x hxs)
        (by rw [slot1ToSlot0_slot_of_ne π hxs hyx, hs0])]
    · rw [fixedSlot_eq_of_slot_pde π hs1, fixedSlot_eq_of_slot_pde (slot1ToSlot0 π x hxs)
        (by rw [slot1ToSlot0_slot_of_ne π hxs hyx, hs1])]

/-- Contracting `pairTensor2SlotDeriv ![v₀, v₁] 1 π α β` against `v₁ β` gives
`|π²| * pairTensor2`. -/
theorem sum_slot1_mul_pairTensor2SlotDeriv_slot1 {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (v₀ v₁ : EuclideanSpace ℝ (Fin D)) (π : PairPartition2 I) (α : I → Fin D) :
    (∑ β : Fin D, v₁ β * pairTensor2SlotDeriv ![v₀, v₁] 1 π α β) =
      (π.slot1Count : ℝ) * pairTensor2 ℝ ![v₀, v₁] π α := by
  classical
  let F := Finset.univ.filter fun y : I ↦ π.pair y = y
  let S₁ := Finset.univ.filter fun x : I ↦ π.slot x = some 1
  simp_rw [pairTensor2SlotDeriv_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ x ∈ S₁,
      (∑ β : Fin D, v₁ β * (pairTensor ℝ π.pair π.involutive D α *
        ((if α x = β then (1 : ℝ) else 0) *
          ∏ y ∈ F.erase x,
            if hy : π.pair y = y then (![v₀, v₁] (fixedSlot π ⟨y, hy⟩)) (α y) else 1))) =
      pairTensor2 ℝ ![v₀, v₁] π α := fun x hx ↦ by
    have hxs : π.slot x = some 1 := (Finset.mem_filter.mp hx).2
    have hxF : x ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_univ x, π.pair_eq_self_of_slot_eq_some hxs⟩
    have hsum_beta : (∑ β : Fin D, v₁ β * (if α x = β then (1 : ℝ) else 0)) = v₁ (α x) := by
      simp
    rw [pairTensor2_def, Finset.sum_congr rfl fun β _ ↦
      (mul_left_comm (pairTensor ℝ π.pair π.involutive D α) (v₁ β) _).symm,
      ← Finset.mul_sum]; congr 1
    calc (∑ β : Fin D, v₁ β * ((if α x = β then (1 : ℝ) else 0) *
            ∏ y ∈ F.erase x,
              if hy : π.pair y = y then (![v₀, v₁] (fixedSlot π ⟨y, hy⟩)) (α y) else 1))
        = v₁ (α x) * ∏ y ∈ F.erase x,
            if hy : π.pair y = y then (![v₀, v₁] (fixedSlot π ⟨y, hy⟩)) (α y) else 1 := by
          simp_rw [← mul_assoc, ← Finset.sum_mul, hsum_beta]
      _ = ∏ y ∈ F,
            if hy : π.pair y = y then (![v₀, v₁] (fixedSlot π ⟨y, hy⟩)) (α y) else 1 := by
          rw [← Finset.mul_prod_erase F _ hxF]; congr 1
          rw [dite_eq_left (π.pair_eq_self_of_slot_eq_some hxs),
            fixedSlot_eq_of_slot_pde π hxs]; rfl
  calc (∑ x ∈ S₁, ∑ β : Fin D, _)
      = ∑ _x ∈ S₁, pairTensor2 ℝ ![v₀, v₁] π α := Finset.sum_congr rfl hterm
    _ = (π.slot1Count : ℝ) * pairTensor2 ℝ ![v₀, v₁] π α := by
        rw [Finset.sum_const, nsmul_eq_mul, PairPartition2.slot1Count_def]

/-- Contracting the slot-1 divergence `∑ β, ∂_{w^β} pairTensor2SlotDeriv ![v₀, w] 1 π α β`
gives the sum over ordered distinct pairs `(x, y)` in slot `1` of `pairTensor2` at
`pairSlot1Indices π x y`. -/
theorem sum_fderiv_pairTensor2SlotDeriv_slot1 {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (v₀ v₁ : EuclideanSpace ℝ (Fin D)) (π : PairPartition2 I) (α : I → Fin D) :
    (∑ β : Fin D, fderiv ℝ (fun w ↦ pairTensor2SlotDeriv ![v₀, w] 1 π α β) v₁
        (EuclideanSpace.single β (1 : ℝ))) =
      ∑ p ∈ Finset.univ.filter (fun p : I × I ↦
          p.1 ≠ p.2 ∧ π.slot p.1 = some 1 ∧ π.slot p.2 = some 1),
        if h : p.1 ≠ p.2 ∧ π.slot p.1 = some 1 ∧ π.slot p.2 = some 1 then
          pairTensor2 ℝ ![v₀, v₁] (pairSlot1Indices π p.1 p.2 h.1 h.2.1 h.2.2) α else 0 := by
  classical
  let F := Finset.univ.filter fun u : I ↦ π.pair u = u
  let S₁ := Finset.univ.filter fun u : I ↦ π.slot u = some 1
  let g : I → EuclideanSpace ℝ (Fin D) → ℝ := fun u w ↦
    if hu : π.pair u = u then (![v₀, w] (fixedSlot π ⟨u, hu⟩)) (α u) else 1
  have hg_fd : ∀ u ∈ F, HasFDerivAt (g u)
      (if π.slot u = some 1 then EuclideanSpace.proj (𝕜 := ℝ) (α u) else 0) v₁ := fun u hu ↦ by
    have hu' : π.pair u = u := (Finset.mem_filter.mp hu).2
    by_cases hs : π.slot u = some 1
    · rw [ite_eq_left hs]
      have heq : g u = fun w ↦ w (α u) := funext fun w ↦ by
        simp [g, hu', fixedSlot_eq_of_slot_pde π hs]
      rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) (α u)).hasFDerivAt
    · rw [ite_eq_right hs]
      rcases π.slot_eq_some_zero_or_one hu' with hs0 | hs1
      · have heq : g u = fun _ ↦ v₀ (α u) := funext fun w ↦ by
          simp [g, hu', fixedSlot_eq_of_slot_pde π hs0]
        rw [heq]; exact hasFDerivAt_const _ _
      · exact False.elim (hs hs1)
  have hterm_β : ∀ β : Fin D,
      fderiv ℝ (fun w ↦ pairTensor2SlotDeriv ![v₀, w] 1 π α β) v₁
          (EuclideanSpace.single β (1 : ℝ)) =
        pairTensor ℝ π.pair π.involutive D α *
          ∑ x ∈ S₁, (if α x = β then (1 : ℝ) else 0) *
            ∑ y ∈ F.erase x, (∏ u ∈ (F.erase x).erase y, g u v₁) *
              (if π.slot y = some 1 then (if α y = β then 1 else 0) else 0) := fun β ↦ by
    have hfun : (fun w ↦ pairTensor2SlotDeriv ![v₀, w] 1 π α β) = fun w ↦
        pairTensor ℝ π.pair π.involutive D α * ∑ x ∈ S₁,
          (if α x = β then (1 : ℝ) else 0) * ∏ u ∈ F.erase x, g u w :=
      funext fun w ↦ pairTensor2SlotDeriv_def ![v₀, w] 1 π α β
    have hprod : ∀ x ∈ S₁, HasFDerivAt
        (fun w ↦ (if α x = β then (1 : ℝ) else 0) * ∏ u ∈ F.erase x, g u w)
        ((if α x = β then (1 : ℝ) else 0) •
          ∑ y ∈ F.erase x, (∏ u ∈ (F.erase x).erase y, g u v₁) •
            (if π.slot y = some 1 then EuclideanSpace.proj (𝕜 := ℝ) (α y) else 0)) v₁ :=
      fun x _ ↦ (hasFDerivAt_finset_prod_pde (F.erase x) fun u hu ↦
        hg_fd u (Finset.mem_of_mem_erase hu)).const_mul _
    have hsum := hasFDerivAt_finset_sum_pde S₁ hprod
    rw [hfun, (hsum.const_mul _).fderiv]
    simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      EuclideanSpace.proj]
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hs : π.slot y = some 1
    · rw [ite_eq_left hs, ite_eq_left hs]
      by_cases hα : α y = β
      · rw [ite_eq_left hα]; simp [hα]
      · rw [ite_eq_right hα]; simp [Ne.symm hα]
    · rw [ite_eq_right hs, ite_eq_right hs]; simp
  have hF_filt : ∀ (β : Fin D) (x : I),
      (∑ y ∈ F.erase x, (∏ u ∈ (F.erase x).erase y, g u v₁) *
        (if π.slot y = some 1 then (if α y = β then (1 : ℝ) else 0) else 0)) =
      ∑ y ∈ S₁.erase x, (∏ u ∈ (F.erase x).erase y, g u v₁) *
        (if α y = β then (1 : ℝ) else 0) := fun β x ↦ by
    have hs_eq : S₁.erase x = (F.erase x).filter (fun y ↦ π.slot y = some 1) := by
      ext y; simp only [S₁, F, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, π.pair_eq_self_of_slot_eq_some h2⟩, h2⟩,
        fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hs_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> simp
  have hbeta_swap : (∑ β : Fin D, pairTensor ℝ π.pair π.involutive D α *
        ∑ x ∈ S₁, (if α x = β then (1 : ℝ) else 0) *
          ∑ y ∈ S₁.erase x, (∏ u ∈ (F.erase x).erase y, g u v₁) *
            (if α y = β then (1 : ℝ) else 0)) =
      ∑ x ∈ S₁, ∑ y ∈ S₁.erase x,
        (pairTensor ℝ π.pair π.involutive D α * (if α x = α y then (1 : ℝ) else 0)) *
          ∏ u ∈ (F.erase x).erase y, g u v₁ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hd : (∑ β : Fin D, (if α x = β then (1 : ℝ) else 0) *
        (if α y = β then (1 : ℝ) else 0)) = if α x = α y then 1 else 0 := by
      have h1 : ∀ β : Fin D, (if α x = β then (1 : ℝ) else 0) *
          (if α y = β then (1 : ℝ) else 0) = if α x = β then (if α y = β then 1 else 0) else 0 :=
        fun β ↦ by split_ifs <;> simp
      simp_rw [h1, Finset.sum_ite_eq, Finset.mem_univ, ite_true, eq_comm]
    calc (∑ β : Fin D, pairTensor ℝ π.pair π.involutive D α *
          ((if α x = β then (1 : ℝ) else 0) *
            ((∏ u ∈ (F.erase x).erase y, g u v₁) * (if α y = β then (1 : ℝ) else 0))))
        = (pairTensor ℝ π.pair π.involutive D α * ∏ u ∈ (F.erase x).erase y, g u v₁) *
            ∑ β : Fin D, (if α x = β then (1 : ℝ) else 0) * (if α y = β then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ by ring
      _ = _ := by rw [hd]; ring
  have h12 : (∑ β : Fin D, fderiv ℝ (fun w ↦ pairTensor2SlotDeriv ![v₀, w] 1 π α β) v₁
        (EuclideanSpace.single β (1 : ℝ))) =
      ∑ x ∈ S₁, ∑ y ∈ S₁.erase x,
        (pairTensor ℝ π.pair π.involutive D α * (if α x = α y then (1 : ℝ) else 0)) *
          ∏ u ∈ (F.erase x).erase y, g u v₁ := by
    rw [← hbeta_swap]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hterm_β β]; congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [hF_filt β x]
  rw [h12]
  have hemb_inj : Function.Injective (fun p : (Σ _ : I, I) ↦ (p.1, p.2)) := fun a b h ↦ by
    cases a; cases b; cases h; rfl
  let emb : (Σ _ : I, I) ↪ I × I := ⟨fun p ↦ (p.1, p.2), hemb_inj⟩
  have hfilt_eq : (Finset.univ.filter (fun p : I × I ↦
      p.1 ≠ p.2 ∧ π.slot p.1 = some 1 ∧ π.slot p.2 = some 1)) =
      (S₁.sigma (fun x ↦ S₁.erase x)).map emb := by
    ext ⟨x, y⟩
    simp only [emb, S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_sigma, Finset.mem_erase, Function.Embedding.coeFn_mk, Prod.ext_iff]
    constructor
    · rintro ⟨hne, hx, hy⟩; exact ⟨⟨x, y⟩, ⟨hx, hne.symm, hy⟩, rfl, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hne, hb⟩, rfl, rfl⟩; exact ⟨hne.symm, ha, hb⟩
  have hsig : (∑ x ∈ S₁, ∑ y ∈ S₁.erase x,
      (pairTensor ℝ π.pair π.involutive D α * (if α x = α y then (1 : ℝ) else 0)) *
        ∏ u ∈ (F.erase x).erase y, g u v₁) =
      ∑ p ∈ S₁.sigma (fun x ↦ S₁.erase x),
        (pairTensor ℝ π.pair π.involutive D α * (if α p.1 = α p.2 then (1 : ℝ) else 0)) *
          ∏ u ∈ (F.erase p.1).erase p.2, g u v₁ :=
    Finset.sum_sigma' S₁ (fun x ↦ S₁.erase x) (fun x y ↦
      (pairTensor ℝ π.pair π.involutive D α * (if α x = α y then (1 : ℝ) else 0)) *
        ∏ u ∈ (F.erase x).erase y, g u v₁)
  rw [hsig, hfilt_eq, Finset.sum_map]
  refine Finset.sum_congr rfl fun ⟨x, y⟩ hxy_mem ↦ ?_
  have hxS : x ∈ S₁ := (Finset.mem_sigma.mp hxy_mem).1
  have hyS : y ∈ S₁.erase x := (Finset.mem_sigma.mp hxy_mem).2
  have hne : x ≠ y := (Finset.mem_erase.mp hyS).1.symm
  have hx : π.slot x = some 1 := (Finset.mem_filter.mp hxS).2
  have hy : π.slot y = some 1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hyS).2).2
  change (pairTensor ℝ π.pair π.involutive D α * (if α x = α y then (1 : ℝ) else 0)) *
      ∏ u ∈ (F.erase x).erase y, g u v₁ =
    if h : x ≠ y ∧ π.slot x = some 1 ∧ π.slot y = some 1 then
      pairTensor2 ℝ ![v₀, v₁] (pairSlot1Indices π x y h.1 h.2.1 h.2.2) α else 0
  rw [dite_eq_left ⟨hne, hx, hy⟩, pairTensor2_def]
  let ρ := pairSlot1Indices π x y hne hx hy
  have hpt_eq : pairTensor ℝ π.pair π.involutive D α * (if α x = α y then (1 : ℝ) else 0) =
      pairTensor ℝ ρ.pair ρ.involutive D α := by
    rw [pairTensor_eq_ite, pairTensor_eq_ite]
    have hiff : (∀ w, α (π.pair w) = α w) ∧ α x = α y ↔ ∀ w, α (ρ.pair w) = α w := by
      constructor
      · rintro ⟨hπ, hαxy⟩ w
        by_cases hwx : w = x
        · subst hwx; simp [ρ, pairSlot1Indices_pair, π.pair_eq_self_of_slot_eq_some hx, hαxy.symm]
        · by_cases hwy : w = y
          · subst hwy; simp [ρ, pairSlot1Indices_pair, π.pair_eq_self_of_slot_eq_some hy, hαxy]
          · have hpx : π.pair w ≠ x := fun h ↦ hwx
              (by simpa [π.pair_eq_self_of_slot_eq_some hx] using congrArg π.pair h)
            have hpy : π.pair w ≠ y := fun h ↦ hwy
              (by simpa [π.pair_eq_self_of_slot_eq_some hy] using congrArg π.pair h)
            simp [ρ, pairSlot1Indices_pair, Equiv.swap_apply_of_ne_of_ne hpx hpy, hπ w]
      · intro hρ
        refine ⟨fun w ↦ ?_, ?_⟩
        · by_cases hwx : w = x
          · subst hwx; simp [π.pair_eq_self_of_slot_eq_some hx]
          · by_cases hwy : w = y
            · subst hwy; simp [π.pair_eq_self_of_slot_eq_some hy]
            · have hpx : π.pair w ≠ x := fun h ↦ hwx
                (by simpa [π.pair_eq_self_of_slot_eq_some hx] using congrArg π.pair h)
              have hpy : π.pair w ≠ y := fun h ↦ hwy
                (by simpa [π.pair_eq_self_of_slot_eq_some hy] using congrArg π.pair h)
              simpa [ρ, pairSlot1Indices_pair, Equiv.swap_apply_of_ne_of_ne hpx hpy] using hρ w
        · simpa [ρ, pairSlot1Indices_pair, π.pair_eq_self_of_slot_eq_some hx] using (hρ x).symm
    by_cases h1 : ∀ w, α (π.pair w) = α w <;> by_cases h2 : α x = α y
    · simp [h1, h2, hiff.mp ⟨h1, h2⟩]
    · simp [h1, h2, mt hiff.mpr (by tauto)]
    · simp [h1, h2, mt hiff.mpr (by tauto)]
    · simp [h1, h2, mt hiff.mpr (by tauto)]
  have hFρ : (Finset.univ.filter fun u : I ↦ ρ.pair u = u) = (F.erase x).erase y := by
    ext u
    have hswap : Equiv.swap x y (π.pair u) = u ↔ u ≠ y ∧ u ≠ x ∧ π.pair u = u := by
      by_cases hux : u = x
      · subst hux; simp [π.pair_eq_self_of_slot_eq_some hx, hne.symm]
      · by_cases huy : u = y
        · subst huy; simp [π.pair_eq_self_of_slot_eq_some hy, hne]
        · have hpx : π.pair u ≠ x := fun h ↦ hux
            (by simpa [π.pair_eq_self_of_slot_eq_some hx] using congrArg π.pair h)
          have hpy : π.pair u ≠ y := fun h ↦ huy
            (by simpa [π.pair_eq_self_of_slot_eq_some hy] using congrArg π.pair h)
          simp [hux, huy, Equiv.swap_apply_of_ne_of_ne hpx hpy]
    simpa [F, ρ, pairSlot1Indices_pair] using hswap
  rw [hpt_eq, hFρ]; congr 1
  refine Finset.prod_congr rfl fun u hu ↦ ?_
  have huy : u ≠ y := (Finset.mem_erase.mp hu).1
  have hux : u ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
  have hpu : π.pair u = u :=
    (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2).2
  have hpu' : ρ.pair u = u :=
    (Finset.mem_filter.mp (by rwa [hFρ] : u ∈ Finset.univ.filter fun w ↦ ρ.pair w = w)).2
  dsimp only [g]; rw [dite_eq_left hpu, dite_eq_left hpu']
  rcases π.slot_eq_some_zero_or_one hpu with hs0 | hs1
  · rw [fixedSlot_eq_of_slot_pde π hs0, fixedSlot_eq_of_slot_pde ρ (s := 0)
      (by simp [ρ, pairSlot1Indices_slot, hux, huy, hs0])]
  · rw [fixedSlot_eq_of_slot_pde π hs1, fixedSlot_eq_of_slot_pde ρ (s := 1)
      (by simp [ρ, pairSlot1Indices_slot, hux, huy, hs1])]

end Papers.arxiv_2504_05850
end
