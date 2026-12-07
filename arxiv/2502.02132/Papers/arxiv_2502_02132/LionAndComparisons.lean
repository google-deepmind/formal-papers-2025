module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias D. Cattaneo, Boris Shigida, "How
   Memory in Optimization Algorithms Implicitly Modifies the Loss", arXiv:2502.02132 (v3),
   https://arxiv.org/abs/2502.02132v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02132.LionExample

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.NhdsWithin

/-!
# AdamW Modified Loss, KKT Equivalence, Smoothed Lion, and Signum Coincidence

Formalization of Section 4 (`sec:adamw-anti-reg-but-lion-not`) and Appendix K (`momentum.tex`)
of Cattaneo and Shigida (`arXiv:2502.02132v3`) under standard Lean axioms.

## Main declarations

- AdamW `ε → 0⁺` modified loss (`momentum.tex:718-727`): `adamwModifiedLoss`,
  `adamwModifiedLoss_def`, `adamwModifiedLoss_apply`, `adamwModifiedLoss_antiReg_coeff_pos`,
  `coordPartial_sum_abs_coordPartial`, `coordPartial_adamwModifiedLoss`,
  `coordPartial_adamwModifiedLoss_div_abs`, `adamw_asymp_eps_tendsto`.
- Xie–Li Lemma 3.8 box KKT characterization (`momentum.tex:727-728`): `IsBoxKKT`,
  `isBoxKKT_def`, `abs_lam_inner_le_l1`, `isBoxKKT_iff_xie_li`.
- Bias-corrected Lion-`K` (`momentum.tex:1401-1407`): `lionKBiasCorrF`, `lionKBiasCorrF_def`,
  `lionKBiasCorrF_apply`, `lionKBiasCorrF_constHistory`, `lagPartial_lionKBiasCorrF_succ`,
  `correctionTerm_lionKBiasCorrF`.
- Perturbed (`ε`-smoothed) Lion (`momentum.tex:736-741`, `1409-1419`):
  `contDiff_smoothedL1Norm`, `coordPartial_smoothedL1Norm`, `coordHess_smoothedL1Norm`,
  `coordPartial_sum_coordPartial_mul_sub`, `coordPartial_smoothedLion_potential`,
  `smoothedLion_asymp_correction`, `smoothedLion_asymp_correction_eq_potential`,
  `lionKBiasCorr_smoothedL1_constHistory`, `correctionTerm_lionKBiasCorr_smoothedL1`,
  `lionKBiasCorr_smoothedL1_tendsto_correctionTerm`,
  `lionKBiasCorr_smoothedL1_memorylessIter_succ`.
- AdamW / Smoothed Lion / Signum coincidence (`momentum.tex:742-743`):
  `lionK_smoothedL1_eq_smoothedSignum`, `lionKBiasCorr_smoothedL1_eq_smoothedSignum`,
  `adamw_eq_smoothedLion_asymp`, `adamw_tendsto_eq_smoothedLion_tendsto`,
  `adamw_eq_smoothedLion_finite`, `adamwF_constHistory_eq_lionKBiasCorr_smoothedL1`,
  `memorylessIter_adamw_eq_lionKBiasCorr_smoothedL1`.

## Source correspondence

- `momentum.tex:712-727`: `adamwModifiedLoss`, `coordPartial_adamwModifiedLoss`,
  `adamw_asymp_eps_tendsto`, `adamwModifiedLoss_antiReg_coeff_pos`.
- `momentum.tex:727-728`: `IsBoxKKT`, `abs_lam_inner_le_l1`, `isBoxKKT_iff_xie_li`.
- `momentum.tex:736-743`: `coordHess_smoothedL1Norm`, `smoothedLion_asymp_correction`,
  `adamw_eq_smoothedLion_asymp`, `lionK_smoothedL1_eq_smoothedSignum`.
- `momentum.tex:1401-1419`: `lionKBiasCorrF`, `lionKBiasCorr_smoothedL1_constHistory`,
  `correctionTerm_lionKBiasCorr_smoothedL1`, `lionKBiasCorr_smoothedL1_memorylessIter_succ`,
  `adamw_eq_smoothedLion_finite`, `memorylessIter_adamw_eq_lionKBiasCorr_smoothedL1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02132

open Filter Set Topology

/-! ### Shared coordinate-calculus helpers -/

section SharedCalculus

variable {d : ℕ}

private theorem hasFDerivAt_of_contDiffOn_two {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D) :
    HasFDerivAt L (fderiv ℝ L θ) θ :=
  ((hL.contDiffAt (hD.mem_nhds hθ)).differentiableAt (by norm_num)).hasFDerivAt

private theorem hasFDerivAt_sum_coordPartial_mul {L : (Fin d → ℝ) → ℝ}
    {D : Set (Fin d → ℝ)} (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ}
    (hθ : θ ∈ D) :
    HasFDerivAt (fun x : Fin d → ℝ ↦ ∑ i : Fin d, coordPartial L x i * x i)
      (∑ i : Fin d,
        (coordPartial L θ i •
            (ContinuousLinearMap.proj (R := ℝ) i : (Fin d → ℝ) →L[ℝ] ℝ) +
          θ i • ((ContinuousLinearMap.apply ℝ ℝ (coordBasis i)).comp
            (fderiv ℝ (fderiv ℝ L) θ)))) θ :=
  HasFDerivAt.fun_sum fun i _ ↦
    (hasFDerivAt_coordPartial hD hL hθ i).mul
      (ContinuousLinearMap.proj (R := ℝ) i : (Fin d → ℝ) →L[ℝ] ℝ).hasFDerivAt

private theorem sum_coordPartial_mul_eval {L : (Fin d → ℝ) → ℝ} (θ : Fin d → ℝ) (r : Fin d) :
    (∑ i : Fin d,
        (coordPartial L θ i •
            (ContinuousLinearMap.proj (R := ℝ) i : (Fin d → ℝ) →L[ℝ] ℝ) +
          θ i • ((ContinuousLinearMap.apply ℝ ℝ (coordBasis i)).comp
            (fderiv ℝ (fderiv ℝ L) θ)))) (coordBasis r) =
      coordPartial L θ r + ∑ i : Fin d, coordHess L θ r i * θ i := by
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, coordBasis_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul, ← coordHess_def]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single r
      (fun i _ hi ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, mul_zero])
      (fun hr ↦ False.elim (hr (Finset.mem_univ r)))]
    simp
  · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private theorem hasFDerivAt_sum_abs_coordPartial {L : (Fin d → ℝ) → ℝ}
    {D : Set (Fin d → ℝ)} (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ}
    (hθ : θ ∈ D) (hne : ∀ i : Fin d, coordPartial L θ i ≠ 0) :
    HasFDerivAt (fun x : Fin d → ℝ ↦ ∑ i : Fin d, |coordPartial L x i|)
      (∑ i : Fin d, (coordPartial L θ i / |coordPartial L θ i|) •
        ((ContinuousLinearMap.apply ℝ ℝ (coordBasis i)).comp (fderiv ℝ (fderiv ℝ L) θ))) θ := by
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have hcoord := hasFDerivAt_coordPartial hD hL hθ i
  rcases lt_or_gt_of_ne (hne i) with hlt | hgt
  · have hsign : (-1 : ℝ) = coordPartial L θ i / |coordPartial L θ i| := by
      rw [abs_of_neg hlt]; field_simp [hlt.ne]
    rw [← hsign]; exact (hasDerivAt_abs_neg hlt).comp_hasFDerivAt θ hcoord
  · have hsign : (1 : ℝ) = coordPartial L θ i / |coordPartial L θ i| := by
      rw [abs_of_pos hgt]; field_simp [hgt.ne']
    rw [← hsign]; exact (hasDerivAt_abs_pos hgt).comp_hasFDerivAt θ hcoord

private theorem differentiableAt_smoothedL1Norm_coordGrad {L : (Fin d → ℝ) → ℝ}
    {D : Set (Fin d → ℝ)} (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ}
    (hθ : θ ∈ D) {eps : ℝ} (hε : 0 < eps) :
    DifferentiableAt ℝ (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ := by
  have heq : (fun x ↦ smoothedL1Norm eps (coordGrad L x)) =
      fun x ↦ ∑ i : Fin d, (Optimization.smoothedNorm eps ∘ fun y ↦ coordPartial L y i) x := by
    ext x; rw [smoothedL1Norm_def]; simp [coordGrad_apply]
  rw [heq]
  exact DifferentiableAt.fun_sum fun i _ ↦
    ((Optimization.hasFDerivAt_smoothedNorm hε (coordPartial L θ i)).comp θ
      (hasFDerivAt_coordPartial hD hL hθ i)).differentiableAt

/-- Partial derivative `∂_r (∑ i, |∂_i L(θ)|)` when `∂_i L(θ) ≠ 0` for all `i`. -/
theorem coordPartial_sum_abs_coordPartial {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    (hne : ∀ i : Fin d, coordPartial L θ i ≠ 0) (r : Fin d) :
    coordPartial (fun x ↦ ∑ i : Fin d, |coordPartial L x i|) θ r =
      ∑ i : Fin d, (coordPartial L θ i / |coordPartial L θ i|) * coordHess L θ r i := by
  rw [coordPartial_def, (hasFDerivAt_sum_abs_coordPartial hD hL hθ hne).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul, ← coordHess_def]

/-- Exact derivative identity `∂_r (∑ i, ∂_i L(θ) * θ_i - L(θ)) = ∑ i, ∂_{r,i} L(θ) * θ_i`
(`momentum.tex:740, 1418`). -/
theorem coordPartial_sum_coordPartial_mul_sub {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D) (r : Fin d) :
    coordPartial (fun x ↦ ∑ i : Fin d, coordPartial L x i * x i - L x) θ r =
      ∑ i : Fin d, coordHess L θ r i * θ i := by
  have hfull := (hasFDerivAt_sum_coordPartial_mul hD hL hθ).fun_sub
    (hasFDerivAt_of_contDiffOn_two hD hL hθ)
  rw [coordPartial_def, hfull.fderiv, sub_apply, sum_coordPartial_mul_eval, ← coordPartial_def]
  ring

end SharedCalculus

/-! ### Section 4: AdamW `ε → 0⁺` modified loss (`momentum.tex:712-727`) -/

section AdamWModifiedLoss

variable {d : ℕ}

/-- Modified loss `L̃(θ)` for AdamW in the `ε → 0⁺` limit (`momentum.tex:725`). -/
noncomputable def adamwModifiedLoss (L : (Fin d → ℝ) → ℝ) (β₁ β₂ lam h : ℝ)
    (θ : Fin d → ℝ) : ℝ :=
  (1 + lam * (β₂ / (1 - β₂) - β₁ / (1 - β₁)) * h) * L θ -
    h * (β₂ / (1 - β₂) - β₁ / (1 - β₁)) *
      (∑ i : Fin d, |coordPartial L θ i| + lam * ∑ i : Fin d, coordPartial L θ i * θ i)

/-- Definitional unfolding of `adamwModifiedLoss`. -/
theorem adamwModifiedLoss_def (L : (Fin d → ℝ) → ℝ) (β₁ β₂ lam h : ℝ) :
    adamwModifiedLoss L β₁ β₂ lam h = fun θ ↦
      (1 + lam * (β₂ / (1 - β₂) - β₁ / (1 - β₁)) * h) * L θ -
        h * (β₂ / (1 - β₂) - β₁ / (1 - β₁)) *
          (∑ i : Fin d, |coordPartial L θ i| + lam * ∑ i : Fin d, coordPartial L θ i * θ i) := by
  ext θ; rw [adamwModifiedLoss]

/-- Pointwise evaluation of `adamwModifiedLoss`. -/
@[simp, grind =]
theorem adamwModifiedLoss_apply (L : (Fin d → ℝ) → ℝ) (β₁ β₂ lam h : ℝ) (θ : Fin d → ℝ) :
    adamwModifiedLoss L β₁ β₂ lam h θ =
      (1 + lam * (β₂ / (1 - β₂) - β₁ / (1 - β₁)) * h) * L θ -
        h * (β₂ / (1 - β₂) - β₁ / (1 - β₁)) *
          (∑ i : Fin d, |coordPartial L θ i| + lam * ∑ i : Fin d, coordPartial L θ i * θ i) := by
  rw [adamwModifiedLoss]

/-- When `β₁ < β₂ < 1`, the anti-regularization coefficient `β₂/(1-β₂) - β₁/(1-β₁)` is strictly
positive (`momentum.tex:727`). -/
theorem adamwModifiedLoss_antiReg_coeff_pos {β₁ β₂ : ℝ} (hβ₁₂ : β₁ < β₂) (hβ₂₁ : β₂ < 1) :
    0 < β₂ / (1 - β₂) - β₁ / (1 - β₁) := by
  have h1 : 0 < 1 - β₁ := sub_pos.mpr (hβ₁₂.trans hβ₂₁)
  have h2 : 0 < 1 - β₂ := sub_pos.mpr hβ₂₁
  rw [sub_pos, div_lt_div_iff₀ h1 h2]; nlinarith

private theorem coordPartial_adamwModifiedLoss_raw {L : (Fin d → ℝ) → ℝ}
    {D : Set (Fin d → ℝ)} (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ}
    (hθ : θ ∈ D) (hne : ∀ i : Fin d, coordPartial L θ i ≠ 0) (β₁ β₂ lam h : ℝ) (r : Fin d) :
    coordPartial (adamwModifiedLoss L β₁ β₂ lam h) θ r =
      coordPartial L θ r + h * (β₁ / (1 - β₁) - β₂ / (1 - β₂)) *
        (∑ i : Fin d, (coordPartial L θ i / |coordPartial L θ i|) * coordHess L θ r i +
          lam * ∑ i : Fin d, coordHess L θ r i * θ i) := by
  let c : ℝ := β₂ / (1 - β₂) - β₁ / (1 - β₁)
  have hFull := ((hasFDerivAt_of_contDiffOn_two hD hL hθ).const_mul (1 + lam * c * h)).fun_sub
    (((hasFDerivAt_sum_abs_coordPartial hD hL hθ hne).fun_add
      ((hasFDerivAt_sum_coordPartial_mul hD hL hθ).const_mul lam)).const_mul (h * c))
  rw [coordPartial_def, adamwModifiedLoss_def, hFull.fderiv, sub_apply, smul_apply, smul_apply,
    add_apply, smul_apply, sum_coordPartial_mul_eval]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul, ← coordHess_def, ← coordPartial_def]
  dsimp only [c]; ring

/-- Preconditioned gradient-descent form `∂_r L̃(θ) / |∂_r L(θ)|` in the `ε → 0⁺` limit of
AdamW (`momentum.tex:720-725`). -/
theorem coordPartial_adamwModifiedLoss_div_abs {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    (hne : ∀ i : Fin d, coordPartial L θ i ≠ 0) (β₁ β₂ lam h : ℝ) (r : Fin d) :
    coordPartial (adamwModifiedLoss L β₁ β₂ lam h) θ r / |coordPartial L θ r| =
      coordPartial L θ r / |coordPartial L θ r| +
        h * (β₁ / (1 - β₁) - β₂ / (1 - β₂)) / |coordPartial L θ r| *
          (coordPartial (fun x ↦ ∑ i : Fin d, |coordPartial L x i|) θ r +
            lam * ∑ i : Fin d, coordHess L θ r i * θ i) := by
  rw [coordPartial_adamwModifiedLoss_raw hD hL hθ hne,
    coordPartial_sum_abs_coordPartial hD hL hθ hne r]
  ring

/-- Exact `ε → 0⁺` AdamW memoryless update identity (`momentum.tex:720-725`): substituting
`adamwModifiedLoss` cancels the `λ ∂_r L(θ)` cross term. -/
theorem coordPartial_adamwModifiedLoss {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    (hne : ∀ i : Fin d, coordPartial L θ i ≠ 0) (β₁ β₂ lam h : ℝ) (r : Fin d) :
    (1 - lam * h) * θ r -
        h * (coordPartial (adamwModifiedLoss L β₁ β₂ lam h) θ r / |coordPartial L θ r|) =
      θ r - h * (coordPartial L θ r / |coordPartial L θ r| + lam * θ r +
        h * (β₁ / (1 - β₁) - β₂ / (1 - β₂)) / |coordPartial L θ r| *
          (∑ i : Fin d, (coordPartial L θ i / |coordPartial L θ i|) * coordHess L θ r i +
            lam * ∑ i : Fin d, coordHess L θ r i * θ i)) := by
  rw [coordPartial_adamwModifiedLoss_div_abs hD hL hθ hne β₁ β₂ lam h r,
    coordPartial_sum_abs_coordPartial hD hL hθ hne r]
  ring

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {g : ι → ℝ} {l : Filter ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Convergence as `ε → 0⁺` of the asymptotic AdamW memoryless update (`momentum.tex:712, 716`) to
the `adamwModifiedLoss` preconditioned gradient update (`momentum.tex:720`). -/
theorem adamw_asymp_eps_tendsto {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    (hne : ∀ i : Fin d, coordPartial L θ i ≠ 0) (β₁ β₂ lam h : ℝ) (r : Fin d) :
    Tendsto (fun eps : ℝ ↦
        (1 - lam * h) * θ r - h *
          (coordPartial L θ r / Real.sqrt ((coordPartial L θ r) ^ 2 + eps) +
            h * ((β₁ * (1 - β₁)⁻¹ - β₂ * (1 - β₂)⁻¹) /
                Real.sqrt ((coordPartial L θ r) ^ 2 + eps) +
              eps * (β₂ * (1 - β₂)⁻¹) /
                (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3) *
              (coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
                lam * ∑ i : Fin d, coordHess L θ r i * θ i)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 - lam * h) * θ r -
        h * (coordPartial (adamwModifiedLoss L β₁ β₂ lam h) θ r / |coordPartial L θ r|))) := by
  have hsqrt_lim : ∀ i : Fin d,
      Tendsto (fun eps : ℝ ↦ Real.sqrt ((coordPartial L θ i) ^ 2 + eps))
        (nhds 0) (nhds |coordPartial L θ i|) := fun i ↦ by
    have hev : Real.sqrt ((coordPartial L θ i) ^ 2 + (0 : ℝ)) = |coordPartial L θ i| := by
      rw [add_zero, Real.sqrt_sq_eq_abs]
    rw [← hev]; exact ((continuous_const.add continuous_id).sqrt).tendsto 0
  have habs_pos : ∀ i : Fin d, |coordPartial L θ i| ≠ 0 := fun i ↦ abs_ne_zero.mpr (hne i)
  have hsum_lim :
      Tendsto (fun eps : ℝ ↦ ∑ i : Fin d,
          coordPartial L θ i * coordHess L θ r i / Real.sqrt ((coordPartial L θ i) ^ 2 + eps))
        (nhds 0)
        (nhds (∑ i : Fin d,
          (coordPartial L θ i / |coordPartial L θ i|) * coordHess L θ r i)) := by
    have ht := tendsto_finset_sum_real Finset.univ fun i _ ↦
      (tendsto_const_nhds (x := coordPartial L θ i * coordHess L θ r i)).div
        (hsqrt_lim i) (habs_pos i)
    convert ht using 2; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hterm1 :
      Tendsto (fun eps ↦ coordPartial L θ r / Real.sqrt ((coordPartial L θ r) ^ 2 + eps))
        (nhds 0) (nhds (coordPartial L θ r / |coordPartial L θ r|)) := by
    simpa only [Pi.div_def] using
      (tendsto_const_nhds (x := coordPartial L θ r)).div (hsqrt_lim r) (habs_pos r)
  have hc1 : Tendsto (fun eps ↦ (β₁ * (1 - β₁)⁻¹ - β₂ * (1 - β₂)⁻¹) /
        Real.sqrt ((coordPartial L θ r) ^ 2 + eps))
      (nhds 0) (nhds ((β₁ * (1 - β₁)⁻¹ - β₂ * (1 - β₂)⁻¹) / |coordPartial L θ r|)) := by
    simpa only [Pi.div_def] using
      (tendsto_const_nhds (x := β₁ * (1 - β₁)⁻¹ - β₂ * (1 - β₂)⁻¹)).div
        (hsqrt_lim r) (habs_pos r)
  have hc2 : Tendsto (fun eps : ℝ ↦
      eps * (β₂ * (1 - β₂)⁻¹) / (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3)
      (nhds 0) (nhds 0) := by
    have hnum : Tendsto (fun eps : ℝ ↦ eps * (β₂ * (1 - β₂)⁻¹)) (nhds 0) (nhds 0) := by
      simpa using (tendsto_id : Tendsto id (nhds (0 : ℝ)) (nhds 0)).mul
        (tendsto_const_nhds (x := β₂ * (1 - β₂)⁻¹))
    have hden : Tendsto (fun eps : ℝ ↦ (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3)
        (nhds 0) (nhds (|coordPartial L θ r| ^ 3)) := (hsqrt_lim r).pow 3
    simpa only [Pi.div_def, zero_div] using hnum.div hden (pow_ne_zero 3 (habs_pos r))
  have hfull_nhds : Tendsto (fun eps : ℝ ↦
      (1 - lam * h) * θ r - h *
        (coordPartial L θ r / Real.sqrt ((coordPartial L θ r) ^ 2 + eps) +
          h * ((β₁ * (1 - β₁)⁻¹ - β₂ * (1 - β₂)⁻¹) /
              Real.sqrt ((coordPartial L θ r) ^ 2 + eps) +
            eps * (β₂ * (1 - β₂)⁻¹) /
              (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3) *
            (∑ i : Fin d, coordPartial L θ i * coordHess L θ r i /
                Real.sqrt ((coordPartial L θ i) ^ 2 + eps) +
              lam * ∑ i : Fin d, coordHess L θ r i * θ i))) (nhds 0)
      (nhds ((1 - lam * h) * θ r - h *
        (coordPartial L θ r / |coordPartial L θ r| +
          h * ((β₁ * (1 - β₁)⁻¹ - β₂ * (1 - β₂)⁻¹) / |coordPartial L θ r| + 0) *
            (∑ i : Fin d, (coordPartial L θ i / |coordPartial L θ i|) * coordHess L θ r i +
              lam * ∑ i : Fin d, coordHess L θ r i * θ i)))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul
      (hterm1.add ((tendsto_const_nhds.mul (hc1.add hc2)).mul
        (hsum_lim.add tendsto_const_nhds))))
  have hcongr : Tendsto (fun eps : ℝ ↦
      (1 - lam * h) * θ r - h *
        (coordPartial L θ r / Real.sqrt ((coordPartial L θ r) ^ 2 + eps) +
          h * ((β₁ * (1 - β₁)⁻¹ - β₂ * (1 - β₂)⁻¹) /
              Real.sqrt ((coordPartial L θ r) ^ 2 + eps) +
            eps * (β₂ * (1 - β₂)⁻¹) /
              (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3) *
            (coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
              lam * ∑ i : Fin d, coordHess L θ r i * θ i)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 - lam * h) * θ r - h *
        (coordPartial L θ r / |coordPartial L θ r| +
          h * ((β₁ * (1 - β₁)⁻¹ - β₂ * (1 - β₂)⁻¹) / |coordPartial L θ r| + 0) *
            (∑ i : Fin d, (coordPartial L θ i / |coordPartial L θ i|) * coordHess L θ r i +
              lam * ∑ i : Fin d, coordHess L θ r i * θ i)))) :=
    (tendsto_nhdsWithin_of_tendsto_nhds hfull_nhds).congr'
      (eventually_nhdsWithin_of_forall fun eps heps ↦ by
        dsimp only; rw [coordPartial_smoothedL1Norm_coordGrad hD hL hθ heps r])
  convert hcongr using 2
  rw [coordPartial_adamwModifiedLoss hD hL hθ hne β₁ β₂ lam h r]
  simp only [div_eq_mul_inv, add_zero]; ring

end AdamWModifiedLoss

/-! ### Xie–Li Lemma 3.8 box KKT characterization (`momentum.tex:727-728`) -/

section BoxKKT

variable {d : ℕ}

/-- First-order KKT conditions for `min_{‖θ‖_∞ ≤ 1 / lam} L(θ)` (`momentum.tex:727-728`). -/
def IsBoxKKT (L : (Fin d → ℝ) → ℝ) (lam : ℝ) (θ : Fin d → ℝ) : Prop :=
  (∀ i : Fin d, |θ i| ≤ 1 / lam) ∧
    ∀ i : Fin d,
      (|θ i| < 1 / lam → coordPartial L θ i = 0) ∧
      (θ i = 1 / lam → coordPartial L θ i ≤ 0) ∧
      (θ i = -1 / lam → 0 ≤ coordPartial L θ i)

/-- Definitional unfolding of `IsBoxKKT`. -/
theorem isBoxKKT_def (L : (Fin d → ℝ) → ℝ) (lam : ℝ) (θ : Fin d → ℝ) :
    IsBoxKKT L lam θ ↔
      (∀ i : Fin d, |θ i| ≤ 1 / lam) ∧
        ∀ i : Fin d,
          (|θ i| < 1 / lam → coordPartial L θ i = 0) ∧
          (θ i = 1 / lam → coordPartial L θ i ≤ 0) ∧
          (θ i = -1 / lam → 0 ≤ coordPartial L θ i) := by
  rw [IsBoxKKT]

private theorem coord_antiReg_nonneg {lam : ℝ} (hlam : 0 < lam) {g x : ℝ} (hx : |x| ≤ 1 / lam) :
    0 ≤ |g| + lam * g * x := by
  have h1 : |lam * g * x| ≤ |g| := by
    rw [abs_mul, abs_mul, abs_of_pos hlam]
    calc lam * |g| * |x| ≤ lam * |g| * (1 / lam) := by gcongr
      _ = |g| := by field_simp [hlam.ne']
  linarith [(abs_le.mp h1).1]

/-- Under `‖θ‖_∞ ≤ 1 / lam` (`0 < lam`), `∑ |∂_i L|` dominates `|lam * ⟨∇ L(θ), θ⟩|`, and
the anti-regularization functional `(*)` is nonnegative (`momentum.tex:728`). -/
theorem abs_lam_inner_le_l1 (L : (Fin d → ℝ) → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {θ : Fin d → ℝ} (hbd : ∀ i : Fin d, |θ i| ≤ 1 / lam) :
    |lam * ∑ i : Fin d, coordPartial L θ i * θ i| ≤ ∑ i : Fin d, |coordPartial L θ i| ∧
      0 ≤ ∑ i : Fin d, |coordPartial L θ i| + lam * ∑ i : Fin d, coordPartial L θ i * θ i := by
  have hdom :
      |lam * ∑ i : Fin d, coordPartial L θ i * θ i| ≤ ∑ i : Fin d, |coordPartial L θ i| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← mul_assoc, abs_mul, abs_mul, abs_of_pos hlam]
    calc lam * |coordPartial L θ i| * |θ i| ≤ lam * |coordPartial L θ i| * (1 / lam) := by
          have := hbd i; gcongr
      _ = |coordPartial L θ i| := by field_simp [hlam.ne']
  exact ⟨hdom, by linarith [(abs_le.mp hdom).1]⟩

/-- **Xie–Li Lemma 3.8 (`momentum.tex:728`)**: for `0 < lam`, `θ` is a KKT point of
`min_{‖θ‖_∞ ≤ 1/lam} L(θ)` if and only if `‖θ‖_∞ ≤ 1/lam` and
`∑ i, |∂_i L(θ)| + lam * ∑ i, ∂_i L(θ) * θ_i = 0`. -/
theorem isBoxKKT_iff_xie_li (L : (Fin d → ℝ) → ℝ) {lam : ℝ} (hlam : 0 < lam) (θ : Fin d → ℝ) :
    IsBoxKKT L lam θ ↔
      (∀ i : Fin d, |θ i| ≤ 1 / lam) ∧
        (∑ i : Fin d, |coordPartial L θ i| + lam * ∑ i : Fin d, coordPartial L θ i * θ i =
          0) := by
  rw [isBoxKKT_def]
  have hsum_eq : ∑ i : Fin d, (|coordPartial L θ i| + lam * coordPartial L θ i * θ i) =
      ∑ i : Fin d, |coordPartial L θ i| + lam * ∑ i : Fin d, coordPartial L θ i * θ i := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  constructor
  · rintro ⟨hbd, hkkt⟩; refine ⟨hbd, ?_⟩; rw [← hsum_eq]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases lt_or_eq_of_le (hbd i) with hlt | heq
    · simp [(hkkt i).1 hlt]
    · rcases abs_eq (div_nonneg zero_le_one hlam.le) |>.mp heq with hp | hn
      · rw [abs_of_nonpos ((hkkt i).2.1 hp), hp]; field_simp [hlam.ne']; ring
      · have hn' : θ i = -1 / lam := by rw [hn, neg_div]
        rw [abs_of_nonneg ((hkkt i).2.2 hn'), hn']; field_simp [hlam.ne']; ring
  · rintro ⟨hbd, hzero⟩
    rw [← hsum_eq, Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ coord_antiReg_nonneg hlam (hbd i))] at hzero
    refine ⟨hbd, fun i ↦ ?_⟩
    have hi := hzero i (Finset.mem_univ i)
    refine ⟨fun hlt ↦ ?_, fun hp ↦ ?_, fun hn ↦ ?_⟩
    · by_contra hg
      have h1 : |lam * coordPartial L θ i * θ i| < |coordPartial L θ i| := by
        rw [abs_mul, abs_mul, abs_of_pos hlam]
        calc lam * |coordPartial L θ i| * |θ i| < lam * |coordPartial L θ i| * (1 / lam) := by
              have hgp : 0 < |coordPartial L θ i| := abs_pos.mpr hg; gcongr
          _ = |coordPartial L θ i| := by field_simp [hlam.ne']
      linarith [(abs_lt.mp h1).1]
    · have h1 : lam * coordPartial L θ i * (1 / lam) = coordPartial L θ i := by
        field_simp [hlam.ne']
      rw [hp, h1] at hi; by_contra! hpos; rw [abs_of_pos hpos] at hi; linarith
    · have h1 : lam * coordPartial L θ i * (-1 / lam) = -coordPartial L θ i := by
        field_simp [hlam.ne']
      rw [hn, h1] at hi; by_contra! hneg; rw [abs_of_neg hneg] at hi; linarith

end BoxKKT

/-! ### Bias-corrected Lion-`K` (`momentum.tex:1401-1407`) -/

section LionBiasCorrected

variable {d : ℕ}

/-- Bias-corrected Lion-`K` single-step update map (`momentum.tex:1401-1407`). -/
noncomputable def lionKBiasCorrF (K L : (Fin d → ℝ) → ℝ) (ρ₁ ρ₂ lam : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) (r : Fin d) : ℝ :=
  -coordPartial K
      (-(((1 - ρ₂) / (1 - ρ₂ ^ (n + 1))) * (ρ₁ / ρ₂)) •
          ∑ k : Fin (n + 1), (ρ₂ ^ k.1) • coordGrad L (u k) -
        (1 - ρ₁ / ρ₂) • coordGrad L (u 0)) r +
    lam * u 0 r

/-- Definitional unfolding of `lionKBiasCorrF`. -/
theorem lionKBiasCorrF_def (K L : (Fin d → ℝ) → ℝ) (ρ₁ ρ₂ lam : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) :
    lionKBiasCorrF K L ρ₁ ρ₂ lam n u = fun r ↦
      -coordPartial K
          (-(((1 - ρ₂) / (1 - ρ₂ ^ (n + 1))) * (ρ₁ / ρ₂)) •
              ∑ k : Fin (n + 1), (ρ₂ ^ k.1) • coordGrad L (u k) -
            (1 - ρ₁ / ρ₂) • coordGrad L (u 0)) r +
        lam * u 0 r := by
  ext r; rw [lionKBiasCorrF]

/-- Coordinate evaluation of `lionKBiasCorrF`. -/
@[simp, grind =]
theorem lionKBiasCorrF_apply (K L : (Fin d → ℝ) → ℝ) (ρ₁ ρ₂ lam : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) (r : Fin d) :
    lionKBiasCorrF K L ρ₁ ρ₂ lam n u r =
      -coordPartial K
          (-(((1 - ρ₂) / (1 - ρ₂ ^ (n + 1))) * (ρ₁ / ρ₂)) •
              ∑ k : Fin (n + 1), (ρ₂ ^ k.1) • coordGrad L (u k) -
            (1 - ρ₁ / ρ₂) • coordGrad L (u 0)) r +
        lam * u 0 r := by
  rw [lionKBiasCorrF]

private noncomputable def lionBiasMomArg (L : (Fin d → ℝ) → ℝ) (ρ₁ ρ₂ : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) : Fin d → ℝ :=
  -(((1 - ρ₂) / (1 - ρ₂ ^ (n + 1))) * (ρ₁ / ρ₂)) •
      ∑ k : Fin (n + 1), (ρ₂ ^ k.1) • coordGrad L (u k) -
    (1 - ρ₁ / ρ₂) • coordGrad L (u 0)

private noncomputable def lionBiasCoeff (ρ₁ ρ₂ : ℝ) (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  -(((1 - ρ₂) / (1 - ρ₂ ^ (n + 1))) * (ρ₁ / ρ₂)) * ρ₂ ^ k.1 - (if k = 0 then 1 - ρ₁ / ρ₂ else 0)

private theorem lionBiasMomArg_eq_sum (L : (Fin d → ℝ) → ℝ) (ρ₁ ρ₂ : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) :
    lionBiasMomArg L ρ₁ ρ₂ n u =
      ∑ k : Fin (n + 1), lionBiasCoeff ρ₁ ρ₂ n k • coordGrad L (u k) := by
  ext r
  simp only [lionBiasMomArg, lionBiasCoeff, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum]
  exact congrArg (· - _) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private theorem lionBiasMomArg_constHistory (L : (Fin d → ℝ) → ℝ) {ρ₁ ρ₂ : ℝ}
    (hρ₂₀ : 0 < ρ₂) (hρ₂₁ : ρ₂ < 1) (n : ℕ) (θ : Fin d → ℝ) :
    lionBiasMomArg L ρ₁ ρ₂ n (constHistory n θ) = -coordGrad L θ := by
  have h1p : 1 - ρ₂ ^ (n + 1) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hρ₂₀.le hρ₂₁ (Nat.succ_ne_zero n))).ne'
  have h1 : 1 - ρ₂ ≠ 0 := (sub_pos.mpr hρ₂₁).ne'
  have hcoeff : -(((1 - ρ₂) / (1 - ρ₂ ^ (n + 1))) * (ρ₁ / ρ₂)) *
      (∑ k : Fin (n + 1), ρ₂ ^ k.1) - (1 - ρ₁ / ρ₂) = -1 := by
    rw [geom_sum_fin_eq hρ₂₁.ne n]; field_simp [hρ₂₀.ne', h1, h1p]; ring
  ext r
  simp only [lionBiasMomArg, constHistory_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, ← Finset.sum_mul, Pi.neg_apply]
  rw [show -(((1 - ρ₂) / (1 - ρ₂ ^ (n + 1))) * (ρ₁ / ρ₂)) *
        ((∑ i : Fin (n + 1), ρ₂ ^ i.1) * coordGrad L θ r) - (1 - ρ₁ / ρ₂) * coordGrad L θ r =
      (-(((1 - ρ₂) / (1 - ρ₂ ^ (n + 1))) * (ρ₁ / ρ₂)) * ∑ k : Fin (n + 1), ρ₂ ^ k.1 -
        (1 - ρ₁ / ρ₂)) * coordGrad L θ r by ring, hcoeff, neg_one_mul]

/-- Constant-history evaluation of `lionKBiasCorrF`: bias correction removes the `(1 - ρ₁ ρ₂^n)`
transient (`momentum.tex:1416`). -/
theorem lionKBiasCorrF_constHistory (K L : (Fin d → ℝ) → ℝ) {ρ₁ ρ₂ : ℝ}
    (hρ₂₀ : 0 < ρ₂) (hρ₂₁ : ρ₂ < 1) (lam : ℝ) (n : ℕ) (θ : Fin d → ℝ) (r : Fin d) :
    lionKBiasCorrF K L ρ₁ ρ₂ lam n (constHistory n θ) r =
      -coordPartial K (-coordGrad L θ) r + lam * θ r := by
  rw [lionKBiasCorrF_apply, show -(((1 - ρ₂) / (1 - ρ₂ ^ (n + 1))) * (ρ₁ / ρ₂)) •
      ∑ k : Fin (n + 1), (ρ₂ ^ k.1) • coordGrad L (constHistory n θ k) -
      (1 - ρ₁ / ρ₂) • coordGrad L (constHistory n θ 0) =
      lionBiasMomArg L ρ₁ ρ₂ n (constHistory n θ) from rfl,
    lionBiasMomArg_constHistory L hρ₂₀ hρ₂₁ n θ, constHistory_apply]

/-- Positive-lag partial derivative of `lionKBiasCorrF` at constant history. -/
theorem lagPartial_lionKBiasCorrF_succ {K L : (Fin d → ℝ) → ℝ} {D M : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) (hM : IsOpen M) (hK : ContDiffOn ℝ 2 K M)
    {ρ₁ ρ₂ : ℝ} (hρ₂₀ : 0 < ρ₂) (hρ₂₁ : ρ₂ < 1) (lam : ℝ) {n : ℕ} {θ : Fin d → ℝ}
    (hθ : θ ∈ D) (hm : -coordGrad L θ ∈ M) (r : Fin d) (k : Fin n) (i : Fin d) :
    lagPartial (lionKBiasCorrF K L ρ₁ ρ₂ lam n) (constHistory n θ) r k.succ i =
      ((1 - ρ₂) / (1 - ρ₂ ^ (n + 1))) * ρ₁ * ρ₂ ^ k.1 *
        ∑ j : Fin d, coordHess K (-coordGrad L θ) j r * coordHess L θ i j := by
  have hm_arg : lionBiasMomArg L ρ₁ ρ₂ n (constHistory n θ) ∈ M := by
    rw [lionBiasMomArg_constHistory L hρ₂₀ hρ₂₁ n θ]; exact hm
  have hgrad0 : DifferentiableAt ℝ (coordGrad L) θ := by
    have hfn : coordGrad L = fun x p ↦ coordPartial L x p := by
      ext x p; exact coordGrad_apply L x p
    rw [hfn, differentiableAt_pi]
    exact fun p ↦ (hasFDerivAt_coordPartial hD hL hθ p).differentiableAt
  let T : Fin (n + 1) → (Fin (n + 1) → Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := fun m ↦
    (fderiv ℝ (coordGrad L) (constHistory n θ m)).comp (ContinuousLinearMap.proj (R := ℝ) m)
  have hm_der : HasFDerivAt (lionBiasMomArg L ρ₁ ρ₂ n)
      (∑ m : Fin (n + 1), lionBiasCoeff ρ₁ ρ₂ n m • T m) (constHistory n θ) := by
    rw [show lionBiasMomArg L ρ₁ ρ₂ n =
      fun v ↦ ∑ m : Fin (n + 1), lionBiasCoeff ρ₁ ρ₂ n m • coordGrad L (v m) from
      funext (lionBiasMomArg_eq_sum L ρ₁ ρ₂ n)]
    refine HasFDerivAt.fun_sum fun m _ ↦ ?_
    have hgm : DifferentiableAt ℝ (coordGrad L) (constHistory n θ m) := by
      rw [constHistory_apply]; exact hgrad0
    exact (hgm.hasFDerivAt.comp (constHistory n θ)
      (ContinuousLinearMap.proj (R := ℝ) m).hasFDerivAt).const_smul
        (lionBiasCoeff ρ₁ ρ₂ n m)
  have hK_der := (hasFDerivAt_coordPartial hM hK hm_arg r).comp (constHistory n θ) hm_der
  let lamCLM : (Fin (n + 1) → Fin d → ℝ) →L[ℝ] ℝ :=
    lam • ((ContinuousLinearMap.proj (R := ℝ) r : (Fin d → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin (n + 1)) :
        (Fin (n + 1) → Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
  have hfull : HasFDerivAt
      (fun v ↦ -coordPartial K (lionBiasMomArg L ρ₁ ρ₂ n v) r + lam * v 0 r)
      (-(((ContinuousLinearMap.apply ℝ ℝ (coordBasis r)).comp
        (fderiv ℝ (fderiv ℝ K) (lionBiasMomArg L ρ₁ ρ₂ n (constHistory n θ)))).comp
          (∑ m : Fin (n + 1), lionBiasCoeff ρ₁ ρ₂ n m • T m)) + lamCLM)
      (constHistory n θ) :=
    hK_der.neg.fun_add lamCLM.hasFDerivAt
  rw [lagPartial_def, show (fun v ↦ lionKBiasCorrF K L ρ₁ ρ₂ lam n v r) =
      fun v ↦ -coordPartial K (lionBiasMomArg L ρ₁ ρ₂ n v) r + lam * v 0 r by
    ext v; rw [lionKBiasCorrF_apply]; rfl, hfull.fderiv]
  simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]
  have hL2 : ContDiffAt ℝ 2 L θ := hL.contDiffAt (hD.mem_nhds hθ)
  let w := (∑ m : Fin (n + 1), lionBiasCoeff ρ₁ ρ₂ n m • T m) (lagBasis k.succ i)
  have hw_eval : ∀ j : Fin d, w j = lionBiasCoeff ρ₁ ρ₂ n k.succ * coordHess L θ i j := fun j ↦ by
    simp only [w, FunLike.coe_sum, Finset.sum_apply, smul_apply, Pi.smul_apply, T,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k.succ
      (fun m _ hm' ↦ by
        simp [show lagBasis k.succ i m = 0 by rw [lagBasis_def, Pi.single_eq_of_ne hm']])
      (fun hk' ↦ False.elim (hk' (Finset.mem_univ k.succ))), constHistory_apply,
      show lagBasis k.succ i k.succ = coordBasis i by rw [lagBasis_def, Pi.single_eq_same],
      fderiv_coordGrad_apply hD hL hθ (coordBasis i) j]
    simp only [coordBasis_apply]
    rw [Finset.sum_eq_single i
      (fun q _ hq ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq), zero_mul])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
    simp only [ite_true, one_mul, coordHess_comm hL2 j i]
  have hterm1 :
      fderiv ℝ (fderiv ℝ K) (lionBiasMomArg L ρ₁ ρ₂ n (constHistory n θ)) w (coordBasis r) =
      lionBiasCoeff ρ₁ ρ₂ n k.succ * ∑ j : Fin d,
        coordHess K (-coordGrad L θ) j r * coordHess L θ i j := by
    conv_lhs => rw [(sum_smul_coordBasis w).symm, map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.map_smul, smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hw_eval j, lionBiasMomArg_constHistory L hρ₂₀ hρ₂₁ n θ, ← coordHess_def]; ring
  have hterm2 : lamCLM (lagBasis k.succ i) = 0 := by
    simp [lamCLM, lagBasis_apply, (Fin.succ_ne_zero k).symm]
  have hcoeff : -lionBiasCoeff ρ₁ ρ₂ n k.succ =
      ((1 - ρ₂) / (1 - ρ₂ ^ (n + 1))) * ρ₁ * ρ₂ ^ k.1 := by
    simp only [lionBiasCoeff, Fin.succ_ne_zero, ite_false, sub_zero, Fin.val_succ, pow_succ]
    field_simp [hρ₂₀.ne']
  change -fderiv ℝ (fderiv ℝ K) (lionBiasMomArg L ρ₁ ρ₂ n (constHistory n θ)) w (coordBasis r) +
      lamCLM (lagBasis k.succ i) = _
  rw [hterm1, hterm2, add_zero, neg_mul_eq_neg_mul, hcoeff]

/-- Exact finite-`n` memory correction term for bias-corrected Lion-`K`
(`momentum.tex:1417-1418`). -/
theorem correctionTerm_lionKBiasCorrF {K L : (Fin d → ℝ) → ℝ} {D M : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) (hM : IsOpen M) (hK : ContDiffOn ℝ 2 K M)
    {ρ₁ ρ₂ : ℝ} (hρ₂₀ : 0 < ρ₂) (hρ₂₁ : ρ₂ < 1) (lam h : ℝ) (n : ℕ) {θ : Fin d → ℝ}
    (hθ : θ ∈ D) (hm : -coordGrad L θ ∈ M) (r : Fin d) :
    correctionTerm (lionKBiasCorrF K L ρ₁ ρ₂ lam) h n θ r =
      h * (ρ₁ / (1 - ρ₂) - (n + 1 : ℝ) * ρ₂ ^ n * ρ₁ / (1 - ρ₂ ^ (n + 1))) *
        ∑ i : Fin d, ∑ j : Fin d,
          coordHess K (-coordGrad L θ) j r * coordHess L θ i j *
            (-coordPartial K (-coordGrad L θ) i + lam * θ i) := by
  let S : ℝ := ∑ i : Fin d, ∑ j : Fin d,
    coordHess K (-coordGrad L θ) j r * coordHess L θ i j *
      (-coordPartial K (-coordGrad L θ) i + lam * θ i)
  rw [correctionTerm_apply]
  have hterm : ∀ k : Fin n, ∑ i : Fin d,
      lagPartial (lionKBiasCorrF K L ρ₁ ρ₂ lam n) (constHistory n θ) r k.succ i *
        ∑ s ∈ Finset.Ico (n - k.succ.1) n,
          lionKBiasCorrF K L ρ₁ ρ₂ lam s (constHistory s θ) i =
      (((1 - ρ₂) / (1 - ρ₂ ^ (n + 1))) * ρ₁ * (k.succ.1 : ℝ) * ρ₂ ^ k.1) * S := fun k ↦ by
    have hinner : ∀ i : Fin d, ∑ s ∈ Finset.Ico (n - k.succ.1) n,
        lionKBiasCorrF K L ρ₁ ρ₂ lam s (constHistory s θ) i =
          (k.succ.1 : ℝ) * (-coordPartial K (-coordGrad L θ) i + lam * θ i) := fun i ↦ by
      simp_rw [lionKBiasCorrF_constHistory K L hρ₂₀ hρ₂₁]
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        show n - (n - k.succ.1) = k.succ.1 by have := k.2; omega]
    have hrew : ∀ i : Fin d,
        lagPartial (lionKBiasCorrF K L ρ₁ ρ₂ lam n) (constHistory n θ) r k.succ i *
          ∑ s ∈ Finset.Ico (n - k.succ.1) n,
            lionKBiasCorrF K L ρ₁ ρ₂ lam s (constHistory s θ) i =
        (((1 - ρ₂) / (1 - ρ₂ ^ (n + 1))) * ρ₁ * (k.succ.1 : ℝ) * ρ₂ ^ k.1) *
          ∑ j : Fin d, coordHess K (-coordGrad L θ) j r * coordHess L θ i j *
            (-coordPartial K (-coordGrad L θ) i + lam * θ i) := fun i ↦ by
      rw [lagPartial_lionKBiasCorrF_succ hD hL hM hK hρ₂₀ hρ₂₁ lam hθ hm r k i, hinner i,
        Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hrew, ← Finset.mul_sum]; rfl
  simp_rw [hterm, ← Finset.sum_mul]
  have h1 : ∑ k : Fin n, (k.succ.1 : ℝ) * ρ₂ ^ k.1 =
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ρ₂ ^ (k - 1) :=
    Finset.sum_bij (fun k _ ↦ k.1 + 1) (fun k _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, k.2⟩)
      (fun _ _ _ _ h' ↦ Fin.ext (Nat.succ.inj h'))
      (fun m hm ↦ ⟨⟨m - 1, by have := Finset.mem_Icc.mp hm; omega⟩, Finset.mem_univ _, by
        dsimp; have := Finset.mem_Icc.mp hm; omega⟩)
      (fun k _ ↦ by simp)
  have h2 : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ρ₂ ^ (k - 1) =
      ρ₂⁻¹ * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ρ₂ ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [← mul_assoc, mul_comm ρ₂⁻¹ (k : ℝ), mul_assoc,
      show ρ₂ ^ k = ρ₂ * ρ₂ ^ (k - 1) by rw [← pow_succ', show k - 1 + 1 = k by omega],
      inv_mul_cancel_left₀ hρ₂₀.ne']
  have h1ρ₂ : 1 - ρ₂ ≠ 0 := (sub_pos.mpr hρ₂₁).ne'
  have h1p : 1 - ρ₂ ^ (n + 1) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hρ₂₀.le hρ₂₁ (Nat.succ_ne_zero n))).ne'
  have hsum_k : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ρ₂ ^ k =
      (ρ₂ - (n + 1 : ℝ) * ρ₂ ^ (n + 1) + (n : ℝ) * ρ₂ ^ (n + 2)) / (1 - ρ₂) ^ 2 := by
    rw [← sum_Icc_coe_mul_pow_eq ρ₂ n, mul_div_cancel_left₀ _ (pow_ne_zero 2 h1ρ₂)]
  have hcoeff_eq :
      ∑ k : Fin n, ((1 - ρ₂) / (1 - ρ₂ ^ (n + 1))) * ρ₁ * (k.succ.1 : ℝ) * ρ₂ ^ k.1 =
      ρ₁ / (1 - ρ₂) - (n + 1 : ℝ) * ρ₂ ^ n * ρ₁ / (1 - ρ₂ ^ (n + 1)) := by
    rw [show ∑ k : Fin n, ((1 - ρ₂) / (1 - ρ₂ ^ (n + 1))) * ρ₁ * (k.succ.1 : ℝ) * ρ₂ ^ k.1 =
        ((1 - ρ₂) / (1 - ρ₂ ^ (n + 1))) * ρ₁ * ∑ k : Fin n, (k.succ.1 : ℝ) * ρ₂ ^ k.1 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
      h1, h2, hsum_k]
    field_simp [hρ₂₀.ne', h1ρ₂, h1p]; rw [pow_succ ρ₂ n, pow_succ ρ₂ (n + 1)]; ring
  rw [hcoeff_eq, ← mul_assoc]; congr 1; dsimp only [S]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm

end LionBiasCorrected

/-! ### Smoothed Lion (`K = smoothedL1Norm eps`, `momentum.tex:736-741, 1409-1419`) -/

section SmoothedLion

variable {d : ℕ}

/-- For `0 < eps`, `smoothedL1Norm eps` is `C^2` on all of `Fin d → ℝ`. -/
theorem contDiff_smoothedL1Norm {eps : ℝ} (hε : 0 < eps) :
    ContDiff ℝ 2 (smoothedL1Norm eps : (Fin d → ℝ) → ℝ) := by
  rw [show (smoothedL1Norm eps : (Fin d → ℝ) → ℝ) =
      fun x ↦ ∑ i : Fin d, Real.sqrt ((x i) ^ 2 + eps) by ext x; exact smoothedL1Norm_apply eps x]
  refine ContDiff.sum fun i _ ↦ ?_
  have hsq : ContDiff ℝ 2 (fun x : Fin d → ℝ ↦ (x i) ^ 2 + eps) :=
    (((ContinuousLinearMap.proj (R := ℝ) i : (Fin d → ℝ) →L[ℝ] ℝ).contDiff).pow 2).add
      contDiff_const
  exact hsq.sqrt fun x ↦ by positivity

/-- Exact first partial derivative of `smoothedL1Norm eps` (`0 < eps`). -/
theorem coordPartial_smoothedL1Norm {eps : ℝ} (hε : 0 < eps) (v : Fin d → ℝ) (r : Fin d) :
    coordPartial (smoothedL1Norm eps) v r = v r / Real.sqrt ((v r) ^ 2 + eps) := by
  have hterm : ∀ i : Fin d, HasFDerivAt
      (fun x : Fin d → ℝ ↦ Optimization.smoothedNorm eps (x i))
      ((innerSL ℝ ((Real.sqrt (eps + ‖v i‖ ^ 2))⁻¹ • v i)).comp
        (ContinuousLinearMap.proj (R := ℝ) i : (Fin d → ℝ) →L[ℝ] ℝ)) v := fun i ↦
    HasFDerivAt.comp (g := Optimization.smoothedNorm eps) v
      (Optimization.hasFDerivAt_smoothedNorm hε (v i))
      (ContinuousLinearMap.proj (R := ℝ) i : (Fin d → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
  have heq : smoothedL1Norm eps =
      fun x : Fin d → ℝ ↦ ∑ i : Fin d, Optimization.smoothedNorm eps (x i) :=
    funext (smoothedL1Norm_def eps)
  rw [coordPartial_def, heq, hsum.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, coordBasis_apply, innerSL_apply_apply, RCLike.inner_apply,
    starRingEnd_apply, star_trivial, smul_eq_mul]
  rw [Finset.sum_eq_single r
    (fun i _ hi ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, zero_mul])
    (fun hr ↦ False.elim (hr (Finset.mem_univ r)))]
  simp only [ite_true, one_mul, Real.norm_eq_abs, sq_abs]
  rw [add_comm eps, div_eq_mul_inv, mul_comm]

/-- Exact Hessian of `smoothedL1Norm eps` (`0 < eps`): diagonal with entry
`eps / (Real.sqrt ((v r) ^ 2 + eps)) ^ 3`. -/
theorem coordHess_smoothedL1Norm {eps : ℝ} (hε : 0 < eps) (v : Fin d → ℝ) (j r : Fin d) :
    coordHess (smoothedL1Norm eps) v j r =
      if j = r then eps / (Real.sqrt ((v r) ^ 2 + eps)) ^ 3 else 0 := by
  have hC2 : ContDiffAt ℝ 2 (smoothedL1Norm eps) v := (contDiff_smoothedL1Norm hε).contDiffAt
  rw [← fderiv_coordPartial_eq_coordHess hC2 j r]
  have heq : (fun x : Fin d → ℝ ↦ coordPartial (smoothedL1Norm eps) x j) =
      fun x ↦ x j / Real.sqrt ((x j) ^ 2 + eps) := by
    ext x; exact coordPartial_smoothedL1Norm hε x j
  have hpos : 0 < (v j) ^ 2 + eps := by positivity
  have hs_pos : 0 < Real.sqrt ((v j) ^ 2 + eps) := Real.sqrt_pos.mpr hpos
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + eps) (2 * v j) (v j) := by
    simpa [pow_two] using ((hasDerivAt_id (v j)).pow 2).add_const eps
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / Real.sqrt (t ^ 2 + eps))
      (eps / (Real.sqrt ((v j) ^ 2 + eps)) ^ 3) (v j) := by
    have hnum : HasDerivAt (fun t : ℝ ↦ t) 1 (v j) := hasDerivAt_id (v j)
    convert hnum.div (hsq.sqrt hpos.ne') hs_pos.ne' using 1
    field_simp [hs_pos.ne']; rw [Real.sq_sqrt hpos.le]; ring
  have hfd := hdiv.comp_hasFDerivAt v
    (ContinuousLinearMap.proj (R := ℝ) j : (Fin d → ℝ) →L[ℝ] ℝ).hasFDerivAt
  rw [heq, show (fun x : Fin d → ℝ ↦ x j / Real.sqrt ((x j) ^ 2 + eps)) =
      (fun t : ℝ ↦ t / Real.sqrt (t ^ 2 + eps)) ∘
        (ContinuousLinearMap.proj (R := ℝ) j : (Fin d → ℝ) →L[ℝ] ℝ) from rfl, hfd.fderiv]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, coordBasis_apply, smul_eq_mul]
  by_cases h : j = r <;> simp [h]

/-- Partial derivative identity for the `λ`-shifted smoothed Lion potential
`‖∇ L(θ)‖_{1, ε} + lam * (∇ L(θ)^T θ - L(θ))` (`momentum.tex:740, 1418`). -/
theorem coordPartial_smoothedLion_potential {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {eps : ℝ} (hε : 0 < eps) (lam : ℝ) (r : Fin d) :
    coordPartial
        (fun x ↦ smoothedL1Norm eps (coordGrad L x) +
          lam * (∑ i : Fin d, coordPartial L x i * x i - L x)) θ r =
      coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
        lam * ∑ i : Fin d, coordHess L θ r i * θ i := by
  have h1 := differentiableAt_smoothedL1Norm_coordGrad hD hL hθ hε
  have h2 := ((hasFDerivAt_sum_coordPartial_mul hD hL hθ).fun_sub
    (hasFDerivAt_of_contDiffOn_two hD hL hθ)).differentiableAt
  rw [coordPartial_def, fderiv_fun_add h1 (h2.const_mul lam), fderiv_const_mul h2 lam]
  simp only [add_apply, smul_apply, smul_eq_mul, ← coordPartial_def]
  rw [coordPartial_sum_coordPartial_mul_sub hD hL hθ r]

private theorem smoothedLion_sum_eq {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {eps : ℝ} (hε : 0 < eps) (lam : ℝ) (r : Fin d) :
    ∑ i : Fin d, ∑ j : Fin d,
        coordHess (smoothedL1Norm eps) (-coordGrad L θ) j r * coordHess L θ i j *
          (-coordPartial (smoothedL1Norm eps) (-coordGrad L θ) i + lam * θ i) =
      (eps / (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3) *
        (coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
          lam * ∑ i : Fin d, coordHess L θ r i * θ i) := by
  have hL2 : ContDiffAt ℝ 2 L θ := hL.contDiffAt (hD.mem_nhds hθ)
  have hinner : ∀ i : Fin d, ∑ j : Fin d,
      coordHess (smoothedL1Norm eps) (-coordGrad L θ) j r * coordHess L θ i j *
        (-coordPartial (smoothedL1Norm eps) (-coordGrad L θ) i + lam * θ i) =
      (eps / (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3) *
        (coordHess L θ r i *
          (coordPartial L θ i / Real.sqrt ((coordPartial L θ i) ^ 2 + eps) + lam * θ i)) :=
    fun i ↦ by
      simp_rw [coordHess_smoothedL1Norm hε]
      rw [Finset.sum_eq_single r
        (fun j _ hj ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, zero_mul, zero_mul])
        (fun hr ↦ False.elim (hr (Finset.mem_univ r)))]
      simp only [ite_true, Pi.neg_apply, coordGrad_apply, neg_sq,
        coordPartial_smoothedL1Norm hε, neg_div, neg_neg]
      rw [coordHess_comm hL2 i r]; ring
  simp_rw [hinner, ← Finset.mul_sum]
  congr 1
  rw [coordPartial_smoothedL1Norm_coordGrad hD hL hθ hε r]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Asymptotic smoothed Lion correction formula (`momentum.tex:740`). -/
theorem smoothedLion_asymp_correction {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {eps : ℝ} (hε : 0 < eps) (ρ₁ ρ₂ lam h : ℝ) (r : Fin d) :
    h * (ρ₁ / (1 - ρ₂)) * ∑ i : Fin d, ∑ j : Fin d,
        coordHess (smoothedL1Norm eps) (-coordGrad L θ) j r * coordHess L θ i j *
          (-coordPartial (smoothedL1Norm eps) (-coordGrad L θ) i + lam * θ i) =
      h * (ρ₁ / (1 - ρ₂)) * (eps / (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3) *
        (coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
          lam * coordPartial (fun x ↦ ∑ i : Fin d, coordPartial L x i * x i - L x) θ r) := by
  rw [smoothedLion_sum_eq hD hL hθ hε lam r,
    coordPartial_sum_coordPartial_mul_sub hD hL hθ r]; ring

/-- Potential-derivative form of `smoothedLion_asymp_correction` (`momentum.tex:740`). -/
theorem smoothedLion_asymp_correction_eq_potential {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {eps : ℝ} (hε : 0 < eps) (ρ₁ ρ₂ lam h : ℝ) (r : Fin d) :
    h * (ρ₁ / (1 - ρ₂)) * ∑ i : Fin d, ∑ j : Fin d,
        coordHess (smoothedL1Norm eps) (-coordGrad L θ) j r * coordHess L θ i j *
          (-coordPartial (smoothedL1Norm eps) (-coordGrad L θ) i + lam * θ i) =
      h * (ρ₁ / (1 - ρ₂)) * (eps / (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3) *
        coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x) +
          lam * (∑ i : Fin d, coordPartial L x i * x i - L x)) θ r := by
  rw [smoothedLion_sum_eq hD hL hθ hε lam r,
    coordPartial_smoothedLion_potential hD hL hθ hε lam r]; ring

/-- Constant-history evaluation of bias-corrected smoothed Lion (`momentum.tex:1416`). -/
theorem lionKBiasCorr_smoothedL1_constHistory (L : (Fin d → ℝ) → ℝ)
    {ρ₁ ρ₂ eps : ℝ} (hρ₂₀ : 0 < ρ₂) (hρ₂₁ : ρ₂ < 1) (hε : 0 < eps) (lam : ℝ)
    (n : ℕ) (θ : Fin d → ℝ) (r : Fin d) :
    lionKBiasCorrF (smoothedL1Norm eps) L ρ₁ ρ₂ lam n (constHistory n θ) r =
      coordPartial L θ r / Real.sqrt ((coordPartial L θ r) ^ 2 + eps) + lam * θ r := by
  rw [lionKBiasCorrF_constHistory (smoothedL1Norm eps) L hρ₂₀ hρ₂₁ lam n θ r,
    coordPartial_smoothedL1Norm hε]
  simp only [Pi.neg_apply, coordGrad_apply, neg_sq, neg_div, neg_neg]

/-- Exact finite-`n` memory correction term for bias-corrected smoothed Lion
(`momentum.tex:1417-1418`). -/
theorem correctionTerm_lionKBiasCorr_smoothedL1 {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {ρ₁ ρ₂ eps : ℝ} (hρ₂₀ : 0 < ρ₂) (hρ₂₁ : ρ₂ < 1) (hε : 0 < eps) (lam h : ℝ)
    (n : ℕ) (r : Fin d) :
    correctionTerm (lionKBiasCorrF (smoothedL1Norm eps) L ρ₁ ρ₂ lam) h n θ r =
      h * (ρ₁ / (1 - ρ₂) - (n + 1 : ℝ) * ρ₂ ^ n * ρ₁ / (1 - ρ₂ ^ (n + 1))) *
        (eps / (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3) *
        (coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
          lam * coordPartial (fun x ↦ ∑ i : Fin d, coordPartial L x i * x i - L x) θ r) := by
  rw [correctionTerm_lionKBiasCorrF hD hL isOpen_univ (contDiff_smoothedL1Norm hε).contDiffOn
      hρ₂₀ hρ₂₁ lam h n hθ (Set.mem_univ _) r,
    smoothedLion_sum_eq hD hL hθ hε lam r,
    coordPartial_sum_coordPartial_mul_sub hD hL hθ r]; ring

/-- Limit as `n → ∞` of the finite-`n` bias-corrected smoothed Lion correction term
(`momentum.tex:740, 1417-1418`). -/
theorem lionKBiasCorr_smoothedL1_tendsto_correctionTerm {L : (Fin d → ℝ) → ℝ}
    {D : Set (Fin d → ℝ)} (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ}
    (hθ : θ ∈ D) {ρ₁ ρ₂ eps : ℝ} (hρ₂₀ : 0 < ρ₂) (hρ₂₁ : ρ₂ < 1) (hε : 0 < eps)
    (lam h : ℝ) (r : Fin d) :
    Tendsto (fun n ↦ correctionTerm (lionKBiasCorrF (smoothedL1Norm eps) L ρ₁ ρ₂ lam) h n θ r)
      atTop
      (nhds (h * (ρ₁ / (1 - ρ₂)) * (eps / (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3) *
        (coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
          lam * coordPartial (fun x ↦ ∑ i : Fin d, coordPartial L x i * x i - L x) θ r))) := by
  have heq : (fun n ↦ correctionTerm (lionKBiasCorrF (smoothedL1Norm eps) L ρ₁ ρ₂ lam) h n θ r) =
      fun n : ℕ ↦ h * (ρ₁ / (1 - ρ₂) - (n + 1 : ℝ) * ρ₂ ^ n * ρ₁ / (1 - ρ₂ ^ (n + 1))) *
        (eps / (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3) *
        (coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
          lam * coordPartial (fun x ↦ ∑ i : Fin d, coordPartial L x i * x i - L x) θ r) := by
    ext (n : ℕ); exact correctionTerm_lionKBiasCorr_smoothedL1 hD hL hθ hρ₂₀ hρ₂₁ hε lam h n r
  rw [heq]
  have hρ_norm : ‖ρ₂‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hρ₂₀] using hρ₂₁
  have hp0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hρ_norm
  have hnp0 := tendsto_nat_mul_pow_zero hρ₂₀.le hρ₂₁
  have hnum : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * ρ₂ ^ n * ρ₁) atTop (nhds 0) := by
    simpa [add_mul, one_mul] using ((hnp0.add hp0).mul (tendsto_const_nhds (x := ρ₁)))
  have hden : Tendsto (fun n : ℕ ↦ 1 - ρ₂ ^ (n + 1)) atTop (nhds (1 - 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub (hp0.comp (tendsto_add_atTop_nat 1))
  have hcoeff : Tendsto
      (fun n : ℕ ↦ ρ₁ / (1 - ρ₂) - (n + 1 : ℝ) * ρ₂ ^ n * ρ₁ / (1 - ρ₂ ^ (n + 1)))
      atTop (nhds (ρ₁ / (1 - ρ₂) - 0 / (1 - 0))) :=
    tendsto_const_nhds.sub (hnum.div hden (by norm_num))
  simpa using ((tendsto_const_nhds.mul hcoeff).mul tendsto_const_nhds).mul tendsto_const_nhds

/-- Explicit one-step memoryless iteration for bias-corrected smoothed Lion
(`momentum.tex:1412-1418`). -/
theorem lionKBiasCorr_smoothedL1_memorylessIter_succ {L : (Fin d → ℝ) → ℝ}
    {D : Set (Fin d → ℝ)} (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D)
    {ρ₁ ρ₂ eps : ℝ} (hρ₂₀ : 0 < ρ₂) (hρ₂₁ : ρ₂ < 1) (hε : 0 < eps) (lam h : ℝ)
    (θ₀ : Fin d → ℝ) {n : ℕ}
    (hn : memorylessIter (lionKBiasCorrF (smoothedL1Norm eps) L ρ₁ ρ₂ lam) h θ₀ n ∈ D)
    (r : Fin d) :
    let x := memorylessIter (lionKBiasCorrF (smoothedL1Norm eps) L ρ₁ ρ₂ lam) h θ₀ n
    memorylessIter (lionKBiasCorrF (smoothedL1Norm eps) L ρ₁ ρ₂ lam) h θ₀ (n + 1) r =
      (1 - lam * h) * x r -
        h * (coordPartial L x r / Real.sqrt ((coordPartial L x r) ^ 2 + eps) +
          h * (ρ₁ / (1 - ρ₂) - (n + 1 : ℝ) * ρ₂ ^ n * ρ₁ / (1 - ρ₂ ^ (n + 1))) *
            (eps / (Real.sqrt ((coordPartial L x r) ^ 2 + eps)) ^ 3) *
            (coordPartial (fun y ↦ smoothedL1Norm eps (coordGrad L y)) x r +
              lam * coordPartial (fun y ↦ ∑ i : Fin d, coordPartial L y i * y i - L y) x r)) := by
  rw [memorylessIter_succ, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    lionKBiasCorr_smoothedL1_constHistory L hρ₂₀ hρ₂₁ hε lam n,
    correctionTerm_lionKBiasCorr_smoothedL1 hD hL hn hρ₂₀ hρ₂₁ hε lam h n r]
  ring

end SmoothedLion

/-! ### AdamW = Smoothed Lion / Signum coincidence (`momentum.tex:742-743, 1397-1418`) -/

section AdamWLionCoincidence

variable {d : ℕ}

/-- When `ρ₁ = ρ₂ = β ≠ 0`, `lionKF (smoothedL1Norm eps)` reduces to smoothed Signum (smoothed
sign of the normalized EMA gradient plus decoupled weight decay `lam * u_0`, `momentum.tex:743`).
-/
theorem lionK_smoothedL1_eq_smoothedSignum (L : (Fin d → ℝ) → ℝ)
    {β eps : ℝ} (hβ : β ≠ 0) (hε : 0 < eps) (lam : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) (r : Fin d) :
    lionKF (smoothedL1Norm eps) L β β lam n u r =
      ((1 - β) * ∑ k : Fin (n + 1), β ^ k.1 * coordPartial L (u k) r) /
        Real.sqrt (((1 - β) * ∑ k : Fin (n + 1), β ^ k.1 * coordPartial L (u k) r) ^ 2 + eps) +
      lam * u 0 r := by
  rw [lionKF_apply, div_self hβ, sub_self, zero_smul, sub_zero, mul_one,
    coordPartial_smoothedL1Norm hε]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, coordGrad_apply,
    neg_mul, neg_sq, neg_div, neg_neg]

/-- Bias-corrected version of `lionK_smoothedL1_eq_smoothedSignum` (`momentum.tex:743, 1404`). -/
theorem lionKBiasCorr_smoothedL1_eq_smoothedSignum (L : (Fin d → ℝ) → ℝ)
    {β eps : ℝ} (hβ : β ≠ 0) (hε : 0 < eps) (lam : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) (r : Fin d) :
    lionKBiasCorrF (smoothedL1Norm eps) L β β lam n u r =
      ((1 - β) / (1 - β ^ (n + 1)) * ∑ k : Fin (n + 1), β ^ k.1 * coordPartial L (u k) r) /
        Real.sqrt (((1 - β) / (1 - β ^ (n + 1)) *
          ∑ k : Fin (n + 1), β ^ k.1 * coordPartial L (u k) r) ^ 2 + eps) +
      lam * u 0 r := by
  rw [lionKBiasCorrF_apply, div_self hβ, sub_self, zero_smul, sub_zero, mul_one,
    coordPartial_smoothedL1Norm hε]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, coordGrad_apply,
    neg_mul, neg_sq, neg_div, neg_neg]

/-- **Asymptotic AdamW / Smoothed Lion coincidence (`momentum.tex:742`)**: when `β₁ = β₂ = β` and
`ρ₁ = ρ₂ = β`, the asymptotic AdamW correction (`L716`) coincides identically with the asymptotic
smoothed Lion correction (`L740`). -/
theorem adamw_eq_smoothedLion_asymp {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    (β eps lam h : ℝ) (r : Fin d) :
    h * ((β * (1 - β)⁻¹ - β * (1 - β)⁻¹) / Real.sqrt ((coordPartial L θ r) ^ 2 + eps) +
        eps * (β * (1 - β)⁻¹) / (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3) *
      (coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
        lam * ∑ i : Fin d, coordHess L θ r i * θ i) =
      h * (β / (1 - β)) * (eps / (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3) *
        (coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
          lam * coordPartial (fun x ↦ ∑ i : Fin d, coordPartial L x i * x i - L x) θ r) := by
  rw [coordPartial_sum_coordPartial_mul_sub hD hL hθ r,
    sub_self, zero_div, zero_add, div_eq_mul_inv]
  ring

/-- Corollary: for `0 < β < 1`, the `n → ∞` limits of `correctionTerm (adamwF L β β eps lam)` and
`correctionTerm (lionKBiasCorrF (smoothedL1Norm eps) L β β lam)` coincide identically. -/
theorem adamw_tendsto_eq_smoothedLion_tendsto {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {β eps : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hε : 0 < eps) (lam h : ℝ) (r : Fin d) :
    ∃ c : ℝ,
      Tendsto (fun n ↦ correctionTerm (adamwF L β β eps lam) h n θ r) atTop (nhds c) ∧
      Tendsto (fun n ↦ correctionTerm (lionKBiasCorrF (smoothedL1Norm eps) L β β lam) h n θ r)
        atTop (nhds c) := by
  refine ⟨_, adamw_tendsto_correctionTerm hD hL hθ hβ₀.le hβ₁ hβ₀.le hβ₁ hε lam h r, ?_⟩
  rw [adamw_eq_smoothedLion_asymp hD hL hθ β eps lam h r]
  exact lionKBiasCorr_smoothedL1_tendsto_correctionTerm hD hL hθ hβ₀ hβ₁ hε lam h r

/-- **Finite-`n` AdamW / Smoothed Lion coincidence (`momentum.tex:742, 1397-1418`)**: when
`0 < β < 1` and `0 < eps`, `correctionTerm (adamwF L β β eps lam) h n θ r` equals
`correctionTerm (lionKBiasCorrF (smoothedL1Norm eps) L β β lam) h n θ r` for every `n : ℕ`. -/
theorem adamw_eq_smoothedLion_finite {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {β eps : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hε : 0 < eps) (lam h : ℝ)
    (n : ℕ) (r : Fin d) :
    correctionTerm (adamwF L β β eps lam) h n θ r =
      correctionTerm (lionKBiasCorrF (smoothedL1Norm eps) L β β lam) h n θ r := by
  rw [correctionTerm_adamwF_split hD hL hθ hβ₀.le hβ₁ hβ₀.le hβ₁ hε lam h n r,
    correctionTerm_lionKBiasCorr_smoothedL1 hD hL hθ hβ₀ hβ₁ hε lam h n r,
    coordPartial_sum_coordPartial_mul_sub hD hL hθ r]
  have hpos_d : 0 < (coordPartial L θ r) ^ 2 + eps := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((coordPartial L θ r) ^ 2 + eps) := Real.sqrt_pos.mpr hpos_d
  have hpow : (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3 =
      ((coordPartial L θ r) ^ 2 + eps) * Real.sqrt ((coordPartial L θ r) ^ 2 + eps) := by
    rw [pow_succ, Real.sq_sqrt hpos_d.le]
  rw [hpow, show (n + 1 : ℝ) * β ^ n * β = (n + 1 : ℝ) * β ^ (n + 1) by rw [pow_succ']; ring]
  field_simp [hsqrt_pos.ne']; ring

/-- Constant-history coincidence of `adamwF` and bias-corrected smoothed Lion (`β₁ = β₂ = β`). -/
theorem adamwF_constHistory_eq_lionKBiasCorr_smoothedL1 (L : (Fin d → ℝ) → ℝ)
    {β eps : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hε : 0 < eps) (lam : ℝ)
    (n : ℕ) (θ : Fin d → ℝ) (r : Fin d) :
    adamwF L β β eps lam n (constHistory n θ) r =
      lionKBiasCorrF (smoothedL1Norm eps) L β β lam n (constHistory n θ) r := by
  rw [adamwF_constHistory L hβ₀.le hβ₁ hβ₀.le hβ₁,
    lionKBiasCorr_smoothedL1_constHistory L hβ₀ hβ₁ hε]

/-- Complete finite-horizon coincidence of the memoryless trajectories of AdamW and
bias-corrected smoothed Lion when `β₁ = β₂ = ρ₁ = ρ₂ = β ∈ (0, 1)`
(`momentum.tex:742, 1390-1418`). -/
theorem memorylessIter_adamw_eq_lionKBiasCorr_smoothedL1 {L : (Fin d → ℝ) → ℝ}
    {D : Set (Fin d → ℝ)} (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D)
    {β eps : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hε : 0 < eps) (lam h : ℝ) (θ₀ : Fin d → ℝ)
    {n : ℕ} (hmem : ∀ m < n, memorylessIter (adamwF L β β eps lam) h θ₀ m ∈ D) :
    memorylessIter (adamwF L β β eps lam) h θ₀ n =
      memorylessIter (lionKBiasCorrF (smoothedL1Norm eps) L β β lam) h θ₀ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm_in : memorylessIter (adamwF L β β eps lam) h θ₀ m ∈ D := hmem m (Nat.lt_succ_self m)
    have ih_m := ih fun k hk ↦ hmem k (hk.trans (Nat.lt_succ_self m))
    ext r
    conv_lhs =>
      rw [memorylessIter_succ, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        adamwF_constHistory_eq_lionKBiasCorr_smoothedL1 L hβ₀ hβ₁ hε lam m _ r,
        adamw_eq_smoothedLion_finite hD hL hm_in hβ₀ hβ₁ hε lam h m r, ih_m]
    rw [memorylessIter_succ, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]

end AdamWLionCoincidence

end Papers.arxiv_2502_02132
