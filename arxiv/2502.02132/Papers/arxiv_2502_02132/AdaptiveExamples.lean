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

public import PaperLib.Optimization.FirstOrder.SmoothedNorm
public import Papers.arxiv_2502_02132.GlobalErrorBound
public import Papers.arxiv_2502_02132.MomentumVariables

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Smoothed `ℓ_1` Norm, AdamW, and NAdamW (`ex:adamw`, `ex:nadamw`, Lemma I.2, Appendix K)

Formalization of Examples 1.3 and 1.4 (`ex:adamw`, `ex:nadamw`), the smoothed `ℓ_1` norm
`‖·‖_{1, ε}` via `Optimization.smoothedNorm`, the exact finite-`n` and asymptotic correction
terms (Section D and Appendix K), and Lemma I.2 (`adamw_global_error_bound`, together with its
NAdamW counterpart `nadamw_global_error_bound`) of Cattaneo and Shigida (`arXiv:2502.02132v3`)
under standard Lean axioms.

## Main declarations

- Shared calculus and summation helpers: `contDiffOn_coordPartial`, `contDiffOn_coordGrad`,
  `hasFDerivAt_coordPartial`, `geom_sum_fin_eq`, `tendsto_nat_mul_pow_zero`,
  `sum_Icc_coe_mul_pow_eq`, `linear_coordGrad_bounds`.
- Smoothed `ℓ_1` norm: `smoothedL1Norm`, `smoothedL1Norm_def`, `smoothedL1Norm_apply`,
  `coordPartial_smoothedL1Norm_coordGrad`.
- AdamW (`ex:adamw`, Lemma I.2, Appendix K): `adamwF`, `adamwF_def`, `adamwF_apply`,
  `adamwF_constHistory`, `lagPartial_adamwF`, `correctionTerm_adamwF_split`,
  `correctionTerm_adamwF`, `adamw_tendsto_correctionTerm`, `adamw_hasMomentumVarForm`,
  `adamw_isMemoryDecaying`, `adamw_memorylessIter_succ`, `adamw_global_error_bound`.
- NAdamW (`ex:nadamw`): `nadamwF`, `nadamwF_def`, `nadamwF_apply`, `nadamwF_constHistory`,
  `lagPartial_nadamwF`, `correctionTerm_nadamwF_split`, `correctionTerm_nadamwF`,
  `nadamw_tendsto_correctionTerm`, `nadamw_hasMomentumVarForm`, `nadamw_isMemoryDecaying`,
  `nadamw_memorylessIter_succ`, `nadamw_global_error_bound`.

## Source correspondence

- `momentum.tex:492-518`: Examples 1.3 (`adamwF`) and 1.4 (`nadamwF`).
- `momentum.tex:716-718`, `918-927`: `smoothedL1Norm`, `adamw_tendsto_correctionTerm`,
  `nadamw_tendsto_correctionTerm`.
- `momentum.tex:865-871`: AdamW momentum-variable representation.
- `momentum.tex:1131-1173`: Lemma I.2 (`adamwF_constHistory`, `lagPartial_adamwF`,
  `correctionTerm_adamwF`, `adamw_global_error_bound`).
- `momentum.tex:1390-1399`: Appendix K AdamW memoryless update (`correctionTerm_adamwF_split`,
  `adamw_memorylessIter_succ`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02132

open Filter Set Topology

/-! ### Shared coordinate-calculus, summation, and momentum-variable helpers -/

section SharedHelpers

variable {d : ℕ}

/-- Coordinate partial derivative `x ↦ coordPartial L x r` is `C^2` on open `D` when `L` is `C^3`.
-/
theorem contDiffOn_coordPartial {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 3 L D) (r : Fin d) :
    ContDiffOn ℝ 2 (fun x ↦ coordPartial L x r) D := by
  rw [hD.contDiffOn_iff]
  intro θ hθ
  have hf : ContDiffAt ℝ 2 (fderiv ℝ L) θ :=
    (hL.contDiffAt (hD.mem_nhds hθ)).fderiv_right (m := 2) (by norm_num)
  have heq : (fun x ↦ coordPartial L x r) =
      fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (coordBasis r)) (fderiv ℝ L x) := by
    ext x; rw [coordPartial_def]; rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (coordBasis r)).contDiff.contDiffAt.comp θ hf

/-- Coordinate gradient `coordGrad L` is `C^2` on open `D` when `L` is `C^3`. -/
theorem contDiffOn_coordGrad {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 3 L D) :
    ContDiffOn ℝ 2 (coordGrad L) D := by
  have heq : coordGrad L = fun x r ↦ coordPartial L x r := by
    ext x r; exact coordGrad_apply L x r
  rw [heq]
  exact contDiffOn_pi.mpr (contDiffOn_coordPartial hD hL)

/-- Explicit `HasFDerivAt` for `x ↦ coordPartial L x r` when `L` is `C^2` on open `D`. -/
theorem hasFDerivAt_coordPartial {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D) (r : Fin d) :
    HasFDerivAt (fun x ↦ coordPartial L x r)
      ((ContinuousLinearMap.apply ℝ ℝ (coordBasis r)).comp (fderiv ℝ (fderiv ℝ L) θ)) θ := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ L) θ :=
    ((hL.contDiffAt (hD.mem_nhds hθ)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  have heq : (fun x ↦ coordPartial L x r) =
      fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (coordBasis r)) (fderiv ℝ L x) := by
    ext x; rw [coordPartial_def]; rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (coordBasis r)).hasFDerivAt.comp θ hdiff.hasFDerivAt

private theorem differentiableAt_coordHess {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 3 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D) (i j : Fin d) :
    DifferentiableAt ℝ (fun x ↦ coordHess L x i j) θ := by
  have hf2 : ContDiffAt ℝ 2 (fderiv ℝ L) θ :=
    (hL.contDiffAt (hD.mem_nhds hθ)).fderiv_right (m := 2) (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ L)) θ :=
    (hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heq : (fun x ↦ coordHess L x i j) =
      fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (coordBasis j))
        ((ContinuousLinearMap.apply ℝ ((Fin d → ℝ) →L[ℝ] ℝ) (coordBasis i))
          (fderiv ℝ (fderiv ℝ L) x)) := by
    ext x; rw [coordHess_def]; rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (coordBasis j)).differentiableAt.comp θ
    ((ContinuousLinearMap.apply ℝ ((Fin d → ℝ) →L[ℝ] ℝ) (coordBasis i)).differentiableAt.comp θ
      hdiff)

/-- Finite geometric sum over `Fin (n + 1)` when `β ≠ 1`. -/
theorem geom_sum_fin_eq {β : ℝ} (hβ : β ≠ 1) (n : ℕ) :
    ∑ k : Fin (n + 1), β ^ k.1 = (1 - β ^ (n + 1)) / (1 - β) := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  rw [Fin.sum_univ_eq_sum_range, ← geom_sum_mul_neg]
  field_simp [h1β]

private theorem norm_pi_single_coordBasis_le {L_cnt : ℕ} (ℓ : Fin L_cnt) (i : Fin d) :
    ‖(Pi.single ℓ (coordBasis i) : Fin L_cnt → Fin d → ℝ)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro ℓ'
  by_cases h : ℓ' = ℓ
  · subst h; rw [Pi.single_eq_same]; exact norm_coordBasis_le_one i
  · rw [Pi.single_eq_of_ne h, norm_zero]; exact zero_le_one

/-- For `0 ≤ β < 1`, `n * β ^ n → 0` as `n → ∞`. -/
theorem tendsto_nat_mul_pow_zero {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * β ^ n) atTop (nhds 0) := by
  have hβ : ‖β‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hβ₀] using hβ₁
  simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 hβ).tendsto_atTop_zero

private theorem tendsto_pow_succ_zero {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    Tendsto (fun n : ℕ ↦ β ^ (n + 1)) atTop (nhds 0) := by
  have hβ : ‖β‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hβ₀] using hβ₁
  exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hβ).comp (tendsto_add_atTop_nat 1)

/-- Exact polynomial identity `(1 - β)^2 ∑_{k=1}^n k β^k = β - (n+1) β^{n+1} + n β^{n+2}`. -/
theorem sum_Icc_coe_mul_pow_eq (β : ℝ) (n : ℕ) :
    (1 - β) ^ 2 * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * β ^ k =
      β - (n + 1 : ℝ) * β ^ (n + 1) + (n : ℝ) * β ^ (n + 2) := by
  have htele : (1 - β) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * β ^ k =
      (∑ k ∈ Finset.range n, β ^ (k + 1)) - (n : ℝ) * β ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
      push_cast; rw [pow_succ]; ring
  have hshift : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * β ^ k =
      ∑ k ∈ Finset.range (n + 1), (k : ℝ) * β ^ k := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
    simp only [Nat.cast_zero, zero_mul, zero_add]; rfl
  have hgeom : (1 - β) * ∑ k ∈ Finset.range n, β ^ (k + 1) = β * (1 - β ^ n) := by
    have hmul : ∑ k ∈ Finset.range n, β ^ (k + 1) = β * ∑ k ∈ Finset.range n, β ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
    rw [hmul, mul_left_comm (1 - β) β, mul_comm (1 - β), geom_sum_mul_neg]
  rw [hshift]
  calc (1 - β) ^ 2 * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * β ^ k
      = (1 - β) * ((1 - β) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * β ^ k) := by ring
    _ = (1 - β) * ∑ k ∈ Finset.range n, β ^ (k + 1) - (1 - β) * ((n : ℝ) * β ^ (n + 1)) := by
        rw [htele, mul_sub]
    _ = β * (1 - β ^ n) - (1 - β) * ((n : ℝ) * β ^ (n + 1)) := by rw [hgeom]
    _ = β - (n + 1 : ℝ) * β ^ (n + 1) + (n : ℝ) * β ^ (n + 2) := by
        rw [pow_succ' β n, pow_succ' β (n + 1)]; ring

/-- Regularity and uniform derivative bounds for `θ r ↦ a + c * coordPartial L θ r`. -/
theorem linear_coordGrad_bounds {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 3 L D)
    {G₁ G₂ G₃ : ℝ}
    (hG₁ : ∀ θ ∈ D, ∀ i : Fin d, |coordPartial L θ i| ≤ G₁)
    (hG₂ : ∀ θ ∈ D, ∀ i j : Fin d, |coordHess L θ i j| ≤ G₂)
    (hG₃ : ∀ θ ∈ D, ∀ i j k : Fin d, |coordPartial (fun x ↦ coordHess L x i j) θ k| ≤ G₃)
    (a c : ℝ) :
    let g : (Fin d → ℝ) → (Fin d → ℝ) := fun θ r ↦ a + c * coordPartial L θ r
    ContDiffOn ℝ 2 g D ∧
    (∀ θ ∈ D, ∀ r, |g θ r| ≤ |a| + |c| * G₁) ∧
    (∀ θ ∈ D, ∀ r i, |coordPartial (fun x ↦ g x r) θ i| ≤ |c| * G₂) ∧
    (∀ θ ∈ D, ∀ r i j, |coordHess (fun x ↦ g x r) θ i j| ≤ |c| * G₃) := by
  intro g
  have hL2 : ContDiffOn ℝ 2 L D := hL.of_le (by norm_num)
  have hC2 : ContDiffOn ℝ 2 g D := contDiffOn_pi.mpr fun r ↦
    contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_coordPartial hD hL r))
  have hcp_eq : ∀ x ∈ D, ∀ r i, coordPartial (fun y ↦ g y r) x i = c * coordHess L x r i :=
    fun x hx r i ↦ by
      have hfd := ((hasFDerivAt_coordPartial hD hL2 hx r).const_mul c).const_add a
      rw [coordPartial_def, hfd.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        smul_eq_mul, ← coordHess_def, coordHess_comm (hL2.contDiffAt (hD.mem_nhds hx)) r i]
  refine ⟨hC2, fun θ hθ r ↦ ?_, fun θ hθ r i ↦ ?_, fun θ hθ r i j ↦ ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left (hG₁ θ hθ r) (abs_nonneg c)
    calc |a + c * coordPartial L θ r|
        ≤ |a| + |c * coordPartial L θ r| := abs_add_le _ _
      _ = |a| + |c| * |coordPartial L θ r| := by rw [abs_mul]
      _ ≤ |a| + |c| * G₁ := add_le_add le_rfl hmul
  · rw [hcp_eq θ hθ r i, abs_mul]
    exact mul_le_mul_of_nonneg_left (hG₂ θ hθ r i) (abs_nonneg c)
  · rw [← fderiv_coordPartial_eq_coordHess (contDiffAt_component_of_contDiffOn hD hC2 hθ r) i j]
    have heq : (fun x ↦ coordPartial (fun y ↦ g y r) x i) =ᶠ[nhds θ]
        fun x ↦ c * coordHess L x r i := by
      filter_upwards [hD.mem_nhds hθ] with x hx
      exact hcp_eq x hx r i
    rw [heq.fderiv_eq, fderiv_const_mul (differentiableAt_coordHess hD hL hθ r i) c,
      smul_apply, smul_eq_mul, ← coordPartial_def, abs_mul]
    exact mul_le_mul_of_nonneg_left (hG₃ θ hθ r i j) (abs_nonneg c)

private theorem sq_coordGrad_bounds {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 3 L D)
    {G₁ G₂ G₃ : ℝ} (hG₁₀ : 0 ≤ G₁) (hG₂₀ : 0 ≤ G₂)
    (hG₁ : ∀ θ ∈ D, ∀ i : Fin d, |coordPartial L θ i| ≤ G₁)
    (hG₂ : ∀ θ ∈ D, ∀ i j : Fin d, |coordHess L θ i j| ≤ G₂)
    (hG₃ : ∀ θ ∈ D, ∀ i j k : Fin d, |coordPartial (fun x ↦ coordHess L x i j) θ k| ≤ G₃)
    (c : ℝ) :
    let g : (Fin d → ℝ) → (Fin d → ℝ) := fun θ r ↦ c * (coordPartial L θ r) ^ 2
    ContDiffOn ℝ 2 g D ∧
    (∀ θ ∈ D, ∀ r, |g θ r| ≤ |c| * G₁ ^ 2) ∧
    (∀ θ ∈ D, ∀ r i, |coordPartial (fun x ↦ g x r) θ i| ≤ 2 * |c| * G₁ * G₂) ∧
    (∀ θ ∈ D, ∀ r i j, |coordHess (fun x ↦ g x r) θ i j| ≤ 2 * |c| * (G₂ * G₂ + G₁ * G₃)) := by
  intro g
  have hL2 : ContDiffOn ℝ 2 L D := hL.of_le (by norm_num)
  have hC2 : ContDiffOn ℝ 2 g D := contDiffOn_pi.mpr fun r ↦
    contDiffOn_const.mul ((contDiffOn_coordPartial hD hL r).pow 2)
  have hcp_eq : ∀ x ∈ D, ∀ r i,
      coordPartial (fun y ↦ g y r) x i = 2 * c * coordPartial L x r * coordHess L x r i :=
    fun x hx r i ↦ by
      have h1 := hasFDerivAt_coordPartial hD hL2 hx r
      have hfn : (fun y ↦ (coordPartial L y r) ^ 2) =
          (fun y ↦ coordPartial L y r) * (fun y ↦ coordPartial L y r) := by ext y; exact sq _
      have hsq : HasFDerivAt (fun y ↦ (coordPartial L y r) ^ 2)
          ((2 * coordPartial L x r) •
            ((ContinuousLinearMap.apply ℝ ℝ (coordBasis r)).comp
              (fderiv ℝ (fderiv ℝ L) x))) x := by
        rw [hfn, two_mul, add_smul]; exact h1.mul h1
      rw [coordPartial_def, (hsq.const_mul c).fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        smul_eq_mul, ← coordHess_def, coordHess_comm (hL2.contDiffAt (hD.mem_nhds hx)) r i]
      ring
  refine ⟨hC2, fun θ hθ r ↦ ?_, fun θ hθ r i ↦ ?_, fun θ hθ r i j ↦ ?_⟩
  · rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hG₁ θ hθ r) 2)
      (abs_nonneg c)
  · rw [hcp_eq θ hθ r i, abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have := hG₁ θ hθ r; have := hG₂ θ hθ r i
    gcongr
  · rw [← fderiv_coordPartial_eq_coordHess (contDiffAt_component_of_contDiffOn hD hC2 hθ r) i j]
    have heq : (fun x ↦ coordPartial (fun y ↦ g y r) x i) =ᶠ[nhds θ]
        fun x ↦ 2 * c * (coordPartial L x r * coordHess L x r i) := by
      filter_upwards [hD.mem_nhds hθ] with x hx
      rw [hcp_eq x hx r i]; ring
    have h1 := hasFDerivAt_coordPartial hD hL2 hθ r
    have h2 := (differentiableAt_coordHess hD hL hθ r i).hasFDerivAt
    rw [heq.fderiv_eq, ((h1.fun_mul h2).const_mul (2 * c)).fderiv]
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul, ← coordHess_def, ← coordPartial_def, abs_mul,
      show |(2 : ℝ)| = 2 by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h₁ := hG₁ θ hθ r; have h₂i := hG₂ θ hθ r i
    have h₂j := hG₂ θ hθ r j; have h₃ := hG₃ θ hθ r i j
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, coordHess_comm (hL2.contDiffAt (hD.mem_nhds hθ)) j r]
    nlinarith [mul_le_mul h₁ h₃ (abs_nonneg _) hG₁₀, mul_le_mul h₂i h₂j (abs_nonneg _) hG₂₀]

private theorem affine_coord_bounds (D : Set (Fin d → ℝ)) {R_D : ℝ}
    (hD_bd : ∀ θ ∈ D, ∀ r : Fin d, |θ r| ≤ R_D) (c : ℝ) :
    let g : (Fin d → ℝ) → (Fin d → ℝ) := fun θ r ↦ c * θ r
    ContDiffOn ℝ 2 g D ∧
    (∀ θ ∈ D, ∀ r, |g θ r| ≤ |c| * R_D) ∧
    (∀ θ ∈ D, ∀ r i, |coordPartial (fun x ↦ g x r) θ i| ≤ |c|) ∧
    (∀ θ ∈ D, ∀ r i j, |coordHess (fun x ↦ g x r) θ i j| ≤ 0) := by
  intro g
  let p : Fin d → (Fin d → ℝ) →L[ℝ] ℝ := fun r ↦ ContinuousLinearMap.proj (R := ℝ) r
  have hC : ContDiff ℝ 2 g := contDiff_pi.mpr fun r ↦ contDiff_const.mul (p r).contDiff
  have hfd_eq : ∀ θ r, fderiv ℝ (fun x ↦ g x r) θ = c • p r := fun θ r ↦
    ((p r).hasFDerivAt.const_mul c).fderiv
  refine ⟨hC.contDiffOn, fun θ hθ r ↦ ?_, fun θ _ r i ↦ ?_, fun θ _ r i j ↦ ?_⟩
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hD_bd θ hθ r) (abs_nonneg c)
  · rw [coordPartial_def, hfd_eq θ r]
    simp only [smul_apply, p, ContinuousLinearMap.proj_apply, coordBasis_apply, smul_eq_mul,
      abs_mul]
    split_ifs <;> simp [abs_nonneg c]
  · rw [coordHess_def, show (fderiv ℝ fun x ↦ g x r) = fun _ ↦ c • p r from
      funext fun x ↦ hfd_eq x r, fderiv_const_apply]
    simp

private theorem momVar_convex_mem_box {L_cnt : ℕ}
    {D : Set (Fin d → ℝ)} {g : Fin L_cnt → ℕ → (Fin d → ℝ) → (Fin d → ℝ)}
    {β : Fin L_cnt → ℝ} {b : Fin L_cnt → ℕ → ℝ} {a R : ℝ}
    (hb_sum : ∀ ℓ n, b ℓ (n + 1) * ∑ k : Fin (n + 1), β ℓ ^ k.1 = 1)
    (hb_nn : ∀ ℓ n, 0 ≤ b ℓ (n + 1)) (hβ_nn : ∀ ℓ, 0 ≤ β ℓ)
    (hg_bd : ∀ ℓ s θ r, θ ∈ D → a < g ℓ s θ r ∧ g ℓ s θ r < R) :
    ∀ (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ),
      u ∈ historyDomain D n → ∀ ℓ r, a < momVar g β b n u ℓ r ∧ momVar g β b n u ℓ r < R := by
  intro n u hu ℓ r
  have hwt_sum : ∑ k : Fin (n + 1), b ℓ (n + 1) * β ℓ ^ k.1 = 1 := by
    rw [← Finset.mul_sum]; exact hb_sum ℓ n
  have hwt_nn : ∀ k : Fin (n + 1), 0 ≤ b ℓ (n + 1) * β ℓ ^ k.1 := fun k ↦
    mul_nonneg (hb_nn ℓ n) (pow_nonneg (hβ_nn ℓ) k.1)
  have hmom_eq : momVar g β b n u ℓ r =
      ∑ k : Fin (n + 1), (b ℓ (n + 1) * β ℓ ^ k.1) * g ℓ (n - k.1) (u k) r := by
    rw [momVar_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hmem : ∀ k : Fin (n + 1), a < g ℓ (n - k.1) (u k) r ∧ g ℓ (n - k.1) (u k) r < R :=
    fun k ↦ hg_bd ℓ (n - k.1) (u k) r ((mem_historyDomain_iff D n u).mp hu k)
  have hpos0 : 0 < b ℓ (n + 1) * β ℓ ^ (0 : Fin (n + 1)).1 := by
    by_contra hle; push Not at hle
    have h0 : b ℓ (n + 1) = 0 :=
      le_antisymm (by simpa [pow_zero, mul_one] using hle) (hb_nn ℓ n)
    have hsum0 := hb_sum ℓ n; rw [h0, zero_mul] at hsum0; linarith
  rw [hmom_eq]
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [show a = ∑ k : Fin (n + 1), (b ℓ (n + 1) * β ℓ ^ k.1) * a by
      rw [← Finset.sum_mul, hwt_sum, one_mul]]
    exact Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hmem k).1.le (hwt_nn k))
      ⟨0, Finset.mem_univ 0, mul_lt_mul_of_pos_left (hmem 0).1 hpos0⟩
  · conv_rhs => rw [show R = ∑ k : Fin (n + 1), (b ℓ (n + 1) * β ℓ ^ k.1) * R by
      rw [← Finset.sum_mul, hwt_sum, one_mul]]
    exact Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hmem k).2.le (hwt_nn k))
      ⟨0, Finset.mem_univ 0, mul_lt_mul_of_pos_left (hmem 0).2 hpos0⟩

end SharedHelpers

/-! ### Smoothed `ℓ_1` norm (`momentum.tex:718, 1161`) -/

section SmoothedL1Norm

variable {d : ℕ}

/-- Perturbed `ℓ_1` norm `‖v‖_{1, ε} = ∑_{i=1}^d √(v_i^2 + ε)` (`momentum.tex:718`),
reusing `Optimization.smoothedNorm` componentwise. -/
noncomputable def smoothedL1Norm (ε : ℝ) (v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, Optimization.smoothedNorm ε (v i)

/-- Definitional unfolding of `smoothedL1Norm`. -/
theorem smoothedL1Norm_def (ε : ℝ) (v : Fin d → ℝ) :
    smoothedL1Norm ε v = ∑ i : Fin d, Optimization.smoothedNorm ε (v i) := by
  rw [smoothedL1Norm]

/-- Component expansion of `smoothedL1Norm`. -/
@[simp, grind =]
theorem smoothedL1Norm_apply (ε : ℝ) (v : Fin d → ℝ) :
    smoothedL1Norm ε v = ∑ i : Fin d, Real.sqrt ((v i) ^ 2 + ε) := by
  rw [smoothedL1Norm_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Optimization.smoothedNorm_apply, Real.norm_eq_abs, sq_abs, add_comm]

/-- Partial derivative `∂_r ‖∇ L(θ)‖_{1, ε}` (`momentum.tex:1161`). -/
theorem coordPartial_smoothedL1Norm_coordGrad {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {ε : ℝ} (hε : 0 < ε) (r : Fin d) :
    coordPartial (fun x ↦ smoothedL1Norm ε (coordGrad L x)) θ r =
      ∑ i : Fin d, coordPartial L θ i * coordHess L θ r i /
        Real.sqrt ((coordPartial L θ i) ^ 2 + ε) := by
  have hterm : ∀ i : Fin d, HasFDerivAt
      (Optimization.smoothedNorm ε ∘ fun x ↦ coordPartial L x i)
      ((innerSL ℝ ((Real.sqrt (ε + ‖coordPartial L θ i‖ ^ 2))⁻¹ • coordPartial L θ i)).comp
        ((ContinuousLinearMap.apply ℝ ℝ (coordBasis i)).comp (fderiv ℝ (fderiv ℝ L) θ))) θ :=
    fun i ↦ HasFDerivAt.comp θ (Optimization.hasFDerivAt_smoothedNorm hε (coordPartial L θ i))
      (hasFDerivAt_coordPartial hD hL hθ i)
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
  have heq : (fun x ↦ smoothedL1Norm ε (coordGrad L x)) =
      fun x ↦ ∑ i : Fin d, (Optimization.smoothedNorm ε ∘ fun y ↦ coordPartial L y i) x := by
    ext x; rw [smoothedL1Norm_def]; simp [coordGrad_apply]
  rw [coordPartial_def, heq, hsum.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, innerSL_apply_apply, RCLike.inner_apply, starRingEnd_apply,
    star_trivial, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← coordHess_def L θ r i, add_comm ε]; ring

end SmoothedL1Norm

/-! ### Shared Adaptive Momentum Family, AdamW (`ex:adamw`), and NAdamW (`ex:nadamw`) -/

section AdaptiveMomentum

variable {d : ℕ}

private noncomputable def adamM1 (L : (Fin d → ℝ) → ℝ) (β₁ : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) (r : Fin d) : ℝ :=
  ((1 - β₁) / (1 - β₁ ^ (n + 1))) * ∑ k : Fin (n + 1), β₁ ^ k.1 * coordPartial L (u k) r

private noncomputable def adamM2 (L : (Fin d → ℝ) → ℝ) (β₂ : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) (r : Fin d) : ℝ :=
  ((1 - β₂) / (1 - β₂ ^ (n + 1))) *
    ∑ k : Fin (n + 1), β₂ ^ k.1 * (coordPartial L (u k) r) ^ 2

private noncomputable def adaMomF (L : (Fin d → ℝ) → ℝ) (β₁ β₂ eps lam αNes : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) (r : Fin d) : ℝ :=
  (αNes * adamM1 L β₁ n u r + (1 - αNes) * coordPartial L (u 0) r) /
    Real.sqrt (adamM2 L β₂ n u r + eps) + lam * u 0 r

private theorem one_sub_pow_succ_pos {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (n : ℕ) :
    0 < 1 - β ^ (n + 1) :=
  sub_pos.mpr (pow_lt_one₀ hβ₀ hβ₁ (Nat.succ_ne_zero n))

private theorem bias_geom_sum_eq_one {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (n : ℕ) :
    ((1 - β) / (1 - β ^ (n + 1))) * ∑ k : Fin (n + 1), β ^ k.1 = 1 := by
  have h1p : 1 - β ^ (n + 1) ≠ 0 := (one_sub_pow_succ_pos hβ₀ hβ₁ n).ne'
  have h1 : 1 - β ≠ 0 := (sub_pos.mpr hβ₁).ne'
  rw [geom_sum_fin_eq hβ₁.ne n]; field_simp [h1, h1p]

private theorem adaMomF_constHistory (L : (Fin d → ℝ) → ℝ) {β₁ β₂ : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (eps lam αNes : ℝ) (n : ℕ) (θ : Fin d → ℝ) (r : Fin d) :
    adaMomF L β₁ β₂ eps lam αNes n (constHistory n θ) r =
      coordPartial L θ r / Real.sqrt ((coordPartial L θ r) ^ 2 + eps) + lam * θ r := by
  have hm1 : adamM1 L β₁ n (constHistory n θ) r = coordPartial L θ r := by
    simp only [adamM1, constHistory_apply, ← Finset.sum_mul, ← mul_assoc]
    rw [bias_geom_sum_eq_one hβ₁₀ hβ₁₁ n, one_mul]
  have hm2 : adamM2 L β₂ n (constHistory n θ) r = (coordPartial L θ r) ^ 2 := by
    simp only [adamM2, constHistory_apply, ← Finset.sum_mul, ← mul_assoc]
    rw [bias_geom_sum_eq_one hβ₂₀ hβ₂₁ n, one_mul]
  rw [adaMomF, hm1, hm2, constHistory_apply]
  rw [show αNes * coordPartial L θ r + (1 - αNes) * coordPartial L θ r =
    coordPartial L θ r by ring]

private theorem sqrt_cube_eq {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt x ^ 3 = x * Real.sqrt x := by
  rw [pow_succ, Real.sq_sqrt hx]

private theorem lagPartial_adaMomF_succ {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {β₁ β₂ eps : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hε : 0 < eps) (lam αNes : ℝ) {n : ℕ} (r : Fin d) (k : Fin n) (i : Fin d) :
    lagPartial (adaMomF L β₁ β₂ eps lam αNes n) (constHistory n θ) r k.succ i =
      αNes * ((1 - β₁) / (1 - β₁ ^ (n + 1))) * β₁ ^ k.succ.1 * coordHess L θ i r /
        Real.sqrt ((coordPartial L θ r) ^ 2 + eps) -
      ((1 - β₂) / (1 - β₂ ^ (n + 1))) * β₂ ^ k.succ.1 * (coordPartial L θ r) ^ 2 *
        coordHess L θ i r / (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3 := by
  let u₀ := constHistory n θ
  let T : Fin (n + 1) → (Fin (n + 1) → Fin d → ℝ) →L[ℝ] ℝ := fun m ↦
    ((ContinuousLinearMap.apply ℝ ℝ (coordBasis r)).comp (fderiv ℝ (fderiv ℝ L) θ)).comp
      (ContinuousLinearMap.proj (R := ℝ) m)
  have hT_coord : ∀ m, HasFDerivAt (fun v : Fin (n + 1) → Fin d → ℝ ↦ coordPartial L (v m) r)
      (T m) u₀ := fun m ↦ by
    have h1 : HasFDerivAt (fun x ↦ coordPartial L x r)
        ((ContinuousLinearMap.apply ℝ ℝ (coordBasis r)).comp (fderiv ℝ (fderiv ℝ L) θ))
        (u₀ m) := by
      have hm : u₀ m = θ := constHistory_apply n θ m
      rw [hm]; exact hasFDerivAt_coordPartial hD hL hθ r
    exact h1.comp u₀ (ContinuousLinearMap.proj (R := ℝ) m).hasFDerivAt
  let c₁ := (1 - β₁) / (1 - β₁ ^ (n + 1))
  let c₂ := (1 - β₂) / (1 - β₂ ^ (n + 1))
  have hM1 : HasFDerivAt (fun v ↦ adamM1 L β₁ n v r)
      (c₁ • ∑ m : Fin (n + 1), β₁ ^ m.1 • T m) u₀ :=
    (HasFDerivAt.fun_sum fun m _ ↦ (hT_coord m).const_mul (β₁ ^ m.1)).const_mul c₁
  have hN : HasFDerivAt (fun v ↦ αNes * adamM1 L β₁ n v r + (1 - αNes) * coordPartial L (v 0) r)
      (αNes • (c₁ • ∑ m : Fin (n + 1), β₁ ^ m.1 • T m) + (1 - αNes) • T 0) u₀ :=
    (hM1.const_mul αNes).add ((hT_coord 0).const_mul (1 - αNes))
  have hM2_term : ∀ m : Fin (n + 1),
      HasFDerivAt (fun v ↦ β₂ ^ m.1 * (coordPartial L (v m) r) ^ 2)
        ((β₂ ^ m.1 * (2 * coordPartial L θ r)) • T m) u₀ := fun m ↦ by
    have hfn : (fun v : Fin (n + 1) → Fin d → ℝ ↦ (coordPartial L (v m) r) ^ 2) =
        (fun v ↦ coordPartial L (v m) r) * (fun v ↦ coordPartial L (v m) r) := by
      ext v; exact sq _
    have hsq : HasFDerivAt (fun v ↦ (coordPartial L (v m) r) ^ 2)
        ((2 * coordPartial L θ r) • T m) u₀ := by
      have hu0m : coordPartial L (u₀ m) r = coordPartial L θ r := by
        dsimp only [u₀]; rw [constHistory_apply]
      rw [hfn, two_mul, add_smul, ← hu0m]
      exact (hT_coord m).mul (hT_coord m)
    simpa [smul_smul] using hsq.const_mul (β₂ ^ m.1)
  have hD2 : HasFDerivAt (fun v ↦ adamM2 L β₂ n v r + eps)
      (c₂ • ∑ m : Fin (n + 1), (β₂ ^ m.1 * (2 * coordPartial L θ r)) • T m) u₀ :=
    ((HasFDerivAt.fun_sum fun m _ ↦ hM2_term m).const_mul c₂).add_const eps
  have hD2_val : adamM2 L β₂ n u₀ r + eps = (coordPartial L θ r) ^ 2 + eps := by
    simp only [u₀, adamM2, constHistory_apply, ← Finset.sum_mul, ← mul_assoc]
    rw [bias_geom_sum_eq_one hβ₂₀ hβ₂₁ n, one_mul]
  have hN_val : αNes * adamM1 L β₁ n u₀ r + (1 - αNes) * coordPartial L (u₀ 0) r =
      coordPartial L θ r := by
    simp only [u₀, adamM1, constHistory_apply, ← Finset.sum_mul, ← mul_assoc]
    rw [mul_assoc αNes, bias_geom_sum_eq_one hβ₁₀ hβ₁₁ n]; ring
  have hD2_pos : 0 < adamM2 L β₂ n u₀ r + eps := by rw [hD2_val]; positivity
  have hS_pos : 0 < Real.sqrt (adamM2 L β₂ n u₀ r + eps) := Real.sqrt_pos.mpr hD2_pos
  have hInv := (hasFDerivAt_inv hS_pos.ne').comp u₀ (hD2.sqrt hD2_pos.ne')
  have hQ := hN.fun_mul hInv
  let lamCLM : (Fin (n + 1) → Fin d → ℝ) →L[ℝ] ℝ :=
    lam • ((ContinuousLinearMap.proj (R := ℝ) r : (Fin d → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin (n + 1)) :
        (Fin (n + 1) → Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
  have hFull := hQ.fun_add (show HasFDerivAt (fun v : Fin (n + 1) → Fin d → ℝ ↦ lam * v 0 r)
    lamCLM u₀ from lamCLM.hasFDerivAt)
  have hT_eval : ∀ m : Fin (n + 1),
      T m (lagBasis k.succ i) = if m = k.succ then coordHess L θ i r else 0 := fun m ↦ by
    by_cases hm : m = k.succ
    · subst hm
      have hdiag : lagBasis k.succ i k.succ = coordBasis i := by
        rw [lagBasis_def, Pi.single_eq_same]
      simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.apply_apply, hdiag, ← coordHess_def, ite_true]
    · simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        show lagBasis k.succ i m = 0 by rw [lagBasis_def, Pi.single_eq_of_ne hm],
        map_zero, ite_false, hm]
  have hT0 : T 0 (lagBasis k.succ i) = 0 := by
    rw [hT_eval 0, ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero k).symm]
  have hsum1 : (∑ m : Fin (n + 1), β₁ ^ m.1 * T m (lagBasis k.succ i)) =
      β₁ ^ k.succ.1 * coordHess L θ i r := by
    rw [Finset.sum_eq_single k.succ
        (fun m _ hm ↦ by rw [hT_eval m, ite_eq_right_iff.mpr fun h ↦ absurd h hm, mul_zero])
        (fun hk ↦ False.elim (hk (Finset.mem_univ k.succ))),
      hT_eval k.succ, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hsum2 : (∑ m : Fin (n + 1),
        β₂ ^ m.1 * (2 * coordPartial L θ r) * T m (lagBasis k.succ i)) =
      β₂ ^ k.succ.1 * (2 * coordPartial L θ r) * coordHess L θ i r := by
    rw [Finset.sum_eq_single k.succ
        (fun m _ hm ↦ by rw [hT_eval m, ite_eq_right_iff.mpr fun h ↦ absurd h hm, mul_zero])
        (fun hk ↦ False.elim (hk (Finset.mem_univ k.succ))),
      hT_eval k.succ, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hLam_eval : lamCLM (lagBasis k.succ i) = 0 := by
    simp [lamCLM, lagBasis_apply, (Fin.succ_ne_zero k).symm]
  rw [lagPartial_def, show (fun v ↦ adaMomF L β₁ β₂ eps lam αNes n v r) =
    (fun v ↦ (αNes * adamM1 L β₁ n v r + (1 - αNes) * coordPartial L (v 0) r) *
      ((fun x ↦ x⁻¹) ∘ fun y ↦ Real.sqrt (adamM2 L β₂ n y r + eps)) v + lam * v 0 r) from by
    ext v; simp [adaMomF, div_eq_mul_inv], hFull.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, FunLike.coe_sum, Finset.sum_apply,
    Function.comp_apply, smul_eq_mul, hLam_eval, add_zero, hT0, mul_zero, hsum1, hsum2,
    hN_val, hD2_val]
  dsimp only [c₁, c₂]
  have hpos_d : 0 < (coordPartial L θ r) ^ 2 + eps := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((coordPartial L θ r) ^ 2 + eps) := Real.sqrt_pos.mpr hpos_d
  rw [sqrt_cube_eq hpos_d.le]
  field_simp [hsqrt_pos.ne']
  rw [Real.sq_sqrt hpos_d.le]
  ring

private theorem biasCorr_sum_Icc {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (n : ℕ) :
    ((1 - β) / (1 - β ^ (n + 1))) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * β ^ k =
      β / (1 - β) - (n + 1 : ℝ) * β ^ (n + 1) / (1 - β ^ (n + 1)) := by
  have h1 : 1 - β ≠ 0 := (sub_pos.mpr hβ₁).ne'
  have h1p : 1 - β ^ (n + 1) ≠ 0 := (one_sub_pow_succ_pos hβ₀ hβ₁ n).ne'
  have hsum : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * β ^ k =
      (β - (n + 1 : ℝ) * β ^ (n + 1) + (n : ℝ) * β ^ (n + 2)) / (1 - β) ^ 2 := by
    rw [← sum_Icc_coe_mul_pow_eq β n, mul_div_cancel_left₀ _ (pow_ne_zero 2 h1)]
  rw [hsum]
  field_simp [h1, h1p]
  rw [pow_succ' β (n + 1)]
  ring

private theorem correctionTerm_adaMomF_split {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {β₁ β₂ eps : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hε : 0 < eps) (lam αNes h : ℝ) (n : ℕ) (r : Fin d) :
    correctionTerm (adaMomF L β₁ β₂ eps lam αNes) h n θ r =
      -h * (β₂ / (1 - β₂) - (n + 1 : ℝ) * β₂ ^ (n + 1) / (1 - β₂ ^ (n + 1))) *
          ((coordPartial L θ r) ^ 2 *
            (coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
              lam * ∑ i : Fin d, coordHess L θ r i * θ i) /
            (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3) +
        h * (αNes * (β₁ / (1 - β₁) - (n + 1 : ℝ) * β₁ ^ (n + 1) / (1 - β₁ ^ (n + 1)))) *
          ((coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
            lam * ∑ i : Fin d, coordHess L θ r i * θ i) /
            Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) := by
  have hL2 : ContDiffAt ℝ 2 L θ := hL.contDiffAt (hD.mem_nhds hθ)
  let S := coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
    lam * ∑ i : Fin d, coordHess L θ r i * θ i
  have hS_eq : ∑ i : Fin d, coordHess L θ i r *
      (coordPartial L θ i / Real.sqrt ((coordPartial L θ i) ^ 2 + eps) + lam * θ i) = S := by
    dsimp only [S]
    rw [coordPartial_smoothedL1Norm_coordGrad hD hL hθ hε r]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by rw [coordHess_comm hL2 i r]; ring
  have hbij : ∀ (f : ℕ → ℝ), ∑ k : Fin n, f k.succ.1 = ∑ k ∈ Finset.Icc 1 n, f k := fun f ↦
    Finset.sum_bij (fun k _ ↦ k.1 + 1) (fun k _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, k.2⟩)
      (fun _ _ _ _ h' ↦ Fin.ext (Nat.succ.inj h'))
      (fun m hm ↦ ⟨⟨m - 1, by have := Finset.mem_Icc.mp hm; omega⟩, Finset.mem_univ _, by
        dsimp; have := Finset.mem_Icc.mp hm; omega⟩) (fun _ _ ↦ rfl)
  rw [correctionTerm_apply]
  have hterm : ∀ k : Fin n, ∑ i : Fin d,
      lagPartial (adaMomF L β₁ β₂ eps lam αNes n) (constHistory n θ) r k.succ i *
        ∑ s ∈ Finset.Ico (n - k.succ.1) n, adaMomF L β₁ β₂ eps lam αNes s (constHistory s θ) i =
      (αNes * ((1 - β₁) / (1 - β₁ ^ (n + 1))) * (k.succ.1 : ℝ) * β₁ ^ k.succ.1 /
          Real.sqrt ((coordPartial L θ r) ^ 2 + eps) -
        ((1 - β₂) / (1 - β₂ ^ (n + 1))) * (k.succ.1 : ℝ) * β₂ ^ k.succ.1 *
          (coordPartial L θ r) ^ 2 / (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3) * S := by
    intro k
    have hinner : ∀ i : Fin d,
        ∑ s ∈ Finset.Ico (n - k.succ.1) n, adaMomF L β₁ β₂ eps lam αNes s (constHistory s θ) i =
          (k.succ.1 : ℝ) *
            (coordPartial L θ i / Real.sqrt ((coordPartial L θ i) ^ 2 + eps) + lam * θ i) := by
      intro i; simp_rw [adaMomF_constHistory L hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁]
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        show n - (n - k.succ.1) = k.succ.1 by have := k.2; omega]
    simp_rw [fun i ↦ lagPartial_adaMomF_succ hD hL hθ hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε lam αNes r k i,
      hinner]
    have hfactor : ∀ i : Fin d,
        (αNes * ((1 - β₁) / (1 - β₁ ^ (n + 1))) * β₁ ^ k.succ.1 * coordHess L θ i r /
            Real.sqrt ((coordPartial L θ r) ^ 2 + eps) -
          ((1 - β₂) / (1 - β₂ ^ (n + 1))) * β₂ ^ k.succ.1 * (coordPartial L θ r) ^ 2 *
            coordHess L θ i r / (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3) *
          ((k.succ.1 : ℝ) *
            (coordPartial L θ i / Real.sqrt ((coordPartial L θ i) ^ 2 + eps) + lam * θ i)) =
        (αNes * ((1 - β₁) / (1 - β₁ ^ (n + 1))) * (k.succ.1 : ℝ) * β₁ ^ k.succ.1 /
            Real.sqrt ((coordPartial L θ r) ^ 2 + eps) -
          ((1 - β₂) / (1 - β₂ ^ (n + 1))) * (k.succ.1 : ℝ) * β₂ ^ k.succ.1 *
            (coordPartial L θ r) ^ 2 / (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3) *
          (coordHess L θ i r *
            (coordPartial L θ i / Real.sqrt ((coordPartial L θ i) ^ 2 + eps) + lam * θ i)) := by
      intro i; ring
    simp_rw [hfactor, ← Finset.mul_sum, hS_eq]
  simp_rw [hterm, ← Finset.sum_mul]
  rw [hbij (fun k ↦
    αNes * ((1 - β₁) / (1 - β₁ ^ (n + 1))) * (k : ℝ) * β₁ ^ k /
        Real.sqrt ((coordPartial L θ r) ^ 2 + eps) -
      ((1 - β₂) / (1 - β₂ ^ (n + 1))) * (k : ℝ) * β₂ ^ k *
        (coordPartial L θ r) ^ 2 / (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3),
    Finset.sum_sub_distrib]
  have hs1 : ∑ k ∈ Finset.Icc 1 n,
        αNes * ((1 - β₁) / (1 - β₁ ^ (n + 1))) * (k : ℝ) * β₁ ^ k /
          Real.sqrt ((coordPartial L θ r) ^ 2 + eps) =
      αNes * (β₁ / (1 - β₁) - (n + 1 : ℝ) * β₁ ^ (n + 1) / (1 - β₁ ^ (n + 1))) /
        Real.sqrt ((coordPartial L θ r) ^ 2 + eps) := by
    rw [← Finset.sum_div, show ∑ k ∈ Finset.Icc 1 n,
      αNes * ((1 - β₁) / (1 - β₁ ^ (n + 1))) * (k : ℝ) * β₁ ^ k =
        αNes * (((1 - β₁) / (1 - β₁ ^ (n + 1))) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * β₁ ^ k) by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      biasCorr_sum_Icc hβ₁₀ hβ₁₁ n]
  have hs2 : ∑ k ∈ Finset.Icc 1 n,
        ((1 - β₂) / (1 - β₂ ^ (n + 1))) * (k : ℝ) * β₂ ^ k *
          (coordPartial L θ r) ^ 2 / (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3 =
      (β₂ / (1 - β₂) - (n + 1 : ℝ) * β₂ ^ (n + 1) / (1 - β₂ ^ (n + 1))) *
        (coordPartial L θ r) ^ 2 / (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3 := by
    rw [← Finset.sum_div, show ∑ k ∈ Finset.Icc 1 n,
      ((1 - β₂) / (1 - β₂ ^ (n + 1))) * (k : ℝ) * β₂ ^ k * (coordPartial L θ r) ^ 2 =
        (((1 - β₂) / (1 - β₂ ^ (n + 1))) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * β₂ ^ k) *
          (coordPartial L θ r) ^ 2 by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      biasCorr_sum_Icc hβ₂₀ hβ₂₁ n]
  rw [hs1, hs2]; dsimp only [S]; ring

private theorem correctionTerm_adaMomF {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {β₁ β₂ eps : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hε : 0 < eps) (lam αNes h : ℝ) (n : ℕ) (r : Fin d) :
    correctionTerm (adaMomF L β₁ β₂ eps lam αNes) h n θ r =
      h *
        (αNes * (β₁ / (1 - β₁) - (n + 1 : ℝ) * β₁ ^ (n + 1) / (1 - β₁ ^ (n + 1))) -
          (β₂ / (1 - β₂) - (n + 1 : ℝ) * β₂ ^ (n + 1) / (1 - β₂ ^ (n + 1))) +
          eps * (β₂ / (1 - β₂) - (n + 1 : ℝ) * β₂ ^ (n + 1) / (1 - β₂ ^ (n + 1))) /
            ((coordPartial L θ r) ^ 2 + eps)) *
        ((coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
            lam * ∑ i : Fin d, coordHess L θ r i * θ i) /
          Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) := by
  rw [correctionTerm_adaMomF_split hD hL hθ hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε lam αNes h n r]
  have hpos_d : 0 < (coordPartial L θ r) ^ 2 + eps := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((coordPartial L θ r) ^ 2 + eps) := Real.sqrt_pos.mpr hpos_d
  rw [sqrt_cube_eq hpos_d.le]
  field_simp [hpos_d.ne', hsqrt_pos.ne']
  ring

private theorem tendsto_biasCorr {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    Tendsto (fun n : ℕ ↦ β / (1 - β) - (n + 1 : ℝ) * β ^ (n + 1) / (1 - β ^ (n + 1)))
      atTop (nhds (β * (1 - β)⁻¹)) := by
  have hp0 := tendsto_pow_succ_zero hβ₀ hβ₁
  have hnp0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * β ^ (n + 1)) atTop (nhds 0) :=
    (tendsto_nat_mul_pow_zero hβ₀ hβ₁).comp (tendsto_add_atTop_nat 1)
  have hnum : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * β ^ (n + 1)) atTop (nhds 0) := by
    simpa [Nat.cast_add, Nat.cast_one] using hnp0
  have hden : Tendsto (fun n : ℕ ↦ 1 - β ^ (n + 1)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hp0
  have hlim := (tendsto_const_nhds (x := β / (1 - β))).sub (hnum.div hden (by norm_num))
  convert hlim using 2
  rw [sub_zero, div_one, sub_zero, div_eq_mul_inv]

private theorem adaMom_tendsto_correctionTerm {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {β₁ β₂ eps : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hε : 0 < eps) (lam αNes h : ℝ) (r : Fin d) :
    Tendsto (fun n ↦ correctionTerm (adaMomF L β₁ β₂ eps lam αNes) h n θ r) atTop
      (nhds
        (h * ((αNes * (β₁ * (1 - β₁)⁻¹) - β₂ * (1 - β₂)⁻¹) /
            Real.sqrt ((coordPartial L θ r) ^ 2 + eps) +
          eps * (β₂ * (1 - β₂)⁻¹) /
            (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3) *
          (coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
            lam * ∑ i : Fin d, coordHess L θ r i * θ i))) := by
  have heq : (fun n ↦ correctionTerm (adaMomF L β₁ β₂ eps lam αNes) h n θ r) =
      fun (n : ℕ) ↦
        -h * (β₂ / (1 - β₂) - (n + 1 : ℝ) * β₂ ^ (n + 1) / (1 - β₂ ^ (n + 1))) *
            ((coordPartial L θ r) ^ 2 *
              (coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
                lam * ∑ i : Fin d, coordHess L θ r i * θ i) /
              (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3) +
          h * (αNes * (β₁ / (1 - β₁) - (n + 1 : ℝ) * β₁ ^ (n + 1) / (1 - β₁ ^ (n + 1)))) *
            ((coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
              lam * ∑ i : Fin d, coordHess L θ r i * θ i) /
              Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) := by
    ext n; exact correctionTerm_adaMomF_split hD hL hθ hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε lam αNes h n r
  rw [heq]
  have ht1 := tendsto_biasCorr hβ₁₀ hβ₁₁
  have ht2 := tendsto_biasCorr hβ₂₀ hβ₂₁
  have hlim : Tendsto (fun n : ℕ ↦
      -h * (β₂ / (1 - β₂) - (n + 1 : ℝ) * β₂ ^ (n + 1) / (1 - β₂ ^ (n + 1))) *
          ((coordPartial L θ r) ^ 2 *
            (coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
              lam * ∑ i : Fin d, coordHess L θ r i * θ i) /
            (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3) +
        h * (αNes * (β₁ / (1 - β₁) - (n + 1 : ℝ) * β₁ ^ (n + 1) / (1 - β₁ ^ (n + 1)))) *
          ((coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
            lam * ∑ i : Fin d, coordHess L θ r i * θ i) /
            Real.sqrt ((coordPartial L θ r) ^ 2 + eps))) atTop
      (nhds
        (-h * (β₂ * (1 - β₂)⁻¹) *
            ((coordPartial L θ r) ^ 2 *
              (coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
                lam * ∑ i : Fin d, coordHess L θ r i * θ i) /
              (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3) +
          h * (αNes * (β₁ * (1 - β₁)⁻¹)) *
            ((coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
              lam * ∑ i : Fin d, coordHess L θ r i * θ i) /
              Real.sqrt ((coordPartial L θ r) ^ 2 + eps)))) :=
    ((tendsto_const_nhds.mul ht2).mul tendsto_const_nhds).add
      ((tendsto_const_nhds.mul (tendsto_const_nhds.mul ht1)).mul tendsto_const_nhds)
  convert hlim using 2
  have hpos_d : 0 < (coordPartial L θ r) ^ 2 + eps := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((coordPartial L θ r) ^ 2 + eps) := Real.sqrt_pos.mpr hpos_d
  rw [sqrt_cube_eq hpos_d.le]; field_simp [hsqrt_pos.ne']; ring

private theorem adaMom_hasMomentumVarForm {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D)
    (hL : ContDiffOn ℝ 3 L D)
    (hG₁ : ∃ G₁ : ℝ, ∀ θ ∈ D, ∀ i : Fin d, |coordPartial L θ i| ≤ G₁)
    (hG₂ : ∃ G₂ : ℝ, ∀ θ ∈ D, ∀ i j : Fin d, |coordHess L θ i j| ≤ G₂)
    (hG₃ : ∃ G₃ : ℝ, ∀ θ ∈ D, ∀ i j k : Fin d,
      |coordPartial (fun x ↦ coordHess L x i j) θ k| ≤ G₃)
    {β₁ β₂ eps : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hε : 0 < eps) (lam αNes : ℝ) :
    ∃ (M : Set (Fin d → ℝ)) (Φ : (Fin 4 → Fin d → ℝ) → (Fin d → ℝ))
      (g : Fin 4 → ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (βv : Fin 4 → ℝ) (b : Fin 4 → ℕ → ℝ),
      HasMomentumVarForm D M Φ g βv b ∧
        ∀ n, adaMomF L β₁ β₂ eps lam αNes n = momFun Φ g βv b n := by
  rcases hG₁ with ⟨G₁', hG₁'⟩; rcases hG₂ with ⟨G₂', hG₂'⟩; rcases hG₃ with ⟨G₃', hG₃'⟩
  let G₁ := max G₁' 0; let G₂ := max G₂' 0; let G₃ := max G₃' 0
  have hG₁₀ : 0 ≤ G₁ := le_max_right _ _
  have hG₂₀ : 0 ≤ G₂ := le_max_right _ _
  have hG₁ : ∀ θ ∈ D, ∀ i, |coordPartial L θ i| ≤ G₁ := fun θ hθ i ↦
    (hG₁' θ hθ i).trans (le_max_left _ _)
  have hG₂ : ∀ θ ∈ D, ∀ i j, |coordHess L θ i j| ≤ G₂ := fun θ hθ i j ↦
    (hG₂' θ hθ i j).trans (le_max_left _ _)
  have hG₃ : ∀ θ ∈ D, ∀ i j k, |coordPartial (fun x ↦ coordHess L x i j) θ k| ≤ G₃ :=
    fun θ hθ i j k ↦ (hG₃' θ hθ i j k).trans (le_max_left _ _)
  obtain ⟨RD', hRD'⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)).mp hD_bdd
  let R_D := max RD' 0
  have hRD₀ : 0 ≤ R_D := le_max_right _ _
  have hD_bd : ∀ θ ∈ D, ∀ r : Fin d, |θ r| ≤ R_D := fun θ hθ r ↦ by
    have hmem : ‖θ‖ ≤ RD' := by simpa [Metric.mem_closedBall, dist_zero_right] using hRD' hθ
    have hnr : |θ r| ≤ ‖θ‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm θ r
    exact hnr.trans (hmem.trans (le_max_left _ _))
  let K : ℝ := G₁ + |lam| * R_D + 1
  have hK_pos : 0 < K := by positivity
  let c₀ : ℝ := K⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr hK_pos
  let α : ℝ := 2 / eps
  have hα_pos : 0 < α := by positivity
  let R_M : ℝ := 1 + max 1 (α * G₁ ^ 2)
  have hRM_ge2 : 2 ≤ R_M := by linarith [le_max_left 1 (α * G₁ ^ 2)]
  let M : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (-1 : ℝ) R_M
  let M_big : Set (Fin d → ℝ) :=
    Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (-3 / 2 : ℝ) (R_M + 1)
  let M_box : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-1 : ℝ) R_M
  let U_M : Set (Fin 4 → Fin d → ℝ) := Set.pi Set.univ fun _ : Fin 4 ↦ M
  let U_big : Set (Fin 4 → Fin d → ℝ) := Set.pi Set.univ fun _ : Fin 4 ↦ M_big
  let K_box : Set (Fin 4 → Fin d → ℝ) := Set.pi Set.univ fun _ : Fin 4 ↦ M_box
  have hM_open : IsOpen M := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hM_bdd : Bornology.IsBounded M := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)]
    refine ⟨R_M, fun m hm ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by linarith)]
    intro r; rw [Real.norm_eq_abs, abs_le]
    have hmr := hm r (Set.mem_univ r); exact ⟨by linarith [hmr.1], hmr.2.le⟩
  let g0 : (Fin d → ℝ) → (Fin d → ℝ) := fun θ r ↦ c₀ * coordPartial L θ r
  let g1 : (Fin d → ℝ) → (Fin d → ℝ) := fun θ r ↦ α * (coordPartial L θ r) ^ 2
  let g2 : (Fin d → ℝ) → (Fin d → ℝ) := fun θ r ↦ c₀ * lam * θ r
  let g : Fin 4 → ℕ → (Fin d → ℝ) → (Fin d → ℝ) :=
    ![fun _ ↦ g0, fun _ ↦ g1, fun _ ↦ g2, fun _ ↦ g0]
  let βv : Fin 4 → ℝ := ![β₁, β₂, 0, 0]
  let b : Fin 4 → ℕ → ℝ :=
    ![fun n ↦ (1 - β₁) / (1 - β₁ ^ n), fun n ↦ (1 - β₂) / (1 - β₂ ^ n), fun _ ↦ 1, fun _ ↦ 1]
  have hb_sum : ∀ ℓ n, b ℓ (n + 1) * ∑ k : Fin (n + 1), βv ℓ ^ k.1 = 1 := fun ℓ n ↦ by
    fin_cases ℓ
    · exact bias_geom_sum_eq_one hβ₁₀ hβ₁₁ n
    · exact bias_geom_sum_eq_one hβ₂₀ hβ₂₁ n
    · simp [b, βv, Fin.sum_univ_succ]
    · simp [b, βv, Fin.sum_univ_succ]
  have hb_bd : ∀ ℓ n, 0 ≤ b ℓ (n + 1) ∧ b ℓ (n + 1) ≤ 1 := fun ℓ n ↦ by
    fin_cases ℓ
    · have h1p := one_sub_pow_succ_pos hβ₁₀ hβ₁₁ n
      have hle : β₁ ^ (n + 1) ≤ β₁ := by
        rw [pow_succ']; exact mul_le_of_le_one_right hβ₁₀ (pow_le_one₀ hβ₁₀ hβ₁₁.le)
      exact ⟨div_nonneg (sub_pos.mpr hβ₁₁).le h1p.le, (div_le_one h1p).mpr (by linarith)⟩
    · have h1p := one_sub_pow_succ_pos hβ₂₀ hβ₂₁ n
      have hle : β₂ ^ (n + 1) ≤ β₂ := by
        rw [pow_succ']; exact mul_le_of_le_one_right hβ₂₀ (pow_le_one₀ hβ₂₀ hβ₂₁.le)
      exact ⟨div_nonneg (sub_pos.mpr hβ₂₁).le h1p.le, (div_le_one h1p).mpr (by linarith)⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hβv : ∀ ℓ, 0 ≤ βv ℓ ∧ βv ℓ < 1 := fun ℓ ↦ by
    fin_cases ℓ
    · exact ⟨hβ₁₀, hβ₁₁⟩
    · exact ⟨hβ₂₀, hβ₂₁⟩
    · exact ⟨le_rfl, zero_lt_one⟩
    · exact ⟨le_rfl, zero_lt_one⟩
  have hg0_box : ∀ θ ∈ D, ∀ r, -1 < g0 θ r ∧ g0 θ r < R_M := fun θ hθ r ↦ by
    have hc : |g0 θ r| < 1 := by
      dsimp only [g0]; rw [abs_mul, abs_of_pos hc₀_pos, inv_mul_lt_iff₀ hK_pos]
      have h1 := hG₁ θ hθ r; have : 0 ≤ |lam| * R_D := mul_nonneg (abs_nonneg _) hRD₀
      dsimp only [K]; linarith
    obtain ⟨hl, hr⟩ := abs_lt.mp hc; exact ⟨hl, by linarith⟩
  have hg_box : ∀ ℓ s θ r, θ ∈ D → -1 < g ℓ s θ r ∧ g ℓ s θ r < R_M := fun ℓ _ θ r hθ ↦ by
    fin_cases ℓ
    · exact hg0_box θ hθ r
    · have h0 : 0 ≤ α * (coordPartial L θ r) ^ 2 := mul_nonneg hα_pos.le (sq_nonneg _)
      have hle : α * (coordPartial L θ r) ^ 2 ≤ α * G₁ ^ 2 := mul_le_mul_of_nonneg_left
        (sq_le_sq' (abs_le.mp (hG₁ θ hθ r)).1 (abs_le.mp (hG₁ θ hθ r)).2) hα_pos.le
      exact ⟨by simp [g, g1]; linarith,
        by simp [g, g1, R_M]; linarith [le_max_right 1 (α * G₁ ^ 2)]⟩
    · have hc : |g2 θ r| < 1 := by
        dsimp only [g2]; rw [mul_assoc, abs_mul, abs_of_pos hc₀_pos, inv_mul_lt_iff₀ hK_pos,
          abs_mul]
        have := mul_le_mul_of_nonneg_left (hD_bd θ hθ r) (abs_nonneg lam)
        dsimp only [K]; linarith
      obtain ⟨hl, hr⟩ := abs_lt.mp hc; exact ⟨by simp [g, hl], by simp [g]; linarith⟩
    · exact hg0_box θ hθ r
  have hm_mem : ∀ (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ),
      u ∈ historyDomain D n → ∀ ℓ, momVar g βv b n u ℓ ∈ M := fun n u hu ℓ r _ ↦
    momVar_convex_mem_box hb_sum (fun ℓ' n' ↦ (hb_bd ℓ' n').1) (fun ℓ' ↦ (hβv ℓ').1)
      hg_box n u hu ℓ r
  have hb0 := linear_coordGrad_bounds hD_open hL hG₁ hG₂ hG₃ 0 c₀
  have hb1 := sq_coordGrad_bounds hD_open hL hG₁₀ hG₂₀ hG₁ hG₂ hG₃ α
  have hb2 := affine_coord_bounds D hD_bd (c₀ * lam)
  have hg_c2 : ∀ ℓ s, ContDiffOn ℝ 2 (g ℓ s) D := fun ℓ _ ↦ by
    fin_cases ℓ
    · simpa [g, g0] using hb0.1
    · exact hb1.1
    · exact hb2.1
    · simpa [g, g0] using hb0.1
  let Φ : (Fin 4 → Fin d → ℝ) → (Fin d → ℝ) := fun z r ↦
    (αNes * (K * z 0 r) + (1 - αNes) * (K * z 3 r)) /
      Real.sqrt ((eps / 2) * z 1 r + eps) + K * z 2 r
  have hU_open : IsOpen U_big :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hK_comp : IsCompact K_box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hM_sub_K : U_M ⊆ K_box := fun z hz ℓ _ r _ ↦
    ⟨(hz ℓ (Set.mem_univ ℓ) r (Set.mem_univ r)).1.le,
     (hz ℓ (Set.mem_univ ℓ) r (Set.mem_univ r)).2.le⟩
  have hK_sub_U : K_box ⊆ U_big := fun z hz ℓ _ r _ ↦
    ⟨by linarith [(hz ℓ (Set.mem_univ ℓ) r (Set.mem_univ r)).1],
     by linarith [(hz ℓ (Set.mem_univ ℓ) r (Set.mem_univ r)).2]⟩
  have hden_pos : ∀ z ∈ U_big, ∀ r : Fin d, 0 < (eps / 2) * z 1 r + eps := fun z hz r ↦ by
    have hz1 := (hz 1 (Set.mem_univ 1) r (Set.mem_univ r)).1; nlinarith [hε]
  have hcoord_cd : ∀ (ℓ : Fin 4) (r : Fin d), ContDiff ℝ 2 (fun z : Fin 4 → Fin d → ℝ ↦ z ℓ r) :=
    fun ℓ r ↦
      ((ContinuousLinearMap.proj (R := ℝ) r : (Fin d → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.proj (R := ℝ) ℓ :
          (Fin 4 → Fin d → ℝ) →L[ℝ] (Fin d → ℝ))).contDiff
  have hΦr_big : ∀ r : Fin d, ContDiffOn ℝ 2 (fun z ↦ Φ z r) U_big := fun r ↦ by
    have hnum : ContDiffOn ℝ 2 (fun z : Fin 4 → Fin d → ℝ ↦
        αNes * (K * z 0 r) + (1 - αNes) * (K * z 3 r)) U_big :=
      (contDiffOn_const.mul (contDiffOn_const.mul (hcoord_cd 0 r).contDiffOn)).add
        (contDiffOn_const.mul (contDiffOn_const.mul (hcoord_cd 3 r).contDiffOn))
    have hden : ContDiffOn ℝ 2 (fun z : Fin 4 → Fin d → ℝ ↦
        Real.sqrt ((eps / 2) * z 1 r + eps)) U_big :=
      ((contDiffOn_const.mul (hcoord_cd 1 r).contDiffOn).add contDiffOn_const).sqrt
        fun z hz ↦ (hden_pos z hz r).ne'
    exact (hnum.div hden fun z hz ↦ (Real.sqrt_pos.mpr (hden_pos z hz r)).ne').add
      (contDiffOn_const.mul (hcoord_cd 2 r).contDiffOn)
  have hΦ_big : ContDiffOn ℝ 2 Φ U_big := contDiffOn_pi.mpr hΦr_big
  obtain ⟨MΦ₀', hMΦ₀'⟩ := hK_comp.exists_bound_of_continuousOn (hΦ_big.continuousOn.mono hK_sub_U)
  choose C₁ hC₁_bd using fun r : Fin d ↦ hK_comp.exists_bound_of_continuousOn
    (((hΦr_big r).fderiv_of_isOpen hU_open (m := 1) (by norm_num)).continuousOn.mono hK_sub_U)
  choose C₂ hC₂_bd using fun r : Fin d ↦ hK_comp.exists_bound_of_continuousOn
    ((((hΦr_big r).fderiv_of_isOpen hU_open (m := 1) (by norm_num)).fderiv_of_isOpen hU_open
      (m := 0) (by norm_num)).continuousOn.mono hK_sub_U)
  let Mg₀ := max (|0| + |c₀| * G₁) (max (|α| * G₁ ^ 2) (|c₀ * lam| * R_D))
  let Mg₁ := max (|c₀| * G₂) (max (2 * |α| * G₁ * G₂) |c₀ * lam|)
  let Mg₂ := max (|c₀| * G₃) (2 * |α| * (G₂ * G₂ + G₁ * G₃))
  refine ⟨M, Φ, g, βv, b, ?_, fun n ↦ ?_⟩
  · rw [hasMomentumVarForm_def]
    refine ⟨hD_open, hD_conv, hM_open, hM_bdd, hg_c2, hβv, hm_mem,
      hΦ_big.mono (hM_sub_K.trans hK_sub_U),
      1, Mg₀, Mg₁, Mg₂, max MΦ₀' 0, ∑ r : Fin d, max (C₁ r) 0, ∑ r : Fin d, max (C₂ r) 0,
      zero_le_one, by positivity, by positivity, by positivity, by positivity,
      Finset.sum_nonneg (fun _ _ ↦ le_max_right _ _),
      Finset.sum_nonneg (fun _ _ ↦ le_max_right _ _), hb_bd, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ℓ _ θ r hθ; fin_cases ℓ
      · have h := hb0.2.1 θ hθ r
        exact le_trans (by simpa [g, g0] using h) (le_max_left _ _)
      · exact (hb1.2.1 θ hθ r).trans (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact (hb2.2.1 θ hθ r).trans (le_trans (le_max_right _ _) (le_max_right _ _))
      · have h := hb0.2.1 θ hθ r
        exact le_trans (by simpa [g, g0] using h) (le_max_left _ _)
    · intro ℓ _ θ r i hθ; fin_cases ℓ
      · have h := hb0.2.2.1 θ hθ r i
        exact le_trans (by simpa [g, g0] using h) (le_max_left _ _)
      · exact (hb1.2.2.1 θ hθ r i).trans (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact (hb2.2.2.1 θ hθ r i).trans (le_trans (le_max_right _ _) (le_max_right _ _))
      · have h := hb0.2.2.1 θ hθ r i
        exact le_trans (by simpa [g, g0] using h) (le_max_left _ _)
    · intro ℓ _ θ r i j hθ; fin_cases ℓ
      · have h := hb0.2.2.2 θ hθ r i j
        exact le_trans (by simpa [g, g0] using h) (le_max_left _ _)
      · exact (hb1.2.2.2 θ hθ r i j).trans (le_max_right _ _)
      · exact (hb2.2.2.2 θ hθ r i j).trans (by positivity)
      · have h := hb0.2.2.2 θ hθ r i j
        exact le_trans (by simpa [g, g0] using h) (le_max_left _ _)
    · intro m hm r
      have hnr : |Φ m r| ≤ ‖Φ m‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (Φ m) r
      exact hnr.trans ((hMΦ₀' m (hM_sub_K fun ℓ _ ↦ hm ℓ)).trans (le_max_left _ _))
    · intro m hm r ℓ i
      have hle : |fderiv ℝ (fun z ↦ Φ z r) m (Pi.single ℓ (coordBasis i))| ≤
          ‖fderiv ℝ (fun z ↦ Φ z r) m‖ := by
        simpa [Real.norm_eq_abs] using
          (fderiv ℝ (fun z ↦ Φ z r) m).le_opNorm_of_le (norm_pi_single_coordBasis_le ℓ i)
      exact hle.trans ((hC₁_bd r m (hM_sub_K fun ℓ' _ ↦ hm ℓ')).trans (le_trans (le_max_left _ _)
        (Finset.single_le_sum (fun r' _ ↦ le_max_right (C₁ r') 0) (Finset.mem_univ r))))
    · intro m hm r ℓ₁ i₁ ℓ₂ i₂
      have hmK := hM_sub_K fun ℓ' _ ↦ hm ℓ'
      have h1 : |fderiv ℝ (fderiv ℝ (fun z ↦ Φ z r)) m
            (Pi.single ℓ₁ (coordBasis i₁)) (Pi.single ℓ₂ (coordBasis i₂))| ≤
          ‖fderiv ℝ (fderiv ℝ (fun z ↦ Φ z r)) m (Pi.single ℓ₁ (coordBasis i₁))‖ := by
        simpa [Real.norm_eq_abs] using (fderiv ℝ (fderiv ℝ (fun z ↦ Φ z r)) m
          (Pi.single ℓ₁ (coordBasis i₁))).le_opNorm_of_le (norm_pi_single_coordBasis_le ℓ₂ i₂)
      have h2 : ‖fderiv ℝ (fderiv ℝ (fun z ↦ Φ z r)) m (Pi.single ℓ₁ (coordBasis i₁))‖ ≤
          ‖fderiv ℝ (fderiv ℝ (fun z ↦ Φ z r)) m‖ := by
        simpa using (fderiv ℝ (fderiv ℝ (fun z ↦ Φ z r)) m).le_opNorm_of_le
          (norm_pi_single_coordBasis_le ℓ₁ i₁)
      exact (h1.trans h2).trans ((hC₂_bd r m hmK).trans (le_trans (le_max_left _ _)
        (Finset.single_le_sum (fun r' _ ↦ le_max_right (C₂ r') 0) (Finset.mem_univ r))))
  · ext u r
    have hK_c₀ : K * c₀ = 1 := mul_inv_cancel₀ hK_pos.ne'
    have heps_α : (eps / 2) * α = 1 := by dsimp [α]; field_simp [hε.ne']
    have hz0 : K * momVar g βv b n u 0 r = adamM1 L β₁ n u r := by
      simp only [momVar_apply, g, g0, βv, b, Matrix.cons_val_zero, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, adamM1]
      rw [show (∑ k : Fin (n + 1), β₁ ^ k.1 * (c₀ * coordPartial L (u k) r)) =
          c₀ * ∑ k : Fin (n + 1), β₁ ^ k.1 * coordPartial L (u k) r by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      calc K * ((1 - β₁) / (1 - β₁ ^ (n + 1)) * (c₀ * ∑ k, _))
          = (K * c₀) * ((1 - β₁) / (1 - β₁ ^ (n + 1)) * ∑ k, _) := by ring
        _ = _ := by rw [hK_c₀, one_mul]
    have hz1 : (eps / 2) * momVar g βv b n u 1 r + eps = adamM2 L β₂ n u r + eps := by
      simp only [momVar_apply, g, g1, βv, b, Matrix.cons_val_one, Matrix.cons_val_zero,
        Pi.smul_apply, Finset.sum_apply, smul_eq_mul, adamM2]
      rw [show (∑ k : Fin (n + 1), β₂ ^ k.1 * (α * (coordPartial L (u k) r) ^ 2)) =
          α * ∑ k : Fin (n + 1), β₂ ^ k.1 * (coordPartial L (u k) r) ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      calc (eps / 2) * ((1 - β₂) / (1 - β₂ ^ (n + 1)) * (α * ∑ k, _)) + eps
          = ((eps / 2) * α) * ((1 - β₂) / (1 - β₂ ^ (n + 1)) * ∑ k, _) + eps := by ring
        _ = _ := by rw [heps_α, one_mul]
    have hz2 : K * momVar g βv b n u 2 r = lam * u 0 r := by
      rw [momVar_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Fin.sum_univ_succ]
      simp only [g, g2, βv, b, Matrix.cons_val, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
        pow_zero, tsub_zero, Pi.smul_apply, smul_eq_mul, one_mul, Fin.val_succ,
        zero_pow (Nat.succ_ne_zero _), zero_mul, Finset.sum_const_zero, add_zero]
      calc K * (c₀ * lam * u 0 r) = (K * c₀) * (lam * u 0 r) := by ring
        _ = lam * u 0 r := by rw [hK_c₀, one_mul]
    have hz3 : K * momVar g βv b n u 3 r = coordPartial L (u 0) r := by
      rw [momVar_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Fin.sum_univ_succ]
      simp only [g, g0, βv, b, Matrix.cons_val, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
        pow_zero, tsub_zero, Pi.smul_apply, smul_eq_mul, one_mul, Fin.val_succ,
        zero_pow (Nat.succ_ne_zero _), zero_mul, Finset.sum_const_zero, add_zero]
      calc K * (c₀ * coordPartial L (u 0) r) = (K * c₀) * coordPartial L (u 0) r := by ring
        _ = coordPartial L (u 0) r := by rw [hK_c₀, one_mul]
    rw [momFun_apply]
    dsimp [Φ, adaMomF]
    rw [hz0, hz1, hz2, hz3]

/-! #### Example 1.3: AdamW (`ex:adamw`, Lemma I.2, Appendix K) -/

/-- AdamW single-step update map (`ex:adamw`, `momentum.tex:495-499`). -/
noncomputable def adamwF (L : (Fin d → ℝ) → ℝ) (β₁ β₂ eps lam : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) (r : Fin d) : ℝ :=
  ((1 - β₁) / (1 - β₁ ^ (n + 1)) * ∑ k : Fin (n + 1), β₁ ^ k.1 * coordPartial L (u k) r) /
    Real.sqrt
      ((1 - β₂) / (1 - β₂ ^ (n + 1)) *
          ∑ k : Fin (n + 1), β₂ ^ k.1 * (coordPartial L (u k) r) ^ 2 + eps) +
    lam * u 0 r

/-- Definitional unfolding of `adamwF`. -/
theorem adamwF_def (L : (Fin d → ℝ) → ℝ) (β₁ β₂ eps lam : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) :
    adamwF L β₁ β₂ eps lam n u = fun r ↦
      ((1 - β₁) / (1 - β₁ ^ (n + 1)) * ∑ k : Fin (n + 1), β₁ ^ k.1 * coordPartial L (u k) r) /
        Real.sqrt
          ((1 - β₂) / (1 - β₂ ^ (n + 1)) *
              ∑ k : Fin (n + 1), β₂ ^ k.1 * (coordPartial L (u k) r) ^ 2 + eps) +
        lam * u 0 r := by
  ext r; rw [adamwF]

/-- Coordinate evaluation of `adamwF`. -/
@[simp, grind =]
theorem adamwF_apply (L : (Fin d → ℝ) → ℝ) (β₁ β₂ eps lam : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) (r : Fin d) :
    adamwF L β₁ β₂ eps lam n u r =
      ((1 - β₁) / (1 - β₁ ^ (n + 1)) * ∑ k : Fin (n + 1), β₁ ^ k.1 * coordPartial L (u k) r) /
        Real.sqrt
          ((1 - β₂) / (1 - β₂ ^ (n + 1)) *
              ∑ k : Fin (n + 1), β₂ ^ k.1 * (coordPartial L (u k) r) ^ 2 + eps) +
        lam * u 0 r := by
  rw [adamwF]

private theorem adamwF_eq_adaMomF (L : (Fin d → ℝ) → ℝ) (β₁ β₂ eps lam : ℝ) :
    adamwF L β₁ β₂ eps lam = adaMomF L β₁ β₂ eps lam 1 := by
  ext n u r; simp [adamwF_apply, adaMomF, adamM1, adamM2]

/-- Exact constant-history evaluation of `adamwF` (`momentum.tex:1151`). -/
theorem adamwF_constHistory (L : (Fin d → ℝ) → ℝ) {β₁ β₂ : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (eps lam : ℝ) (n : ℕ) (θ : Fin d → ℝ) (r : Fin d) :
    adamwF L β₁ β₂ eps lam n (constHistory n θ) r =
      coordPartial L θ r / Real.sqrt ((coordPartial L θ r) ^ 2 + eps) + lam * θ r := by
  rw [adamwF_eq_adaMomF]; exact adaMomF_constHistory L hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ eps lam 1 n θ r

/-- Exact positive-lag partial derivative of `adamwF` at constant history (`momentum.tex:1152`).
-/
theorem lagPartial_adamwF {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {β₁ β₂ eps : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hε : 0 < eps) (lam : ℝ) {n : ℕ} (r : Fin d) (k : Fin n) (i : Fin d) :
    lagPartial (adamwF L β₁ β₂ eps lam n) (constHistory n θ) r k.succ i =
      ((1 - β₁) / (1 - β₁ ^ (n + 1))) * β₁ ^ k.succ.1 * coordHess L θ i r /
        Real.sqrt ((coordPartial L θ r) ^ 2 + eps) -
      ((1 - β₂) / (1 - β₂ ^ (n + 1))) * β₂ ^ k.succ.1 * (coordPartial L θ r) ^ 2 *
        coordHess L θ i r / (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3 := by
  rw [adamwF_eq_adaMomF]
  simpa using lagPartial_adaMomF_succ hD hL hθ hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε lam 1 r k i

/-- Exact finite-`n` AdamW correction term in the Appendix K split form
(`momentum.tex:1397-1398`). -/
theorem correctionTerm_adamwF_split {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {β₁ β₂ eps : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hε : 0 < eps) (lam h : ℝ) (n : ℕ) (r : Fin d) :
    correctionTerm (adamwF L β₁ β₂ eps lam) h n θ r =
      -h * (β₂ / (1 - β₂) - (n + 1 : ℝ) * β₂ ^ (n + 1) / (1 - β₂ ^ (n + 1))) *
          ((coordPartial L θ r) ^ 2 *
            (coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
              lam * ∑ i : Fin d, coordHess L θ r i * θ i) /
            (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3) +
        h * (β₁ / (1 - β₁) - (n + 1 : ℝ) * β₁ ^ (n + 1) / (1 - β₁ ^ (n + 1))) *
          ((coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
            lam * ∑ i : Fin d, coordHess L θ r i * θ i) /
            Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) := by
  rw [adamwF_eq_adaMomF]
  simpa [one_mul] using
    correctionTerm_adaMomF_split hD hL hθ hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε lam 1 h n r

/-- Exact finite-`n` AdamW correction term (`momentum.tex:1135-1142`). -/
theorem correctionTerm_adamwF {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {β₁ β₂ eps : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hε : 0 < eps) (lam h : ℝ) (n : ℕ) (r : Fin d) :
    correctionTerm (adamwF L β₁ β₂ eps lam) h n θ r =
      h *
        ((β₁ / (1 - β₁) - (n + 1 : ℝ) * β₁ ^ (n + 1) / (1 - β₁ ^ (n + 1))) -
          (β₂ / (1 - β₂) - (n + 1 : ℝ) * β₂ ^ (n + 1) / (1 - β₂ ^ (n + 1))) +
          eps * (β₂ / (1 - β₂) - (n + 1 : ℝ) * β₂ ^ (n + 1) / (1 - β₂ ^ (n + 1))) /
            ((coordPartial L θ r) ^ 2 + eps)) *
        ((coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
            lam * ∑ i : Fin d, coordHess L θ r i * θ i) /
          Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) := by
  rw [adamwF_eq_adaMomF]
  simpa [one_mul] using correctionTerm_adaMomF hD hL hθ hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε lam 1 h n r

/-- Asymptotic full-batch correction term for AdamW (`momentum.tex:716, 920-921`). -/
theorem adamw_tendsto_correctionTerm {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {β₁ β₂ eps : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hε : 0 < eps) (lam h : ℝ) (r : Fin d) :
    Tendsto (fun n ↦ correctionTerm (adamwF L β₁ β₂ eps lam) h n θ r) atTop
      (nhds
        (h * ((β₁ * (1 - β₁)⁻¹ - β₂ * (1 - β₂)⁻¹) /
            Real.sqrt ((coordPartial L θ r) ^ 2 + eps) +
          eps * (β₂ * (1 - β₂)⁻¹) /
            (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3) *
          (coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
            lam * ∑ i : Fin d, coordHess L θ r i * θ i))) := by
  simp_rw [adamwF_eq_adaMomF]
  simpa [one_mul] using adaMom_tendsto_correctionTerm hD hL hθ hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε lam 1 h r

/-- AdamW admits a bounded momentum-variable representation (`momentum.tex:865-871`). -/
theorem adamw_hasMomentumVarForm {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D)
    (hL : ContDiffOn ℝ 3 L D)
    (hG₁ : ∃ G₁ : ℝ, ∀ θ ∈ D, ∀ i : Fin d, |coordPartial L θ i| ≤ G₁)
    (hG₂ : ∃ G₂ : ℝ, ∀ θ ∈ D, ∀ i j : Fin d, |coordHess L θ i j| ≤ G₂)
    (hG₃ : ∃ G₃ : ℝ, ∀ θ ∈ D, ∀ i j k : Fin d,
      |coordPartial (fun x ↦ coordHess L x i j) θ k| ≤ G₃)
    {β₁ β₂ eps : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hε : 0 < eps) (lam : ℝ) :
    ∃ (M : Set (Fin d → ℝ)) (Φ : (Fin 4 → Fin d → ℝ) → (Fin d → ℝ))
      (g : Fin 4 → ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (βv : Fin 4 → ℝ) (b : Fin 4 → ℕ → ℝ),
      HasMomentumVarForm D M Φ g βv b ∧
        ∀ n, adamwF L β₁ β₂ eps lam n = momFun Φ g βv b n := by
  obtain ⟨M, Φ, g, βv, b, hForm, hEq⟩ :=
    adaMom_hasMomentumVarForm hD_open hD_conv hD_bdd hL hG₁ hG₂ hG₃ hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε lam 1
  exact ⟨M, Φ, g, βv, b, hForm, fun n ↦ by rw [adamwF_eq_adaMomF, hEq n]⟩

/-- AdamW satisfies `IsMemoryDecaying` (Lemma I.2, `momentum.tex:1131-1144`). -/
theorem adamw_isMemoryDecaying {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D)
    (hL : ContDiffOn ℝ 3 L D)
    (hG₁ : ∃ G₁ : ℝ, ∀ θ ∈ D, ∀ i : Fin d, |coordPartial L θ i| ≤ G₁)
    (hG₂ : ∃ G₂ : ℝ, ∀ θ ∈ D, ∀ i j : Fin d, |coordHess L θ i j| ≤ G₂)
    (hG₃ : ∃ G₃ : ℝ, ∀ θ ∈ D, ∀ i j k : Fin d,
      |coordPartial (fun x ↦ coordHess L x i j) θ k| ≤ G₃)
    {β₁ β₂ eps : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hε : 0 < eps) (lam : ℝ) :
    IsMemoryDecaying D (adamwF L β₁ β₂ eps lam) := by
  obtain ⟨M, Φ, g, βv, b, hForm, hEq⟩ :=
    adamw_hasMomentumVarForm hD_open hD_conv hD_bdd hL hG₁ hG₂ hG₃ hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε lam
  rw [show adamwF L β₁ β₂ eps lam = momFun Φ g βv b from funext hEq]
  exact momFun_isMemoryDecaying hForm

/-- Explicit one-step formula for the AdamW memoryless iteration (`momentum.tex:1134, 1392`). -/
theorem adamw_memorylessIter_succ (L : (Fin d → ℝ) → ℝ)
    {β₁ β₂ : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (eps lam h : ℝ) (θ₀ : Fin d → ℝ) (n : ℕ) (r : Fin d) :
    memorylessIter (adamwF L β₁ β₂ eps lam) h θ₀ (n + 1) r =
      (1 - lam * h) * memorylessIter (adamwF L β₁ β₂ eps lam) h θ₀ n r -
        h * (coordPartial L (memorylessIter (adamwF L β₁ β₂ eps lam) h θ₀ n) r /
            Real.sqrt ((coordPartial L (memorylessIter (adamwF L β₁ β₂ eps lam) h θ₀ n) r) ^ 2 +
              eps) +
          correctionTerm (adamwF L β₁ β₂ eps lam) h n
            (memorylessIter (adamwF L β₁ β₂ eps lam) h θ₀ n) r) := by
  rw [memorylessIter_succ, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    adamwF_constHistory L hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁]
  ring

/-- **Lemma I.2 (`momentum.tex:1131-1144`)**: application of `cor:global-error`
(`global_memoryless_error_bound`) to AdamW (`ex:adamw`), with explicit memoryless iteration
(`momentum.tex:1134-1142`) and Appendix K split form (`momentum.tex:1397-1398`). -/
theorem adamw_global_error_bound {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D)
    (hL : ContDiffOn ℝ 3 L D)
    (hG₁ : ∃ G₁ : ℝ, ∀ θ ∈ D, ∀ i : Fin d, |coordPartial L θ i| ≤ G₁)
    (hG₂ : ∃ G₂ : ℝ, ∀ θ ∈ D, ∀ i j : Fin d, |coordHess L θ i j| ≤ G₂)
    (hG₃ : ∃ G₃ : ℝ, ∀ θ ∈ D, ∀ i j k : Fin d,
      |coordPartial (fun x ↦ coordHess L x i j) θ k| ≤ G₃)
    {β₁ β₂ eps : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hε : 0 < eps) (lam : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C₂ > 0, ∀ (h : ℝ), 0 < h → ∀ (θ₀ : Fin d → ℝ),
      (∀ n ≤ Nat.floor (T / h),
        memoryIter (adamwF L β₁ β₂ eps lam) h θ₀ n ∈ D ∧
        memorylessIter (adamwF L β₁ β₂ eps lam) h θ₀ n ∈ D) →
      ((∀ n ≤ Nat.floor (T / h),
        ‖memoryIter (adamwF L β₁ β₂ eps lam) h θ₀ n -
          memorylessIter (adamwF L β₁ β₂ eps lam) h θ₀ n‖ ≤ C₂ * h ^ 2) ∧
      (Finset.range (Nat.floor (T / h) + 1)).sup' Finset.nonempty_range_add_one
        (fun n ↦ ‖memoryIter (adamwF L β₁ β₂ eps lam) h θ₀ n -
          memorylessIter (adamwF L β₁ β₂ eps lam) h θ₀ n‖) ≤ C₂ * h ^ 2) ∧
      (∀ n ≤ Nat.floor (T / h), ∀ r : Fin d,
        memorylessIter (adamwF L β₁ β₂ eps lam) h θ₀ (n + 1) r =
          (1 - lam * h) * memorylessIter (adamwF L β₁ β₂ eps lam) h θ₀ n r -
            h * (coordPartial L (memorylessIter (adamwF L β₁ β₂ eps lam) h θ₀ n) r /
                Real.sqrt ((coordPartial L
                  (memorylessIter (adamwF L β₁ β₂ eps lam) h θ₀ n) r) ^ 2 + eps) +
              h *
                ((β₁ / (1 - β₁) - (n + 1 : ℝ) * β₁ ^ (n + 1) / (1 - β₁ ^ (n + 1))) -
                  (β₂ / (1 - β₂) - (n + 1 : ℝ) * β₂ ^ (n + 1) / (1 - β₂ ^ (n + 1))) +
                  eps * (β₂ / (1 - β₂) - (n + 1 : ℝ) * β₂ ^ (n + 1) / (1 - β₂ ^ (n + 1))) /
                    ((coordPartial L
                      (memorylessIter (adamwF L β₁ β₂ eps lam) h θ₀ n) r) ^ 2 + eps)) *
                ((coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x))
                    (memorylessIter (adamwF L β₁ β₂ eps lam) h θ₀ n) r +
                  lam * ∑ i : Fin d,
                    coordHess L (memorylessIter (adamwF L β₁ β₂ eps lam) h θ₀ n) r i *
                      memorylessIter (adamwF L β₁ β₂ eps lam) h θ₀ n i) /
                  Real.sqrt ((coordPartial L
                    (memorylessIter (adamwF L β₁ β₂ eps lam) h θ₀ n) r) ^ 2 + eps)))) := by
  have hDec :=
    adamw_isMemoryDecaying hD_open hD_conv hD_bdd hL hG₁ hG₂ hG₃ hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε lam
  obtain ⟨C₂, hC₂, hBd⟩ := global_memoryless_error_bound hDec hT
  have hL2 : ContDiffOn ℝ 2 L D := hL.of_le (by norm_num)
  refine ⟨C₂, hC₂, fun h hh θ₀ hmem ↦ ⟨hBd h hh θ₀ hmem, fun n hn r ↦ ?_⟩⟩
  rw [adamw_memorylessIter_succ L hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ eps lam h θ₀ n r,
    correctionTerm_adamwF hD_open hL2 (hmem n hn).2 hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε lam h n r]

/-! #### Example 1.4: NAdamW (`ex:nadamw`, `momentum.tex:507-518, 924-927`) -/

/-- NAdamW single-step update map (`ex:nadamw`, `momentum.tex:510-515`). -/
noncomputable def nadamwF (L : (Fin d → ℝ) → ℝ) (β₁ β₂ eps lam : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) (r : Fin d) : ℝ :=
  (β₁ * ((1 - β₁) / (1 - β₁ ^ (n + 1)) *
        ∑ k : Fin (n + 1), β₁ ^ k.1 * coordPartial L (u k) r) +
      (1 - β₁) * coordPartial L (u 0) r) /
    Real.sqrt
      ((1 - β₂) / (1 - β₂ ^ (n + 1)) *
          ∑ k : Fin (n + 1), β₂ ^ k.1 * (coordPartial L (u k) r) ^ 2 + eps) +
    lam * u 0 r

/-- Definitional unfolding of `nadamwF`. -/
theorem nadamwF_def (L : (Fin d → ℝ) → ℝ) (β₁ β₂ eps lam : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) :
    nadamwF L β₁ β₂ eps lam n u = fun r ↦
      (β₁ * ((1 - β₁) / (1 - β₁ ^ (n + 1)) *
            ∑ k : Fin (n + 1), β₁ ^ k.1 * coordPartial L (u k) r) +
          (1 - β₁) * coordPartial L (u 0) r) /
        Real.sqrt
          ((1 - β₂) / (1 - β₂ ^ (n + 1)) *
              ∑ k : Fin (n + 1), β₂ ^ k.1 * (coordPartial L (u k) r) ^ 2 + eps) +
        lam * u 0 r := by
  ext r; rw [nadamwF]

/-- Coordinate evaluation of `nadamwF`. -/
@[simp, grind =]
theorem nadamwF_apply (L : (Fin d → ℝ) → ℝ) (β₁ β₂ eps lam : ℝ)
    (n : ℕ) (u : Fin (n + 1) → Fin d → ℝ) (r : Fin d) :
    nadamwF L β₁ β₂ eps lam n u r =
      (β₁ * ((1 - β₁) / (1 - β₁ ^ (n + 1)) *
            ∑ k : Fin (n + 1), β₁ ^ k.1 * coordPartial L (u k) r) +
          (1 - β₁) * coordPartial L (u 0) r) /
        Real.sqrt
          ((1 - β₂) / (1 - β₂ ^ (n + 1)) *
              ∑ k : Fin (n + 1), β₂ ^ k.1 * (coordPartial L (u k) r) ^ 2 + eps) +
        lam * u 0 r := by
  rw [nadamwF]

private theorem nadamwF_eq_adaMomF (L : (Fin d → ℝ) → ℝ) (β₁ β₂ eps lam : ℝ) :
    nadamwF L β₁ β₂ eps lam = adaMomF L β₁ β₂ eps lam β₁ := by
  ext n u r; rw [nadamwF_apply, adaMomF, adamM1, adamM2]

/-- Exact constant-history evaluation of `nadamwF`. -/
theorem nadamwF_constHistory (L : (Fin d → ℝ) → ℝ) {β₁ β₂ : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (eps lam : ℝ) (n : ℕ) (θ : Fin d → ℝ) (r : Fin d) :
    nadamwF L β₁ β₂ eps lam n (constHistory n θ) r =
      coordPartial L θ r / Real.sqrt ((coordPartial L θ r) ^ 2 + eps) + lam * θ r := by
  rw [nadamwF_eq_adaMomF]; exact adaMomF_constHistory L hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ eps lam β₁ n θ r

/-- Exact positive-lag partial derivative of `nadamwF` at constant history. -/
theorem lagPartial_nadamwF {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {β₁ β₂ eps : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hε : 0 < eps) (lam : ℝ) {n : ℕ} (r : Fin d) (k : Fin n) (i : Fin d) :
    lagPartial (nadamwF L β₁ β₂ eps lam n) (constHistory n θ) r k.succ i =
      β₁ * ((1 - β₁) / (1 - β₁ ^ (n + 1))) * β₁ ^ k.succ.1 * coordHess L θ i r /
        Real.sqrt ((coordPartial L θ r) ^ 2 + eps) -
      ((1 - β₂) / (1 - β₂ ^ (n + 1))) * β₂ ^ k.succ.1 * (coordPartial L θ r) ^ 2 *
        coordHess L θ i r / (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3 := by
  rw [nadamwF_eq_adaMomF]
  exact lagPartial_adaMomF_succ hD hL hθ hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε lam β₁ r k i

/-- Exact finite-`n` NAdamW correction term in split form. -/
theorem correctionTerm_nadamwF_split {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {β₁ β₂ eps : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hε : 0 < eps) (lam h : ℝ) (n : ℕ) (r : Fin d) :
    correctionTerm (nadamwF L β₁ β₂ eps lam) h n θ r =
      -h * (β₂ / (1 - β₂) - (n + 1 : ℝ) * β₂ ^ (n + 1) / (1 - β₂ ^ (n + 1))) *
          ((coordPartial L θ r) ^ 2 *
            (coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
              lam * ∑ i : Fin d, coordHess L θ r i * θ i) /
            (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3) +
        h * (β₁ * (β₁ / (1 - β₁) - (n + 1 : ℝ) * β₁ ^ (n + 1) / (1 - β₁ ^ (n + 1)))) *
          ((coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
            lam * ∑ i : Fin d, coordHess L θ r i * θ i) /
            Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) := by
  rw [nadamwF_eq_adaMomF]
  exact correctionTerm_adaMomF_split hD hL hθ hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε lam β₁ h n r

/-- Exact finite-`n` NAdamW correction term. -/
theorem correctionTerm_nadamwF {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {β₁ β₂ eps : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hε : 0 < eps) (lam h : ℝ) (n : ℕ) (r : Fin d) :
    correctionTerm (nadamwF L β₁ β₂ eps lam) h n θ r =
      h *
        (β₁ * (β₁ / (1 - β₁) - (n + 1 : ℝ) * β₁ ^ (n + 1) / (1 - β₁ ^ (n + 1))) -
          (β₂ / (1 - β₂) - (n + 1 : ℝ) * β₂ ^ (n + 1) / (1 - β₂ ^ (n + 1))) +
          eps * (β₂ / (1 - β₂) - (n + 1 : ℝ) * β₂ ^ (n + 1) / (1 - β₂ ^ (n + 1))) /
            ((coordPartial L θ r) ^ 2 + eps)) *
        ((coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
            lam * ∑ i : Fin d, coordHess L θ r i * θ i) /
          Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) := by
  rw [nadamwF_eq_adaMomF]
  exact correctionTerm_adaMomF hD hL hθ hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε lam β₁ h n r

/-- Asymptotic full-batch correction term for NAdamW (`momentum.tex:926`). -/
theorem nadamw_tendsto_correctionTerm {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD : IsOpen D) (hL : ContDiffOn ℝ 2 L D) {θ : Fin d → ℝ} (hθ : θ ∈ D)
    {β₁ β₂ eps : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hε : 0 < eps) (lam h : ℝ) (r : Fin d) :
    Tendsto (fun n ↦ correctionTerm (nadamwF L β₁ β₂ eps lam) h n θ r) atTop
      (nhds
        (h * ((β₁ ^ 2 * (1 - β₁)⁻¹ - β₂ * (1 - β₂)⁻¹) /
            Real.sqrt ((coordPartial L θ r) ^ 2 + eps) +
          eps * (β₂ * (1 - β₂)⁻¹) /
            (Real.sqrt ((coordPartial L θ r) ^ 2 + eps)) ^ 3) *
          (coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x)) θ r +
            lam * ∑ i : Fin d, coordHess L θ r i * θ i))) := by
  simp_rw [nadamwF_eq_adaMomF]
  simpa [sq, mul_assoc] using
    adaMom_tendsto_correctionTerm hD hL hθ hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε lam β₁ h r

/-- NAdamW admits a bounded momentum-variable representation. -/
theorem nadamw_hasMomentumVarForm {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D)
    (hL : ContDiffOn ℝ 3 L D)
    (hG₁ : ∃ G₁ : ℝ, ∀ θ ∈ D, ∀ i : Fin d, |coordPartial L θ i| ≤ G₁)
    (hG₂ : ∃ G₂ : ℝ, ∀ θ ∈ D, ∀ i j : Fin d, |coordHess L θ i j| ≤ G₂)
    (hG₃ : ∃ G₃ : ℝ, ∀ θ ∈ D, ∀ i j k : Fin d,
      |coordPartial (fun x ↦ coordHess L x i j) θ k| ≤ G₃)
    {β₁ β₂ eps : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hε : 0 < eps) (lam : ℝ) :
    ∃ (M : Set (Fin d → ℝ)) (Φ : (Fin 4 → Fin d → ℝ) → (Fin d → ℝ))
      (g : Fin 4 → ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (βv : Fin 4 → ℝ) (b : Fin 4 → ℕ → ℝ),
      HasMomentumVarForm D M Φ g βv b ∧
        ∀ n, nadamwF L β₁ β₂ eps lam n = momFun Φ g βv b n := by
  obtain ⟨M, Φ, g, βv, b, hForm, hEq⟩ :=
    adaMom_hasMomentumVarForm hD_open hD_conv hD_bdd hL hG₁ hG₂ hG₃ hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε lam β₁
  exact ⟨M, Φ, g, βv, b, hForm, fun n ↦ by rw [nadamwF_eq_adaMomF, hEq n]⟩

/-- NAdamW satisfies `IsMemoryDecaying`. -/
theorem nadamw_isMemoryDecaying {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D)
    (hL : ContDiffOn ℝ 3 L D)
    (hG₁ : ∃ G₁ : ℝ, ∀ θ ∈ D, ∀ i : Fin d, |coordPartial L θ i| ≤ G₁)
    (hG₂ : ∃ G₂ : ℝ, ∀ θ ∈ D, ∀ i j : Fin d, |coordHess L θ i j| ≤ G₂)
    (hG₃ : ∃ G₃ : ℝ, ∀ θ ∈ D, ∀ i j k : Fin d,
      |coordPartial (fun x ↦ coordHess L x i j) θ k| ≤ G₃)
    {β₁ β₂ eps : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hε : 0 < eps) (lam : ℝ) :
    IsMemoryDecaying D (nadamwF L β₁ β₂ eps lam) := by
  obtain ⟨M, Φ, g, βv, b, hForm, hEq⟩ :=
    nadamw_hasMomentumVarForm hD_open hD_conv hD_bdd hL hG₁ hG₂ hG₃ hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε lam
  rw [show nadamwF L β₁ β₂ eps lam = momFun Φ g βv b from funext hEq]
  exact momFun_isMemoryDecaying hForm

/-- Explicit one-step formula for the NAdamW memoryless iteration. -/
theorem nadamw_memorylessIter_succ (L : (Fin d → ℝ) → ℝ)
    {β₁ β₂ : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (eps lam h : ℝ) (θ₀ : Fin d → ℝ) (n : ℕ) (r : Fin d) :
    memorylessIter (nadamwF L β₁ β₂ eps lam) h θ₀ (n + 1) r =
      (1 - lam * h) * memorylessIter (nadamwF L β₁ β₂ eps lam) h θ₀ n r -
        h * (coordPartial L (memorylessIter (nadamwF L β₁ β₂ eps lam) h θ₀ n) r /
            Real.sqrt ((coordPartial L (memorylessIter (nadamwF L β₁ β₂ eps lam) h θ₀ n) r) ^ 2 +
              eps) +
          correctionTerm (nadamwF L β₁ β₂ eps lam) h n
            (memorylessIter (nadamwF L β₁ β₂ eps lam) h θ₀ n) r) := by
  rw [memorylessIter_succ, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    nadamwF_constHistory L hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁]
  ring

/-- Global `O(h^2)` memoryless approximation error bound for NAdamW (`cor:global-error` applied to
`ex:nadamw`). -/
theorem nadamw_global_error_bound {L : (Fin d → ℝ) → ℝ} {D : Set (Fin d → ℝ)}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D)
    (hL : ContDiffOn ℝ 3 L D)
    (hG₁ : ∃ G₁ : ℝ, ∀ θ ∈ D, ∀ i : Fin d, |coordPartial L θ i| ≤ G₁)
    (hG₂ : ∃ G₂ : ℝ, ∀ θ ∈ D, ∀ i j : Fin d, |coordHess L θ i j| ≤ G₂)
    (hG₃ : ∃ G₃ : ℝ, ∀ θ ∈ D, ∀ i j k : Fin d,
      |coordPartial (fun x ↦ coordHess L x i j) θ k| ≤ G₃)
    {β₁ β₂ eps : ℝ} (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hε : 0 < eps) (lam : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C₂ > 0, ∀ (h : ℝ), 0 < h → ∀ (θ₀ : Fin d → ℝ),
      (∀ n ≤ Nat.floor (T / h),
        memoryIter (nadamwF L β₁ β₂ eps lam) h θ₀ n ∈ D ∧
        memorylessIter (nadamwF L β₁ β₂ eps lam) h θ₀ n ∈ D) →
      ((∀ n ≤ Nat.floor (T / h),
        ‖memoryIter (nadamwF L β₁ β₂ eps lam) h θ₀ n -
          memorylessIter (nadamwF L β₁ β₂ eps lam) h θ₀ n‖ ≤ C₂ * h ^ 2) ∧
      (Finset.range (Nat.floor (T / h) + 1)).sup' Finset.nonempty_range_add_one
        (fun n ↦ ‖memoryIter (nadamwF L β₁ β₂ eps lam) h θ₀ n -
          memorylessIter (nadamwF L β₁ β₂ eps lam) h θ₀ n‖) ≤ C₂ * h ^ 2) ∧
      (∀ n ≤ Nat.floor (T / h), ∀ r : Fin d,
        memorylessIter (nadamwF L β₁ β₂ eps lam) h θ₀ (n + 1) r =
          (1 - lam * h) * memorylessIter (nadamwF L β₁ β₂ eps lam) h θ₀ n r -
            h * (coordPartial L (memorylessIter (nadamwF L β₁ β₂ eps lam) h θ₀ n) r /
                Real.sqrt ((coordPartial L
                  (memorylessIter (nadamwF L β₁ β₂ eps lam) h θ₀ n) r) ^ 2 + eps) +
              h *
                (β₁ * (β₁ / (1 - β₁) - (n + 1 : ℝ) * β₁ ^ (n + 1) / (1 - β₁ ^ (n + 1))) -
                  (β₂ / (1 - β₂) - (n + 1 : ℝ) * β₂ ^ (n + 1) / (1 - β₂ ^ (n + 1))) +
                  eps * (β₂ / (1 - β₂) - (n + 1 : ℝ) * β₂ ^ (n + 1) / (1 - β₂ ^ (n + 1))) /
                    ((coordPartial L
                      (memorylessIter (nadamwF L β₁ β₂ eps lam) h θ₀ n) r) ^ 2 + eps)) *
                ((coordPartial (fun x ↦ smoothedL1Norm eps (coordGrad L x))
                    (memorylessIter (nadamwF L β₁ β₂ eps lam) h θ₀ n) r +
                  lam * ∑ i : Fin d,
                    coordHess L (memorylessIter (nadamwF L β₁ β₂ eps lam) h θ₀ n) r i *
                      memorylessIter (nadamwF L β₁ β₂ eps lam) h θ₀ n i) /
                  Real.sqrt ((coordPartial L
                    (memorylessIter (nadamwF L β₁ β₂ eps lam) h θ₀ n) r) ^ 2 + eps)))) := by
  have hDec :=
    nadamw_isMemoryDecaying hD_open hD_conv hD_bdd hL hG₁ hG₂ hG₃ hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε lam
  obtain ⟨C₂, hC₂, hBd⟩ := global_memoryless_error_bound hDec hT
  have hL2 : ContDiffOn ℝ 2 L D := hL.of_le (by norm_num)
  refine ⟨C₂, hC₂, fun h hh θ₀ hmem ↦ ⟨hBd h hh θ₀ hmem, fun n hn r ↦ ?_⟩⟩
  rw [nadamw_memorylessIter_succ L hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ eps lam h θ₀ n r,
    correctionTerm_nadamwF hD_open hL2 (hmem n hn).2 hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε lam h n r]

end AdaptiveMomentum

end Papers.arxiv_2502_02132
