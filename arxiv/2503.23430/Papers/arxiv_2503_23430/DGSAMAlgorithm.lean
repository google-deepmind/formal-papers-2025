module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youngjun Song, Youngsik Hwang, Jonghun Lee,
   Heechang Lee, Dong-Young Lim, "DGSAM: Domain Generalization via Individual Sharpness-Aware
   Minimization", arXiv:2503.23430 (v2), https://arxiv.org/abs/2503.23430. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23430.SubsamplingER
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Spectrum

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# DGSAM Algorithm, Perturbation Bounds, Spectral Approximation, and Recursion Lemmas

Formalization of Sections 4.2–4.3, Appendix D.2, and Appendix F of Song, Hwang, Lee, Lee, and Lim,
*DGSAM: Domain Generalization via Individual Sharpness-Aware Minimization*, `arXiv:2503.23430v2`:
normalized ascent directions, gradual domain-wise perturbations and DGSAM updates, Carathéodory
strong measurability and moment integrability on general Hilbert spaces, second-moment and
inner-product drift bounds, recursive minimum bounds, Hessian spectral Taylor approximations, and
per-iteration gradient computation cost comparisons.

## Main declarations
* `Papers.arxiv_2503_23430.unitStep`, `Papers.arxiv_2503_23430.stepDomainIdx`,
  `Papers.arxiv_2503_23430.dgsamPerturb`, `Papers.arxiv_2503_23430.dgsamGrad`,
  `Papers.arxiv_2503_23430.dgsamStep`: ascent direction, schedule, trajectory, and update.
* `Papers.arxiv_2503_23430.aestronglyMeasurable_dgsamPerturb`,
  `Papers.arxiv_2503_23430.aestronglyMeasurable_dgsamGrad`,
  `Papers.arxiv_2503_23430.aestronglyMeasurable_dgsamStep_prod`,
  `Papers.arxiv_2503_23430.integrable_dgsamGrad`,
  `Papers.arxiv_2503_23430.integrable_dgsamGrad_norm_sq`: measurability and integrability.
* `Papers.arxiv_2503_23430.lemma_dgsam_grad_sq_bound`,
  `Papers.arxiv_2503_23430.lemma_dgsam_grad_inner_lower`,
  `Papers.arxiv_2503_23430.lemma_rec_min_bound`: drift and weighted telescoping bounds.
* `Papers.arxiv_2503_23430.symmetric_spectral_expansion`,
  `Papers.arxiv_2503_23430.dgsam_hessian_spectral_approx_isLittleO`,
  `Papers.arxiv_2503_23430.dgsam_hessian_spectral_approx_bound`,
  `Papers.arxiv_2503_23430.dgsamGrad_hessian_spectral_approx_bound`: spectral Taylor bounds.
* `Papers.arxiv_2503_23430.dgsamGradCost`, `Papers.arxiv_2503_23430.samPerDomainGradCost`,
  `Papers.arxiv_2503_23430.dgsamGradCost_lt_samPerDomainGradCost`: gradient cost comparison.

## Source correspondence
Formalizes `alg:algorithm1`, `eq:dgsam_grad`, `eq:dgsam_update` (Section 4.2),
`Eq:approximated_perturb` (Section 4.3), `lem:1`, `lem:2`, `lem:delta-N` (Appendix D.2), and
`app:cost_comparison_with_figure` (Appendix F) in `arXiv:2503.23430v2`.

## Formalization Notes
None in the statements formalized here; `lemma_rec_min_bound` relaxes `1 < g` in `lem:delta-N` to
`1 ≤ g` so that the `M₁ = 0` boundary case of `ExpectedResidual` is covered uniformly.
-/

public section
noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal RealInnerProductSpace Asymptotics

namespace Papers.arxiv_2503_23430

/-! ### Normalized ascent direction and DGSAM update (`alg:algorithm1`, `eq:dgsam_grad`,
`eq:dgsam_update`) -/

section UnitStep
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Normalized ascent direction `‖v‖⁻¹ • v`, taking the value `0` when `v = 0`. -/
def unitStep (v : E) : E := ‖v‖⁻¹ • v
/-- Defining equation for `unitStep`. -/
theorem unitStep_def : unitStep (E := E) = fun v ↦ ‖v‖⁻¹ • v := by rfl
@[simp] theorem unitStep_apply (v : E) : unitStep v = ‖v‖⁻¹ • v := by rfl
/-- At `0`, the normalized ascent direction vanishes. -/
theorem unitStep_zero : unitStep (0 : E) = 0 := by simp
/-- The norm of `unitStep v` never exceeds `1`. -/
theorem norm_unitStep_le_one (v : E) : ‖unitStep v‖ ≤ 1 := by
  rw [unitStep_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  by_cases hv : ‖v‖ = 0 <;> simp [hv]
/-- For any nonzero vector `v`, `unitStep v` has unit norm. -/
theorem norm_unitStep_of_ne_zero {v : E} (hv : v ≠ 0) : ‖unitStep v‖ = 1 := by
  rw [unitStep_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
end UnitStep

section StepDomainIdx
/-- Domain-index schedule for the `S + 1` gradient evaluations of a DGSAM step: stages `j < S`
visit domain slot `j`, while the final stage `j = S` revisits the initial domain slot `0`. -/
def stepDomainIdx {S : ℕ} (hS : 0 < S) (j : Fin (S + 1)) : Fin S :=
  if h : j.1 < S then ⟨j.1, h⟩ else ⟨0, hS⟩
/-- Defining equation for `stepDomainIdx`. -/
theorem stepDomainIdx_def {S : ℕ} (hS : 0 < S) :
    stepDomainIdx hS = fun j : Fin (S + 1) ↦ if h : j.1 < S then ⟨j.1, h⟩ else ⟨0, hS⟩ := by rfl
/-- For `j.1 < S`, `stepDomainIdx hS j` selects `⟨j.1, hj⟩`. -/
theorem stepDomainIdx_of_lt {S : ℕ} (hS : 0 < S) {j : Fin (S + 1)} (hj : j.1 < S) :
    stepDomainIdx hS j = ⟨j.1, hj⟩ := by simp [stepDomainIdx, hj]
/-- At the final index `Fin.last S`, `stepDomainIdx hS` wraps around to `⟨0, hS⟩`. -/
theorem stepDomainIdx_last {S : ℕ} (hS : 0 < S) :
    stepDomainIdx hS (Fin.last S) = ⟨0, hS⟩ := by simp [stepDomainIdx]
end StepDomainIdx

section DGSAMUpdate
variable {S : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ℬ : Fin S → Type*}
/-- Sequential perturbed parameter trajectory `θ̃_j` of DGSAM: starts at `θ̃_0 = θ` and for
`j < S` steps by `ρ • unitStep (batchGrad (σ ⟨j, hj⟩) (b (σ ⟨j, hj⟩)) θ̃_j)` (`S ≤ j` fixed). -/
def dgsamPerturb (batchGrad : ∀ r, ℬ r → E → E) (σ : Equiv.Perm (Fin S)) (b : ∀ r, ℬ r)
    (ρ : ℝ) (θ : E) : ℕ → E
  | 0 => θ
  | j + 1 =>
    if h : j < S then
      let r := σ ⟨j, h⟩
      dgsamPerturb batchGrad σ b ρ θ j +
        ρ • unitStep (batchGrad r (b r) (dgsamPerturb batchGrad σ b ρ θ j))
    else dgsamPerturb batchGrad σ b ρ θ j
@[simp] theorem dgsamPerturb_zero (batchGrad : ∀ r, ℬ r → E → E) (σ : Equiv.Perm (Fin S))
    (b : ∀ r, ℬ r) (ρ : ℝ) (θ : E) : dgsamPerturb batchGrad σ b ρ θ 0 = θ := by rw [dgsamPerturb]
/-- Single ascent step of `dgsamPerturb` when `j < S`. -/
theorem dgsamPerturb_succ_of_lt (batchGrad : ∀ r, ℬ r → E → E) (σ : Equiv.Perm (Fin S))
    (b : ∀ r, ℬ r) (ρ : ℝ) (θ : E) {j : ℕ} (hj : j < S) :
    dgsamPerturb batchGrad σ b ρ θ (j + 1) = dgsamPerturb batchGrad σ b ρ θ j +
      ρ • unitStep (batchGrad (σ ⟨j, hj⟩) (b (σ ⟨j, hj⟩)) (dgsamPerturb batchGrad σ b ρ θ j)) :=
  by simp [dgsamPerturb, hj]
/-- Stabilization of `dgsamPerturb` once `S ≤ j`. -/
theorem dgsamPerturb_succ_of_ge (batchGrad : ∀ r, ℬ r → E → E) (σ : Equiv.Perm (Fin S))
    (b : ∀ r, ℬ r) (ρ : ℝ) (θ : E) {j : ℕ} (hj : S ≤ j) :
    dgsamPerturb batchGrad σ b ρ θ (j + 1) = dgsamPerturb batchGrad σ b ρ θ j := by
  simp [dgsamPerturb, not_lt.mpr hj]
/-- With zero perturbation radius `ρ = 0`, `dgsamPerturb` remains constant at `θ`. -/
theorem dgsamPerturb_rho_zero (batchGrad : ∀ r, ℬ r → E → E) (σ : Equiv.Perm (Fin S))
    (b : ∀ r, ℬ r) (θ : E) (j : ℕ) : dgsamPerturb batchGrad σ b 0 θ j = θ := by
  induction j with
  | zero => exact dgsamPerturb_zero batchGrad σ b 0 θ
  | succ j ih =>
    by_cases hj : j < S
    · rw [dgsamPerturb_succ_of_lt batchGrad σ b 0 θ hj, zero_smul, add_zero, ih]
    · rw [dgsamPerturb_succ_of_ge batchGrad σ b 0 θ (not_lt.mp hj), ih]
/-- Telescoping expansion of `dgsamPerturb` as `θ` plus `min j S` normalized ascent increments. -/
theorem dgsamPerturb_eq_add_sum (batchGrad : ∀ r, ℬ r → E → E) (σ : Equiv.Perm (Fin S))
    (b : ∀ r, ℬ r) (ρ : ℝ) (θ : E) (j : ℕ) :
    dgsamPerturb batchGrad σ b ρ θ j = θ + ∑ k ∈ Finset.range (min j S),
      if hk : k < S then
        ρ • unitStep (batchGrad (σ ⟨k, hk⟩) (b (σ ⟨k, hk⟩)) (dgsamPerturb batchGrad σ b ρ θ k))
      else 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hj : j < S
    · rw [dgsamPerturb_succ_of_lt batchGrad σ b ρ θ hj]; nth_rw 1 [ih]
      rw [Nat.min_eq_left (Nat.succ_le_of_lt hj), Nat.min_eq_left hj.le, Finset.sum_range_succ,
        dite_eq_left_of_eq_true (eq_true hj), add_assoc]
    · rw [dgsamPerturb_succ_of_ge batchGrad σ b ρ θ (not_lt.mp hj), ih,
        show min (j + 1) S = min j S by omega]
/-- Stage-`j` stochastic gradient `g_{j+1}` in DGSAM on domain `σ (stepDomainIdx hS j)` at
perturbed parameter `dgsamPerturb batchGrad σ b ρ θ j.1`. -/
def dgsamGrad (hS : 0 < S) (batchGrad : ∀ r, ℬ r → E → E) (σ : Equiv.Perm (Fin S))
    (b : ∀ r, ℬ r) (ρ : ℝ) (θ : E) (j : Fin (S + 1)) : E :=
  batchGrad (σ (stepDomainIdx hS j)) (b (σ (stepDomainIdx hS j)))
    (dgsamPerturb batchGrad σ b ρ θ j.1)
/-- Defining equation for `dgsamGrad`. -/
theorem dgsamGrad_def (hS : 0 < S) (batchGrad : ∀ r, ℬ r → E → E) (σ : Equiv.Perm (Fin S))
    (b : ∀ r, ℬ r) (ρ : ℝ) (θ : E) : dgsamGrad hS batchGrad σ b ρ θ = fun j : Fin (S + 1) ↦
      batchGrad (σ (stepDomainIdx hS j)) (b (σ (stepDomainIdx hS j)))
        (dgsamPerturb batchGrad σ b ρ θ j.1) := by rfl
@[simp] theorem dgsamGrad_apply (hS : 0 < S) (batchGrad : ∀ r, ℬ r → E → E)
    (σ : Equiv.Perm (Fin S)) (b : ∀ r, ℬ r) (ρ : ℝ) (θ : E) (j : Fin (S + 1)) :
    dgsamGrad hS batchGrad σ b ρ θ j = batchGrad (σ (stepDomainIdx hS j))
      (b (σ (stepDomainIdx hS j))) (dgsamPerturb batchGrad σ b ρ θ j.1) := by rfl
/-- For stages `j.1 < S`, `dgsamGrad` evaluates domain `σ ⟨j.1, hj⟩` at `θ̃_{j.1}`. -/
theorem dgsamGrad_of_lt (hS : 0 < S) (batchGrad : ∀ r, ℬ r → E → E) (σ : Equiv.Perm (Fin S))
    (b : ∀ r, ℬ r) (ρ : ℝ) (θ : E) {j : Fin (S + 1)} (hj : j.1 < S) :
    dgsamGrad hS batchGrad σ b ρ θ j =
      batchGrad (σ ⟨j.1, hj⟩) (b (σ ⟨j.1, hj⟩)) (dgsamPerturb batchGrad σ b ρ θ j.1) := by
  rw [dgsamGrad_apply, stepDomainIdx_of_lt hS hj]
/-- At the final stage `Fin.last S`, `dgsamGrad` re-evaluates `σ ⟨0, hS⟩` at `θ̃_S`. -/
theorem dgsamGrad_last (hS : 0 < S) (batchGrad : ∀ r, ℬ r → E → E) (σ : Equiv.Perm (Fin S))
    (b : ∀ r, ℬ r) (ρ : ℝ) (θ : E) : dgsamGrad hS batchGrad σ b ρ θ (Fin.last S) =
      batchGrad (σ ⟨0, hS⟩) (b (σ ⟨0, hS⟩)) (dgsamPerturb batchGrad σ b ρ θ S) := by
  rw [dgsamGrad_apply, stepDomainIdx_last hS, Fin.val_last]
/-- At radius `ρ = 0`, every stage gradient `dgsamGrad` is evaluated at the unperturbed `θ`. -/
theorem dgsamGrad_rho_zero (hS : 0 < S) (batchGrad : ∀ r, ℬ r → E → E) (σ : Equiv.Perm (Fin S))
    (b : ∀ r, ℬ r) (θ : E) (j : Fin (S + 1)) : dgsamGrad hS batchGrad σ b 0 θ j =
      batchGrad (σ (stepDomainIdx hS j)) (b (σ (stepDomainIdx hS j))) θ := by
  rw [dgsamGrad_apply, dgsamPerturb_rho_zero]
/-- Indexed sum form of `dgsamPerturb` (`j ≤ S`) via the preceding `dgsamGrad` stages. -/
theorem dgsamPerturb_eq_add_sum_dgsamGrad (hS : 0 < S) (batchGrad : ∀ r, ℬ r → E → E)
    (σ : Equiv.Perm (Fin S)) (b : ∀ r, ℬ r) (ρ : ℝ) (θ : E) {j : ℕ} (hj : j ≤ S) :
    dgsamPerturb batchGrad σ b ρ θ j = θ + ∑ k : Fin j,
      ρ • unitStep (dgsamGrad hS batchGrad σ b ρ θ ⟨k.1, Nat.lt_succ_of_lt (k.2.trans_le hj)⟩) :=
  by rw [dgsamPerturb_eq_add_sum, Nat.min_eq_left hj, ← Fin.sum_univ_eq_sum_range]
     congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
     have hk : k.1 < S := k.2.trans_le hj
     rw [dite_eq_left_of_eq_true (eq_true hk), dgsamGrad_of_lt hS batchGrad σ b ρ θ hk]
/-- Single outer iteration parameter update of DGSAM:
`θ - (γ * (S / (S + 1))) • ∑ j : Fin (S + 1), dgsamGrad hS batchGrad σ b ρ θ j`. -/
def dgsamStep (hS : 0 < S) (batchGrad : ∀ r, ℬ r → E → E) (ρ γ : ℝ) (θ : E)
    (σ : Equiv.Perm (Fin S)) (b : ∀ r, ℬ r) : E :=
  θ - (γ * ((S : ℝ) / ((S : ℝ) + 1))) • ∑ j : Fin (S + 1), dgsamGrad hS batchGrad σ b ρ θ j
/-- Defining equation for `dgsamStep`. -/
theorem dgsamStep_def (hS : 0 < S) (batchGrad : ∀ r, ℬ r → E → E) (ρ γ : ℝ) :
    dgsamStep hS batchGrad ρ γ = fun θ σ b ↦ θ - (γ * ((S : ℝ) / ((S : ℝ) + 1))) •
      ∑ j : Fin (S + 1), dgsamGrad hS batchGrad σ b ρ θ j := by rfl
@[simp] theorem dgsamStep_apply (hS : 0 < S) (batchGrad : ∀ r, ℬ r → E → E) (ρ γ : ℝ) (θ : E)
    (σ : Equiv.Perm (Fin S)) (b : ∀ r, ℬ r) :
    dgsamStep hS batchGrad ρ γ θ σ b = θ - (γ * ((S : ℝ) / ((S : ℝ) + 1))) •
      ∑ j : Fin (S + 1), dgsamGrad hS batchGrad σ b ρ θ j := by rfl
private lemma norm_dgsamPerturb_term_le (batchGrad : ∀ r, ℬ r → E → E) (σ : Equiv.Perm (Fin S))
    (b : ∀ r, ℬ r) (ρ : ℝ) (θ : E) (k : ℕ) :
    ‖(if hk : k < S then
        ρ • unitStep (batchGrad (σ ⟨k, hk⟩) (b (σ ⟨k, hk⟩)) (dgsamPerturb batchGrad σ b ρ θ k))
      else 0)‖ ≤ |ρ| := by
  split_ifs with hk
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg ρ) (norm_unitStep_le_one _)
  · simp
private lemma norm_dgsamPerturb_sub_le_min_abs (batchGrad : ∀ r, ℬ r → E → E)
    (σ : Equiv.Perm (Fin S)) (b : ∀ r, ℬ r) (ρ : ℝ) (θ : E) (j : ℕ) :
    ‖dgsamPerturb batchGrad σ b ρ θ j - θ‖ ≤ ((Nat.min j S : ℕ) : ℝ) * |ρ| := by
  rw [dgsamPerturb_eq_add_sum, add_sub_cancel_left]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦
    norm_dgsamPerturb_term_le batchGrad σ b ρ θ k).trans_eq (by simp [Finset.sum_const]))
/-- Perturbation norm bound at stage `j`: `‖θ̃_j - θ‖ ≤ min(j, S) * ρ` when `0 ≤ ρ`. -/
theorem norm_dgsamPerturb_sub_le_min (batchGrad : ∀ r, ℬ r → E → E) (σ : Equiv.Perm (Fin S))
    (b : ∀ r, ℬ r) {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : E) (j : ℕ) :
    ‖dgsamPerturb batchGrad σ b ρ θ j - θ‖ ≤ ((Nat.min j S : ℕ) : ℝ) * ρ := by
  simpa [abs_of_nonneg hρ] using norm_dgsamPerturb_sub_le_min_abs batchGrad σ b ρ θ j
/-- Uniform perturbation norm bound across all stages: `‖θ̃_j - θ‖ ≤ S * ρ` when `0 ≤ ρ`. -/
theorem norm_dgsamPerturb_sub_le (batchGrad : ∀ r, ℬ r → E → E) (σ : Equiv.Perm (Fin S))
    (b : ∀ r, ℬ r) {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : E) (j : ℕ) :
    ‖dgsamPerturb batchGrad σ b ρ θ j - θ‖ ≤ (S : ℝ) * ρ := by
  exact (norm_dgsamPerturb_sub_le_min batchGrad σ b hρ θ j).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.min_le_right j S) hρ)
/-- Squared perturbation norm bound `‖θ̃_j - θ‖ ^ 2 ≤ S ^ 2 * ρ ^ 2`, proved via Cauchy–Schwarz
sum-of-squares inequality `norm_sum_sq_le_card_mul_sum_sq`. -/
theorem norm_dgsamPerturb_sub_sq_le (batchGrad : ∀ r, ℬ r → E → E) (σ : Equiv.Perm (Fin S))
    (b : ∀ r, ℬ r) (ρ : ℝ) (θ : E) (j : ℕ) :
    ‖dgsamPerturb batchGrad σ b ρ θ j - θ‖ ^ 2 ≤ (S : ℝ) ^ 2 * ρ ^ 2 := by
  rw [dgsamPerturb_eq_add_sum, add_sub_cancel_left]
  refine (norm_sum_sq_le_card_mul_sum_sq _ _).trans ?_
  let m : ℕ := min j S
  have h1 (k : ℕ) : ‖(if hk : k < S then
      ρ • unitStep (batchGrad (σ ⟨k, hk⟩) (b (σ ⟨k, hk⟩)) (dgsamPerturb batchGrad σ b ρ θ k))
      else 0)‖ ^ 2 ≤ ρ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_dgsamPerturb_term_le batchGrad σ b ρ θ k) 2).trans_eq
      (sq_abs ρ)
  have hsum := (Finset.sum_le_sum (s := Finset.range m) fun k _ ↦ h1 k).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  change ((Finset.range m).card : ℝ) * _ ≤ _; rw [Finset.card_range]
  have hm_sq : (m : ℝ) ^ 2 ≤ (S : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast Nat.min_le_right j S) 2
  refine (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg m)).trans ?_
  rw [← mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right hm_sq (sq_nonneg ρ)
end DGSAMUpdate

/-! ### Strong measurability and moment integrability on general Hilbert spaces -/

section SmoothnessHelpers
variable {S : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ℬ : Fin S → Type*}
private lemma continuous_batchGrad_of_batchLSmooth {batchLoss : ∀ r, ℬ r → E → ℝ}
    {batchGrad : ∀ r, ℬ r → E → E} {L : ℝ} (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (r : Fin S) (b : ℬ r) : Continuous (batchGrad r b) := by
  rw [Metric.continuous_iff]; intro x ε hε
  have hL1 : 0 < |L| + 1 := by positivity
  refine ⟨ε / (|L| + 1), div_pos hε hL1, fun y hy ↦ ?_⟩; rw [dist_eq_norm] at hy ⊢
  have hle : L * ‖y - x‖ ≤ (|L| + 1) * ‖y - x‖ :=
    mul_le_mul_of_nonneg_right ((le_abs_self L).trans (by linarith)) (norm_nonneg _)
  exact ((batchLSmooth_iff.mp hsmooth r b).lipschitz y x).trans_lt
    (hle.trans_lt ((mul_lt_mul_of_pos_left hy hL1).trans_eq (mul_div_cancel₀ ε hL1.ne')))
private lemma norm_dgsamGrad_sub_unperturbed_le (hS : 0 < S) {batchLoss : ∀ r, ℬ r → E → ℝ}
    {batchGrad : ∀ r, ℬ r → E → E} {L : ℝ} (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (σ : Equiv.Perm (Fin S)) (b : ∀ r, ℬ r) (ρ : ℝ) (θ : E) (j : Fin (S + 1)) :
    ‖dgsamGrad hS batchGrad σ b ρ θ j -
        batchGrad (σ (stepDomainIdx hS j)) (b (σ (stepDomainIdx hS j))) θ‖ ≤
      L * ((S : ℝ) * |ρ|) := by
  have hs := batchLSmooth_iff.mp hsmooth (σ (stepDomainIdx hS j)) (b (σ (stepDomainIdx hS j)))
  exact (hs.lipschitz _ θ).trans (mul_le_mul_of_nonneg_left
    ((norm_dgsamPerturb_sub_le_min_abs batchGrad σ b ρ θ j.1).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.min_le_right j.1 S) (abs_nonneg ρ)))
    hs.nonneg)
end SmoothnessHelpers

section MeasurabilityAndIntegrability
private lemma sum_fiber_indicator_eq {α ι β : Type*} [AddCommMonoid β] (s : Finset ι)
    (φ : α → ι) (hmem : ∀ a, φ a ∈ s) (g : ι → α → β) :
    (fun a ↦ g (φ a) a) = ∑ y ∈ s, {a | φ a = y}.indicator (g y) := by
  ext a; rw [Finset.sum_apply, Finset.sum_eq_single (φ a)]
  · exact (Set.indicator_of_mem (rfl : a ∈ {a' | φ a' = φ a}) (g (φ a))).symm
  · exact fun y _ hy ↦ Set.indicator_of_notMem (fun h ↦ hy (Set.mem_ofPred_eq.mp h).symm) (g y)
  · exact fun hnot ↦ False.elim (hnot (hmem a))
private lemma aestronglyMeasurable_comp_caratheodory {α E F : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedAddCommGroup F] {g : α → E → F}
    (hg_meas : ∀ y : E, AEStronglyMeasurable (fun a ↦ g a y) μ)
    (hg_cont : ∀ a : α, Continuous (g a)) {φ : α → E} (hφ : AEStronglyMeasurable φ μ) :
    AEStronglyMeasurable (fun a ↦ g a (φ a)) μ := by
  let ψ : α → E := hφ.mk φ
  have hψ : StronglyMeasurable ψ := hφ.stronglyMeasurable_mk
  let s : ℕ → SimpleFunc α E := hψ.approx
  have hs_meas (n : ℕ) : AEStronglyMeasurable (fun a ↦ g a (s n a)) μ := by
    rw [sum_fiber_indicator_eq (s n).range (s n) (s n).mem_range_self (fun y a ↦ g a y)]
    exact Finset.aestronglyMeasurable_sum (s n).range fun y _ ↦
      (hg_meas y).indicator ((s n).measurableSet_fiber y)
  have htend : ∀ᵐ a ∂μ, Tendsto (fun n ↦ g a (s n a)) atTop (nhds (g a (ψ a))) :=
    Eventually.of_forall fun a ↦ ((hg_cont a).tendsto (ψ a)).comp (hψ.tendsto_approx a)
  exact (aestronglyMeasurable_of_tendsto_ae atTop hs_meas htend).congr
    (hφ.ae_eq_mk.symm.mono fun a ha ↦ congrArg (g a) ha)
private lemma aestronglyMeasurable_unitStep {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : α → E} (hφ : AEStronglyMeasurable φ μ) :
    AEStronglyMeasurable (fun a ↦ unitStep (φ a)) μ :=
  hφ.norm.aemeasurable.inv.aestronglyMeasurable.smul hφ

variable {S : ℕ} {E : Type*} [NormedAddCommGroup E]
  {ℬ : Fin S → Type*} [∀ r, MeasurableSpace (ℬ r)] [MeasurableSpace (Equiv.Perm (Fin S))]
private lemma measurePreserving_stepEval (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] (r : Fin S) :
    MeasurePreserving (fun p : Equiv.Perm (Fin S) × (∀ r', ℬ r') ↦ p.2 r)
      (stepMeasure Q) (Q r) := by
  rw [stepMeasure_def]; exact (measurePreserving_eval Q r).comp measurePreserving_snd

variable [MeasurableSingletonClass (Equiv.Perm (Fin S))]
private lemma aestronglyMeasurable_stepGrad_fixed (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] {batchGrad : ∀ r, ℬ r → E → E}
    (hIntGrad : ∀ r θ', Integrable (fun b ↦ batchGrad r b θ') (Q r)) (idx : Fin S) (y : E) :
    AEStronglyMeasurable (fun p ↦ batchGrad (p.1 idx) (p.2 (p.1 idx)) y) (stepMeasure Q) := by
  rw [sum_fiber_indicator_eq Finset.univ (fun p : Equiv.Perm (Fin S) × (∀ r, ℬ r) ↦ p.1 idx)
    (fun _ ↦ Finset.mem_univ _) (fun r p ↦ batchGrad r (p.2 r) y)]
  refine Finset.aestronglyMeasurable_sum Finset.univ fun r _ ↦ ?_
  have hmeasSet : MeasurableSet {p : Equiv.Perm (Fin S) × (∀ r, ℬ r) | p.1 idx = r} := by
    rw [show {p : Equiv.Perm (Fin S) × (∀ r, ℬ r) | p.1 idx = r} =
        {σ : Equiv.Perm (Fin S) | σ idx = r} ×ˢ Set.univ from by ext ⟨σ, b⟩; simp]
    exact (Set.toFinite _).measurableSet.prod MeasurableSet.univ
  exact ((hIntGrad r y).aestronglyMeasurable.comp_quasiMeasurePreserving
    (measurePreserving_stepEval Q r).quasiMeasurePreserving).indicator hmeasSet
private lemma integrable_stepGrad_unperturbed (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] {batchGrad : ∀ r, ℬ r → E → E}
    (hIntGrad : ∀ r θ', Integrable (fun b ↦ batchGrad r b θ') (Q r)) (idx : Fin S) (θ : E) :
    Integrable (fun p ↦ batchGrad (p.1 idx) (p.2 (p.1 idx)) θ) (stepMeasure Q) := by
  have hdom : Integrable (fun p ↦ ∑ r : Fin S, ‖batchGrad r (p.2 r) θ‖) (stepMeasure Q) :=
    integrable_finsetSum Finset.univ fun r _ ↦
      (measurePreserving_stepEval Q r).integrable_comp_of_integrable (hIntGrad r θ).norm
  refine hdom.mono' (aestronglyMeasurable_stepGrad_fixed Q hIntGrad idx θ)
    (Eventually.of_forall fun p ↦ ?_)
  exact Finset.single_le_sum (f := fun r ↦ ‖batchGrad r (p.2 r) θ‖)
    (fun r _ ↦ norm_nonneg (batchGrad r (p.2 r) θ)) (Finset.mem_univ (p.1 idx))
private lemma integrable_stepGrad_norm_sq_unperturbed (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] {batchGrad : ∀ r, ℬ r → E → E} {θ : E}
    (hIntGrad : ∀ r θ', Integrable (fun b ↦ batchGrad r b θ') (Q r))
    (hIntGradSq : ∀ r : Fin S, Integrable (fun b ↦ ‖batchGrad r b θ‖ ^ 2) (Q r)) (idx : Fin S) :
    Integrable (fun p ↦ ‖batchGrad (p.1 idx) (p.2 (p.1 idx)) θ‖ ^ 2) (stepMeasure Q) := by
  have hdom : Integrable (fun p ↦ ∑ r : Fin S, ‖batchGrad r (p.2 r) θ‖ ^ 2) (stepMeasure Q) :=
    integrable_finsetSum Finset.univ fun r _ ↦
      (measurePreserving_stepEval Q r).integrable_comp_of_integrable (hIntGradSq r)
  have hasm := ((aestronglyMeasurable_stepGrad_fixed Q hIntGrad idx θ).norm.aemeasurable.pow_const
    2).aestronglyMeasurable
  refine hdom.mono' hasm (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact Finset.single_le_sum (f := fun r ↦ ‖batchGrad r (p.2 r) θ‖ ^ 2)
    (fun r _ ↦ sq_nonneg _) (Finset.mem_univ (p.1 idx))

variable [InnerProductSpace ℝ E]
private lemma aestronglyMeasurable_dgsamPerturb_comp {α : Type*} [MeasurableSpace α]
    {ν : Measure α} (Q : ∀ r, Measure (ℬ r)) [∀ r, IsProbabilityMeasure (Q r)]
    {batchLoss : ∀ r, ℬ r → E → ℝ} {batchGrad : ∀ r, ℬ r → E → E} {L : ℝ}
    (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (hIntGrad : ∀ r θ', Integrable (fun b ↦ batchGrad r b θ') (Q r))
    {stepf : α → Equiv.Perm (Fin S) × (∀ r, ℬ r)}
    (hstep : QuasiMeasurePreserving stepf ν (stepMeasure Q))
    {θf : α → E} (hθ : AEStronglyMeasurable θf ν) (ρ : ℝ) (j : ℕ) :
    AEStronglyMeasurable
      (fun a ↦ dgsamPerturb batchGrad (stepf a).1 (stepf a).2 ρ (θf a) j) ν := by
  induction j with
  | zero => simpa using hθ
  | succ j ih =>
    by_cases hj : j < S
    · rw [show (fun a ↦ dgsamPerturb batchGrad (stepf a).1 (stepf a).2 ρ (θf a) (j + 1)) =
          fun a ↦ dgsamPerturb batchGrad (stepf a).1 (stepf a).2 ρ (θf a) j +
            ρ • unitStep (batchGrad ((stepf a).1 ⟨j, hj⟩) ((stepf a).2 ((stepf a).1 ⟨j, hj⟩))
              (dgsamPerturb batchGrad (stepf a).1 (stepf a).2 ρ (θf a) j)) from by
        ext a; exact dgsamPerturb_succ_of_lt batchGrad (stepf a).1 (stepf a).2 ρ (θf a) hj]
      have hg := aestronglyMeasurable_comp_caratheodory
        (fun y ↦ (aestronglyMeasurable_stepGrad_fixed Q hIntGrad ⟨j, hj⟩
          y).comp_quasiMeasurePreserving hstep)
        (fun _ ↦ continuous_batchGrad_of_batchLSmooth hsmooth _ _) ih
      exact ih.add ((aestronglyMeasurable_unitStep hg).const_smul ρ)
    · rw [show (fun a ↦ dgsamPerturb batchGrad (stepf a).1 (stepf a).2 ρ (θf a) (j + 1)) =
          fun a ↦ dgsamPerturb batchGrad (stepf a).1 (stepf a).2 ρ (θf a) j from by
        ext a; exact dgsamPerturb_succ_of_ge batchGrad (stepf a).1 (stepf a).2 ρ (θf a)
          (not_lt.mp hj)]
      exact ih
private lemma aestronglyMeasurable_dgsamGrad_comp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (hS : 0 < S) (Q : ∀ r, Measure (ℬ r)) [∀ r, IsProbabilityMeasure (Q r)]
    {batchLoss : ∀ r, ℬ r → E → ℝ} {batchGrad : ∀ r, ℬ r → E → E} {L : ℝ}
    (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (hIntGrad : ∀ r θ', Integrable (fun b ↦ batchGrad r b θ') (Q r))
    {stepf : α → Equiv.Perm (Fin S) × (∀ r, ℬ r)}
    (hstep : QuasiMeasurePreserving stepf ν (stepMeasure Q))
    {θf : α → E} (hθ : AEStronglyMeasurable θf ν) (ρ : ℝ) (j : Fin (S + 1)) :
    AEStronglyMeasurable (fun a ↦ dgsamGrad hS batchGrad (stepf a).1 (stepf a).2 ρ (θf a) j) ν :=
  aestronglyMeasurable_comp_caratheodory
    (fun y ↦ (aestronglyMeasurable_stepGrad_fixed Q hIntGrad (stepDomainIdx hS j)
      y).comp_quasiMeasurePreserving hstep)
    (fun _ ↦ continuous_batchGrad_of_batchLSmooth hsmooth _ _)
    (aestronglyMeasurable_dgsamPerturb_comp Q hsmooth hIntGrad hstep hθ ρ j.1)
/-- Strong measurability of `dgsamStep` composed with any quasi-measure-preserving step projection
and strongly measurable parameter map. -/
theorem aestronglyMeasurable_dgsamStep_comp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (hS : 0 < S) (Q : ∀ r, Measure (ℬ r)) [∀ r, IsProbabilityMeasure (Q r)]
    {batchLoss : ∀ r, ℬ r → E → ℝ} {batchGrad : ∀ r, ℬ r → E → E} {L : ℝ}
    (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (hIntGrad : ∀ r θ', Integrable (fun b ↦ batchGrad r b θ') (Q r))
    {stepf : α → Equiv.Perm (Fin S) × (∀ r, ℬ r)}
    (hstep : QuasiMeasurePreserving stepf ν (stepMeasure Q))
    {θf : α → E} (hθ : AEStronglyMeasurable θf ν) (ρ γ : ℝ) :
    AEStronglyMeasurable
      (fun a ↦ dgsamStep hS batchGrad ρ γ (θf a) (stepf a).1 (stepf a).2) ν := by
  have hsum := Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
    aestronglyMeasurable_dgsamGrad_comp hS Q hsmooth hIntGrad hstep hθ ρ j
  exact hθ.sub (hsum.const_smul (γ * ((S : ℝ) / ((S : ℝ) + 1))))
/-- Strong measurability of `dgsamStep` on the product space `(stepMeasure Q).prod μ`. -/
theorem aestronglyMeasurable_dgsamStep_prod {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hS : 0 < S) (Q : ∀ r, Measure (ℬ r)) [∀ r, IsProbabilityMeasure (Q r)]
    {batchLoss : ∀ r, ℬ r → E → ℝ} {batchGrad : ∀ r, ℬ r → E → E} {L : ℝ}
    (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (hIntGrad : ∀ r θ', Integrable (fun b ↦ batchGrad r b θ') (Q r))
    {θf : α → E} (hθ : AEStronglyMeasurable θf μ) (ρ γ : ℝ) :
    AEStronglyMeasurable
      (fun q : (Equiv.Perm (Fin S) × (∀ r, ℬ r)) × α ↦
        dgsamStep hS batchGrad ρ γ (θf q.2) q.1.1 q.1.2) ((stepMeasure Q).prod μ) := by
  exact aestronglyMeasurable_dgsamStep_comp hS Q hsmooth hIntGrad
    Measure.quasiMeasurePreserving_fst
    (hθ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd) ρ γ
/-- Strong measurability of `dgsamPerturb` at a fixed parameter `θ` under `stepMeasure Q`. -/
theorem aestronglyMeasurable_dgsamPerturb (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] {batchLoss : ∀ r, ℬ r → E → ℝ}
    {batchGrad : ∀ r, ℬ r → E → E} {L : ℝ} (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (hIntGrad : ∀ r θ', Integrable (fun b ↦ batchGrad r b θ') (Q r)) (ρ : ℝ) (θ : E) (j : ℕ) :
    AEStronglyMeasurable (fun p ↦ dgsamPerturb batchGrad p.1 p.2 ρ θ j) (stepMeasure Q) := by
  exact aestronglyMeasurable_dgsamPerturb_comp Q hsmooth hIntGrad
    (QuasiMeasurePreserving.id (stepMeasure Q)) aestronglyMeasurable_const ρ j
/-- Strong measurability of `dgsamGrad` at a fixed parameter `θ` under `stepMeasure Q`. -/
theorem aestronglyMeasurable_dgsamGrad (hS : 0 < S) (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] {batchLoss : ∀ r, ℬ r → E → ℝ}
    {batchGrad : ∀ r, ℬ r → E → E} {L : ℝ} (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (hIntGrad : ∀ r θ', Integrable (fun b ↦ batchGrad r b θ') (Q r)) (ρ : ℝ) (θ : E)
    (j : Fin (S + 1)) :
    AEStronglyMeasurable (fun p ↦ dgsamGrad hS batchGrad p.1 p.2 ρ θ j) (stepMeasure Q) := by
  exact aestronglyMeasurable_dgsamGrad_comp hS Q hsmooth hIntGrad
    (QuasiMeasurePreserving.id (stepMeasure Q)) aestronglyMeasurable_const ρ j
/-- Integrability of `dgsamGrad` under `stepMeasure Q` from `BatchLSmooth` and per-domain
gradient integrability. -/
theorem integrable_dgsamGrad (hS : 0 < S) (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] {batchLoss : ∀ r, ℬ r → E → ℝ}
    {batchGrad : ∀ r, ℬ r → E → E} {L : ℝ} (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (hIntGrad : ∀ r θ', Integrable (fun b ↦ batchGrad r b θ') (Q r)) (ρ : ℝ) (θ : E)
    (j : Fin (S + 1)) :
    Integrable (fun p ↦ dgsamGrad hS batchGrad p.1 p.2 ρ θ j) (stepMeasure Q) := by
  let idx := stepDomainIdx hS j
  have hdom : Integrable (fun p ↦ L * ((S : ℝ) * |ρ|) + ‖batchGrad (p.1 idx) (p.2 (p.1 idx)) θ‖)
      (stepMeasure Q) :=
    (integrable_const _).add (integrable_stepGrad_unperturbed Q hIntGrad idx θ).norm
  refine hdom.mono' (aestronglyMeasurable_dgsamGrad hS Q hsmooth hIntGrad ρ θ j)
    (Eventually.of_forall fun p ↦ ?_)
  have hsub := norm_dgsamGrad_sub_unperturbed_le hS hsmooth p.1 p.2 ρ θ j
  have htri := norm_le_norm_sub_add (dgsamGrad hS batchGrad p.1 p.2 ρ θ j)
    (batchGrad (p.1 idx) (p.2 (p.1 idx)) θ)
  linarith
/-- Second-moment integrability `Integrable (fun p ↦ ‖dgsamGrad ...‖ ^ 2) (stepMeasure Q)` from
`BatchLSmooth`, first-moment integrability, and per-domain second-moment integrability at `θ`. -/
theorem integrable_dgsamGrad_norm_sq (hS : 0 < S) (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] {batchLoss : ∀ r, ℬ r → E → ℝ}
    {batchGrad : ∀ r, ℬ r → E → E} {L : ℝ} (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (hIntGrad : ∀ r θ', Integrable (fun b ↦ batchGrad r b θ') (Q r)) {θ : E}
    (hIntGradSq : ∀ r : Fin S, Integrable (fun b ↦ ‖batchGrad r b θ‖ ^ 2) (Q r))
    (ρ : ℝ) (j : Fin (S + 1)) :
    Integrable (fun p ↦ ‖dgsamGrad hS batchGrad p.1 p.2 ρ θ j‖ ^ 2) (stepMeasure Q) := by
  let idx := stepDomainIdx hS j
  have hdom : Integrable
      (fun p ↦ 2 * (L * ((S : ℝ) * |ρ|)) ^ 2 + 2 * ‖batchGrad (p.1 idx) (p.2 (p.1 idx)) θ‖ ^ 2)
      (stepMeasure Q) := (integrable_const _).add
    ((integrable_stepGrad_norm_sq_unperturbed Q hIntGrad hIntGradSq idx).const_mul 2)
  have hasm :=
    ((aestronglyMeasurable_dgsamGrad hS Q hsmooth hIntGrad ρ θ j).norm.aemeasurable.pow_const
      2).aestronglyMeasurable
  refine hdom.mono' hasm (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  let g := dgsamGrad hS batchGrad p.1 p.2 ρ θ j; let g0 := batchGrad (p.1 idx) (p.2 (p.1 idx)) θ
  have hyoung : ‖g‖ ^ 2 ≤ 2 * ‖g - g0‖ ^ 2 + 2 * ‖g0‖ ^ 2 := by
    simpa [sub_add_cancel] using norm_add_sq_le_two_mul_sq_add (g - g0) g0
  have hsub_sq : ‖g - g0‖ ^ 2 ≤ (L * ((S : ℝ) * |ρ|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_dgsamGrad_sub_unperturbed_le hS hsmooth p.1 p.2 ρ θ j) 2
  linarith
end MeasurabilityAndIntegrability

/-! ### Perturbed gradient drift bounds and recursion lemma (`lem:1`, `lem:2`, `lem:delta-N`) -/

section DriftBounds
variable {S : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ℬ : Fin S → Type*} [∀ r, MeasurableSpace (ℬ r)]
  [MeasurableSpace (Equiv.Perm (Fin S))] [MeasurableSingletonClass (Equiv.Perm (Fin S))]
private lemma nonempty_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : Nonempty α := by
  by_contra h; have h1 : μ Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h), measure_empty] at h1
  exact zero_ne_one h1
/-- Second-moment upper bound on the stage-`j` DGSAM gradient:
`∫ ‖g_j‖ ^ 2 ∂(stepMeasure Q) ≤ 2 * S ^ 2 * L ^ 2 * ρ ^ 2 + 2 * ∫ ‖g^Q(θ)‖ ^ 2`. -/
theorem lemma_dgsam_grad_sq_bound (hS : 0 < S) (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] {batchLoss : ∀ r, ℬ r → E → ℝ}
    {batchGrad : ∀ r, ℬ r → E → E} {L : ℝ} (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (hIntGrad : ∀ r θ', Integrable (fun b ↦ batchGrad r b θ') (Q r)) {θ : E}
    (hIntGradSq : ∀ r : Fin S, Integrable (fun b ↦ ‖batchGrad r b θ‖ ^ 2) (Q r))
    (ρ : ℝ) (j : Fin (S + 1)) :
    ∫ p, ‖dgsamGrad hS batchGrad p.1 p.2 ρ θ j‖ ^ 2 ∂(stepMeasure Q) ≤
      2 * (S : ℝ) ^ 2 * L ^ 2 * ρ ^ 2 +
        2 * ∫ z, ‖batchGrad z.1 z.2 θ‖ ^ 2 ∂(subsamplingMeasure Q) := by
  let idx := stepDomainIdx hS j
  have hIntL := integrable_dgsamGrad_norm_sq hS Q hsmooth hIntGrad hIntGradSq ρ j
  have hInt0 := integrable_stepGrad_norm_sq_unperturbed Q hIntGrad hIntGradSq idx
  have hIntR : Integrable
      (fun p ↦ 2 * (S : ℝ) ^ 2 * L ^ 2 * ρ ^ 2 + 2 * ‖batchGrad (p.1 idx) (p.2 (p.1 idx)) θ‖ ^ 2)
      (stepMeasure Q) := (integrable_const _).add (hInt0.const_mul 2)
  have hpt (p : Equiv.Perm (Fin S) × (∀ r, ℬ r)) :
      ‖dgsamGrad hS batchGrad p.1 p.2 ρ θ j‖ ^ 2 ≤
        2 * (S : ℝ) ^ 2 * L ^ 2 * ρ ^ 2 + 2 * ‖batchGrad (p.1 idx) (p.2 (p.1 idx)) θ‖ ^ 2 := by
    let r := p.1 idx; let g := dgsamGrad hS batchGrad p.1 p.2 ρ θ j
    let g0 := batchGrad r (p.2 r) θ
    have hyoung : ‖g‖ ^ 2 ≤ 2 * ‖g - g0‖ ^ 2 + 2 * ‖g0‖ ^ 2 := by
      simpa [sub_add_cancel] using norm_add_sq_le_two_mul_sq_add (g - g0) g0
    have hlip : ‖g - g0‖ ≤ L * ‖dgsamPerturb batchGrad p.1 p.2 ρ θ j.1 - θ‖ :=
      (batchLSmooth_iff.mp hsmooth r (p.2 r)).lipschitz _ θ
    have hlip_sq : ‖g - g0‖ ^ 2 ≤ L ^ 2 * ((S : ℝ) ^ 2 * ρ ^ 2) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans ?_; rw [mul_pow]
      exact mul_le_mul_of_nonneg_left
        (norm_dgsamPerturb_sub_sq_le batchGrad p.1 p.2 ρ θ j.1) (sq_nonneg L)
    linarith
  refine (integral_mono hIntL hIntR hpt).trans_eq ?_
  rw [integral_add (integrable_const _) (hInt0.const_mul 2), integral_const, probReal_univ,
    one_smul, integral_const_mul,
    (integral_stepSample_coord_eq_subsampling Q idx
      (F := fun z ↦ ‖batchGrad z.1 z.2 θ‖ ^ 2) hIntGradSq).1]
/-- Expected inner-product lower bound between the stage-`j` DGSAM gradient and the total source
gradient `totalDomGrad Q batchGrad θ` for `0 ≤ ρ`:
`-(S * L * ρ) + (1 - S * L * ρ / 4) * ‖∇ L_s(θ)‖ ^ 2 ≤ ∫ ⟪g_j, ∇ L_s(θ)⟫`. -/
theorem lemma_dgsam_grad_inner_lower [CompleteSpace E] (hS : 0 < S) (Q : ∀ r, Measure (ℬ r))
    [∀ r, IsProbabilityMeasure (Q r)] {batchLoss : ∀ r, ℬ r → E → ℝ}
    {batchGrad : ∀ r, ℬ r → E → E} {L ρ : ℝ} (hsmooth : BatchLSmooth batchLoss batchGrad L)
    (hρ : 0 ≤ ρ) (hIntGrad : ∀ r θ', Integrable (fun b ↦ batchGrad r b θ') (Q r))
    (θ : E) (j : Fin (S + 1)) :
    -(S : ℝ) * L * ρ + (1 - (S : ℝ) * L * ρ / 4) * ‖totalDomGrad Q batchGrad θ‖ ^ 2 ≤
      ∫ p, ⟪dgsamGrad hS batchGrad p.1 p.2 ρ θ j, totalDomGrad Q batchGrad θ⟫
        ∂(stepMeasure Q) := by
  let idx := stepDomainIdx hS j; let G := totalDomGrad Q batchGrad θ
  have hneg : -(S : ℝ) * L * ρ = -((S : ℝ) * L * ρ) := by ring
  have hIntG := integrable_dgsamGrad hS Q hsmooth hIntGrad ρ θ j
  have hInt0 := integrable_stepGrad_unperturbed Q hIntGrad idx θ
  have hIntInner0 : Integrable (fun p ↦ ⟪batchGrad (p.1 idx) (p.2 (p.1 idx)) θ, G⟫)
      (stepMeasure Q) := by
    simpa [innerSL_apply_apply ℝ, real_inner_comm] using (innerSL ℝ G).integrable_comp hInt0
  have hIntDiff : Integrable
      (fun p ↦ ⟪dgsamGrad hS batchGrad p.1 p.2 ρ θ j - batchGrad (p.1 idx) (p.2 (p.1 idx)) θ, G⟫)
      (stepMeasure Q) := by
    simpa [innerSL_apply_apply ℝ, real_inner_comm] using
      (innerSL ℝ G).integrable_comp (hIntG.sub hInt0)
  have hunb : ∫ p, ⟪batchGrad (p.1 idx) (p.2 (p.1 idx)) θ, G⟫ ∂(stepMeasure Q) = ‖G‖ ^ 2 := by
    have hcomm : ∫ p, ⟪batchGrad (p.1 idx) (p.2 (p.1 idx)) θ, G⟫ ∂(stepMeasure Q) =
        ⟪∫ p, batchGrad (p.1 idx) (p.2 (p.1 idx)) θ ∂(stepMeasure Q), G⟫ := by
      simpa [innerSL_apply_apply ℝ, real_inner_comm] using (innerSL ℝ G).integral_comp_comm hInt0
    rw [hcomm, (subsampling_unbiased Q batchGrad θ idx (fun r ↦ hIntGrad r θ)).1,
      real_inner_self_eq_norm_sq]
  have hsplit : ∫ p, ⟪dgsamGrad hS batchGrad p.1 p.2 ρ θ j, G⟫ ∂(stepMeasure Q) =
      ∫ p, ⟪dgsamGrad hS batchGrad p.1 p.2 ρ θ j -
        batchGrad (p.1 idx) (p.2 (p.1 idx)) θ, G⟫ ∂(stepMeasure Q) + ‖G‖ ^ 2 := by
    rw [← hunb, ← integral_add hIntDiff hIntInner0]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [inner_sub_left, sub_add_cancel]
  obtain ⟨b₀⟩ := nonempty_of_prob (Q ⟨0, hS⟩)
  have hSLρ : 0 ≤ (S : ℝ) * L * ρ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg S) (batchLSmooth_iff.mp hsmooth ⟨0, hS⟩ b₀).nonneg) hρ
  rcases eq_or_lt_of_le hSLρ with hzero | hpos
  · have hzero' : (S : ℝ) * L * ρ = 0 := hzero.symm
    have hpt0 (p : Equiv.Perm (Fin S) × (∀ r, ℬ r)) :
        dgsamGrad hS batchGrad p.1 p.2 ρ θ j - batchGrad (p.1 idx) (p.2 (p.1 idx)) θ = 0 := by
      rw [← norm_le_zero_iff]
      have h1 := norm_dgsamGrad_sub_unperturbed_le hS hsmooth p.1 p.2 ρ θ j
      rw [abs_of_nonneg hρ] at h1; linarith
    have hint0 : ∫ p, ⟪dgsamGrad hS batchGrad p.1 p.2 ρ θ j -
        batchGrad (p.1 idx) (p.2 (p.1 idx)) θ, G⟫ ∂(stepMeasure Q) = 0 := by
      simp only [hpt0, inner_zero_left, integral_zero]
    change -(S : ℝ) * L * ρ + (1 - (S : ℝ) * L * ρ / 4) * ‖G‖ ^ 2 ≤
      ∫ p, ⟪dgsamGrad hS batchGrad p.1 p.2 ρ θ j, G⟫ ∂(stepMeasure Q)
    rw [hsplit, hint0, hneg, hzero']; norm_num
  · let β : ℝ := (S : ℝ) * L * ρ / 2
    have hpt (p : Equiv.Perm (Fin S) × (∀ r, ℬ r)) :
        -((S : ℝ) * L * ρ) - ((S : ℝ) * L * ρ / 4) * ‖G‖ ^ 2 ≤
          ⟪dgsamGrad hS batchGrad p.1 p.2 ρ θ j - batchGrad (p.1 idx) (p.2 (p.1 idx)) θ, G⟫ := by
      let Δ := dgsamGrad hS batchGrad p.1 p.2 ρ θ j - batchGrad (p.1 idx) (p.2 (p.1 idx)) θ
      have hΔ : ‖Δ‖ ≤ (S : ℝ) * L * ρ := by
        have h1 := norm_dgsamGrad_sub_unperturbed_le hS hsmooth p.1 p.2 ρ θ j
        rw [abs_of_nonneg hρ] at h1; linarith
      have hy := (neg_le_abs _).trans (abs_real_inner_le_young Δ G (half_pos hpos))
      have hmul : (2 * β)⁻¹ * ‖Δ‖ ^ 2 ≤ (S : ℝ) * L * ρ := by
        refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΔ 2)
          (inv_nonneg.mpr (by dsimp [β]; positivity))).trans_eq ?_
        dsimp [β]; field_simp [hpos.ne']
      rw [show β / 2 = (S : ℝ) * L * ρ / 4 by dsimp [β]; ring] at hy
      change -((S : ℝ) * L * ρ) - ((S : ℝ) * L * ρ / 4) * ‖G‖ ^ 2 ≤ ⟪Δ, G⟫; linarith
    have hint_lb : -((S : ℝ) * L * ρ) - ((S : ℝ) * L * ρ / 4) * ‖G‖ ^ 2 ≤
        ∫ p, ⟪dgsamGrad hS batchGrad p.1 p.2 ρ θ j -
          batchGrad (p.1 idx) (p.2 (p.1 idx)) θ, G⟫ ∂(stepMeasure Q) :=
      (le_of_eq (by rw [integral_const, probReal_univ, one_smul])).trans
        (integral_mono (integrable_const _) hIntDiff hpt)
    change -(S : ℝ) * L * ρ + (1 - (S : ℝ) * L * ρ / 4) * ‖G‖ ^ 2 ≤
      ∫ p, ⟪dgsamGrad hS batchGrad p.1 p.2 ρ θ j, G⟫ ∂(stepMeasure Q)
    rw [hneg, hsplit]; linarith
end DriftBounds

section RecursionBound
/-- Weighted telescoping minimum bound: if `1 ≤ g`, `0 ≤ δ t`, and
`r t ≤ g * δ t - δ (t + 1) + N` for all `t < T` (`0 < T`), then
`min_{t < T} r t ≤ (g ^ T / T) * δ 0 + N`. -/
theorem lemma_rec_min_bound {r δ : ℕ → ℝ} {g N : ℝ} {T : ℕ} (hT : 0 < T) (hg : 1 ≤ g)
    (hδ : ∀ t, 0 ≤ δ t) (hrec : ∀ t < T, r t ≤ g * δ t - δ (t + 1) + N) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne') r ≤
      (g ^ T / (T : ℝ)) * δ 0 + N := by
  let m : ℝ := (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne') r
  let W : ℝ := ∑ t ∈ Finset.range T, g ^ (T - 1 - t)
  have hg0 : 0 ≤ g := zero_le_one.trans hg
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hTW : (T : ℝ) ≤ W := by
    rw [show (T : ℝ) = ∑ _t ∈ Finset.range T, (1 : ℝ) by simp]
    exact Finset.sum_le_sum fun t _ ↦ one_le_pow₀ hg
  have hWpos : 0 < W := hTpos.trans_le hTW
  have hsum_le : (m - N) * W ≤ g ^ T * δ 0 := by
    have hstep (t : ℕ) (ht : t ∈ Finset.range T) :
        g ^ (T - 1 - t) * (m - N) ≤ g ^ (T - t) * δ t - g ^ (T - (t + 1)) * δ (t + 1) := by
      have ht_lt : t < T := Finset.mem_range.mp ht
      have hle : m - N ≤ g * δ t - δ (t + 1) := by linarith [Finset.inf'_le r ht, hrec t ht_lt]
      have hmul := mul_le_mul_of_nonneg_left hle (pow_nonneg hg0 (T - 1 - t))
      have hexp1 : T - 1 - t = T - (t + 1) := by omega
      have hpow : g ^ (T - t) = g ^ (T - 1 - t) * g := by
        rw [hexp1, show T - t = T - (t + 1) + 1 by omega, pow_succ]
      exact hmul.trans_eq (by rw [mul_sub, ← mul_assoc, ← hpow, hexp1])
    have hsum := Finset.sum_le_sum hstep
    rw [← Finset.sum_mul, mul_comm W (m - N)] at hsum
    have htele := Finset.sum_range_sub' (fun k ↦ g ^ (T - k) * δ k) T
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, one_mul] at htele; linarith [hδ T]
  have hdivW : m - N ≤ (g ^ T * δ 0) / W := (le_div_iff₀ hWpos).mpr hsum_le
  have hdivT : (g ^ T * δ 0) / W ≤ (g ^ T / (T : ℝ)) * δ 0 := by
    rw [← mul_div_right_comm]
    exact div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hg0 T) (hδ 0)) hTpos hTW
  change m ≤ (g ^ T / (T : ℝ)) * δ 0 + N; linarith
/-- Existential form of `lemma_rec_min_bound`: there exists an iterate `t < T` achieving
`r t ≤ (g ^ T / T) * δ 0 + N`. -/
theorem exists_lt_le_of_rec_bound {r δ : ℕ → ℝ} {g N : ℝ} {T : ℕ} (hT : 0 < T) (hg : 1 ≤ g)
    (hδ : ∀ t, 0 ≤ δ t) (hrec : ∀ t < T, r t ≤ g * δ t - δ (t + 1) + N) :
    ∃ t < T, r t ≤ (g ^ T / (T : ℝ)) * δ 0 + N := by
  obtain ⟨t, ht, hmin⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_range_iff.mpr hT.ne') r
  exact ⟨t, Finset.mem_range.mp ht, hmin ▸ lemma_rec_min_bound hT hg hδ hrec⟩
end RecursionBound

/-! ### Hessian spectral Taylor expansion of DGSAM perturbations (`Eq:approximated_perturb`) -/

section SpectralApproximation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
/-- Orthonormal eigendecomposition of a symmetric linear operator `H : E →ₗ[ℝ] E`:
`H w = ∑ n, (λ_n * ⟪v_n, w⟫) • v_n`. -/
theorem symmetric_spectral_expansion {d : ℕ} {H : E →ₗ[ℝ] E} (hH : H.IsSymmetric)
    (hn : Module.finrank ℝ E = d) (w : E) :
    H w = ∑ n : Fin d,
      (hH.eigenvalues hn n * ⟪(hH.eigenvectorBasis hn n : E), w⟫) •
        (hH.eigenvectorBasis hn n : E) := by
  let b := hH.eigenvectorBasis hn; conv_lhs => rw [← b.sum_repr (H w)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hH.eigenvectorBasis_apply_self_apply hn w n, b.repr_apply_apply w n]; simp [b]
/-- Because `hH.eigenvectorBasis hn` has unit-norm vectors, the directional alignment
`⟪v_n, unitStep g⟫` equals the cosine-similarity quotient `⟪v_n, g⟫ / (‖v_n‖ * ‖g‖)`. -/
theorem inner_eigenvectorBasis_unitStep {d : ℕ} {H : E →ₗ[ℝ] E} (hH : H.IsSymmetric)
    (hn : Module.finrank ℝ E = d) (n : Fin d) (g : E) :
    ⟪(hH.eigenvectorBasis hn n : E), unitStep g⟫ =
      ⟪(hH.eigenvectorBasis hn n : E), g⟫ / (‖(hH.eigenvectorBasis hn n : E)‖ * ‖g‖) := by
  rw [(hH.eigenvectorBasis hn).orthonormal.1 n, one_mul, unitStep_apply, inner_smul_right,
    div_eq_inv_mul]
/-- First-order asymptotic Hessian spectral expansion of a gradient evaluated at a sum of `m`
normalized ascent steps of radius `ρ` (`=o[nhds 0] ρ`). -/
theorem dgsam_hessian_spectral_approx_isLittleO {d m : ℕ} {grad : E → E} {H : E →ₗ[ℝ] E}
    {θ₀ : E} (hH : H.IsSymmetric) (hn : Module.finrank ℝ E = d)
    (hderiv : HasFDerivAt grad H.toContinuousLinearMap θ₀) (dirs : Fin m → E) :
    (fun ρ : ℝ ↦ grad (θ₀ + ∑ k : Fin m, ρ • unitStep (dirs k)) -
      (grad θ₀ + ρ • ∑ n : Fin d,
        (hH.eigenvalues hn n * ∑ k : Fin m, ⟪(hH.eigenvectorBasis hn n : E), unitStep (dirs k)⟫) •
          (hH.eigenvectorBasis hn n : E))) =o[nhds 0] (fun ρ : ℝ ↦ ρ) := by
  let u : E := ∑ k : Fin m, unitStep (dirs k)
  have hcurve : HasDerivAt (fun ρ : ℝ ↦ θ₀ + ρ • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add θ₀
  have hcomp : HasDerivAt (fun ρ : ℝ ↦ grad (θ₀ + ρ • u)) (H u) 0 := by
    have hderiv0 : HasFDerivAt grad H.toContinuousLinearMap (θ₀ + (0 : ℝ) • u) := by
      simpa using hderiv
    exact hderiv0.comp_hasDerivAt 0 hcurve
  have ho := hasDerivAt_iff_isLittleO_nhds_zero.mp hcomp
  have hspec : H u = ∑ n : Fin d,
      (hH.eigenvalues hn n * ∑ k : Fin m, ⟪(hH.eigenvectorBasis hn n : E), unitStep (dirs k)⟫) •
        (hH.eigenvectorBasis hn n : E) := by
    rw [symmetric_spectral_expansion hH hn u]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [inner_sum]
  refine ho.congr' (Eventually.of_forall fun ρ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [zero_add, zero_smul, add_zero, hspec, sub_sub]; congr 2; rw [Finset.smul_sum]
/-- Quantitative `O(ρ ^ 2)` Hessian spectral Taylor bound for `ρ`-dependent ascent directions
under an `M_H`-Lipschitz Jacobian `H_map`: error at most `M_H * m ^ 2 * ρ ^ 2`. -/
theorem dgsam_hessian_spectral_approx_bound {d m : ℕ} {grad : E → E}
    {H_map : E → (E →L[ℝ] E)} {H : E →ₗ[ℝ] E} {θ₀ : E} {M_H : ℝ}
    (hH : H.IsSymmetric) (hn : Module.finrank ℝ E = d) (hM : 0 ≤ M_H)
    (hderiv : ∀ θ : E, HasFDerivAt grad (H_map θ) θ)
    (hlip : ∀ θ θ' : E, ‖H_map θ - H_map θ'‖ ≤ M_H * ‖θ - θ'‖)
    (hH0 : H_map θ₀ = H.toContinuousLinearMap) (dirs : ℝ → Fin m → E) (ρ : ℝ) :
    ‖grad (θ₀ + ∑ k : Fin m, ρ • unitStep (dirs ρ k)) -
        (grad θ₀ + ρ • ∑ n : Fin d,
          (hH.eigenvalues hn n *
            ∑ k : Fin m, ⟪(hH.eigenvectorBasis hn n : E), unitStep (dirs ρ k)⟫) •
            (hH.eigenvectorBasis hn n : E))‖ ≤ M_H * (m : ℝ) ^ 2 * ρ ^ 2 := by
  let u : E := ∑ k : Fin m, unitStep (dirs ρ k); let w : E := ρ • u
  have hu_norm : ‖u‖ ≤ (m : ℝ) := (norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun k _ ↦ norm_unitStep_le_one (dirs ρ k)).trans_eq (by simp))
  have hw_norm : ‖w‖ ≤ (m : ℝ) * |ρ| := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hu_norm (abs_nonneg ρ)
  let s : Set E := Metric.closedBall θ₀ ‖w‖
  have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := grad) (f' := H_map) (φ := H_map θ₀) (s := s) (x := θ₀) (y := θ₀ + w) (C := M_H * ‖w‖)
    (fun x _ ↦ (hderiv x).hasFDerivWithinAt)
    (fun x hx ↦ (hlip x θ₀).trans
      (mul_le_mul_of_nonneg_left (dist_eq_norm x θ₀ ▸ Metric.mem_closedBall.mp hx) hM))
    (convex_closedBall θ₀ ‖w‖) (Metric.mem_closedBall_self (norm_nonneg w)) (by simp [s])
  have hHw : H_map θ₀ (θ₀ + w - θ₀) = ρ • ∑ n : Fin d,
      (hH.eigenvalues hn n * ∑ k : Fin m, ⟪(hH.eigenvectorBasis hn n : E), unitStep (dirs ρ k)⟫) •
        (hH.eigenvectorBasis hn n : E) := by
    rw [add_sub_cancel_left, hH0]; change H (ρ • u) = _
    rw [map_smul, symmetric_spectral_expansion hH hn u]
    congr 1; exact Finset.sum_congr rfl fun n _ ↦ by rw [inner_sum]
  rw [← Finset.smul_sum, ← sub_sub, ← hHw]; refine hmv.trans ?_
  rw [add_sub_cancel_left, mul_assoc, ← sq]
  have hw_sq : ‖w‖ ^ 2 ≤ (m : ℝ) ^ 2 * ρ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg w) hw_norm 2).trans_eq (by rw [mul_pow, sq_abs])
  exact (mul_le_mul_of_nonneg_left hw_sq hM).trans_eq (mul_assoc _ _ _).symm
/-- Direct specialization of `dgsam_hessian_spectral_approx_bound` to the `j`-th DGSAM stage
gradient `dgsamGrad` around `θ₀` up to error `M_H * j ^ 2 * ρ ^ 2`. -/
theorem dgsamGrad_hessian_spectral_approx_bound {S d : ℕ} (hS : 0 < S) {ℬ : Fin S → Type*}
    (batchGrad : ∀ r, ℬ r → E → E) (σ : Equiv.Perm (Fin S)) (b : ∀ r, ℬ r)
    (j : Fin (S + 1)) {H_map : E → (E →L[ℝ] E)} {H : E →ₗ[ℝ] E} {θ₀ : E} {M_H : ℝ}
    (hH : H.IsSymmetric) (hn : Module.finrank ℝ E = d) (hM : 0 ≤ M_H)
    (hderiv : ∀ θ : E,
      HasFDerivAt (batchGrad (σ (stepDomainIdx hS j)) (b (σ (stepDomainIdx hS j)))) (H_map θ) θ)
    (hlip : ∀ θ θ' : E, ‖H_map θ - H_map θ'‖ ≤ M_H * ‖θ - θ'‖)
    (hH0 : H_map θ₀ = H.toContinuousLinearMap) (ρ : ℝ) :
    ‖dgsamGrad hS batchGrad σ b ρ θ₀ j -
        (batchGrad (σ (stepDomainIdx hS j)) (b (σ (stepDomainIdx hS j))) θ₀ +
          ρ • ∑ n : Fin d,
            (hH.eigenvalues hn n * ∑ k : Fin j.1,
              ⟪(hH.eigenvectorBasis hn n : E),
                unitStep (dgsamGrad hS batchGrad σ b ρ θ₀ ⟨k.1, k.2.trans j.2⟩)⟫) •
              (hH.eigenvectorBasis hn n : E))‖ ≤ M_H * (j.1 : ℝ) ^ 2 * ρ ^ 2 := by
  have hj : j.1 ≤ S := Nat.lt_succ_iff.mp j.2
  rw [dgsamGrad_apply, dgsamPerturb_eq_add_sum_dgsamGrad hS batchGrad σ b ρ θ₀ hj]
  exact dgsam_hessian_spectral_approx_bound hH hn hM hderiv hlip hH0
    (fun ρ' (k : Fin j.1) ↦ dgsamGrad hS batchGrad σ b ρ' θ₀ ⟨k.1, k.2.trans j.2⟩) ρ
end SpectralApproximation

/-! ### Per-iteration gradient computation cost (`app:cost_comparison_with_figure`) -/

section ComputationalCost
/-- Per-iteration gradient cost `((S : ℝ) + 1) * c` of DGSAM across `S` domains at cost `c`. -/
def dgsamGradCost (S : ℕ) (c : ℝ) : ℝ := ((S : ℝ) + 1) * c
/-- Defining equation for `dgsamGradCost`. -/
theorem dgsamGradCost_def (S : ℕ) (c : ℝ) : dgsamGradCost S c = ((S : ℝ) + 1) * c := by rfl
@[simp] theorem dgsamGradCost_apply (S : ℕ) (c : ℝ) :
    dgsamGradCost S c = ((S : ℝ) + 1) * c := by rfl
/-- Per-iteration gradient cost `(2 * (S : ℝ)) * c` of standard per-domain SAM on `S` domains. -/
def samPerDomainGradCost (S : ℕ) (c : ℝ) : ℝ := (2 * (S : ℝ)) * c
/-- Defining equation for `samPerDomainGradCost`. -/
theorem samPerDomainGradCost_def (S : ℕ) (c : ℝ) :
    samPerDomainGradCost S c = (2 * (S : ℝ)) * c := by rfl
@[simp] theorem samPerDomainGradCost_apply (S : ℕ) (c : ℝ) :
    samPerDomainGradCost S c = (2 * (S : ℝ)) * c := by rfl
/-- Exact per-iteration gradient cost savings `(S - 1) * c` of DGSAM relative to standard SAM. -/
theorem samPerDomainGradCost_sub_dgsamGradCost (S : ℕ) (c : ℝ) :
    samPerDomainGradCost S c - dgsamGradCost S c = ((S : ℝ) - 1) * c := by
  rw [samPerDomainGradCost_apply, dgsamGradCost_apply]; ring
/-- For `1 < S` and `0 < c`, DGSAM strictly reduces per-iteration gradient computation cost. -/
theorem dgsamGradCost_lt_samPerDomainGradCost {S : ℕ} {c : ℝ} (hS : 1 < S) (hc : 0 < c) :
    dgsamGradCost S c < samPerDomainGradCost S c := by
  rw [dgsamGradCost_apply, samPerDomainGradCost_apply]
  exact mul_lt_mul_of_pos_right (by linarith [show (1 : ℝ) < S by exact_mod_cast hS]) hc
end ComputationalCost
end Papers.arxiv_2503_23430
