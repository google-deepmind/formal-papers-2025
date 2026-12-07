module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Broderick, Ali Jadbabaie, Vanessa
   Lin, Manuel Quintero, Arnab Sarker, Sean R. Sinclair, "Network and Risk Analysis of Surety
   Bonds", arXiv:2511.05691 (v2), https://arxiv.org/abs/2511.05691. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2511_05691.Monotonicity

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Intermediary Exposure Sensitivity, Partial Derivatives, and Combined Monotonicity Theorem

This module formalizes the calculus sensitivity of limiting mean failure probabilities with respect
to intermediary exposure `α_i` (`\label{lem:alpha_monotonicity}`), its reverse-direction counterpart
(`\label{cor:reverse_mean_monotonicity}`), and the full Theorem 1 (`\label{thm:average_increase}`)
of `arXiv:2511.05691v2`.

## Main declarations

- `Papers.«arxiv-2511.05691».ContractorNetwork.withIntermediaryExposure`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.perturbedExposureMatrix`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.hasDerivAt_perturbedExposureMatrix`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.perturbedLimitMeanProb`
- `Papers.«arxiv-2511.05691».ContractorNetwork.hasDerivAt_perturbedLimitMeanProb`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.deriv_perturbedLimitMeanProb`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.deriv_perturbedLimitMeanProb_nonneg`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.perturbedLimitMeanProb_le_of_le`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.monotoneOn_perturbedLimitMeanProb`
- `Papers.«arxiv-2511.05691».ContractorNetwork.deriv_perturbedLimitMeanProb_nonpos`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.perturbedLimitMeanProb_ge_of_le`
- `Papers.«arxiv-2511.05691».ContractorNetwork.average_increase_of_hasLargerNeighborRisk`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.reverse_average_increase_of_hasSmallerNeighborRisk`

## Source correspondence

- `parts/mean_field_analysis.tex`
  (`\label{thm:average_increase}`, lines 172–193).
- `parts/app_mean_field_proofs.tex`
  (`\label{lem:alpha_monotonicity}`, `\label{cor:reverse_mean_monotonicity}`, lines 164–200 and
  223–255).

-/

public section

namespace Papers.arxiv_2511_05691

open Filter Finset Matrix
open scoped Topology

namespace ContractorNetwork

/-! ### 3. Intermediary Exposure Perturbation and Partial Derivative -/

section ExposurePerturbation

variable {V : Type*} [Fintype V] [DecidableEq V] (net : ContractorNetwork V)

/-- Contractor network obtained from `net` by updating the exposure `α_i` of an intermediary `i`
to `s ∈ (0, 1)`, keeping `digraph`, `weight`, `risk`, and `loss` unchanged. -/
def withIntermediaryExposure {i : V} (hi : net.IsIntermediary i) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) : ContractorNetwork V where
  digraph := net.digraph
  weight := net.weight
  risk := net.risk
  exposure := Function.update net.exposure i s
  loss := net.loss
  adj_iff_weight_pos := net.adj_iff_weight_pos
  weight_nonneg := net.weight_nonneg
  rowSum_weight_le_one := net.rowSum_weight_le_one
  exposure_eq_zero_of_purePrincipal j hj := by
    have hji : j ≠ i := fun h ↦ (net.isIntermediary_iff.mp hi).1 (h ▸ hj)
    rw [Function.update_of_ne hji]
    exact net.exposure_eq_zero_of_purePrincipal j hj
  rowSum_weight_eq_one_of_pureObligee := net.rowSum_weight_eq_one_of_pureObligee
  exposure_eq_one_of_pureObligee j hj := by
    have hji : j ≠ i := fun h ↦ (net.isIntermediary_iff.mp hi).2 (h ▸ hj)
    rw [Function.update_of_ne hji]
    exact net.exposure_eq_one_of_pureObligee j hj
  risk_eq_zero_of_pureObligee := net.risk_eq_zero_of_pureObligee
  loss_eq_zero_of_pureObligee := net.loss_eq_zero_of_pureObligee
  risk_pos_of_not_pureObligee := net.risk_pos_of_not_pureObligee
  risk_lt_one_of_not_pureObligee := net.risk_lt_one_of_not_pureObligee
  exposure_pos_of_intermediary j hjin hjout := by
    by_cases hji : j = i
    · subst hji; simpa using hs0
    · rw [Function.update_of_ne hji]
      exact net.exposure_pos_of_intermediary j hjin hjout
  exposure_lt_one_of_intermediary j hjin hjout := by
    by_cases hji : j = i
    · subst hji; simpa using hs1
    · rw [Function.update_of_ne hji]
      exact net.exposure_lt_one_of_intermediary j hjin hjout
  loss_nonneg := net.loss_nonneg

@[simp]
lemma digraph_withIntermediaryExposure {i : V} (hi : net.IsIntermediary i) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    (net.withIntermediaryExposure hi hs0 hs1).digraph = net.digraph := by rfl

@[simp]
lemma weight_withIntermediaryExposure {i : V} (hi : net.IsIntermediary i) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    (net.withIntermediaryExposure hi hs0 hs1).weight = net.weight := by rfl

@[simp]
lemma risk_withIntermediaryExposure {i : V} (hi : net.IsIntermediary i) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    (net.withIntermediaryExposure hi hs0 hs1).risk = net.risk := by rfl

@[simp]
lemma exposure_withIntermediaryExposure {i : V} (hi : net.IsIntermediary i) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    (net.withIntermediaryExposure hi hs0 hs1).exposure = Function.update net.exposure i s := by rfl

@[simp]
lemma loss_withIntermediaryExposure {i : V} (hi : net.IsIntermediary i) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    (net.withIntermediaryExposure hi hs0 hs1).loss = net.loss := by rfl

@[simp]
lemma inNeighborFinset_withIntermediaryExposure {i : V} (hi : net.IsIntermediary i) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (j : V) :
    (net.withIntermediaryExposure hi hs0 hs1).inNeighborFinset j = net.inNeighborFinset j := by
  ext k; simp

lemma isIntermediary_withIntermediaryExposure {i : V} (hi : net.IsIntermediary i) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (j : V) :
    (net.withIntermediaryExposure hi hs0 hs1).IsIntermediary j ↔ net.IsIntermediary j := by
  simp

lemma isPrincipal_withIntermediaryExposure {i : V} (hi : net.IsIntermediary i) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (j : V) :
    (net.withIntermediaryExposure hi hs0 hs1).IsPrincipal j ↔ net.IsPrincipal j := by
  simp

lemma hasLargerNeighborRisk_withIntermediaryExposure {i : V} (hi : net.IsIntermediary i) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    (net.withIntermediaryExposure hi hs0 hs1).HasLargerNeighborRisk ↔
      net.HasLargerNeighborRisk := by
  simp

/-- Real-parameter diagonal exposure matrix `diag(update α i s)` perturbing entry `(i, i)` to
`s : ℝ`. -/
def perturbedExposureMatrix (i : V) (s : ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (Function.update net.exposure i s)

lemma perturbedExposureMatrix_def (i : V) (s : ℝ) :
    net.perturbedExposureMatrix i s = Matrix.diagonal (Function.update net.exposure i s) := by rfl

@[simp]
lemma perturbedExposureMatrix_self (i : V) :
    net.perturbedExposureMatrix i (net.exposure i) = net.exposureMatrix := by
  rw [perturbedExposureMatrix_def, Function.update_eq_self, exposureMatrix_def]

@[simp]
lemma exposureMatrix_withIntermediaryExposure {i : V} (hi : net.IsIntermediary i) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    (net.withIntermediaryExposure hi hs0 hs1).exposureMatrix = net.perturbedExposureMatrix i s := by
  rw [exposureMatrix_def, exposure_withIntermediaryExposure, perturbedExposureMatrix_def]

/-- Entrywise derivative `∂A(s)_{kl} / ∂s = (E_{ii})_{kl}` identifying `∂A / ∂α_i` with
`Matrix.single i i 1`. -/
theorem hasDerivAt_perturbedExposureMatrix (i : V) (s : ℝ) (k l : V) :
    HasDerivAt (fun t : ℝ ↦ net.perturbedExposureMatrix i t k l)
      (Matrix.single i i (1 : ℝ) k l) s := by
  simp only [perturbedExposureMatrix_def, Matrix.single]
  by_cases hkl : k = l
  · subst hkl
    simp only [Matrix.diagonal_apply_eq, Matrix.of_apply]
    by_cases hki : k = i
    · subst hki
      simp only [Function.update_self, and_self, ↓reduceIte]
      exact hasDerivAt_id' s
    · have hik : i ≠ k := Ne.symm hki
      simp [Function.update_of_ne hki, hik, hasDerivAt_const]
  · have hnot : ¬ (i = k ∧ i = l) := fun ⟨rfl, rfl⟩ ↦ hkl rfl
    simp [Matrix.diagonal_apply_ne _ hkl, hnot, hasDerivAt_const]

/-- Real-parameter mean-field fixed-point curve `(I - A(s) * W)⁻¹ *ᵥ ((I - A(s)) *ᵥ r)` extending
the limiting failure probability vector across all `s : ℝ`. -/
noncomputable def perturbedLimitMeanProb (i : V) (s : ℝ) : V → ℝ :=
  (1 - net.perturbedExposureMatrix i s * net.weight)⁻¹ *ᵥ
    ((1 - net.perturbedExposureMatrix i s) *ᵥ net.risk)

lemma perturbedLimitMeanProb_def (i : V) (s : ℝ) :
    net.perturbedLimitMeanProb i s =
      (1 - net.perturbedExposureMatrix i s * net.weight)⁻¹ *ᵥ
        ((1 - net.perturbedExposureMatrix i s) *ᵥ net.risk) := by rfl

/-- Evaluating `perturbedLimitMeanProb i` at the baseline exposure `α_i` recovers
`limitMeanProb`. -/
@[simp]
theorem perturbedLimitMeanProb_self (i : V) :
    net.perturbedLimitMeanProb i (net.exposure i) = net.limitMeanProb := by
  rw [perturbedLimitMeanProb_def, perturbedExposureMatrix_self, limitMeanProb_def]

/-- For every `s ∈ (0, 1)`, `perturbedLimitMeanProb i s` coincides with the `limitMeanProb` of the
genuine perturbed contractor network `withIntermediaryExposure`. -/
@[simp]
theorem limitMeanProb_withIntermediaryExposure {i : V} (hi : net.IsIntermediary i) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    (net.withIntermediaryExposure hi hs0 hs1).limitMeanProb = net.perturbedLimitMeanProb i s := by
  rw [limitMeanProb_def, exposureMatrix_withIntermediaryExposure, weight_withIntermediaryExposure,
    risk_withIntermediaryExposure, perturbedLimitMeanProb_def]

private lemma perturbedExposureMatrix_sub (i : V) (s₂ s₁ : ℝ) :
    net.perturbedExposureMatrix i s₂ - net.perturbedExposureMatrix i s₁ =
      (s₂ - s₁) • Matrix.single i i (1 : ℝ) := by
  ext k l
  rw [perturbedExposureMatrix_def, perturbedExposureMatrix_def, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.single]
  by_cases hkl : k = l
  · subst hkl
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    by_cases hki : k = i
    · subst hki; simp
    · simp [Function.update_of_ne hki, Ne.symm hki]
  · rw [Matrix.diagonal_apply_ne _ hkl, Matrix.diagonal_apply_ne _ hkl]
    have hnot : ¬ (i = k ∧ i = l) := fun ⟨rfl, rfl⟩ ↦ hkl rfl
    simp [hnot]

private lemma mul_single_one_mulVec_apply (M : Matrix V V ℝ) (i : V) (v : V → ℝ) (k : V) :
    ((M * Matrix.single i i (1 : ℝ)) *ᵥ v) k = M k i * v i := by
  have hentry : ∀ l : V, (M * Matrix.single i i (1 : ℝ)) k l = if l = i then M k i else 0 :=
    fun l ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · by_cases hli : l = i
        · subst hli; simp
        · have hil : i ≠ l := Ne.symm hli; simp [hli, hil]
      · intro m _ hmi
        have him : i ≠ m := Ne.symm hmi; simp [him]
      · exact fun hm ↦ (hm (Finset.mem_univ i)).elim
  simp only [Matrix.mulVec, dotProduct, hentry, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact two-point finite-difference identity for `perturbedLimitMeanProb i` across any two
exposures `s₁, s₂ ∈ (0, 1)`. -/
theorem perturbedLimitMeanProb_sub_perturbedLimitMeanProb {i : V} (hi : net.IsIntermediary i)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Ioo (0 : ℝ) 1) (hs₂ : s₂ ∈ Set.Ioo (0 : ℝ) 1) :
    net.perturbedLimitMeanProb i s₂ - net.perturbedLimitMeanProb i s₁ =
      (s₂ - s₁) •
        (((1 - net.perturbedExposureMatrix i s₂ * net.weight)⁻¹ * Matrix.single i i 1) *ᵥ
          (net.weight *ᵥ net.perturbedLimitMeanProb i s₁ - net.risk)) := by
  let net₁ := net.withIntermediaryExposure hi hs₁.1 hs₁.2
  let net₂ := net.withIntermediaryExposure hi hs₂.1 hs₂.2
  set A₁ := net.perturbedExposureMatrix i s₁
  set A₂ := net.perturbedExposureMatrix i s₂
  set m₁ := net.perturbedLimitMeanProb i s₁
  set m₂ := net.perturbedLimitMeanProb i s₂
  have hfp₁ : (1 - A₁ * net.weight) *ᵥ m₁ = (1 - A₁) *ᵥ net.risk := by
    have h := net₁.limitMeanProb_fixed_point_mulVec
    simp only [net₁, limitMeanProb_withIntermediaryExposure,
      exposureMatrix_withIntermediaryExposure, weight_withIntermediaryExposure,
      risk_withIntermediaryExposure] at h
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact sub_eq_of_eq_add h
  have hfp₂ : (1 - A₂ * net.weight) *ᵥ m₂ = (1 - A₂) *ᵥ net.risk := by
    have h := net₂.limitMeanProb_fixed_point_mulVec
    simp only [net₂, limitMeanProb_withIntermediaryExposure,
      exposureMatrix_withIntermediaryExposure, weight_withIntermediaryExposure,
      risk_withIntermediaryExposure] at h
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact sub_eq_of_eq_add h
  have hlin : (1 - A₂ * net.weight) *ᵥ (m₂ - m₁) =
      (A₂ - A₁) *ᵥ (net.weight *ᵥ m₁ - net.risk) := by
    have hsplit : (1 - A₂ * net.weight) *ᵥ m₁ =
        (1 - A₁ * net.weight) *ᵥ m₁ - ((A₂ - A₁) * net.weight) *ᵥ m₁ := by
      rw [← Matrix.sub_mulVec]
      congr 1
      rw [Matrix.sub_mul]
      abel
    rw [Matrix.mulVec_sub, hfp₂, hsplit, hfp₁, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
    ext k
    simp only [Pi.sub_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
    ring
  have hinv₂ : (1 - A₂ * net.weight)⁻¹ * (1 - A₂ * net.weight) = 1 := by
    have h := net₂.inv_mul_one_sub_propMatrix
    simpa only [propMatrix_def, net₂, exposureMatrix_withIntermediaryExposure,
      weight_withIntermediaryExposure] using h
  calc m₂ - m₁
      = ((1 - A₂ * net.weight)⁻¹ * (1 - A₂ * net.weight)) *ᵥ (m₂ - m₁) := by
          rw [hinv₂, Matrix.one_mulVec]
    _ = (1 - A₂ * net.weight)⁻¹ *ᵥ ((1 - A₂ * net.weight) *ᵥ (m₂ - m₁)) :=
          (Matrix.mulVec_mulVec _ _ _).symm
    _ = (1 - A₂ * net.weight)⁻¹ *ᵥ
          (((s₂ - s₁) • Matrix.single i i (1 : ℝ)) *ᵥ (net.weight *ᵥ m₁ - net.risk)) := by
          rw [hlin, net.perturbedExposureMatrix_sub i s₂ s₁]
    _ = (s₂ - s₁) •
          (((1 - A₂ * net.weight)⁻¹ * Matrix.single i i 1) *ᵥ (net.weight *ᵥ m₁ - net.risk)) := by
          rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec]

/-- Exact finite-difference identity comparing `perturbedLimitMeanProb i s` to `limitMeanProb` for
`s ∈ (0, 1)`. -/
theorem perturbedLimitMeanProb_sub_limitMeanProb {i : V} (hi : net.IsIntermediary i)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    net.perturbedLimitMeanProb i s - net.limitMeanProb =
      (s - net.exposure i) •
        (((1 - net.perturbedExposureMatrix i s * net.weight)⁻¹ * Matrix.single i i 1) *ᵥ
          (net.weight *ᵥ net.limitMeanProb - net.risk)) := by
  have hα : net.exposure i ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨net.exposure_pos_of_intermediary i (net.isIntermediary_iff.mp hi).1
        (net.isIntermediary_iff.mp hi).2,
      net.exposure_lt_one_of_intermediary i (net.isIntermediary_iff.mp hi).1
        (net.isIntermediary_iff.mp hi).2⟩
  simpa only [net.perturbedLimitMeanProb_self i] using
    net.perturbedLimitMeanProb_sub_perturbedLimitMeanProb hi hα hs

/-- Exact matrix resolvent perturbation identity for `s ∈ (0, 1)`. -/
theorem perturbedResolvent_sub {i : V} (hi : net.IsIntermediary i)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - net.perturbedExposureMatrix i s * net.weight)⁻¹ -
        (1 - net.exposureMatrix * net.weight)⁻¹ =
      (s - net.exposure i) •
        ((1 - net.perturbedExposureMatrix i s * net.weight)⁻¹ *
          Matrix.single i i 1 * net.weight * (1 - net.exposureMatrix * net.weight)⁻¹) := by
  let net_s := net.withIntermediaryExposure hi hs.1 hs.2
  set R_s := (1 - net.perturbedExposureMatrix i s * net.weight)⁻¹
  set R₀ := (1 - net.exposureMatrix * net.weight)⁻¹
  have h0 : (1 - net.exposureMatrix * net.weight) * R₀ = 1 := by
    simpa only [propMatrix_def] using net.one_sub_propMatrix_mul_inv
  have hs_inv : R_s * (1 - net.perturbedExposureMatrix i s * net.weight) = 1 := by
    have h := net_s.inv_mul_one_sub_propMatrix
    simpa only [propMatrix_def, net_s, exposureMatrix_withIntermediaryExposure,
      weight_withIntermediaryExposure] using h
  have hdiff :
      (1 - net.exposureMatrix * net.weight) -
        (1 - net.perturbedExposureMatrix i s * net.weight) =
      (s - net.exposure i) • (Matrix.single i i (1 : ℝ) * net.weight) := by
    have hsub :
        (1 - net.exposureMatrix * net.weight) -
          (1 - net.perturbedExposureMatrix i s * net.weight) =
        (net.perturbedExposureMatrix i s - net.exposureMatrix) * net.weight := by
      rw [Matrix.sub_mul]
      abel
    rw [hsub, ← net.perturbedExposureMatrix_self i,
      net.perturbedExposureMatrix_sub i s (net.exposure i), Matrix.smul_mul]
  calc R_s - R₀
      = R_s * ((1 - net.exposureMatrix * net.weight) * R₀) -
          (R_s * (1 - net.perturbedExposureMatrix i s * net.weight)) * R₀ := by
          rw [h0, hs_inv, Matrix.mul_one, Matrix.one_mul]
    _ = (R_s * (1 - net.exposureMatrix * net.weight)) * R₀ -
          (R_s * (1 - net.perturbedExposureMatrix i s * net.weight)) * R₀ := by
          rw [← Matrix.mul_assoc R_s (1 - net.exposureMatrix * net.weight) R₀]
    _ = (R_s * ((1 - net.exposureMatrix * net.weight) -
          (1 - net.perturbedExposureMatrix i s * net.weight))) * R₀ := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    _ = R_s * ((s - net.exposure i) • (Matrix.single i i (1 : ℝ) * net.weight)) * R₀ := by
          rw [hdiff]
    _ = (s - net.exposure i) • (R_s * Matrix.single i i 1 * net.weight * R₀) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc]

private lemma matrix_pow_entry_mono {M₁ M₂ : Matrix V V ℝ}
    (hnn : ∀ u v : V, 0 ≤ M₁ u v) (hle : ∀ u v : V, M₁ u v ≤ M₂ u v) :
    ∀ (n : ℕ) (u v : V), 0 ≤ (M₁ ^ n) u v ∧ (M₁ ^ n) u v ≤ (M₂ ^ n) u v
  | 0, u, v => by
    rw [pow_zero, pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | n + 1, u, v => by
    have ih := matrix_pow_entry_mono hnn hle n
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    exact ⟨Finset.sum_nonneg fun w _ ↦ mul_nonneg (ih u w).1 (hnn w v),
      Finset.sum_le_sum fun w _ ↦
        mul_le_mul (ih u w).2 (hle w v) (hnn w v) ((ih u w).1.trans (ih u w).2)⟩

/-- Entrywise nonnegativity and upper dominance of `(I - A(s) * W)⁻¹` by its value at the midpoint
`(1 + α_i) / 2` for all `s ∈ (0, (1 + α_i) / 2)`. -/
theorem perturbedResolvent_bounds_of_mem_Ioo {i : V} (hi : net.IsIntermediary i)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) ((1 + net.exposure i) / 2)) (k l : V) :
    0 ≤ (1 - net.perturbedExposureMatrix i s * net.weight)⁻¹ k l ∧
      (1 - net.perturbedExposureMatrix i s * net.weight)⁻¹ k l ≤
        (1 - net.perturbedExposureMatrix i ((1 + net.exposure i) / 2) * net.weight)⁻¹ k l := by
  set s_mid : ℝ := (1 + net.exposure i) / 2
  have hα0 : 0 < net.exposure i :=
    net.exposure_pos_of_intermediary i (net.isIntermediary_iff.mp hi).1
      (net.isIntermediary_iff.mp hi).2
  have hα1 : net.exposure i < 1 :=
    net.exposure_lt_one_of_intermediary i (net.isIntermediary_iff.mp hi).1
      (net.isIntermediary_iff.mp hi).2
  have hmid0 : 0 < s_mid := by dsimp [s_mid]; linarith
  have hmid1 : s_mid < 1 := by dsimp [s_mid]; linarith
  have hs1 : s < 1 := hs.2.trans hmid1
  let net_s := net.withIntermediaryExposure hi hs.1 hs1
  let net_m := net.withIntermediaryExposure hi hmid0 hmid1
  have hnonneg : 0 ≤ (1 - net.perturbedExposureMatrix i s * net.weight)⁻¹ k l := by
    simpa only [net_s, exposureMatrix_withIntermediaryExposure,
      weight_withIntermediaryExposure] using net_s.inv_one_sub_propMatrix_nonneg k l
  refine ⟨hnonneg, ?_⟩
  have hsum_s : HasSum (fun n : ℕ ↦ ((net.perturbedExposureMatrix i s * net.weight) ^ n) k l)
      ((1 - net.perturbedExposureMatrix i s * net.weight)⁻¹ k l) := by
    simpa only [net_s, exposureMatrix_withIntermediaryExposure,
      weight_withIntermediaryExposure] using
      Pi.hasSum.mp (Pi.hasSum.mp net_s.hasSum_propMatrix_pow k) l
  have hsum_m : HasSum (fun n : ℕ ↦ ((net.perturbedExposureMatrix i s_mid * net.weight) ^ n) k l)
      ((1 - net.perturbedExposureMatrix i s_mid * net.weight)⁻¹ k l) := by
    simpa only [net_m, exposureMatrix_withIntermediaryExposure,
      weight_withIntermediaryExposure] using
      Pi.hasSum.mp (Pi.hasSum.mp net_m.hasSum_propMatrix_pow k) l
  have hnn : ∀ u v : V, 0 ≤ (net.perturbedExposureMatrix i s * net.weight) u v := fun u v ↦ by
    simpa only [propMatrix_def, net_s, exposureMatrix_withIntermediaryExposure,
      weight_withIntermediaryExposure] using net_s.propMatrix_nonneg u v
  have hle : ∀ u v : V,
      (net.perturbedExposureMatrix i s * net.weight) u v ≤
        (net.perturbedExposureMatrix i s_mid * net.weight) u v := fun u v ↦ by
    rw [perturbedExposureMatrix_def, perturbedExposureMatrix_def, Matrix.diagonal_mul,
      Matrix.diagonal_mul]
    refine mul_le_mul_of_nonneg_right ?_ (net.weight_nonneg u v)
    by_cases hui : u = i
    · subst hui; simp [hs.2.le]
    · simp [Function.update_of_ne hui]
  exact le_of_tendsto_of_tendsto hsum_s.tendsto_sum_nat hsum_m.tendsto_sum_nat
    (Eventually.of_forall fun N ↦
      Finset.sum_le_sum fun n _ ↦ (matrix_pow_entry_mono hnn hle n k l).2)

/-- Entrywise continuity of the perturbed resolvent `(I - A(s) * W)⁻¹` at `s = α_i`. -/
theorem tendsto_perturbedResolvent {i : V} (hi : net.IsIntermediary i) (k l : V) :
    Tendsto (fun s : ℝ ↦ (1 - net.perturbedExposureMatrix i s * net.weight)⁻¹ k l)
      (𝓝 (net.exposure i)) (𝓝 ((1 - net.exposureMatrix * net.weight)⁻¹ k l)) := by
  set α₀ : ℝ := net.exposure i
  set s_mid : ℝ := (1 + α₀) / 2
  set R₀ : Matrix V V ℝ := (1 - net.exposureMatrix * net.weight)⁻¹
  have hα0 : 0 < α₀ :=
    net.exposure_pos_of_intermediary i (net.isIntermediary_iff.mp hi).1
      (net.isIntermediary_iff.mp hi).2
  have hα1 : α₀ < 1 :=
    net.exposure_lt_one_of_intermediary i (net.isIntermediary_iff.mp hi).1
      (net.isIntermediary_iff.mp hi).2
  have hmid : α₀ < s_mid := by dsimp [s_mid]; linarith
  have hmid1 : s_mid < 1 := by dsimp [s_mid]; linarith
  set C : ℝ :=
    (1 - net.perturbedExposureMatrix i s_mid * net.weight)⁻¹ k i * (net.weight * R₀) i l
  have hWR_nn : 0 ≤ (net.weight * R₀) i l := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ ↦
      mul_nonneg (net.weight_nonneg i m) (net.inv_one_sub_propMatrix_nonneg m l)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hU : Set.Ioo (0 : ℝ) s_mid ∈ 𝓝 α₀ := Ioo_mem_nhds hα0 hmid
  have hcont_C : Continuous (fun s : ℝ ↦ |s - α₀| * C) := by fun_prop
  have hlim : Tendsto (fun s : ℝ ↦ |s - α₀| * C) (𝓝 α₀) (𝓝 0) := by
    simpa only [sub_self, abs_zero, zero_mul] using hcont_C.tendsto α₀
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [hU] with s hs
  have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hmid1⟩
  have hb := net.perturbedResolvent_bounds_of_mem_Ioo hi hs k i
  have hsub := congrFun (congrFun (net.perturbedResolvent_sub hi hs_Ioo) k) l
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hsub
  have hentry :
      ((1 - net.perturbedExposureMatrix i s * net.weight)⁻¹ *
        Matrix.single i i (1 : ℝ) * net.weight * R₀) k l =
      (1 - net.perturbedExposureMatrix i s * net.weight)⁻¹ k i * (net.weight * R₀) i l := by
    rw [Matrix.mul_assoc _ net.weight R₀]
    change (((1 - net.perturbedExposureMatrix i s * net.weight)⁻¹ * Matrix.single i i (1 : ℝ)) *ᵥ
      fun m ↦ (net.weight * R₀) m l) k = _
    exact mul_single_one_mulVec_apply _ i _ k
  rw [hentry] at hsub
  rw [Real.norm_eq_abs, hsub, abs_mul,
    abs_of_nonneg (mul_nonneg hb.1 hWR_nn)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb.2 hWR_nn) (abs_nonneg _)

/-- Genuine Fréchet/scalar derivative of `s ↦ perturbedLimitMeanProb i s k` at `s = α_i` for an
intermediary `i`. -/
theorem hasDerivAt_perturbedLimitMeanProb {i : V} (hi : net.IsIntermediary i) (k : V) :
    HasDerivAt (fun s : ℝ ↦ net.perturbedLimitMeanProb i s k)
      ((((1 - net.exposureMatrix * net.weight)⁻¹ * Matrix.single i i 1) *ᵥ
        (net.weight *ᵥ net.limitMeanProb - net.risk)) k)
      (net.exposure i) := by
  set α₀ : ℝ := net.exposure i
  set v : V → ℝ := net.weight *ᵥ net.limitMeanProb - net.risk
  set g : ℝ → ℝ := fun s ↦
    (((1 - net.perturbedExposureMatrix i s * net.weight)⁻¹ * Matrix.single i i (1 : ℝ)) *ᵥ v) k
  set L : ℝ := (((1 - net.exposureMatrix * net.weight)⁻¹ * Matrix.single i i (1 : ℝ)) *ᵥ v) k
  have hα0 : 0 < α₀ :=
    net.exposure_pos_of_intermediary i (net.isIntermediary_iff.mp hi).1
      (net.isIntermediary_iff.mp hi).2
  have hα1 : α₀ < 1 :=
    net.exposure_lt_one_of_intermediary i (net.isIntermediary_iff.mp hi).1
      (net.isIntermediary_iff.mp hi).2
  have hg_eq : ∀ s : ℝ,
      g s = (1 - net.perturbedExposureMatrix i s * net.weight)⁻¹ k i * v i := fun s ↦
    mul_single_one_mulVec_apply _ i v k
  have hL_eq : L = (1 - net.exposureMatrix * net.weight)⁻¹ k i * v i :=
    mul_single_one_mulVec_apply _ i v k
  have hg_tendsto : Tendsto (fun s : ℝ ↦ ‖g s - L‖) (𝓝 α₀) (𝓝 0) := by
    rw [← tendsto_iff_norm_sub_tendsto_zero]
    have hcongr : g = fun s ↦ (1 - net.perturbedExposureMatrix i s * net.weight)⁻¹ k i * v i :=
      funext hg_eq
    rw [hcongr, hL_eq]
    exact (net.tendsto_perturbedResolvent hi k i).mul_const (v i)
  rw [hasDerivAt_iff_tendsto]
  refine squeeze_zero'
    (Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
    ?_ hg_tendsto
  filter_upwards [Ioo_mem_nhds hα0 hα1] with s hs
  have hdiff := congrFun (net.perturbedLimitMeanProb_sub_limitMeanProb hi hs) k
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hdiff
  have hrem :
      net.perturbedLimitMeanProb i s k - net.perturbedLimitMeanProb i α₀ k - (s - α₀) • L =
        (s - α₀) * (g s - L) := by
    rw [net.perturbedLimitMeanProb_self i, smul_eq_mul, hdiff]
    dsimp [g, L, v]
    ring
  rw [hrem, norm_mul]
  by_cases hs0 : ‖s - α₀‖ = 0
  · rw [hs0, _root_.inv_zero, zero_mul]
    exact norm_nonneg _
  · rw [inv_mul_cancel_left₀ hs0]

/-- Partial derivative formula `∂m_k / ∂α_i = (((I - A * W)⁻¹ * E_{ii}) *ᵥ (W *ᵥ m - r))_k` for
any intermediary `i` and node `k`. -/
theorem deriv_perturbedLimitMeanProb {i : V} (hi : net.IsIntermediary i) (k : V) :
    deriv (fun s : ℝ ↦ net.perturbedLimitMeanProb i s k) (net.exposure i) =
      (((1 - net.exposureMatrix * net.weight)⁻¹ * Matrix.single i i 1) *ᵥ
        (net.weight *ᵥ net.limitMeanProb - net.risk)) k :=
  (net.hasDerivAt_perturbedLimitMeanProb hi k).deriv

private lemma weight_mulVec_limitMeanProb_sub_risk_nonneg (h : net.HasLargerNeighborRisk)
    {i : V} (hi : net.IsIntermediary i) :
    0 ≤ (net.weight *ᵥ net.limitMeanProb - net.risk) i := by
  rw [Pi.sub_apply]
  have hmul : (net.weight *ᵥ net.limitMeanProb) i =
      ∑ j ∈ net.inNeighborFinset i, net.weight i j * net.limitMeanProb j := by
    rw [Matrix.mulVec, dotProduct, ← net.sum_inNeighborFinset_weight_mul]
  rw [hmul, sub_nonneg]
  exact (net.hasLargerNeighborRisk_iff.mp h i hi).trans (Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (net.risk_le_limitMeanProb h j) (net.weight_nonneg i j))

/-- Under `HasLargerNeighborRisk`, the partial derivative of every coordinate `m_k` with respect
to an intermediary's exposure `α_i` is nonnegative (`0 ≤ ∂m_k / ∂α_i`). -/
theorem deriv_perturbedLimitMeanProb_nonneg (h : net.HasLargerNeighborRisk)
    {i : V} (hi : net.IsIntermediary i) (k : V) :
    0 ≤ deriv (fun s : ℝ ↦ net.perturbedLimitMeanProb i s k) (net.exposure i) := by
  rw [net.deriv_perturbedLimitMeanProb hi k, mul_single_one_mulVec_apply]
  exact mul_nonneg (net.inv_one_sub_propMatrix_nonneg k i)
    (net.weight_mulVec_limitMeanProb_sub_risk_nonneg h hi)

/-- Under `HasLargerNeighborRisk`, increasing an intermediary's exposure across `(0, 1)`
monotonically increases every coordinate of the limiting failure probability vector. -/
theorem perturbedLimitMeanProb_le_of_le (h : net.HasLargerNeighborRisk)
    {i : V} (hi : net.IsIntermediary i) {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) (hs₂ : s₂ < 1) (k : V) :
    net.perturbedLimitMeanProb i s₁ k ≤ net.perturbedLimitMeanProb i s₂ k := by
  have hs₁_mem : s₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs₁, hle.trans_lt hs₂⟩
  have hs₂_mem : s₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs₁.trans_le hle, hs₂⟩
  let net₁ := net.withIntermediaryExposure hi hs₁_mem.1 hs₁_mem.2
  let net₂ := net.withIntermediaryExposure hi hs₂_mem.1 hs₂_mem.2
  have h₁ : net₁.HasLargerNeighborRisk :=
    (net.hasLargerNeighborRisk_withIntermediaryExposure hi hs₁_mem.1 hs₁_mem.2).mpr h
  have hi₁ : net₁.IsIntermediary i :=
    (net.isIntermediary_withIntermediaryExposure hi hs₁_mem.1 hs₁_mem.2 i).mpr hi
  have hdiff :=
    congrFun (net.perturbedLimitMeanProb_sub_perturbedLimitMeanProb hi hs₁_mem hs₂_mem) k
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_single_one_mulVec_apply] at hdiff
  have hm₁ : net.perturbedLimitMeanProb i s₁ = net₁.limitMeanProb :=
    (net.limitMeanProb_withIntermediaryExposure hi hs₁_mem.1 hs₁_mem.2).symm
  have hw₁ : net.weight = net₁.weight := rfl
  have hr₁ : net.risk = net₁.risk := rfl
  have hnn₂ : 0 ≤ (1 - net.perturbedExposureMatrix i s₂ * net.weight)⁻¹ k i := by
    simpa only [net₂, exposureMatrix_withIntermediaryExposure,
      weight_withIntermediaryExposure] using net₂.inv_one_sub_propMatrix_nonneg k i
  have hnn₁ : 0 ≤ (net.weight *ᵥ net.perturbedLimitMeanProb i s₁ - net.risk) i := by
    rw [hm₁, hw₁, hr₁]
    exact net₁.weight_mulVec_limitMeanProb_sub_risk_nonneg h₁ hi₁
  have hnn : 0 ≤ (s₂ - s₁) *
      ((1 - net.perturbedExposureMatrix i s₂ * net.weight)⁻¹ k i *
        (net.weight *ᵥ net.perturbedLimitMeanProb i s₁ - net.risk) i) :=
    mul_nonneg (sub_nonneg.mpr hle) (mul_nonneg hnn₂ hnn₁)
  linarith

/-- Under `HasLargerNeighborRisk`, `s ↦ perturbedLimitMeanProb i s` is monotone on `(0, 1)`. -/
theorem monotoneOn_perturbedLimitMeanProb (h : net.HasLargerNeighborRisk)
    {i : V} (hi : net.IsIntermediary i) :
    MonotoneOn (net.perturbedLimitMeanProb i) (Set.Ioo (0 : ℝ) 1) :=
  fun _ hs₁ _ hs₂ hle k ↦ net.perturbedLimitMeanProb_le_of_le h hi hs₁.1 hle hs₂.2 k

end ExposurePerturbation

/-! ### 4. Reverse Exposure Sensitivity and Combined Monotonicity Theorem -/

section ReverseExposureAndSummary

variable {V : Type*} [Fintype V] [DecidableEq V] (net : ContractorNetwork V)

lemma hasSmallerNeighborRisk_withIntermediaryExposure {i : V} (hi : net.IsIntermediary i)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (net.withIntermediaryExposure hi hs0 hs1).HasSmallerNeighborRisk ↔
      net.HasSmallerNeighborRisk := by
  simp

private lemma weight_mulVec_limitMeanProb_sub_risk_nonpos (h : net.HasSmallerNeighborRisk)
    {i : V} (hi : net.IsIntermediary i) :
    (net.weight *ᵥ net.limitMeanProb - net.risk) i ≤ 0 := by
  rw [Pi.sub_apply]
  have hmul : (net.weight *ᵥ net.limitMeanProb) i =
      ∑ j ∈ net.inNeighborFinset i, net.weight i j * net.limitMeanProb j := by
    rw [Matrix.mulVec, dotProduct, ← net.sum_inNeighborFinset_weight_mul]
  rw [hmul, sub_nonpos]
  refine (Finset.sum_le_sum fun j hj ↦ ?_).trans (net.hasSmallerNeighborRisk_iff.mp h i hi)
  exact mul_le_mul_of_nonneg_left
    (net.limitMeanProb_le_risk_of_isPrincipal h
      (net.isPrincipal_of_adj (net.mem_inNeighborFinset.mp hj)))
    (net.weight_nonneg i j)

/-- Under `HasSmallerNeighborRisk`, the partial derivative of every coordinate `m_k` (including
pure obligees) with respect to an intermediary's exposure `α_i` is nonpositive
(`∂m_k / ∂α_i ≤ 0`). -/
theorem deriv_perturbedLimitMeanProb_nonpos (h : net.HasSmallerNeighborRisk)
    {i : V} (hi : net.IsIntermediary i) (k : V) :
    deriv (fun s : ℝ ↦ net.perturbedLimitMeanProb i s k) (net.exposure i) ≤ 0 := by
  rw [net.deriv_perturbedLimitMeanProb hi k, mul_single_one_mulVec_apply]
  exact mul_nonpos_of_nonneg_of_nonpos (net.inv_one_sub_propMatrix_nonneg k i)
    (net.weight_mulVec_limitMeanProb_sub_risk_nonpos h hi)

/-- Under `HasSmallerNeighborRisk`, increasing an intermediary's exposure across `(0, 1)`
monotonically decreases every coordinate of the limiting failure probability vector. -/
theorem perturbedLimitMeanProb_ge_of_le (h : net.HasSmallerNeighborRisk)
    {i : V} (hi : net.IsIntermediary i) {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) (hs₂ : s₂ < 1) (k : V) :
    net.perturbedLimitMeanProb i s₂ k ≤ net.perturbedLimitMeanProb i s₁ k := by
  have hs₁_mem : s₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs₁, hle.trans_lt hs₂⟩
  have hs₂_mem : s₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs₁.trans_le hle, hs₂⟩
  let net₁ := net.withIntermediaryExposure hi hs₁_mem.1 hs₁_mem.2
  let net₂ := net.withIntermediaryExposure hi hs₂_mem.1 hs₂_mem.2
  have h₁ : net₁.HasSmallerNeighborRisk :=
    (net.hasSmallerNeighborRisk_withIntermediaryExposure hi hs₁_mem.1 hs₁_mem.2).mpr h
  have hi₁ : net₁.IsIntermediary i :=
    (net.isIntermediary_withIntermediaryExposure hi hs₁_mem.1 hs₁_mem.2 i).mpr hi
  have hdiff :=
    congrFun (net.perturbedLimitMeanProb_sub_perturbedLimitMeanProb hi hs₁_mem hs₂_mem) k
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_single_one_mulVec_apply] at hdiff
  have hm₁ : net.perturbedLimitMeanProb i s₁ = net₁.limitMeanProb :=
    (net.limitMeanProb_withIntermediaryExposure hi hs₁_mem.1 hs₁_mem.2).symm
  have hw₁ : net.weight = net₁.weight := rfl
  have hr₁ : net.risk = net₁.risk := rfl
  have hnn₂ : 0 ≤ (1 - net.perturbedExposureMatrix i s₂ * net.weight)⁻¹ k i := by
    simpa only [net₂, exposureMatrix_withIntermediaryExposure,
      weight_withIntermediaryExposure] using net₂.inv_one_sub_propMatrix_nonneg k i
  have hnp₁ : (net.weight *ᵥ net.perturbedLimitMeanProb i s₁ - net.risk) i ≤ 0 := by
    rw [hm₁, hw₁, hr₁]
    exact net₁.weight_mulVec_limitMeanProb_sub_risk_nonpos h₁ hi₁
  have hnp : (s₂ - s₁) *
      ((1 - net.perturbedExposureMatrix i s₂ * net.weight)⁻¹ k i *
        (net.weight *ᵥ net.perturbedLimitMeanProb i s₁ - net.risk) i) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) (mul_nonpos_of_nonneg_of_nonpos hnn₂ hnp₁)
  linarith

/-- Under `HasSmallerNeighborRisk`, `s ↦ perturbedLimitMeanProb i s` is antitone on `(0, 1)`. -/
theorem antitoneOn_perturbedLimitMeanProb (h : net.HasSmallerNeighborRisk)
    {i : V} (hi : net.IsIntermediary i) :
    AntitoneOn (net.perturbedLimitMeanProb i) (Set.Ioo (0 : ℝ) 1) :=
  fun _ hs₁ _ hs₂ hle k ↦ net.perturbedLimitMeanProb_ge_of_le h hi hs₁.1 hle hs₂.2 k

/-- Combined mean-field monotonicity and exposure sensitivity under `HasLargerNeighborRisk`:
`m^t ≤ m^{t+1}`, `E[L(X^t)] ≤ E[L(X^{t+1})]`, `r ≤ m`, `E[L(X^0)] ≤ E[L(X^∞)]`, and
`0 ≤ ∂m_k / ∂α_i = (((I - A * W)⁻¹ * E_{ii}) *ᵥ (W *ᵥ m - r))_k` for every intermediary `i`. -/
theorem average_increase_of_hasLargerNeighborRisk (h : net.HasLargerNeighborRisk) :
    (∀ t : ℕ, net.meanFailProb t ≤ net.meanFailProb (t + 1)) ∧
      (∀ t : ℕ, net.expectedLoss t ≤ net.expectedLoss (t + 1)) ∧
      net.risk ≤ net.limitMeanProb ∧
      net.expectedLoss 0 ≤ net.stationaryExpectedLoss ∧
      ∀ i : V, net.IsIntermediary i → ∀ k : V,
        deriv (fun s : ℝ ↦ net.perturbedLimitMeanProb i s k) (net.exposure i) =
          (((1 - net.exposureMatrix * net.weight)⁻¹ * Matrix.single i i 1) *ᵥ
            (net.weight *ᵥ net.limitMeanProb - net.risk)) k ∧
        0 ≤ deriv (fun s : ℝ ↦ net.perturbedLimitMeanProb i s k) (net.exposure i) :=
  ⟨fun t ↦ net.meanFailProb_le_succ h t,
    net.expectedLoss_le_succ h,
    net.risk_le_limitMeanProb h,
    net.expectedLoss_zero_le_stationaryExpectedLoss h,
    fun _ hi k ↦
      ⟨net.deriv_perturbedLimitMeanProb hi k, net.deriv_perturbedLimitMeanProb_nonneg h hi k⟩⟩

/-- Combined reverse mean-field monotonicity and exposure sensitivity under
`HasSmallerNeighborRisk`:
`m_j^{t+1} ≤ m_j^t` and `m_j ≤ r_j` for all principals and intermediaries `j ∈ N = V \ O`,
`E[L(X^{t+1})] ≤ E[L(X^t)]`, `E[L(X^∞)] ≤ E[L(X^0)]`, and `∂m_k / ∂α_i ≤ 0`. -/
theorem reverse_average_increase_of_hasSmallerNeighborRisk (h : net.HasSmallerNeighborRisk) :
    (∀ t : ℕ, ∀ j : V, net.IsPrincipal j → net.meanFailProb (t + 1) j ≤ net.meanFailProb t j) ∧
      (∀ t : ℕ, net.expectedLoss (t + 1) ≤ net.expectedLoss t) ∧
      (∀ j : V, net.IsPrincipal j → net.limitMeanProb j ≤ net.risk j) ∧
      net.stationaryExpectedLoss ≤ net.expectedLoss 0 ∧
      ∀ i : V, net.IsIntermediary i → ∀ k : V,
        deriv (fun s : ℝ ↦ net.perturbedLimitMeanProb i s k) (net.exposure i) =
          (((1 - net.exposureMatrix * net.weight)⁻¹ * Matrix.single i i 1) *ᵥ
            (net.weight *ᵥ net.limitMeanProb - net.risk)) k ∧
        deriv (fun s : ℝ ↦ net.perturbedLimitMeanProb i s k) (net.exposure i) ≤ 0 :=
  ⟨fun t _ hj ↦ net.meanFailProb_succ_le_of_isPrincipal h t hj,
    net.expectedLoss_succ_le h,
    fun _ hj ↦ net.limitMeanProb_le_risk_of_isPrincipal h hj,
    net.stationaryExpectedLoss_le_expectedLoss_zero h,
    fun _ hi k ↦
      ⟨net.deriv_perturbedLimitMeanProb hi k, net.deriv_perturbedLimitMeanProb_nonpos h hi k⟩⟩

end ReverseExposureAndSummary

end ContractorNetwork

end Papers.arxiv_2511_05691
