module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rotnitzky, Ezequiel Smucler, James
   M. Robins, "A note on the relation between one-step, outcome regression and IPW-type
   estimators of parameters with the mixed bias property", arXiv:2509.22452,
   https://arxiv.org/abs/2509.22452v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.LassoIrrepresentable
public import PaperLib.Statistics.HighDimensional.SparseRegression
public import PaperLib.Statistics.HighDimensional.SparseRIP.BasisPursuit
public import Papers.arxiv_2509_22452.BrunsSmithAugmentation

/-!
# Regularization Bridge: Canonical Lasso and Dantzig Selector Carriers for Section 4

This module connects Section 4 of Rotnitzky, Smucler, and Robins
(`arXiv:2509.22452v2`) to the canonical high-dimensional regression carriers
`Matrix.IsLassoMinimizer` and `Matrix.IsDantzigSelector` in `PaperLib`, under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2509_22452.exists_lasso_subgradient_of_isLassoMinimizer`: extracts an $\ell_1$
  KKT subgradient `s : J → ℝ` and weighted Gram normal-residual identity from
  `Matrix.IsLassoMinimizer` via `Matrix.isLassoMinimizer_iff_kkt`.
- `mixedBiasEstimator_isLassoMinimizer_eq_outcomeRegressionEstimator_augmented`:
  Proposition 1 augmented outcome-regression characterization and coordinatewise $\ell_\infty$
  perturbation bound directly from `Matrix.IsLassoMinimizer`.
- `Papers.arxiv_2509_22452.weightedFeatureGramMatrix_mulVec_sub_abs_le_of_isDantzigSelector`:
  coordinatewise $\ell_\infty$ weighted Gram normal-residual bound `lam / (n : ℝ)` from
  `Matrix.IsDantzigSelector`.
- `mixedBiasEstimator_isDantzigSelector_eq_outcomeRegressionEstimator_augmented`:
  Proposition 1 augmented outcome-regression characterization and coordinatewise perturbation bounds
  directly from `Matrix.IsDantzigSelector`.
- `Papers.arxiv_2509_22452.exists_nonvacuous_lasso_and_dantzig_prop1`: explicit finite-sample
  joint non-vacuity witness on `Bool × ℝ` using `Matrix.hadamardTwo`.
-/

public section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2509_22452

/-! ### 1. Weighted Gram normal residuals and canonical Lasso / Dantzig characterizations -/

section RegularizationBridge

variable {𝒪 𝒵 J : Type*} {n : ℕ}

private lemma weightedFeatureGramMatrix_mulVec_sub_empiricalMean_m₂ [Fintype J]
    (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (Y : 𝒪 → ℝ) {m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)}
    (hm₂ : ∀ g o, m₂ g o = Y o * g (Z o)) (φ : 𝒵 → J → ℝ) (β_hat : J → ℝ) (j : J) :
    (weightedFeatureGramMatrix O Z (fun _ ↦ -1) φ *ᵥ β_hat -
        fun k ↦ MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k))) j =
      -((n : ℝ)⁻¹ * ∑ i : Fin n, φ (Z (O i)) j *
        (Y (O i) - ((Matrix.of fun r c ↦ φ (Z (O r)) c) *ᵥ β_hat) i)) := by
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, weightedFeatureGramMatrix_apply,
    MeasureTheory.empiricalMean_def, smul_eq_mul, hm₂, Matrix.of_apply]
  have h1 :
      (∑ k : J, ((n : ℝ)⁻¹ * ∑ i : Fin n, -(-1 : ℝ) * φ (Z (O i)) j * φ (Z (O i)) k) * β_hat k) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, φ (Z (O i)) j * ∑ k : J, φ (Z (O i)) k * β_hat k := by
    calc (∑ k : J, ((n : ℝ)⁻¹ * ∑ i : Fin n, -(-1 : ℝ) * φ (Z (O i)) j * φ (Z (O i)) k) *
          β_hat k)
        = ∑ k : J, ∑ i : Fin n,
            (n : ℝ)⁻¹ * (φ (Z (O i)) j * (φ (Z (O i)) k * β_hat k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin n, ∑ k : J,
            (n : ℝ)⁻¹ * (φ (Z (O i)) j * (φ (Z (O i)) k * β_hat k)) := Finset.sum_comm
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, φ (Z (O i)) j * ∑ k : J, φ (Z (O i)) k * β_hat k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.mul_sum]
  have h2 :
      (n : ℝ)⁻¹ * ∑ i : Fin n, Y (O i) * φ (Z (O i)) j =
        (n : ℝ)⁻¹ * ∑ i : Fin n, φ (Z (O i)) j * Y (O i) := by
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsub : ∀ a b : ℝ, (n : ℝ)⁻¹ * a - (n : ℝ)⁻¹ * b = -((n : ℝ)⁻¹ * (b - a)) :=
    fun a b ↦ by ring
  rw [h1, h2, hsub]
  congr 2
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- First-order KKT subgradient extraction from a global Lasso minimizer
`Matrix.IsLassoMinimizer`: yields a subgradient `s : J → ℝ` in the $\ell_1$ subdifferential at
`β_hat` satisfying the weighted Gram normal-residual equation
$\widehat{G} \widehat{\beta} - \mathbb{P}_n\{m_2(O, \phi)\} = -\lambda s$. -/
theorem exists_lasso_subgradient_of_isLassoMinimizer [Fintype J] (hn : n ≠ 0) (O : Fin n → 𝒪)
    (Z : 𝒪 → 𝒵) (Y : 𝒪 → ℝ) {m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)}
    (hm₂ : ∀ g o, m₂ g o = Y o * g (Z o)) (φ : 𝒵 → J → ℝ) {β_hat : J → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam)
    (hmin : PaperLib.Matrix.IsLassoMinimizer (Matrix.of fun i j ↦ φ (Z (O i)) j)
      (fun i ↦ Y (O i)) lam β_hat) :
    ∃ s : J → ℝ,
      (∀ j : J, |s j| ≤ 1 ∧ s j * β_hat j = |β_hat j|) ∧
      weightedFeatureGramMatrix O Z (fun _ ↦ -1) φ *ᵥ β_hat -
        (fun k ↦ MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k))) = -(lam • s) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  obtain ⟨hAct, hInact⟩ := (Matrix.isLassoMinimizer_iff_kkt hlam β_hat).mp hmin
  set r : J → ℝ :=
    weightedFeatureGramMatrix O Z (fun _ ↦ -1) φ *ᵥ β_hat -
      fun k ↦ MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k))
  let s : J → ℝ := fun j ↦
    if β_hat j = 0 then (if lam = 0 then 0 else -(r j) / lam)
    else Real.sign (β_hat j)
  have hr_eq : ∀ j : J,
      r j = -((1 / (Fintype.card (Fin n) : ℝ)) * ∑ i : Fin n,
        φ (Z (O i)) j * (Y (O i) - ((Matrix.of fun a b ↦ φ (Z (O a)) b) *ᵥ β_hat) i)) := by
    intro j
    simpa only [Fintype.card_fin, one_div] using
      weightedFeatureGramMatrix_mulVec_sub_empiricalMean_m₂ O Z Y hm₂ φ β_hat j
  refine ⟨s, fun j ↦ ?_, funext fun j ↦ ?_⟩
  · dsimp only [s]
    split_ifs with hj hlam0
    · simp [hj]
    · rw [hj, mul_zero, abs_zero]
      refine ⟨?_, rfl⟩
      have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
      rw [abs_div, abs_neg, abs_of_pos hlam_pos, div_le_one hlam_pos]
      have hin := hInact j hj
      simp only [Matrix.of_apply] at hin
      simpa only [hr_eq j, abs_neg] using hin
    · rcases lt_trichotomy (β_hat j) 0 with hneg | hzero | hpos
      · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
        norm_num
      · exact absurd hzero hj
      · rw [Real.sign_of_pos hpos, abs_of_pos hpos]
        norm_num
  · simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    dsimp only [s]
    split_ifs with hj hlam0
    · rw [hlam0, zero_mul, neg_zero]
      have hin := hInact j hj
      simp only [Matrix.of_apply, hlam0] at hin
      have habs : |r j| ≤ 0 := by simpa only [hr_eq j, abs_neg] using hin
      exact abs_nonpos_iff.mp habs
    · rw [mul_div_cancel₀ _ hlam0, neg_neg]
    · have hact := hAct j hj
      simp only [Matrix.of_apply] at hact
      rw [hr_eq j, hact]

/-- Proposition 1 augmented outcome-regression characterization and coordinatewise $\ell_\infty$
perturbation bound for a global Lasso minimizer `Matrix.IsLassoMinimizer`. -/
theorem mixedBiasEstimator_isLassoMinimizer_eq_outcomeRegressionEstimator_augmented
    [Fintype J] [DecidableEq J] (hn : n ≠ 0) (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (Y : 𝒪 → ℝ)
    (m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) {m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)}
    (hm₂ : ∀ g o, m₂ g o = Y o * g (Z o)) (φ : 𝒵 → J → ℝ) (α_hat β_hat : J → ℝ) (lam : ℝ)
    (hlam : 0 ≤ lam) (hG : IsUnit (weightedFeatureGramMatrix O Z (fun _ ↦ -1) φ).det)
    (hmin : PaperLib.Matrix.IsLassoMinimizer (Matrix.of fun i j ↦ φ (Z (O i)) j)
      (fun i ↦ Y (O i)) lam β_hat)
    (hdenom : ∀ j : J, MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j)) ≠ 0) :
    let G := weightedFeatureGramMatrix O Z (fun _ ↦ -1) φ
    let b_hat := linearFeatureMap φ α_hat
    let Γ := Matrix.diagonal (imbalanceRatio O Z (fun _ ↦ -1) m₁ φ b_hat)
    let β_aug := augmentedBeta O Z (fun _ ↦ -1) m₁ φ b_hat β_hat (olsBetaHat O Z (fun _ ↦ -1) m₂ φ)
    let est := mixedBiasEstimator O Z (fun _ ↦ -1) m₁ m₂ (linearFeatureMap φ β_hat) b_hat
    est = outcomeRegressionEstimator O Z (fun _ ↦ -1) m₁ m₂
        (augmentedOutcomeEst O Z (fun _ ↦ -1) m₁ φ b_hat β_hat (olsBetaHat O Z (fun _ ↦ -1) m₂ φ)) ∧
      (∀ j : J, |β_aug j - β_hat j| ≤ lam * ∑ k : J, |(Γ * G⁻¹) j k|) ∧
      ∃ s : J → ℝ,
        (∀ j : J, |s j| ≤ 1 ∧ s j * β_hat j = |β_hat j|) ∧
        est = outcomeRegressionEstimator O Z (fun _ ↦ -1) m₁ m₂
          (linearFeatureMap φ (β_hat + lam • ((Γ * G⁻¹) *ᵥ s))) ∧
        est = outcomeRegressionEstimator O Z (fun _ ↦ -1) m₁ m₂
          (linearFeatureMap φ
            (olsBetaHat O Z (fun _ ↦ -1) m₂ φ - lam • (((1 - Γ) * G⁻¹) *ᵥ s))) := by
  intro G b_hat Γ β_aug est
  obtain ⟨s, hs, hr⟩ := exists_lasso_subgradient_of_isLassoMinimizer hn O Z Y hm₂ φ hlam hmin
  have hprop1 := mixedBiasEstimator_eq_outcomeRegressionEstimator_augmented O Z (fun _ ↦ -1) m₁ φ
    m₂ b_hat β_hat (olsBetaHat O Z (fun _ ↦ -1) m₂ φ)
    (olsBetaHat_satisfiesLinearOutcomeEq hG m₂ α_hat) hdenom
  obtain ⟨h1, h2, hbd⟩ := mixedBiasEstimator_lasso_eq_outcomeRegressionEstimator_augmented O Z
    (fun _ ↦ -1) m₁ m₂ φ α_hat β_hat s lam hG hr hs hdenom
  rw [abs_of_nonneg hlam] at hbd
  exact ⟨hprop1, hbd, s, hs, h1, h2⟩

/-- Coordinatewise $\ell_\infty$ bound on the weighted Gram normal residual
$\widehat{G}\widehat{\beta} - \mathbb{P}_n\{m_2(O, \phi)\}$ induced by a Dantzig selector
`Matrix.IsDantzigSelector` with threshold `lam`. -/
theorem weightedFeatureGramMatrix_mulVec_sub_abs_le_of_isDantzigSelector [Fintype J]
    (hn : n ≠ 0) (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (Y : 𝒪 → ℝ) {m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)}
    (hm₂ : ∀ g o, m₂ g o = Y o * g (Z o)) (φ : 𝒵 → J → ℝ) {β_hat : J → ℝ} {lam : ℝ}
    (hdant : PaperLib.Matrix.IsDantzigSelector (Matrix.of fun i j ↦ φ (Z (O i)) j)
      (fun i ↦ Y (O i)) lam β_hat) :
    ∀ j : J, |(weightedFeatureGramMatrix O Z (fun _ ↦ -1) φ *ᵥ β_hat -
      fun k ↦ MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k))) j| ≤ lam / (n : ℝ) := by
  intro j
  let X : Matrix (Fin n) J ℝ := Matrix.of fun i k ↦ φ (Z (O i)) k
  let y : Fin n → ℝ := fun i ↦ Y (O i)
  have hres : |((Xᵀ *ᵥ (y - X *ᵥ β_hat)) j)| ≤ lam :=
    (PaperLib.Matrix.abs_le_vecLInfNorm (Xᵀ *ᵥ (y - X *ᵥ β_hat)) j).trans hdant.residual_le
  have hmul : (weightedFeatureGramMatrix O Z (fun _ ↦ -1) φ *ᵥ β_hat -
      fun k ↦ MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k))) j =
      -((n : ℝ)⁻¹ * (Xᵀ *ᵥ (y - X *ᵥ β_hat)) j) := by
    rw [weightedFeatureGramMatrix_mulVec_sub_empiricalMean_m₂ O Z Y hm₂ φ β_hat j]
    simp only [X, y, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Pi.sub_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [hmul, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hres hn_pos.le

/-- Proposition 1 augmented outcome-regression characterization and coordinatewise perturbation
bounds for a Dantzig selector `Matrix.IsDantzigSelector`. -/
theorem mixedBiasEstimator_isDantzigSelector_eq_outcomeRegressionEstimator_augmented
    [Fintype J] [DecidableEq J] (hn : n ≠ 0) (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (Y : 𝒪 → ℝ)
    (m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) {m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)}
    (hm₂ : ∀ g o, m₂ g o = Y o * g (Z o)) (φ : 𝒵 → J → ℝ) (α_hat β_hat : J → ℝ) (lam : ℝ)
    (hG : IsUnit (weightedFeatureGramMatrix O Z (fun _ ↦ -1) φ).det)
    (hdant : PaperLib.Matrix.IsDantzigSelector (Matrix.of fun i j ↦ φ (Z (O i)) j)
      (fun i ↦ Y (O i)) lam β_hat)
    (hdenom : ∀ j : J, MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j)) ≠ 0) :
    let G := weightedFeatureGramMatrix O Z (fun _ ↦ -1) φ
    let b_hat := linearFeatureMap φ α_hat
    let Γ := Matrix.diagonal (imbalanceRatio O Z (fun _ ↦ -1) m₁ φ b_hat)
    let β_aug := augmentedBeta O Z (fun _ ↦ -1) m₁ φ b_hat β_hat (olsBetaHat O Z (fun _ ↦ -1) m₂ φ)
    mixedBiasEstimator O Z (fun _ ↦ -1) m₁ m₂ (linearFeatureMap φ β_hat) b_hat =
        outcomeRegressionEstimator O Z (fun _ ↦ -1) m₁ m₂
          (augmentedOutcomeEst O Z (fun _ ↦ -1) m₁ φ b_hat β_hat
            (olsBetaHat O Z (fun _ ↦ -1) m₂ φ)) ∧
      (∀ j : J, |β_aug j - β_hat j| ≤ (lam / (n : ℝ)) * ∑ k : J, |(Γ * G⁻¹) j k|) ∧
      (∀ j : J, |β_aug j - olsBetaHat O Z (fun _ ↦ -1) m₂ φ j| ≤
        (lam / (n : ℝ)) * ∑ k : J, |((1 - Γ) * G⁻¹) j k|) :=
  mixedBiasEstimator_linfty_eq_outcomeRegressionEstimator_augmented O Z (fun _ ↦ -1) m₁ m₂ φ
    α_hat β_hat (lam / (n : ℝ)) hG
    (weightedFeatureGramMatrix_mulVec_sub_abs_le_of_isDantzigSelector hn O Z Y hm₂ φ hdant)
    hdenom

end RegularizationBridge

/-! ### 2. Explicit finite-sample joint witness for Lasso and Dantzig Proposition 1 -/

section JointWitness

private def regObs : Fin 2 → Bool × ℝ := fun i ↦ if i = 0 then (false, 2) else (true, 2)

private def regM1 : (Bool → ℝ) →ₗ[ℝ] (Bool × ℝ → ℝ) where
  toFun h _ := h true
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma regM1_apply (h : Bool → ℝ) (o : Bool × ℝ) : regM1 h o = h true := rfl

private def regM2 : (Bool → ℝ) →ₗ[ℝ] (Bool × ℝ → ℝ) where
  toFun g o := o.2 * g o.1
  map_add' _ _ := by ext o; dsimp; ring
  map_smul' _ _ := by ext o; dsimp; ring

private lemma regM2_apply (g : Bool → ℝ) (o : Bool × ℝ) : regM2 g o = o.2 * g o.1 := rfl

private def regPhi : Bool → Fin 2 → ℝ :=
  fun z j ↦ PaperLib.Matrix.hadamardTwo (if z then 1 else 0) j

private lemma reg_design_eq_hadamardTwo :
    (Matrix.of fun i j ↦ regPhi (regObs i).1 j) = PaperLib.Matrix.hadamardTwo := by
  ext i j
  fin_cases i <;> rfl

private lemma reg_resp_eq_two : (fun i : Fin 2 ↦ (regObs i).2) = (fun _ ↦ (2 : ℝ)) := by
  ext i
  fin_cases i <;> rfl

private lemma reg_empiricalMean_fin2 (f : Bool × ℝ → ℝ) :
    MeasureTheory.empiricalMean regObs f = (2 : ℝ)⁻¹ * (f (false, 2) + f (true, 2)) := by
  have h0 : regObs 0 = (false, 2) := rfl
  have h1 : regObs 1 = (true, 2) := rfl
  rw [MeasureTheory.empiricalMean_def, smul_eq_mul, Fin.sum_univ_two, h0, h1]
  norm_num

private lemma reg_gram_entries :
    let G := weightedFeatureGramMatrix regObs Prod.fst (fun _ ↦ -1) regPhi
    G 0 0 = 1 ∧ G 0 1 = 0 ∧ G 1 0 = 0 ∧ G 1 1 = 1 := by
  intro G
  simp only [G, weightedFeatureGramMatrix_apply, reg_empiricalMean_fin2, regPhi,
    PaperLib.Matrix.hadamardTwo_def, Matrix.of_apply]
  norm_num

private lemma reg_gram_det_isUnit :
    IsUnit (weightedFeatureGramMatrix regObs Prod.fst (fun _ ↦ -1) regPhi).det := by
  obtain ⟨h00, h01, h10, h11⟩ := reg_gram_entries
  rw [Matrix.det_fin_two, h00, h01, h10, h11, isUnit_iff_ne_zero]
  norm_num

private lemma reg_denom_ne_zero :
    ∀ j : Fin 2, MeasureTheory.empiricalMean regObs (regM1 (fun z ↦ regPhi z j)) ≠ 0 := by
  intro j
  fin_cases j <;>
  · simp only [reg_empiricalMean_fin2, regM1_apply, regPhi,
      PaperLib.Matrix.hadamardTwo_def, Matrix.of_apply]
    norm_num

private lemma reg_hadamardTwo_isDantzigSelector :
    PaperLib.Matrix.IsDantzigSelector PaperLib.Matrix.hadamardTwo (fun _ ↦ 2) 2 ![1, 0] := by
  rw [PaperLib.Matrix.isDantzigSelector_def]
  refine ⟨?_, fun γ hγ ↦ ?_⟩
  · rw [PaperLib.Matrix.vecLInfNorm_le_iff (by norm_num)]
    intro j
    fin_cases j <;>
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        PaperLib.Matrix.hadamardTwo_def, Matrix.of_apply, Pi.sub_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  · have h0 := (PaperLib.Matrix.abs_le_vecLInfNorm (PaperLib.Matrix.hadamardTwoᵀ *ᵥ
        ((fun _ : Fin 2 ↦ (2 : ℝ)) - PaperLib.Matrix.hadamardTwo *ᵥ γ)) 0).trans hγ
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      PaperLib.Matrix.hadamardTwo_def, Matrix.of_apply, Pi.sub_apply, Fin.sum_univ_two] at h0
    norm_num at h0
    have hlow : 1 ≤ γ 0 := by linarith [(abs_le.mp h0).2]
    simp only [PaperLib.Matrix.vecL1Norm_def, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, abs_one, abs_zero, add_zero]
    linarith [le_abs_self (γ 0), abs_nonneg (γ 1)]

/-- Unconditional non-degenerate finite-sample joint witness connecting `Matrix.IsLassoMinimizer`
and `Matrix.IsDantzigSelector` to Proposition 1 (`n = 2` on `Bool × ℝ` with Hadamard design
`Matrix.hadamardTwo`): the weighted Gram determinant is a unit, all denominators are nonzero,
`imbalanceRatio` avoids `{0, 1}` in every coordinate, `β_hat = ![1, 0]` is simultaneously a
global Lasso minimizer (`lam = 1`) and a Dantzig selector (`lam = 2`) distinct from `olsBetaHat`,
the un-augmented one-step and outcome-regression estimators differ, and both the Lasso and Dantzig
Proposition 1 augmentation identities and perturbation bounds hold. -/
theorem exists_nonvacuous_lasso_and_dantzig_prop1 :
    ∃ (n : ℕ) (O : Fin n → Bool × ℝ) (Z : Bool × ℝ → Bool) (Y : Bool × ℝ → ℝ)
      (m₁ m₂ : (Bool → ℝ) →ₗ[ℝ] (Bool × ℝ → ℝ)) (φ : Bool → Fin 2 → ℝ)
      (α_hat β_hat : Fin 2 → ℝ) (lam_lasso lam_dantzig : ℝ),
      2 ≤ n ∧
      (∀ g o, m₂ g o = Y o * g (Z o)) ∧
      0 < lam_lasso ∧
      0 < lam_dantzig ∧
      IsUnit (weightedFeatureGramMatrix O Z (fun _ ↦ -1) φ).det ∧
      (∀ j : Fin 2, MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j)) ≠ 0) ∧
      (∀ j : Fin 2,
        imbalanceRatio O Z (fun _ ↦ -1) m₁ φ (linearFeatureMap φ α_hat) j ≠ 0 ∧
        imbalanceRatio O Z (fun _ ↦ -1) m₁ φ (linearFeatureMap φ α_hat) j ≠ 1) ∧
      PaperLib.Matrix.IsLassoMinimizer (Matrix.of fun i j ↦ φ (Z (O i)) j)
        (fun i ↦ Y (O i)) lam_lasso β_hat ∧
      PaperLib.Matrix.IsDantzigSelector (Matrix.of fun i j ↦ φ (Z (O i)) j)
        (fun i ↦ Y (O i)) lam_dantzig β_hat ∧
      β_hat ≠ olsBetaHat O Z (fun _ ↦ -1) m₂ φ ∧
      mixedBiasEstimator O Z (fun _ ↦ -1) m₁ m₂
          (linearFeatureMap φ β_hat) (linearFeatureMap φ α_hat) ≠
        outcomeRegressionEstimator O Z (fun _ ↦ -1) m₁ m₂ (linearFeatureMap φ β_hat) ∧
      let G := weightedFeatureGramMatrix O Z (fun _ ↦ -1) φ
      let b_hat := linearFeatureMap φ α_hat
      let Γ := Matrix.diagonal (imbalanceRatio O Z (fun _ ↦ -1) m₁ φ b_hat)
      let β_aug := augmentedBeta O Z (fun _ ↦ -1) m₁ φ b_hat β_hat
        (olsBetaHat O Z (fun _ ↦ -1) m₂ φ)
      let est := mixedBiasEstimator O Z (fun _ ↦ -1) m₁ m₂ (linearFeatureMap φ β_hat) b_hat
      est = outcomeRegressionEstimator O Z (fun _ ↦ -1) m₁ m₂
          (augmentedOutcomeEst O Z (fun _ ↦ -1) m₁ φ b_hat β_hat
            (olsBetaHat O Z (fun _ ↦ -1) m₂ φ)) ∧
        (∀ j : Fin 2, |β_aug j - β_hat j| ≤ lam_lasso * ∑ k : Fin 2, |(Γ * G⁻¹) j k|) ∧
        (∃ s : Fin 2 → ℝ,
          (∀ j : Fin 2, |s j| ≤ 1 ∧ s j * β_hat j = |β_hat j|) ∧
          est = outcomeRegressionEstimator O Z (fun _ ↦ -1) m₁ m₂
            (linearFeatureMap φ (β_hat + lam_lasso • ((Γ * G⁻¹) *ᵥ s))) ∧
          est = outcomeRegressionEstimator O Z (fun _ ↦ -1) m₁ m₂
            (linearFeatureMap φ
              (olsBetaHat O Z (fun _ ↦ -1) m₂ φ - lam_lasso • (((1 - Γ) * G⁻¹) *ᵥ s)))) ∧
        (∀ j : Fin 2,
          |β_aug j - β_hat j| ≤ (lam_dantzig / (n : ℝ)) * ∑ k : Fin 2, |(Γ * G⁻¹) j k|) ∧
        (∀ j : Fin 2, |β_aug j - olsBetaHat O Z (fun _ ↦ -1) m₂ φ j| ≤
          (lam_dantzig / (n : ℝ)) * ∑ k : Fin 2, |((1 - Γ) * G⁻¹) j k|) := by
  let α_hat : Fin 2 → ℝ := ![2, 1]
  let β_hat : Fin 2 → ℝ := ![1, 0]
  have hm₂ : ∀ g o, regM2 g o = o.2 * g (Prod.fst o) := fun _ _ ↦ rfl
  have himb : ∀ j : Fin 2,
      imbalanceRatio regObs Prod.fst (fun _ ↦ -1) regM1 regPhi
        (linearFeatureMap regPhi α_hat) j ≠ 0 ∧
      imbalanceRatio regObs Prod.fst (fun _ ↦ -1) regM1 regPhi
        (linearFeatureMap regPhi α_hat) j ≠ 1 := by
    intro j
    fin_cases j <;>
    · simp only [imbalanceRatio_apply, reg_empiricalMean_fin2, regM1_apply, regPhi,
        linearFeatureMap_apply, PaperLib.Matrix.hadamardTwo_def, α_hat,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  have hlasso :
      PaperLib.Matrix.IsLassoMinimizer (Matrix.of fun i j ↦ regPhi (regObs i).1 j)
        (fun i ↦ (regObs i).2) 1 β_hat := by
    rw [reg_design_eq_hadamardTwo, reg_resp_eq_two]
    exact PaperLib.Matrix.hadamardTwo_isLassoMinimizer
  have hdant :
      PaperLib.Matrix.IsDantzigSelector (Matrix.of fun i j ↦ regPhi (regObs i).1 j)
        (fun i ↦ (regObs i).2) 2 β_hat := by
    rw [reg_design_eq_hadamardTwo, reg_resp_eq_two]
    exact reg_hadamardTwo_isDantzigSelector
  have hβ_ne : β_hat ≠ olsBetaHat regObs Prod.fst (fun _ ↦ -1) regM2 regPhi := by
    intro h
    have h0 : olsBetaHat regObs Prod.fst (fun _ ↦ -1) regM2 regPhi 0 = 1 := by
      simpa [β_hat] using (congrFun h 0).symm
    have heq := congrFun
      (weightedFeatureGramMatrix_mulVec_olsBetaHat reg_gram_det_isUnit regM2) 0
    obtain ⟨h00, h01, _, _⟩ := reg_gram_entries
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01, h0] at heq
    simp only [one_mul, zero_mul, add_zero, reg_empiricalMean_fin2, regM2_apply, regPhi,
      PaperLib.Matrix.hadamardTwo_def] at heq
    norm_num at heq
  have hneq : mixedBiasEstimator regObs Prod.fst (fun _ ↦ -1) regM1 regM2
      (linearFeatureMap regPhi β_hat) (linearFeatureMap regPhi α_hat) ≠
      outcomeRegressionEstimator regObs Prod.fst (fun _ ↦ -1) regM1 regM2
        (linearFeatureMap regPhi β_hat) := by
    simp only [mixedBiasEstimator_def, outcomeRegressionEstimator_eq_empiricalMean,
      reg_empiricalMean_fin2, regM1_apply, regM2_apply, linearFeatureMap_apply, regPhi,
      PaperLib.Matrix.hadamardTwo_def, α_hat, β_hat, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  obtain ⟨hprop1, hbdL, hsubL⟩ :=
    mixedBiasEstimator_isLassoMinimizer_eq_outcomeRegressionEstimator_augmented (by decide)
      regObs Prod.fst Prod.snd regM1 hm₂ regPhi α_hat β_hat 1 zero_le_one
      reg_gram_det_isUnit hlasso reg_denom_ne_zero
  obtain ⟨_, hbdD1, hbdD2⟩ :=
    mixedBiasEstimator_isDantzigSelector_eq_outcomeRegressionEstimator_augmented (by decide)
      regObs Prod.fst Prod.snd regM1 hm₂ regPhi α_hat β_hat 2
      reg_gram_det_isUnit hdant reg_denom_ne_zero
  exact ⟨2, regObs, Prod.fst, Prod.snd, regM1, regM2, regPhi, α_hat, β_hat, 1, 2,
    le_rfl, hm₂, zero_lt_one, two_pos, reg_gram_det_isUnit, reg_denom_ne_zero, himb,
    hlasso, hdant, hβ_ne, hneq, hprop1, hbdL, hsubL, hbdD1, hbdD2⟩

end JointWitness

end Papers.arxiv_2509_22452
