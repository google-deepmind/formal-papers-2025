module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, Yuchen Fang, Javad Lavaei, "On
   the Sharp Input-Output Analysis of Nonlinear Systems under Adversarial Attacks",
   arXiv:2505.11688v3, https://arxiv.org/abs/2505.11688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11688.AttackModel

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import PaperLib.Probability.Moments.OrliczCondExp
import Papers.arxiv_2505_11688.SubGaussian

/-!
# Pointwise Sub-Gaussian Feature Bounds, Condition Ratio, and Fixed-Direction Margin

Sub-Gaussian Orlicz norm bounds on control windows and feature projections, uniform condition-ratio
lower bounds, expected signed-margin bounds, fixed-direction concentration of `signedMarginSum`,
and compiling counterexamples for `arXiv:2505.11688v3`.

## Main declarations

- `psiOrliczNorm_norm_inputWindow_le`,
  `psiOrliczNorm_norm_inputWindow_le_of_hasDirSubgaussianInputs`,
  `exists_hasDirSubgaussianInputs_psiOrliczNorm_inputWindow_gt`.
- `pos_of_mem_frobeniusSphere`, `psiOrliczNorm_norm_toEuclideanLin_basisMap_le`,
  `lam_sq_mul_frobenius_sq_le_integral_norm_sq`, `half_le_conditionRatio_sq`,
  `inv_sqrt_two_le_conditionRatio`.
- `integral_norm_toEuclideanLin_basisMap_ge`, `integral_signedMarginTerm_attackFree_ge`,
  `integral_signedMarginTerm_ge`.
- `measurable_attackFree_signedMarginSum`, `prob_attackFree_signedMarginSum_ge_fixed`,
  `prob_attackFree_signedMarginSum_ge_fixed_of_lt`,
  `prob_signedMarginSum_ge_fixed`, `prob_signedMarginSum_ge_fixed_of_lt`,
  `exists_prob_signedMarginSum_ge_fixed`, `exists_neg_signedMarginSum_without_attackProb`,
  `exists_neg_integral_signedMarginSum_without_indepFun_xi_u`.

## Source correspondence

In `example_paper.tex` (`arXiv:2505.11688v3`):
- `Lemma D.2`: `psiOrliczNorm_norm_inputWindow_le`,
  `psiOrliczNorm_norm_inputWindow_le_of_hasDirSubgaussianInputs`,
  `exists_hasDirSubgaussianInputs_psiOrliczNorm_inputWindow_gt`.
- `Eq. (40)`, `Eq. (41)`, and `Lemma D.3`: `pos_of_mem_frobeniusSphere`,
  `psiOrliczNorm_norm_toEuclideanLin_basisMap_le`, `lam_sq_mul_frobenius_sq_le_integral_norm_sq`,
  `integral_norm_toEuclideanLin_basisMap_ge`, `integral_signedMarginTerm_attackFree_ge`,
  `integral_signedMarginTerm_ge`.
- `Lemma D.4`, `Eq. (44)`: `half_le_conditionRatio_sq`,
  `inv_sqrt_two_le_conditionRatio`.
- `Lemma D.5`, `Eq. (45)`, `Eq. (46)`, `Eq. (52)`, and the probability bound in `Lemma D.5`:
  `prob_signedMarginSum_ge_fixed`, `prob_signedMarginSum_ge_fixed_of_lt`,
  `exists_prob_signedMarginSum_ge_fixed`, `exists_neg_signedMarginSum_without_attackProb`.
-/

public section

namespace Papers.arxiv_2505_11688

open MeasureTheory ProbabilityTheory Filter Set Real Matrix
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius

/-! ### 1. Input-Window Orlicz Norm Bounds and Directional Separation -/

section InputWindowSubgaussian

/-- Under `HasNormSubgaussianInputs`, for `τ ≤ t < T`, `‖inputWindow (u · ω) τ t‖` is in
`L^{ψ₂}(μ)` with `psiOrliczNorm 2 ≤ √(τ + 1) * σu`. -/
theorem psiOrliczNorm_norm_inputWindow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m τ T : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {σu : ℝ}
    (hInputs : HasNormSubgaussianInputs μ U u T σu) {t : ℕ} (hτ : τ ≤ t) (ht : t < T) :
    MemOrliczPsi 2 (fun ω ↦ ‖inputWindow (fun s ↦ u s ω) τ t‖) μ ∧
      psiOrliczNorm 2 (fun ω ↦ ‖inputWindow (fun s ↦ u s ω) τ t‖) μ ≤
        Real.sqrt ((τ : ℝ) + 1) * σu := by
  have hlag : ∀ i : Fin (τ + 1), t - i.val < T := fun _ ↦ by omega
  obtain ⟨hmem_sq, hle_sq⟩ := psiOrliczNorm_two_sqrt_sum_sq_le
    (X := fun (i : Fin (τ + 1)) ω ↦ ‖u (t - i.val) ω‖)
    (fun i ↦ (hInputs.measurable_u _ (hlag i)).norm.aestronglyMeasurable)
    (fun i ↦ (hInputs.norm_psi2_le _ (hlag i)).1)
  rw [show (fun ω ↦ ‖inputWindow (fun s ↦ u s ω) τ t‖) =
      fun ω ↦ Real.sqrt (∑ i : Fin (τ + 1), ‖u (t - i.val) ω‖ ^ 2) from
    funext fun _ ↦ by rw [← Real.sqrt_sq (norm_nonneg _), norm_inputWindow_sq]]
  have hsum : ∑ i : Fin (τ + 1), (psiOrliczNorm 2 (fun ω ↦ ‖u (t - i.val) ω‖) μ) ^ 2 ≤
      ((τ : ℝ) + 1) * σu ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (psiOrliczNorm_nonneg 2 _ μ)
      (hInputs.norm_psi2_le _ (hlag i)).2 2).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  exact ⟨hmem_sq, hle_sq.trans ((Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hInputs.σu_pos.le]))⟩

/-- Under `HasDirSubgaussianInputs` in dimension `m ≥ 1`, for `τ ≤ t < T`,
`‖inputWindow (u · ω) τ t‖` is in `L^{ψ₂}(μ)` with `psiOrliczNorm 2 ≤ √m * √(τ + 1) * σu`. -/
theorem psiOrliczNorm_norm_inputWindow_le_of_hasDirSubgaussianInputs {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {m τ T : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {σu : ℝ}
    (hInputs : HasDirSubgaussianInputs μ U u T σu) (hm : 1 ≤ m) {t : ℕ}
    (hτ : τ ≤ t) (ht : t < T) :
    MemOrliczPsi 2 (fun ω ↦ ‖inputWindow (fun s ↦ u s ω) τ t‖) μ ∧
      psiOrliczNorm 2 (fun ω ↦ ‖inputWindow (fun s ↦ u s ω) τ t‖) μ ≤
        Real.sqrt m * Real.sqrt ((τ : ℝ) + 1) * σu :=
  let ⟨h1, h2⟩ := psiOrliczNorm_norm_inputWindow_le (hInputs.to_hasNormSubgaussianInputs hm) hτ ht
  ⟨h1, h2.trans_eq (by ring)⟩

/-- Counterexample in dimension `m = 2`: for `τ < T`, i.i.d. 2D Rademacher controls satisfy
`HasDirSubgaussianInputs` with `σu = √(2 / log 3)`, while at `t = τ`,
`psiOrliczNorm 2 (fun ω ↦ ‖inputWindow (u · ω) τ τ‖) μ = √(τ + 1) * √(2 / log 2)`. -/
theorem exists_hasDirSubgaussianInputs_psiOrliczNorm_inputWindow_gt (τ T : ℕ) (hT : τ < T) :
    ∃ (μ : Measure (Fin T → Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (u : ℕ → (Fin T → Bool × Bool) → EuclideanSpace ℝ (Fin 2)) (σu : ℝ),
      σu = Real.sqrt (2 / Real.log 3) ∧ HasDirSubgaussianInputs μ Set.univ u T σu ∧
      psiOrliczNorm 2 (fun ω ↦ ‖inputWindow (fun s ↦ u s ω) τ τ‖) μ =
        Real.sqrt ((τ : ℝ) + 1) * Real.sqrt (2 / Real.log 2) ∧
      Real.sqrt ((τ : ℝ) + 1) * σu <
        psiOrliczNorm 2 (fun ω ↦ ‖inputWindow (fun s ↦ u s ω) τ τ‖) μ := by
  obtain ⟨μ₀, _, w, _, hw_coord, hw_meas, hw_mem, hw_vec, hw_norm, hw_lt⟩ :=
    exists_fin_two_vecPsi2Norm_lt_psiOrliczNorm_norm
  let μ := Measure.pi (fun _ : Fin T ↦ μ₀)
  let u : ℕ → (Fin T → Bool × Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun t ω ↦ if ht : t < T then w (ω ⟨t, ht⟩) else 0
  have hu_eq : ∀ {t : ℕ} (ht : t < T), u t = w ∘ fun ω ↦ ω ⟨t, ht⟩ :=
    fun ht ↦ funext fun _ ↦ dite_eq_left ht
  have heVec : ∀ {t : ℕ} (ht : t < T), eVecPsi2Norm (u t) μ = eVecPsi2Norm w μ₀ := fun ht ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin T ↦ μ₀) (⟨_, ht⟩ : Fin T)
    rw [hu_eq ht, eVecPsi2Norm_def, eVecPsi2Norm_def]; congr 1; ext x; congr 1; ext _
    rw [eOrliczPsiNorm_def, eOrliczPsiNorm_def]; congr 1; ext c; congr 1; ext _
    have hl := hmp.lintegral_comp (f := fun b : Bool × Bool ↦
      ENNReal.ofReal (psiOrlicz 2 (|@inner ℝ _ _ (w b) x| / (c : ℝ)))) (measurable_of_finite _)
    dsimp only [Function.comp_def, μ] at hl ⊢; rw [hl]
  have hDir : HasDirSubgaussianInputs μ Set.univ u T (Real.sqrt (2 / Real.log 3)) :=
    ⟨Real.sqrt_pos.mpr (div_pos zero_lt_two (Real.log_pos (by norm_num))),
      fun t ht ↦ hu_eq ht ▸ hw_meas.comp (measurable_pi_apply _), fun _ _ _ ↦ Set.mem_univ _,
      ((iIndepFun_pi (X := fun _ (b : Bool × Bool) ↦ b) fun _ ↦ measurable_id.aemeasurable).comp
        (fun _ ↦ w) (fun _ ↦ hw_meas)).congr fun i ↦ ae_of_all _ fun ω ↦
        (congrFun (hu_eq i.isLt) ω).symm,
      fun t ht ↦ by
        rw [memVecPsi2_iff, vecPsi2Norm_def, heVec ht, ← vecPsi2Norm_def, hw_vec]
        exact ⟨memVecPsi2_iff.mp hw_mem, le_rfl⟩⟩
  have hwin : (fun ω ↦ ‖inputWindow (fun s ↦ u s ω) τ τ‖) =
      fun _ ↦ Real.sqrt ((τ : ℝ) + 1) * Real.sqrt 2 := funext fun ω ↦ by
    have hsq_b : ∀ b : Bool × Bool, ‖w b‖ ^ 2 = 2 := fun ⟨b1, b2⟩ ↦ by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, (hw_coord _).1, (hw_coord _).2]
      cases b1 <;> cases b2 <;> norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), norm_inputWindow_sq]
    simp [fun i : Fin (τ + 1) ↦ congrFun (hu_eq (by omega : τ - i.val < T)) ω, hsq_b,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (τ : ℝ) + 1)]
  have hpsi : psiOrliczNorm 2 (fun ω ↦ ‖inputWindow (fun s ↦ u s ω) τ τ‖) μ =
      Real.sqrt ((τ : ℝ) + 1) * Real.sqrt (2 / Real.log 2) := by
    rw [hwin, psiOrliczNorm_const zero_lt_two _ μ, abs_of_pos (by positivity),
      ← Real.sqrt_eq_rpow, mul_div_assoc, ← Real.sqrt_div zero_le_two]
  exact ⟨μ, inferInstance, u, Real.sqrt (2 / Real.log 3), rfl, hDir, hpsi,
    hpsi ▸ mul_lt_mul_of_pos_left (by rwa [hw_vec, hw_norm] at hw_lt) (by positivity)⟩

end InputWindowSubgaussian

/-! ### 2. Feature-Projection Moment Bounds and Condition-Ratio Lower Bound -/

section FeatureMomentsAndConditionRatio

/-- Any matrix on `frobeniusSphere r M` has positive dimensions `1 ≤ r` and `1 ≤ M`. -/
theorem pos_of_mem_frobeniusSphere {r M : ℕ} {Z : Matrix (Fin r) (Fin M) ℝ}
    (hZ : Z ∈ frobeniusSphere r M) : 1 ≤ r ∧ 1 ≤ M := by
  have hnorm : ‖Z‖ = 1 := mem_frobeniusSphere_iff.mp hZ
  refine ⟨Nat.pos_of_ne_zero fun hr ↦ ?_, Nat.pos_of_ne_zero fun hM ↦ ?_⟩
  · subst hr; have h0 : Z = 0 := Matrix.ext fun i ↦ Fin.elim0 i; simp [h0] at hnorm
  · subst hM; have h0 : Z = 0 := Matrix.ext fun _ j ↦ Fin.elim0 j; simp [h0] at hnorm

section FeatureBounds

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m M r τ T : ℕ}
  {U : Set (EuclideanSpace ℝ (Fin m))}
  {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
  {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {Lφ lam σu : ℝ}

private lemma measurable_norm_proj (hBasis : IsExcitingBasis μ U φ u T Lφ lam)
    (hInputs : HasNormSubgaussianInputs μ U u T σu) {t : ℕ} (ht : t < T)
    (Z : Matrix (Fin r) (Fin M) ℝ) :
    Measurable (fun ω ↦ ‖Z.toEuclideanLin (basisMap φ (inputWindow (fun s ↦ u s ω) τ t))‖) :=
  continuous_norm.measurable.comp (Z.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
    (hBasis.measurable_basisMap_inputWindow fun s hs ↦ hInputs.measurable_u s (by omega)))

/-- Sub-Gaussian Orlicz norm bound for `‖Z.toEuclideanLin (basisMap φ (inputWindow ...))‖`. -/
theorem psiOrliczNorm_norm_toEuclideanLin_basisMap_le (h0 : 0 ∈ U)
    (hBasis : IsExcitingBasis μ U φ u T Lφ lam) (hInputs : HasNormSubgaussianInputs μ U u T σu)
    {t : ℕ} (ht : t ∈ Finset.Ico τ T) (Z : Matrix (Fin r) (Fin M) ℝ) :
    MemOrliczPsi 2
        (fun ω ↦ ‖Z.toEuclideanLin (basisMap φ (inputWindow (fun s ↦ u s ω) τ t))‖) μ ∧
      psiOrliczNorm 2
        (fun ω ↦ ‖Z.toEuclideanLin (basisMap φ (inputWindow (fun s ↦ u s ω) τ t))‖) μ ≤
        ‖Z‖ * Real.sqrt M * Lφ * Real.sqrt ((τ : ℝ) + 1) * σu := by
  have htT : t < T := (Finset.mem_Ico.mp ht).2
  obtain ⟨hmem_w, hle_w⟩ := psiOrliczNorm_norm_inputWindow_le hInputs (Finset.mem_Ico.mp ht).1 htT
  have hLφ := hBasis.Lφ_pos
  set c : ℝ := ‖Z‖ * Real.sqrt M * Lφ
  have hc_nn : 0 ≤ c := by positivity
  have hdom := hmem_w.const_mul zero_lt_two c
  have hpt : ∀ ω, |‖Z.toEuclideanLin (basisMap φ (inputWindow (fun s ↦ u s ω) τ t))‖| ≤
      |c * ‖inputWindow (fun s ↦ u s ω) τ t‖| := fun ω ↦ by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg hc_nn (norm_nonneg _))]
    exact (norm_toEuclideanLin_le_frobenius Z _).trans ((mul_le_mul_of_nonneg_left
      (hBasis.norm_basisMap_le h0 fun j ↦ by
        rw [inputWindow_ofLp]; exact hInputs.u_mem (t - j.val) (by omega) ω)
      (norm_nonneg Z)).trans_eq (by dsimp [c]; ring))
  refine ⟨ne_top_of_le_ne_top hdom (eOrliczPsiNorm_mono_ae zero_lt_two (ae_of_all _ hpt)),
    (psiOrliczNorm_mono_ae zero_lt_two hdom (ae_of_all _ hpt)).trans ?_⟩
  rw [psiOrliczNorm_const_mul zero_lt_two c, abs_of_nonneg hc_nn]
  exact (mul_le_mul_of_nonneg_left hle_w hc_nn).trans_eq (by dsimp [c]; ring)

/-- Persistent-excitation second-moment lower bound
`lam ^ 2 * ‖Z‖ ^ 2 ≤ ∫ ω, ‖Z.toEuclideanLin (basisMap φ (inputWindow (u · ω) τ t))‖ ^ 2 ∂μ`. -/
theorem lam_sq_mul_frobenius_sq_le_integral_norm_sq (h0 : 0 ∈ U)
    (hBasis : IsExcitingBasis μ U φ u T Lφ lam) (hInputs : HasNormSubgaussianInputs μ U u T σu)
    {t : ℕ} (ht : t ∈ Finset.Ico τ T) (Z : Matrix (Fin r) (Fin M) ℝ) :
    lam ^ 2 * ‖Z‖ ^ 2 ≤
      ∫ ω, ‖Z.toEuclideanLin (basisMap φ (inputWindow (fun s ↦ u s ω) τ t))‖ ^ 2 ∂μ := by
  have := hInputs.isProbabilityMeasure; have htT : t < T := (Finset.mem_Ico.mp ht).2
  obtain ⟨hmem_w, _⟩ := psiOrliczNorm_norm_inputWindow_le hInputs (Finset.mem_Ico.mp ht).1 htT
  have hg_meas : Measurable (fun ω ↦ Real.sqrt M * Lφ * ‖inputWindow (fun s ↦ u s ω) τ t‖) :=
    measurable_const.mul ((measurable_inputWindow_of_le fun s hs ↦
      hInputs.measurable_u s (lt_of_le_of_lt hs htT)).norm)
  have hΦ_lp : MemLp (fun ω ↦ basisMap φ (inputWindow (fun s ↦ u s ω) τ t)) 2 μ :=
    (show MemLp (fun ω ↦ Real.sqrt M * Lφ * ‖inputWindow (fun s ↦ u s ω) τ t‖) 2 μ by
      simpa using MemOrliczPsi.memLp zero_lt_two hg_meas.aestronglyMeasurable
        (hmem_w.const_mul zero_lt_two (Real.sqrt M * Lφ)) 2).mono'
      (hBasis.measurable_basisMap_inputWindow fun s hs ↦
        hInputs.measurable_u s (lt_of_le_of_lt hs htT)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ hBasis.norm_basisMap_le h0 fun j ↦ by
        rw [inputWindow_ofLp]; exact hInputs.u_mem (t - j.val) (by omega) ω)
  rw [integral_norm_mulVec_sq hΦ_lp Z]
  exact mul_frobenius_sq_le_trace_of_posSemidef_sub (hBasis.posSemidef_gram t ht) Z

/-- Uniform squared lower bound `1 / 2 ≤ (conditionRatio M τ Lφ σu lam) ^ 2`. -/
theorem half_le_conditionRatio_sq (h0 : 0 ∈ U) (hM : 1 ≤ M) (hτ : 1 ≤ τ) (hT : τ < T)
    (hBasis : IsExcitingBasis μ U φ u T Lφ lam) (hInputs : HasNormSubgaussianInputs μ U u T σu) :
    1 / 2 ≤ (conditionRatio M τ Lφ σu lam) ^ 2 := by
  have := hInputs.isProbabilityMeasure
  let Z : Matrix (Fin 1) (Fin M) ℝ := Matrix.of (fun _ j ↦ if j = ⟨0, hM⟩ then 1 else 0)
  have hZ_sq : ‖Z‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_eq_sum, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    simp [Z, apply_ite (fun x : ℝ ↦ x ^ 2)]
  have hZ_norm : ‖Z‖ = 1 := by nlinarith [norm_nonneg Z]
  have ht : τ ∈ Finset.Ico τ T := Finset.mem_Ico.mpr ⟨le_rfl, hT⟩
  have hlow := lam_sq_mul_frobenius_sq_le_integral_norm_sq h0 hBasis hInputs ht Z
  obtain ⟨hmem_Z, hpsi_Z⟩ := psiOrliczNorm_norm_toEuclideanLin_basisMap_le h0 hBasis hInputs ht Z
  have hup := (integral_sq_le_psiOrliczNorm_two_sq
    (measurable_norm_proj hBasis hInputs hT Z).aestronglyMeasurable hmem_Z).trans
    (pow_le_pow_left₀ (psiOrliczNorm_nonneg 2 _ μ) hpsi_Z 2)
  rw [hZ_sq, mul_one] at hlow; rw [hZ_norm, one_mul] at hup
  have hτ1 : (τ : ℝ) + 1 ≤ 2 * (τ : ℝ) := by linarith [show (1 : ℝ) ≤ (τ : ℝ) by exact_mod_cast hτ]
  have hrhs : (Real.sqrt M * Lφ * Real.sqrt ((τ : ℝ) + 1) * σu) ^ 2 ≤
      2 * ((M : ℝ) * (τ : ℝ) * Lφ ^ 2 * σu ^ 2) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M), Real.sq_sqrt (by positivity)]
    nlinarith [show (0 : ℝ) ≤ (M : ℝ) * Lφ ^ 2 * σu ^ 2 by positivity]
  rw [conditionRatio_def, div_pow, mul_pow, mul_pow,
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg τ)),
    div_le_div_iff₀ two_pos (pow_pos hBasis.lam_pos 2)]
  linarith [hlow.trans (hup.trans hrhs)]

/-- Uniform lower bound `1 / √2 ≤ conditionRatio M τ Lφ σu lam`. -/
theorem inv_sqrt_two_le_conditionRatio (h0 : 0 ∈ U) (hM : 1 ≤ M) (hτ : 1 ≤ τ) (hT : τ < T)
    (hBasis : IsExcitingBasis μ U φ u T Lφ lam) (hInputs : HasNormSubgaussianInputs μ U u T σu) :
    1 / Real.sqrt 2 ≤ conditionRatio M τ Lφ σu lam := by
  have hsq := Real.sqrt_le_sqrt (half_le_conditionRatio_sq h0 hM hτ hT hBasis hInputs)
  rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq
    (conditionRatio_pos hM hτ hBasis.Lφ_pos hInputs.σu_pos hBasis.lam_pos).le] at hsq

end FeatureBounds

end FeatureMomentsAndConditionRatio

/-! ### 3. Expected Signed Margin Lower Bound -/

section ExpectedSignedMargin

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n m d r M τ T : ℕ}
  {U : Set (EuclideanSpace ℝ (Fin m))}
  {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
  {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {Lφ lam σu : ℝ}

/-- First-moment persistent-excitation lower bound
`lam / (18 * ν ^ 3) ≤ ∫ ω, ‖Z.toEuclideanLin (Φ_t ω)‖ ∂μ` for `Z ∈ frobeniusSphere r M`. -/
theorem integral_norm_toEuclideanLin_basisMap_ge (h0 : 0 ∈ U) (hτ : 1 ≤ τ)
    (hBasis : IsExcitingBasis μ U φ u T Lφ lam) (hInputs : HasNormSubgaussianInputs μ U u T σu)
    {t : ℕ} (ht : t ∈ Finset.Ico τ T) {Z : Matrix (Fin r) (Fin M) ℝ}
    (hZ : Z ∈ frobeniusSphere r M) :
    lam / (18 * (conditionRatio M τ Lφ σu lam) ^ 3) ≤
      ∫ ω, ‖Z.toEuclideanLin (basisMap φ (inputWindow (fun s ↦ u s ω) τ t))‖ ∂μ := by
  have := hInputs.isProbabilityMeasure; obtain ⟨_, hM⟩ := pos_of_mem_frobeniusSphere hZ
  have hZ1 : ‖Z‖ = 1 := mem_frobeniusSphere_iff.mp hZ; have htT : t < T := (Finset.mem_Ico.mp ht).2
  have hlam := hBasis.lam_pos; have hLφ := hBasis.Lφ_pos; have hσu := hInputs.σu_pos
  set ν : ℝ := conditionRatio M τ Lφ σu lam
  have hν_pos : 0 < ν := conditionRatio_pos hM hτ hLφ hσu hlam
  set X : Ω → ℝ := fun ω ↦ ‖Z.toEuclideanLin (basisMap φ (inputWindow (fun s ↦ u s ω) τ t))‖
  have hX_meas : Measurable X := measurable_norm_proj hBasis hInputs htT Z
  obtain ⟨hmemX, hpsiX⟩ := psiOrliczNorm_norm_toEuclideanLin_basisMap_le h0 hBasis hInputs ht Z
  rw [hZ1, one_mul] at hpsiX
  have hpsi_ν : psiOrliczNorm 2 X μ ≤ Real.sqrt 2 * lam * ν := hpsiX.trans <| by
    have hτ1 : Real.sqrt ((τ : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt τ := by
      rw [← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt (by linarith [show (1 : ℝ) ≤ (τ : ℝ) by exact_mod_cast hτ])
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ1 (by positivity))
      hσu.le).trans_eq ?_
    dsimp [ν]; rw [conditionRatio_def, Real.sqrt_mul (Nat.cast_nonneg M)]; field_simp [hlam.ne']
  have hmemX_sq := memOrliczPsi_two_iff_memOrliczPsi_one_sq.mp hmemX
  have hX_int := hmemX.integrable zero_lt_two hX_meas.aestronglyMeasurable
  have hX2_int := hmemX_sq.integrable zero_lt_one (hX_meas.pow_const 2).aestronglyMeasurable
  have hX_lp : MemLp X 2 μ := by
    simpa using MemOrliczPsi.memLp zero_lt_two hX_meas.aestronglyMeasurable hmemX 2
  have hX2_lp : MemLp (fun ω ↦ (X ω) ^ 2) 2 μ := by
    simpa using MemOrliczPsi.memLp zero_lt_one
      (hX_meas.pow_const 2).aestronglyMeasurable hmemX_sq 2
  have hX3_int : Integrable (fun ω ↦ (X ω) ^ 3) μ :=
    (hX_lp.integrable_mul hX2_lp).congr (ae_of_all _ fun _ ↦ by simp only [Pi.mul_apply]; ring)
  have h2_low : lam ^ 2 ≤ ∫ ω, (X ω) ^ 2 ∂μ := by
    simpa only [hZ1, one_pow, mul_one] using
      lam_sq_mul_frobenius_sq_le_integral_norm_sq h0 hBasis hInputs ht Z
  have h1_pos : 0 < ∫ ω, X ω ∂μ :=
    lt_of_le_of_ne (integral_nonneg fun _ ↦ norm_nonneg _) fun h0_eq ↦ by
      have hae : X =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun _ ↦ norm_nonneg _) hX_int).mp h0_eq.symm
      rw [integral_eq_zero_of_ae (hae.mono fun ω hω ↦ by simp [hω])] at h2_low
      linarith [pow_pos hlam 2]
  have hcs : (∫ ω, (X ω) ^ 2 ∂μ) ^ 2 ≤ (∫ ω, X ω ∂μ) * ∫ ω, (X ω) ^ 3 ∂μ := by
    set a : ℝ := (∫ ω, (X ω) ^ 2 ∂μ) / (∫ ω, X ω ∂μ)
    have h0le : 0 ≤ ∫ ω, ((a ^ 2 * X ω - 2 * a * (X ω) ^ 2) + (X ω) ^ 3) ∂μ :=
      integral_nonneg fun ω ↦ (show (a ^ 2 * X ω - 2 * a * (X ω) ^ 2) + (X ω) ^ 3 =
        X ω * (X ω - a) ^ 2 by ring) ▸ mul_nonneg (norm_nonneg _) (sq_nonneg _)
    have h1 := integral_add ((hX_int.const_mul (a ^ 2)).sub (hX2_int.const_mul (2 * a))) hX3_int
    have h2 := integral_sub (hX_int.const_mul (a ^ 2)) (hX2_int.const_mul (2 * a))
    dsimp only [Pi.sub_apply] at h1; rw [h1, h2, integral_const_mul, integral_const_mul] at h0le
    have hid : (∫ ω, X ω ∂μ) * (a ^ 2 * (∫ ω, X ω ∂μ) - 2 * a * (∫ ω, (X ω) ^ 2 ∂μ) +
        ∫ ω, (X ω) ^ 3 ∂μ) = (∫ ω, X ω ∂μ) * (∫ ω, (X ω) ^ 3 ∂μ) - (∫ ω, (X ω) ^ 2 ∂μ) ^ 2 := by
      dsimp [a]; field_simp [h1_pos.ne']; ring
    linarith [mul_nonneg h1_pos.le h0le]
  have h3_up : ∫ ω, (X ω) ^ 3 ∂μ ≤ 18 * lam ^ 3 * ν ^ 3 := by
    have hrt2 : Real.sqrt 2 ≤ 3 / 2 :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)) ▸ Real.sqrt_le_sqrt (by norm_num)
    have h3eq : (fun ω ↦ (X ω) ^ 3) = fun ω ↦ |X ω| ^ 3 :=
      funext fun ω ↦ by dsimp only [X]; rw [abs_of_nonneg (norm_nonneg _)]
    have hstep1 := (h3eq ▸ integral_abs_cube_le_six_mul_psiOrliczNorm_two_cube
      hX_meas.aestronglyMeasurable hmemX).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (psiOrliczNorm_nonneg 2 X μ) hpsi_ν 3) (by norm_num))
    have hpow : 6 * (Real.sqrt 2 * lam * ν) ^ 3 = 12 * Real.sqrt 2 * (lam ^ 3 * ν ^ 3) := by
      rw [mul_pow, mul_pow, pow_succ (Real.sqrt 2) 2, Real.sq_sqrt zero_le_two]; ring
    exact hstep1.trans ((hpow ▸ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrt2
      (by norm_num)) (by positivity)).trans_eq (by ring))
  have hlam4 : lam ^ 4 ≤ (∫ ω, X ω ∂μ) * (18 * lam ^ 3 * ν ^ 3) :=
    (show lam ^ 4 = (lam ^ 2) ^ 2 by ring) ▸ (pow_le_pow_left₀ (sq_nonneg lam) h2_low 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left h3_up h1_pos.le))
  rw [div_le_iff₀ (by positivity : 0 < 18 * ν ^ 3)]; nlinarith [pow_pos hlam 3]

/-- Expected signed margin lower bound on the consecutive `Bernoulli(p)` attack-free gate window
`{∀ k ∈ Finset.Icc 1 τ, ξ (t - k) = 0}` for `Z ∈ frobeniusSphere r M` and `t ∈ Finset.Ico τ T`. -/
theorem integral_signedMarginTerm_attackFree_ge {ξ : ℕ → Ω → ℝ} {p : ℝ}
    (h0 : 0 ∈ U) (hτ : 1 ≤ τ) (hBasis : IsExcitingBasis μ U φ u T Lφ lam)
    (hInputs : HasNormSubgaussianInputs μ U u T σu) (hξ_meas : ∀ s < T, Measurable (ξ s))
    (hξ_bern : ∀ s < T, (∀ ω, ξ s ω = 0 ∨ ξ s ω = 1) ∧ μ.real {ω | ξ s ω = 1} = p)
    (hξ_indep : iIndepFun (fun i : Fin T ↦ ξ i.val) μ)
    (hξu : IndepFun (fun ω (i : Fin T) ↦ ξ i.val ω) (fun ω (i : Fin T) ↦ u i.val ω) μ)
    (hp : p < 1 / (2 * (τ : ℝ))) {t : ℕ} (ht : t ∈ Finset.Ico τ T)
    {Z : Matrix (Fin r) (Fin M) ℝ} (hZ : Z ∈ frobeniusSphere r M) :
    (2 * (1 - p) ^ τ - 1) * lam / (18 * (conditionRatio M τ Lφ σu lam) ^ 3) ≤
      ∫ ω, signedIndicator (∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0) *
        ‖Z.toEuclideanLin (basisMap φ (inputWindow (fun s ↦ u s ω) τ t))‖ ∂μ := by
  have := hInputs.isProbabilityMeasure
  have hτ_le : τ ≤ t := (Finset.mem_Ico.mp ht).1; have htT : t < T := (Finset.mem_Ico.mp ht).2
  have hind : IndepFun (fun ω ↦ signedIndicator (∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0))
      (fun ω ↦ ‖Z.toEuclideanLin (basisMap φ (inputWindow (fun s ↦ u s ω) τ t))‖) μ :=
    ((indepFun_inputWindow_attackFreeIndicator hξu htT).comp
      (continuous_norm.measurable.comp
        (Z.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
          (measurable_basisMap hBasis.measurable_φ measurable_id))) measurable_id).symm
  rw [hind.integral_fun_mul_eq_mul_integral
      (measurable_signedIndicator_attackFreeWindow hξ_meas htT).aestronglyMeasurable
      (measurable_norm_proj hBasis hInputs htT Z).aestronglyMeasurable,
    integral_signedIndicator_attackFreeWindow hξ_meas hξ_bern hξ_indep hτ_le htT, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (integral_norm_toEuclideanLin_basisMap_ge h0 hτ hBasis hInputs ht hZ)
    (two_mul_one_sub_attack_pow_sub_one_pos hτ hp).le

/-- Pointwise expected signed margin lower bound
`(2 * (1 - p) ^ τ - 1) * lam / (18 * ν ^ 3) ≤ ∫ ω, signedIndicator (W_t^{(τ)} = 0) * ‖Z Φ_t‖ ∂μ`. -/
theorem integral_signedMarginTerm_ge
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r)}
    (hf : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin d) ↦ f p.1 p.2.1 p.2.2))
    (hg : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ g p.1 p.2))
    (ρ : ℝ) {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {p : ℝ}
    (hx₀ : Measurable x₀) (hw : ∀ s < T, Measurable (w s))
    (h0 : 0 ∈ U) (hBasis : IsExcitingBasis μ U φ u T Lφ lam)
    (hInputs : HasNormSubgaussianInputs μ U u T σu) (hAtt : HasBoundedAttackProb μ x₀ u w τ T p)
    {t : ℕ} (ht : t ∈ Finset.Ico τ T) {Z : Matrix (Fin r) (Fin M) ℝ}
    (hZ : Z ∈ frobeniusSphere r M) :
    (2 * (1 - p) ^ τ - 1) * lam / (18 * (conditionRatio M τ Lφ σu lam) ^ 3) ≤
      ∫ ω, signedIndicator
          (disturbanceResidual f g ρ (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) τ t = 0) *
        ‖Z.toEuclideanLin (basisMap φ (inputWindow (fun s ↦ u s ω) τ t))‖ ∂μ := by
  have := hInputs.isProbabilityMeasure; have hτ_le : τ ≤ t := (Finset.mem_Ico.mp ht).1
  have htT : t < T := (Finset.mem_Ico.mp ht).2
  obtain ⟨ξ, hξ_meas, hξ_bern, hξ_indep, hξu, _, hξw⟩ := hAtt.exists_bernoulli
  let uC : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun s ω ↦ if s < T then u s ω else 0
  let wC : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦ if s < T then w s ω else 0
  have hcl {E : Type} [Zero E] [MeasurableSpace E] (v : ℕ → Ω → E)
      (hv : ∀ s < T, Measurable (v s)) (s : ℕ) :
      Measurable (fun ω ↦ if s < T then v s ω else 0) := by
    by_cases hs : s < T
    · simp only [hs, ↓reduceIte]; exact hv s hs
    · simp only [hs, ↓reduceIte]; exact measurable_const
  have hW_eq : (fun ω ↦ disturbanceResidual f g ρ (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) τ t) =
      fun ω ↦ disturbanceResidual f g ρ (x₀ ω) (fun s ↦ uC s ω) (fun s ↦ wC s ω) τ t := by
    ext ω; rw [disturbanceResidual_def, disturbanceResidual_def]; dsimp only
    have hu : ∀ s ≤ t, u s ω = uC s ω := fun s hs ↦ (ite_eq_left (by omega : s < T)).symm
    have hw' : ∀ s < t, w s ω = wC s ω := fun s hs ↦ (ite_eq_left (by omega : s < T)).symm
    rw [Finset.sum_congr rfl (fun k hk ↦ by
        have := Finset.mem_Icc.mp hk; rw [hw' (t - k) (by omega)]),
      disturbedRollout_congr rfl (fun s hs ↦ hu s (by omega)) (fun s hs ↦ hw' s (by omega)),
      disturbedOutput_congr hu hw', cleanOutput_apply, cleanOutput_apply,
      show (fun j : Fin τ ↦ u (t - τ + j.val) ω) = fun j : Fin τ ↦ uC (t - τ + j.val) ω from
        funext fun j ↦ hu _ (by omega), hu t le_rfl]
  have hW_meas := hW_eq ▸ measurable_disturbanceResidual hf hg ρ hx₀
    (hcl u hInputs.measurable_u) (hcl w hw) τ t
  obtain ⟨hmemX, _⟩ := psiOrliczNorm_norm_toEuclideanLin_basisMap_le h0 hBasis hInputs ht Z
  have hmeasX := measurable_norm_proj hBasis hInputs htT Z
  have hintX := hmemX.integrable zero_lt_two hmeasX.aestronglyMeasurable
  have hmeas_indW : Measurable (fun ω ↦ signedIndicator
      (disturbanceResidual f g ρ (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) τ t = 0)) := by
    classical
    rw [show (fun ω ↦ signedIndicator
        (disturbanceResidual f g ρ (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω) τ t = 0)) =
      fun ω ↦ if ω ∈ {ω' | disturbanceResidual f g ρ (x₀ ω')
        (fun s ↦ u s ω') (fun s ↦ w s ω') τ t = 0} then (1 : ℝ) else -1 by
        ext ω; rw [signedIndicator_def]; rfl]
    exact Measurable.ite (measurableSet_eq_fun hW_meas measurable_const)
      measurable_const measurable_const
  refine (integral_signedMarginTerm_attackFree_ge h0 hAtt.τ_pos hBasis hInputs
    hξ_meas hξ_bern hξ_indep hξu hAtt.p_lt ht hZ).trans (integral_mono
    (hintX.mono' ((measurable_signedIndicator_attackFreeWindow hξ_meas htT).mul
        hmeasX).aestronglyMeasurable (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs]))
    (hintX.mono' (hmeas_indW.mul hmeasX).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs]))
    fun ω ↦ mul_le_mul_of_nonneg_right (signedIndicator_mono fun hω ↦
      disturbanceResidual_eq_zero_of_window_zero f g ρ (x₀ ω) (fun s ↦ u s ω) (fun s ↦ w s ω)
        fun k hk ↦ by
          have := Finset.mem_Icc.mp hk; exact hξw (t - k) (by omega) ω (hω k hk)) (norm_nonneg _))

end ExpectedSignedMargin

/-! ### 4. Fixed-Direction High-Probability Signed Margin Bound and Attack-Rate Counterexample -/

section FixedDirectionMargin

private lemma exp_half_le_two : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-1 / 2 : ℝ))
    (Real.exp_nonneg (1 / 2 : ℝ))
  rw [← Real.exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.exp_zero] at h; linarith

private lemma bounded_abs_one_psi2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (hbdd : ∀ ω, |X ω| ≤ 1) :
    MemOrliczPsi 2 X μ ∧ psiOrliczNorm 2 X μ ≤ 2 := by
  have hexp14 : Real.exp ((1 : ℝ) / 4) ≤ 2 :=
    (Real.exp_le_exp.mpr (by norm_num)).trans exp_half_le_two
  have hpt : ∀ ω, Real.exp ((X ω) ^ 2 / 2 ^ 2) ≤ 2 := fun ω ↦ (Real.exp_le_exp.mpr (by
    have hsq : (X ω) ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hbdd ω) 2
    linarith)).trans hexp14
  have hint : Integrable (fun ω ↦ Real.exp ((X ω) ^ 2 / 2 ^ 2)) μ :=
    (integrable_const (2 : ℝ)).mono' ((Real.continuous_exp.comp
      ((continuous_pow 2).div_const (2 ^ 2))).comp_aestronglyMeasurable hX.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hpt ω)
  exact (psiOrliczNorm_two_le_iff_integral_exp_sq_le_two hX.aestronglyMeasurable two_pos).mpr
    ⟨hint, (integral_mono hint (integrable_const 2) hpt).trans_eq (by simp)⟩

private lemma card_strideIdx_le (τ T r₀ : ℕ) (hT : 2 * τ ≤ T) (hτ : 1 ≤ τ) :
    (Fintype.card (StrideIdx τ T r₀) : ℝ) ≤ 2 * (T : ℝ) / ((τ : ℝ) + 1) := by
  let qMap : StrideIdx τ T r₀ → Fin (T / (τ + 1) + 1) :=
    fun t ↦ ⟨t.1.val / (τ + 1), Nat.lt_succ_of_le (Nat.div_le_div_right t.1.isLt.le)⟩
  have hq_inj : Function.Injective qMap := fun t₁ t₂ heq ↦ Subtype.ext <| Fin.ext <| by
    have h1 := Nat.div_add_mod t₁.1.val (τ + 1); have h2 := Nat.div_add_mod t₂.1.val (τ + 1)
    rw [show t₁.1.val / (τ + 1) = t₂.1.val / (τ + 1) from congrArg Fin.val heq, t₁.2.2] at h1
    rw [t₂.2.2] at h2; omega
  have h1 : (Fintype.card (StrideIdx τ T r₀) : ℝ) ≤ ((T / (τ + 1) : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Fintype.card_le_of_injective qMap hq_inj).trans_eq (Fintype.card_fin _)
  have h2 : ((T / (τ + 1) : ℕ) : ℝ) ≤ (T : ℝ) / ((τ : ℝ) + 1) :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self T (τ + 1))
  have h3 : 1 ≤ (T : ℝ) / ((τ : ℝ) + 1) :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast (by omega : 1 * (τ + 1) ≤ T))
  linarith [show (T : ℝ) / ((τ : ℝ) + 1) + (T : ℝ) / ((τ : ℝ) + 1) =
    2 * (T : ℝ) / ((τ : ℝ) + 1) by ring]

private lemma sum_ico_eq_sum_stride {E : Type*} [AddCommMonoid E] (τ T : ℕ) (f : ℕ → E) :
    ∑ t ∈ Finset.Ico τ T, f t = ∑ r₀ ∈ Finset.range (τ + 1), ∑ t : StrideIdx τ T r₀, f t.1.val := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.Ico τ T) (t := Finset.range (τ + 1))
    (fun t _ ↦ Finset.mem_range.mpr (Nat.mod_lt t (Nat.succ_pos τ))) f]
  exact Finset.sum_congr rfl fun r₀ _ ↦ Finset.sum_bij
    (fun t ht ↦ ⟨⟨t, (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).2⟩,
      (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).1, (Finset.mem_filter.mp ht).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ congrArg (fun x ↦ x.1.val) heq)
    (fun t _ ↦ ⟨t.1.val, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨t.2.1, t.1.isLt⟩, t.2.2⟩, Subtype.ext (Fin.ext rfl)⟩)
    (fun _ _ ↦ rfl)

section AttackFreeMarginConcentration

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m r M τ T : ℕ}
  {U : Set (EuclideanSpace ℝ (Fin m))}
  {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
  {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {Lφ lam σu : ℝ}

/-- Measurability of the attack-free signed margin sum driven by indicators `ξ`. -/
theorem measurable_attackFree_signedMarginSum (hBasis : IsExcitingBasis μ U φ u T Lφ lam)
    (hInputs : HasNormSubgaussianInputs μ U u T σu) {ξ : ℕ → Ω → ℝ}
    (hξ_meas : ∀ s < T, Measurable (ξ s)) (Z : Matrix (Fin r) (Fin M) ℝ) :
    Measurable (fun ω ↦ ∑ t ∈ Finset.Ico τ T,
      signedIndicator (∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0) *
        ‖Z.toEuclideanLin (basisMap φ (inputWindow (fun s ↦ u s ω) τ t))‖) :=
  Finset.measurable_sum _ fun _ ht ↦
    (measurable_signedIndicator_attackFreeWindow hξ_meas (Finset.mem_Ico.mp ht).2).mul
      (measurable_norm_proj hBasis hInputs (Finset.mem_Ico.mp ht).2 Z)

/-- Fixed-direction high-probability concentration for the measurable attack-free signed margin sum
driven by `Bernoulli(p)` attack indicators `ξ` under `2 * τ ≤ T` and `δ ∈ Set.Ioc 0 1`. -/
theorem prob_attackFree_signedMarginSum_ge_fixed (h0 : 0 ∈ U) (hT : 2 * τ ≤ T) (hτ : 1 ≤ τ)
    (hBasis : IsExcitingBasis μ U φ u T Lφ lam) (hInputs : HasNormSubgaussianInputs μ U u T σu)
    {ξ : ℕ → Ω → ℝ} {p : ℝ} (hp : p < 1 / (2 * (τ : ℝ)))
    (hξ_meas : ∀ s < T, Measurable (ξ s))
    (hξ_bern : ∀ s < T, (∀ ω, ξ s ω = 0 ∨ ξ s ω = 1) ∧ μ.real {ω | ξ s ω = 1} = p)
    (hξ_indep : iIndepFun (fun i : Fin T ↦ ξ i.val) μ)
    (hξu : IndepFun (fun ω (i : Fin T) ↦ ξ i.val ω) (fun ω (i : Fin T) ↦ u i.val ω) μ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) {Z : Matrix (Fin r) (Fin M) ℝ} (hZ : Z ∈ frobeniusSphere r M)
    (htime : 2293235712 * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
      (2 * (1 - p) ^ τ - 1) ^ 2 * Real.log (1 / δ)) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | (2 * (1 - p) ^ τ - 1) * lam * (T : ℝ) /
        (72 * (conditionRatio M τ Lφ σu lam) ^ 3) ≤
      ∑ t ∈ Finset.Ico τ T, signedIndicator (∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0) *
        ‖Z.toEuclideanLin (basisMap φ (inputWindow (fun s ↦ u s ω) τ t))‖} := by
  have := hInputs.isProbabilityMeasure; have hlam := hBasis.lam_pos
  have hLφ := hBasis.Lφ_pos; have hσu := hInputs.σu_pos
  obtain ⟨_, hM⟩ := pos_of_mem_frobeniusSphere hZ
  have hq_pos : 0 < 2 * (1 - p) ^ τ - 1 := two_mul_one_sub_attack_pow_sub_one_pos hτ hp
  set q : ℝ := 2 * (1 - p) ^ τ - 1; set ν : ℝ := conditionRatio M τ Lφ σu lam
  have hν_pos : 0 < ν := conditionRatio_pos hM hτ hLφ hσu hlam
  let Y : ℕ → Ω → ℝ := fun t ω ↦ signedIndicator (∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0) *
    ‖Z.toEuclideanLin (basisMap φ (inputWindow (fun s ↦ u s ω) τ t))‖
  let Wc : ℕ → Ω → ℝ := fun t ω ↦ Y t ω - ∫ x, Y t x ∂μ
  set Stot : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.Ico τ T, Wc t ω
  have hZ1 : ‖Z‖ = 1 := mem_frobeniusSphere_iff.mp hZ
  set B₀ : ℝ := Real.sqrt M * Lφ * Real.sqrt ((τ : ℝ) + 1) * σu
  classical
  let HZ : (Fin (τ + 1) → EuclideanSpace ℝ (Fin m) × ℝ) → ℝ := fun win ↦
    (if ∀ j : Fin (τ + 1), 1 ≤ j.val → (win j).2 = 0 then (1 : ℝ) else -1) *
      ‖Z.toEuclideanLin (basisMap φ (WithLp.toLp 2 (fun j ↦ (win j).1)))‖
  have hHZ_meas : Measurable HZ := by
    have hset : MeasurableSet {win : Fin (τ + 1) → EuclideanSpace ℝ (Fin m) × ℝ |
        ∀ j : Fin (τ + 1), 1 ≤ j.val → (win j).2 = 0} := by
      rw [show {win : Fin (τ + 1) → EuclideanSpace ℝ (Fin m) × ℝ |
          ∀ j : Fin (τ + 1), 1 ≤ j.val → (win j).2 = 0} =
        ⋂ j ∈ Finset.univ.filter (fun j : Fin (τ + 1) ↦ 1 ≤ j.val), {win | (win j).2 = 0} by
          ext; simp]
      exact Finset.measurableSet_biInter _ fun _ _ ↦
        measurableSet_eq_fun (measurable_snd.comp (measurable_pi_apply _)) measurable_const
    exact (Measurable.ite hset measurable_const measurable_const).mul
      (continuous_norm.measurable.comp
        (Z.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
          (measurable_basisMap hBasis.measurable_φ ((WithLp.measurable_toLp 2 _).comp
            (Measurable.of_eval fun j ↦ measurable_fst.comp (measurable_pi_apply j))))))
  have hY_eq_HZ : ∀ t ω,
      Y t ω = HZ (fun j : Fin (τ + 1) ↦ (u (t - j.val) ω, ξ (t - j.val) ω)) := fun t ω ↦ by
    have hiff : (∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0) ↔
        (∀ j : Fin (τ + 1), 1 ≤ j.val → ξ (t - j.val) ω = 0) :=
      ⟨fun hk j hj ↦ hk j.val (Finset.mem_Icc.mpr ⟨hj, Nat.lt_succ_iff.mp j.isLt⟩),
       fun hj k hk ↦ hj ⟨k, Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2⟩ (Finset.mem_Icc.mp hk).1⟩
    simp only [Y, HZ, signedIndicator_def, inputWindow_def, hiff]
  have hY_meas : ∀ t ∈ Finset.Ico τ T, Measurable (Y t) := fun t ht ↦
    (measurable_signedIndicator_attackFreeWindow hξ_meas (Finset.mem_Ico.mp ht).2).mul
      (measurable_norm_proj hBasis hInputs (Finset.mem_Ico.mp ht).2 Z)
  have hWc_prop : ∀ t ∈ Finset.Ico τ T, ∫ ω, Wc t ω ∂μ = 0 ∧
      MemOrliczPsi 2 (Wc t) μ ∧ psiOrliczNorm 2 (Wc t) μ ≤ 2 * B₀ := fun t ht ↦ by
    obtain ⟨hmemX, hleX⟩ := psiOrliczNorm_norm_toEuclideanLin_basisMap_le h0 hBasis hInputs ht Z
    rw [hZ1, one_mul] at hleX
    have hpt : ∀ ω, |Y t ω| ≤
        |‖Z.toEuclideanLin (basisMap φ (inputWindow (fun s ↦ u s ω) τ t))‖| := fun _ ↦ by simp [Y]
    have hmemY : MemOrliczPsi 2 (Y t) μ :=
      ne_top_of_le_ne_top hmemX (eOrliczPsiNorm_mono_ae zero_lt_two (ae_of_all _ hpt))
    obtain ⟨hmem_c, hle_c⟩ := psiOrliczNorm_sub_integral_le_two_mul one_le_two
      (hY_meas t ht).aestronglyMeasurable hmemY
    refine ⟨?_, hmem_c, hle_c.trans (mul_le_mul_of_nonneg_left
      ((psiOrliczNorm_mono_ae zero_lt_two hmemX (ae_of_all _ hpt)).trans hleX) zero_le_two)⟩
    rw [integral_sub (hmemY.integrable zero_lt_two (hY_meas t ht).aestronglyMeasurable)
      (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hstride_psi2 : ∀ r₀ ∈ Finset.range (τ + 1),
      MemOrliczPsi 2 (fun ω ↦ ∑ t : StrideIdx τ T r₀, Wc t.1.val ω) μ ∧
        psiOrliczNorm 2 (fun ω ↦ ∑ t : StrideIdx τ T r₀, Wc t.1.val ω) μ ≤
          48 * Real.sqrt 2 * Real.sqrt M * Lφ * σu * Real.sqrt T := fun r₀ _ ↦ by
    have hind_r₀ : iIndepFun (fun (t : StrideIdx τ T r₀) ω ↦ Wc t.1.val ω) μ :=
      (iIndepFun_stride_windows (r₀ := r₀) hInputs.measurable_u hξ_meas hInputs.indep_u hξ_indep
        hξu (h := fun (t : StrideIdx τ T r₀) win ↦ HZ win - ∫ x, Y t.1.val x ∂μ)
        (fun _ ↦ hHZ_meas.sub measurable_const)).congr
        fun t ↦ ae_of_all _ fun ω ↦ by simp only [Wc, hY_eq_HZ]
    have hmem_t : ∀ t : StrideIdx τ T r₀, t.1.val ∈ Finset.Ico τ T :=
      fun t ↦ Finset.mem_Ico.mpr ⟨t.2.1, t.1.isLt⟩
    obtain ⟨hmem_s, hle_s⟩ := psiOrliczNorm_two_sum_le_of_iIndepFun hind_r₀
      (fun t ↦ ((hY_meas _ (hmem_t t)).sub measurable_const).aestronglyMeasurable)
      (fun t ↦ (hWc_prop _ (hmem_t t)).2.1) (fun t ↦ (hWc_prop _ (hmem_t t)).1)
    have hsum_sq : ∑ t : StrideIdx τ T r₀, (psiOrliczNorm 2 (Wc t.1.val) μ) ^ 2 ≤
        (2 * (T : ℝ) / ((τ : ℝ) + 1)) * (2 * B₀) ^ 2 :=
      ((Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ (psiOrliczNorm_nonneg 2 _ μ)
        (hWc_prop _ (hmem_t t)).2.2 2).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])).trans
        (mul_le_mul_of_nonneg_right (card_strideIdx_le τ T r₀ hT hτ) (sq_nonneg _))
    refine ⟨hmem_s, hle_s.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_sq)
      (by norm_num)).trans_eq ?_)⟩
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity : 0 ≤ 2 * B₀),
      Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]
    dsimp [B₀]; field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (τ : ℝ) + 1)).ne']; ring
  have hStot_eq : Stot = fun ω ↦ ∑ r₀ ∈ Finset.range (τ + 1),
      ∑ t : StrideIdx τ T r₀, Wc t.1.val ω := funext fun ω ↦ sum_ico_eq_sum_stride τ T (Wc · ω)
  obtain ⟨_, hStot_mem, hle_tot⟩ := memOrliczPsi_two_finset_sum_le (Finset.range (τ + 1))
    (Y := fun r₀ ω ↦ ∑ t : StrideIdx τ T r₀, Wc t.1.val ω)
    (fun r₀ _ ↦ (Finset.measurable_sum _ fun t _ ↦
      (hY_meas _ (Finset.mem_Ico.mpr ⟨t.2.1, t.1.isLt⟩)).sub measurable_const).aestronglyMeasurable)
    (fun r₀ hr₀ ↦ (hstride_psi2 r₀ hr₀).1)
  rw [← hStot_eq] at hStot_mem hle_tot
  set sScale : ℝ := 96 * Real.sqrt 2 * lam * ν * Real.sqrt ((τ : ℝ) * (T : ℝ))
  have hStot_psi2 : psiOrliczNorm 2 Stot μ ≤ sScale := hle_tot.trans <| by
    have hτ1 : ((τ : ℝ) + 1) ≤ 2 * (τ : ℝ) := by
      linarith [show (1 : ℝ) ≤ (τ : ℝ) by exact_mod_cast hτ]
    have hν_eq : Real.sqrt M * Real.sqrt τ * Lφ * σu = lam * ν := by
      dsimp [ν]; rw [conditionRatio_def, Real.sqrt_mul (Nat.cast_nonneg M)]; field_simp [hlam.ne']
    have hsum_le : ∑ r₀ ∈ Finset.range (τ + 1),
        psiOrliczNorm 2 (fun ω ↦ ∑ t : StrideIdx τ T r₀, Wc t.1.val ω) μ ≤
        (2 * (τ : ℝ)) * (48 * Real.sqrt 2 * Real.sqrt M * Lφ * σu * Real.sqrt T) :=
      ((Finset.sum_le_sum fun r₀ hr₀ ↦ (hstride_psi2 r₀ hr₀).2).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])).trans
        (mul_le_mul_of_nonneg_right hτ1 (by positivity))
    have hsq : Real.sqrt τ * Real.sqrt τ = (τ : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg τ)
    refine hsum_le.trans_eq ?_
    calc (2 * (τ : ℝ)) * (48 * Real.sqrt 2 * Real.sqrt M * Lφ * σu * Real.sqrt T)
        = 96 * Real.sqrt 2 * (Real.sqrt M * Real.sqrt τ * Lφ * σu) *
            (Real.sqrt τ * Real.sqrt T) := by
          linear_combination -(96 * Real.sqrt 2 * Real.sqrt M * Lφ * σu * Real.sqrt T) * hsq
      _ = sScale := by dsimp [sScale]; rw [hν_eq, ← Real.sqrt_mul (Nat.cast_nonneg τ)]; ring
  set sDev : ℝ := q * lam * (T : ℝ) / (72 * ν ^ 3)
  have hmean_sum : 2 * sDev ≤ ∑ t ∈ Finset.Ico τ T, ∫ x, Y t x ∂μ :=
    (calc 2 * sDev = ((T : ℝ) / 2) * (q * lam / (18 * ν ^ 3)) := by dsimp [sDev]; ring
      _ ≤ ((Finset.Ico τ T).card : ℝ) * (q * lam / (18 * ν ^ 3)) :=
          mul_le_mul_of_nonneg_right (by
            rw [Nat.card_Ico, Nat.cast_sub (by omega : τ ≤ T)]
            linarith [show 2 * (τ : ℝ) ≤ (T : ℝ) by exact_mod_cast hT]) (by positivity)
      _ = ∑ _t ∈ Finset.Ico τ T, (q * lam / (18 * ν ^ 3)) := by
          simp [Finset.sum_const, nsmul_eq_mul]).trans
      (Finset.sum_le_sum fun t ht ↦ integral_signedMarginTerm_attackFree_ge h0 hτ hBasis hInputs
        hξ_meas hξ_bern hξ_indep hξu hp ht hZ)
  have hStot_meas : Measurable Stot :=
    Finset.measurable_sum _ fun t ht ↦ (hY_meas t ht).sub measurable_const
  have hStot_mean : ∫ ω, Stot ω ∂μ = 0 := by
    have hsum := integral_finsetSum (μ := μ) (f := fun t ω ↦ Y t ω - ∫ x, Y t x ∂μ)
      (Finset.Ico τ T) fun t ht ↦ (hWc_prop t ht).2.1.integrable zero_lt_two
        ((hY_meas t ht).sub measurable_const).aestronglyMeasurable
    have hzero : (∑ i ∈ Finset.Ico τ T, ∫ a, (Y i a - ∫ x, Y i x ∂μ) ∂μ) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ (hWc_prop t ht).1
    exact hsum.trans hzero
  set E : Set Ω := {ω | -sDev < Stot ω}
  have hEc_le : μ.real Eᶜ ≤ δ := by
    rw [show Eᶜ = {ω | Stot ω ≤ -sDev} by ext; simp [E]]
    refine (measureReal_le_neg_le_of_memOrliczPsi_two_of_integral_eq_zero
      hStot_meas.aestronglyMeasurable hStot_mem hStot_mean (by positivity : 0 ≤ sScale)
      hStot_psi2 (by positivity : 0 ≤ sDev)).trans ?_
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hτ_pos_r : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
    have hsScale_sq : 24 * sScale ^ 2 = 442368 * lam ^ 2 * ν ^ 2 * (τ : ℝ) * (T : ℝ) := by
      dsimp [sScale]; rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
        Real.sq_sqrt (by positivity)]; ring
    have hquot : sDev ^ 2 / (24 * sScale ^ 2) =
        (T : ℝ) * q ^ 2 / (2293235712 * (τ : ℝ) * ν ^ 8) := by
      rw [hsScale_sq]; dsimp [sDev]
      field_simp [hlam.ne', hν_pos.ne', hτ_pos_r.ne', hT_pos.ne']; ring
    have hlog_le : Real.log (1 / δ) ≤ sDev ^ 2 / (24 * sScale ^ 2) := by
      rw [hquot, le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right htime (sq_nonneg q)
      rw [show 2293235712 * ((τ : ℝ) * ν ^ 8 / q ^ 2 * Real.log (1 / δ)) * q ^ 2 =
        2293235712 * (τ : ℝ) * ν ^ 8 * Real.log (1 / δ) by field_simp [hq_pos.ne']] at hmul
      linarith
    exact (neg_div (24 * sScale ^ 2) (sDev ^ 2) ▸
      Real.exp_le_exp.mpr (neg_le_neg hlog_le)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ.1), one_div, inv_inv])
  have hE_prob : 1 - δ ≤ μ.real E := by
    rw [probReal_compl_eq_one_sub (measurableSet_lt measurable_const hStot_meas)] at hEc_le
    linarith
  refine hE_prob.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _))
  have hdecomp : ∑ t ∈ Finset.Ico τ T, Y t ω = Stot ω + ∑ t ∈ Finset.Ico τ T, ∫ x, Y t x ∂μ := by
    dsimp [Stot, Wc]; rw [Finset.sum_sub_distrib, sub_add_cancel]
  have hgt : -sDev < Stot ω := hω
  exact show sDev ≤ ∑ t ∈ Finset.Ico τ T, Y t ω by linarith [hmean_sum]

/-- Fixed-direction high-probability concentration for the measurable attack-free signed margin sum
driven by `Bernoulli(p)` attack indicators `ξ` under `τ < T` and `δ ∈ Set.Ioc 0 1`. -/
theorem prob_attackFree_signedMarginSum_ge_fixed_of_lt (h0 : 0 ∈ U) (hT : τ < T) (hτ : 1 ≤ τ)
    (hBasis : IsExcitingBasis μ U φ u T Lφ lam) (hInputs : HasNormSubgaussianInputs μ U u T σu)
    {ξ : ℕ → Ω → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1 / (2 * (τ : ℝ)))
    (hξ_meas : ∀ s < T, Measurable (ξ s))
    (hξ_bern : ∀ s < T, (∀ ω, ξ s ω = 0 ∨ ξ s ω = 1) ∧ μ.real {ω | ξ s ω = 1} = p)
    (hξ_indep : iIndepFun (fun i : Fin T ↦ ξ i.val) μ)
    (hξu : IndepFun (fun ω (i : Fin T) ↦ ξ i.val ω) (fun ω (i : Fin T) ↦ u i.val ω) μ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) {Z : Matrix (Fin r) (Fin M) ℝ} (hZ : Z ∈ frobeniusSphere r M)
    (htime : 2293235712 * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
      (2 * (1 - p) ^ τ - 1) ^ 2 * Real.log (2 / δ)) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | (2 * (1 - p) ^ τ - 1) * lam * (T : ℝ) /
        (72 * (conditionRatio M τ Lφ σu lam) ^ 3) ≤
      ∑ t ∈ Finset.Ico τ T, signedIndicator (∀ k ∈ Finset.Icc 1 τ, ξ (t - k) ω = 0) *
        ‖Z.toEuclideanLin (basisMap φ (inputWindow (fun s ↦ u s ω) τ t))‖} := by
  obtain ⟨_, hM⟩ := pos_of_mem_frobeniusSphere hZ
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
  have hq0 : 0 < 2 * (1 - p) ^ τ - 1 := two_mul_one_sub_attack_pow_sub_one_pos hτ hp
  have hp1 : p ≤ 1 := (hp.le.trans (div_le_self (by norm_num) (by linarith))).trans (by norm_num)
  have hq1 : 2 * (1 - p) ^ τ - 1 ≤ 1 := two_mul_one_sub_attack_pow_sub_one_le_one hp0 hp1
  have hν8 : (1 / 16 : ℝ) ≤ (conditionRatio M τ Lφ σu lam) ^ 8 := by
    have hp4 := pow_le_pow_left₀ (by positivity)
      (half_le_conditionRatio_sq h0 hM hτ hT hBasis hInputs) 4
    ring_nf at hp4 ⊢; exact hp4
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (2 / δ) :=
    ((Real.le_log_iff_exp_le zero_lt_two).mpr exp_half_le_two).trans
      (Real.log_le_log zero_lt_two (by rw [le_div_iff₀ hδ.1]; linarith [hδ.2]))
  set q : ℝ := 2 * (1 - p) ^ τ - 1; set ν : ℝ := conditionRatio M τ Lφ σu lam
  have h2τ : 2 * τ ≤ T := by
    have hmul := mul_le_mul_of_nonneg_right htime (sq_nonneg q)
    rw [show 2293235712 * ((τ : ℝ) * ν ^ 8 / q ^ 2 * Real.log (2 / δ)) * q ^ 2 =
      2293235712 * (τ : ℝ) * ν ^ 8 * Real.log (2 / δ) by field_simp [hq0.ne']] at hmul
    have hq_sq : q ^ 2 ≤ 1 := by nlinarith
    have h3 : (T : ℝ) * q ^ 2 ≤ (T : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) T]
    have h4 := mul_le_mul hν8 hlog2 (by norm_num) (by positivity)
    exact_mod_cast (show ((2 * τ : ℕ) : ℝ) ≤ (T : ℝ) by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) τ])
  exact prob_attackFree_signedMarginSum_ge_fixed h0 h2τ hτ hBasis hInputs hp hξ_meas hξ_bern
    hξ_indep hξu hδ hZ ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.log_le_log
      (one_div_pos.mpr hδ.1) (div_le_div_of_nonneg_right (by norm_num) hδ.1.le))
      (by positivity)) (by norm_num)).trans htime)

end AttackFreeMarginConcentration

section MarginConcentration

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n m d r M τ T : ℕ}
  {U : Set (EuclideanSpace ℝ (Fin m))}
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
  (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
  (ρ : ℝ) {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
  {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
  {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Lφ lam σu p : ℝ}

/-- Fixed-direction high-probability signed margin lower bound under `2 * τ ≤ T` and
`δ ∈ Set.Ioc 0 1` with `Real.log (1 / δ)`. -/
theorem prob_signedMarginSum_ge_fixed (h0 : 0 ∈ U) (hT : 2 * τ ≤ T)
    (hBasis : IsExcitingBasis μ U φ u T Lφ lam) (hInputs : HasNormSubgaussianInputs μ U u T σu)
    (hAtt : HasBoundedAttackProb μ x₀ u w τ T p) {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1)
    {Z : Matrix (Fin r) (Fin M) ℝ} (hZ : Z ∈ frobeniusSphere r M)
    (htime : 2293235712 * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
      (2 * (1 - p) ^ τ - 1) ^ 2 * Real.log (1 / δ)) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | (2 * (1 - p) ^ τ - 1) * lam * (T : ℝ) /
        (72 * (conditionRatio M τ Lφ σu lam) ^ 3) ≤
      signedMarginSum
        (fun s ↦ disturbanceResidual f g ρ (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) τ s)
        (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T Z} := by
  have := hInputs.isProbabilityMeasure
  obtain ⟨ξ, hξ_meas, hξ_bern, hξ_indep, hξu, _, hξw⟩ := hAtt.exists_bernoulli
  refine (prob_attackFree_signedMarginSum_ge_fixed h0 hT hAtt.τ_pos hBasis hInputs hAtt.p_lt
    hξ_meas hξ_bern hξ_indep hξu hδ hZ htime).trans (measureReal_mono (fun ω hω ↦ ?_)
      (measure_ne_top μ _))
  refine (show _ ≤ _ from hω).trans ?_; rw [signedMarginSum_def]
  exact Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right (signedIndicator_mono fun hξ0 ↦
    disturbanceResidual_eq_zero_of_window_zero f g ρ (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω)
      fun k hk ↦ by
        have := Finset.mem_Icc.mp hk; have := (Finset.mem_Ico.mp ht).2
        exact hξw (t - k) (by omega) ω (hξ0 k hk)) (norm_nonneg _)

/-- Fixed-direction high-probability signed margin lower bound under `τ < T` and `δ ∈ Set.Ioc 0 1`
using `Real.log (2 / δ)` in the time threshold. -/
theorem prob_signedMarginSum_ge_fixed_of_lt (h0 : 0 ∈ U) (hT : τ < T)
    (hBasis : IsExcitingBasis μ U φ u T Lφ lam) (hInputs : HasNormSubgaussianInputs μ U u T σu)
    (hAtt : HasBoundedAttackProb μ x₀ u w τ T p) {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1)
    {Z : Matrix (Fin r) (Fin M) ℝ} (hZ : Z ∈ frobeniusSphere r M)
    (htime : 2293235712 * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
      (2 * (1 - p) ^ τ - 1) ^ 2 * Real.log (2 / δ)) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | (2 * (1 - p) ^ τ - 1) * lam * (T : ℝ) /
        (72 * (conditionRatio M τ Lφ σu lam) ^ 3) ≤
      signedMarginSum
        (fun s ↦ disturbanceResidual f g ρ (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) τ s)
        (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T Z} := by
  have := hInputs.isProbabilityMeasure
  obtain ⟨ξ, hξ_meas, hξ_bern, hξ_indep, hξu, _, hξw⟩ := hAtt.exists_bernoulli
  refine (prob_attackFree_signedMarginSum_ge_fixed_of_lt h0 hT hAtt.τ_pos hBasis hInputs
    hAtt.p_nonneg hAtt.p_lt hξ_meas hξ_bern hξ_indep hξu hδ hZ htime).trans
      (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _))
  refine (show _ ≤ _ from hω).trans ?_; rw [signedMarginSum_def]
  exact Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right (signedIndicator_mono fun hξ0 ↦
    disturbanceResidual_eq_zero_of_window_zero f g ρ (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω)
      fun k hk ↦ by
        have := Finset.mem_Icc.mp hk; have := (Finset.mem_Ico.mp ht).2
        exact hξw (t - k) (by omega) ω (hξ0 k hk)) (norm_nonneg _)

end MarginConcentration

/-- Asymptotic `Ω(...)` formulation of the fixed-direction high-probability signed margin lower
bound certifying linear-in-`T` growth with probability at least `1 - δ`. -/
theorem exists_prob_signedMarginSum_ge_fixed :
    ∃ C_time > 0, ∃ c_margin > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n m d r M τ T : ℕ}
        {U : Set (EuclideanSpace ℝ (Fin m))}
        (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
        (ρ : ℝ) {φ : Fin M → PiLp 2 (fun _ : Fin (τ + 1) ↦ EuclideanSpace ℝ (Fin m)) → ℝ}
        {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
        {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Lφ lam σu p δ : ℝ},
        0 ∈ U → 2 * τ ≤ T → IsExcitingBasis μ U φ u T Lφ lam →
        HasNormSubgaussianInputs μ U u T σu → HasBoundedAttackProb μ x₀ u w τ T p →
        δ ∈ Set.Ioc 0 1 → ∀ {Z : Matrix (Fin r) (Fin M) ℝ}, Z ∈ frobeniusSphere r M →
        C_time * ((τ : ℝ) * (conditionRatio M τ Lφ σu lam) ^ 8 /
          (2 * (1 - p) ^ τ - 1) ^ 2 * Real.log (1 / δ)) ≤ (T : ℝ) →
        1 - δ ≤ μ.real {ω | c_margin * ((2 * (1 - p) ^ τ - 1) * lam * (T : ℝ) /
            (conditionRatio M τ Lφ σu lam) ^ 3) ≤
          signedMarginSum
            (fun s ↦ disturbanceResidual f g ρ (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) τ s)
            (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) τ s)) τ T Z} := by
  refine ⟨2293235712, by norm_num, 1 / 72, by norm_num, ?_⟩
  intro Ω _ μ n m d r M τ T U f g ρ φ x₀ u w Lφ lam σu p δ h0 hT hB hI hA hδ Z hZ ht
  simpa only [show ∀ a b : ℝ, (1 / 72 : ℝ) * (a / b) = a / (72 * b) from fun _ _ ↦ by ring] using
    prob_signedMarginSum_ge_fixed f g ρ h0 hT hB hI hA hδ hZ ht

/-- Counterexample when `HasBoundedAttackProb` is omitted: for `T ≥ 2`, a contractive linear
system on `ℝ¹`, exciting basis `φ` (`τ = 1`), i.i.d. Rademacher `u`, and constant `w = 1`
satisfy all other hypotheses with `p = 0` and `Z = 1`, yet `signedMarginSum < 0` everywhere. -/
theorem exists_neg_signedMarginSum_without_attackProb (T : ℕ) (hT : 2 ≤ T) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (φ : Fin 1 → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) → ℝ)
      (x₀ : Ω → EuclideanSpace ℝ (Fin 1)) (u : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (w : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (C L p : ℝ) (Z : Matrix (Fin 1) (Fin 1) ℝ),
      0 ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      IsContractiveIOModel Set.univ f g C L (1 / 2) ∧
      IsExcitingBasis μ Set.univ φ u T 1 1 ∧
      HasDirSubgaussianInputs μ Set.univ u T 2 ∧
      HasNormSubgaussianInputs μ Set.univ u T 2 ∧
      HasDirSubgaussianDisturbances μ x₀ u w T 2 ∧
      HasNormSubgaussianDisturbances μ x₀ u w T 2 ∧
      0 ≤ p ∧ p < 1 / (2 * (1 : ℝ)) ∧
      (∀ t ω, w t ω = WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) ∧ Z ∈ frobeniusSphere 1 1 ∧
      ∀ ω : Ω, signedMarginSum
        (fun s ↦ disturbanceResidual f g (1 / 2) (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) 1 s)
        (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) 1 s)) 1 T Z < 0 := by
  let μB : Measure Bool := (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
  have hμB_prob : IsProbabilityMeasure μB := ⟨by
    simp only [μB, smul_apply, FunLike.coe_add, Pi.add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, smul_eq_mul]
    rw [one_add_one_eq_two, one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  let Ω := Fin T → Bool; let μ : Measure Ω := Measure.pi (fun _ : Fin T ↦ μB)
  let rad : Bool → EuclideanSpace ℝ (Fin 1) :=
    fun b ↦ WithLp.toLp 2 (fun _ ↦ if b then (1 : ℝ) else -1)
  let u : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ if ht : t < T then rad (ω ⟨t, ht⟩) else 0
  let x₀ : Ω → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let w : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let φ : Fin 1 → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) → ℝ :=
    fun _ v ↦ (v.ofLp 0).ofLp 0
  have hu_eq : ∀ {t : ℕ} (ht : t < T), u t = rad ∘ fun ω : Ω ↦ ω ⟨t, ht⟩ :=
    fun ht ↦ funext fun _ ↦ dite_eq_left ht
  have hu_meas : ∀ t < T, Measurable (u t) := fun t ht ↦
    hu_eq ht ▸ (measurable_of_finite rad).comp (measurable_pi_apply (⟨t, ht⟩ : Fin T))
  have hu_norm1 : ∀ {t : ℕ} (ht : t < T) (ω : Ω), ‖u t ω‖ = 1 := fun ht ω ↦ by
    rw [congrFun (hu_eq ht) ω, PiLp.norm_eq_of_L2]
    simp only [Function.comp_apply, rad, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Real.norm_eq_abs]; split_ifs <;> norm_num
  have hInputs : HasNormSubgaussianInputs μ Set.univ u T 2 :=
    ⟨two_pos, hu_meas, fun _ _ _ ↦ Set.mem_univ _,
      ((iIndepFun_pi (X := fun _ (b : Bool) ↦ b) fun _ ↦ measurable_id.aemeasurable).comp
        (fun _ ↦ rad) (fun _ ↦ measurable_of_finite rad)).congr
        fun i ↦ ae_of_all _ fun ω ↦ (congrFun (hu_eq i.isLt) ω).symm,
      fun t ht ↦ bounded_abs_one_psi2 (hu_meas t ht).norm fun ω ↦ by
        rw [abs_of_nonneg (norm_nonneg _), hu_norm1 ht ω]⟩
  have hBasis : IsExcitingBasis μ Set.univ φ u T 1 1 := by
    refine ⟨one_pos, one_pos,
      fun _ ↦ ((EuclideanSpace.proj 0).continuous.comp (PiLp.continuous_apply 2 _ 0)).measurable,
      fun _ ↦ rfl, fun _ v v' _ _ ↦ ?_, fun t ht ↦ ?_⟩
    · rw [one_mul, show |φ 0 v - φ 0 v'| = ‖(v - v').ofLp 0‖ by
        rw [PiLp.norm_eq_of_L2]; simp [φ, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]]
      refine le_of_sq_le_sq ?_ (norm_nonneg _); conv_rhs => rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(v - v').ofLp j‖) (Finset.mem_univ 0)
    · have htT : t < T := (Finset.mem_Ico.mp ht).2
      have hgram : secondMomentMatrix μ
          (fun ω ↦ basisMap φ (inputWindow (fun s ↦ u s ω) 1 t)) = 1 := by
        ext i j; fin_cases i; fin_cases j; rw [secondMomentMatrix_apply, Matrix.one_apply_eq]
        have h1 : ∀ ω : Ω, ((u t ω).ofLp 0) * ((u t ω).ofLp 0) = 1 := fun ω ↦ by
          simp only [congrFun (hu_eq htT) ω, Function.comp_apply, rad]; split_ifs <;> norm_num
        simp_rw [basisMap_ofLp, φ, inputWindow_ofLp, Fin.val_zero, Nat.sub_zero, h1]
        rw [integral_const, probReal_univ, one_smul]
      rw [hgram, one_pow, one_smul, sub_self]; exact Matrix.PosSemidef.zero
  have hw_norm1 : ∀ t ω, ‖w t ω‖ = 1 := fun _ _ ↦ by rw [PiLp.norm_eq_of_L2]; simp [w]
  have hDist : HasNormSubgaussianDisturbances μ x₀ u w T 2 := by
    refine ⟨two_pos, measurable_const, fun _ _ ↦ measurable_const,
      bounded_abs_one_psi2 measurable_const.norm (fun _ ↦ by simp [x₀]), fun t ht ↦ ?_⟩
    have hm_le := ioSigmaAlgebra_le (x₀ := x₀) (u := u) (w := w) (t := t) measurable_const
      (fun s hs ↦ hu_meas s (lt_of_le_of_lt hs ht)) (fun _ _ ↦ measurable_const)
    have hint : Integrable (fun ω ↦ Real.exp (‖w t ω‖ ^ 2 / 2 ^ 2)) μ := by simp [hw_norm1]
    have hexp14 : Real.exp ((1 : ℝ) / 4) ≤ 2 :=
      (Real.exp_le_exp.mpr (by norm_num)).trans exp_half_le_two
    exact ⟨hm_le, two_pos, measurable_const.norm.aestronglyMeasurable, hint,
      (condExp_mono hint (integrable_const 2) (ae_of_all _ fun ω ↦ by
        dsimp only; rw [hw_norm1 t ω]; norm_num; exact hexp14)).trans_eq
        (EventuallyEq.of_eq (condExp_const hm_le (2 : ℝ)))⟩
  let A : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := (1 / 4 : ℝ) • 1
  have hA_norm : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 / 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ by
      rw [LinearMap.coe_toContinuousLinearMap', show A.toEuclideanLin v = (1 / 2 : ℝ) • v from
        by ext; simp [A], norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hModel := isContractiveIOModel_linear_of_norm_le (U := Set.univ) (Set.mem_univ 0) A B
    (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hA_norm
  let fSys := fun x u_v w_v ↦ A.toEuclideanLin x + B.toEuclideanLin u_v + w_v
  let gSys : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x u_v ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x +
      (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin u_v
  let Z : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hZ_mem : Z ∈ frobeniusSphere 1 1 := mem_frobeniusSphere_iff.mpr <| by
    nlinarith [norm_nonneg Z, show ‖Z‖ ^ 2 = 1 by rw [frobenius_norm_sq_eq_sum]; simp [Z]]
  refine ⟨Ω, inferInstance, μ, inferInstance, fSys, gSys, φ, x₀, u, w, _, _, 0, Z,
    Set.mem_univ 0, hModel, hBasis, hInputs.to_hasDirSubgaussianInputs, hInputs,
    hDist.to_hasDirSubgaussianDisturbances, hDist, le_rfl, by norm_num, fun _ _ ↦ rfl,
    hZ_mem, fun ω ↦ ?_⟩
  have hroll_nn : ∀ s ≤ T, 0 ≤ (disturbedRollout fSys (x₀ ω) (fun k ↦ u k ω)
      (fun k ↦ w k ω) s).ofLp 0 := fun s hs ↦ by
    induction s with
    | zero => simp [x₀]
    | succ s ih =>
      have hsT : s < T := Nat.lt_of_succ_le hs
      have hu_ge : -1 ≤ (u s ω).ofLp 0 := by
        simp only [congrFun (hu_eq hsT) ω, Function.comp_apply, rad]; split_ifs <;> norm_num
      have hstep : (disturbedRollout fSys (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) (s + 1)).ofLp 0 =
          (1 / 2 : ℝ) * (disturbedRollout fSys (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) s).ofLp 0 +
            (1 / 4 : ℝ) * (u s ω).ofLp 0 + 1 := by simp [disturbedRollout_succ, fSys, A, B, w]
      linarith [ih hsT.le]
  have hterm_neg : ∀ t ∈ Finset.Ico 1 T,
      signedIndicator (disturbanceResidual fSys gSys (1 / 2) (x₀ ω)
          (fun k ↦ u k ω) (fun k ↦ w k ω) 1 t = 0) *
        ‖Z.toEuclideanLin (basisMap φ (inputWindow (fun k ↦ u k ω) 1 t))‖ = -1 := fun t ht ↦ by
    have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1; have htT : t < T := (Finset.mem_Ico.mp ht).2
    have hW_ne : disturbanceResidual fSys gSys (1 / 2) (x₀ ω)
        (fun k ↦ u k ω) (fun k ↦ w k ω) 1 t ≠ 0 := by
      rw [disturbanceResidual_def]; dsimp only
      rw [show ∑ k ∈ Finset.Icc 1 1, ((1 / 2 : ℝ) ^ k * ‖w (t - k) ω‖) = 1 / 2 by simp [hw_norm1]]
      have hden_pos : 0 < (1 / 2 : ℝ) ^ 1 *
          ‖disturbedRollout fSys (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) (t - 1)‖ + 1 / 2 :=
        by positivity
      rw [ite_eq_right fun h ↦ (hden_pos.ne' h).elim]; intro hzero
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0)
        ((smul_eq_zero.mp hzero).resolve_left (div_pos (by norm_num) hden_pos).ne')
      have hout0 : (disturbedOutput fSys gSys (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) t).ofLp 0 =
          (1 / 2 : ℝ) * (disturbedRollout fSys (x₀ ω) (fun k ↦ u k ω)
            (fun k ↦ w k ω) (t - 1)).ofLp 0 + (1 / 4 : ℝ) * (u (t - 1) ω).ofLp 0 + 1 := by
        conv_lhs => rw [disturbedOutput_apply, show t = (t - 1) + 1 by omega, disturbedRollout_succ]
        simp [fSys, gSys, A, B, w]
      have hcl0 : (cleanOutput fSys gSys (fun k ↦ u k ω) 1 t).ofLp 0 =
          (1 / 4 : ℝ) * (u (t - 1) ω).ofLp 0 := by
        simp [cleanOutput_apply, iterStep_succ, iterStep_zero, fSys, gSys, A, B]
      simp only [PiLp.sub_apply, hout0, hcl0, PiLp.zero_apply] at hcoord
      linarith [hroll_nn (t - 1) (by omega)]
    have hnormZ : ‖Z.toEuclideanLin (basisMap φ (inputWindow (fun k ↦ u k ω) 1 t))‖ = 1 := by
      simpa only [Z, Matrix.toLpLin_one, LinearEquiv.refl_apply, LinearMap.id_apply,
        PiLp.norm_eq_of_L2, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        basisMap_ofLp, φ, inputWindow_ofLp, Fin.val_zero, Nat.sub_zero] using hu_norm1 htT ω
    rw [signedIndicator_of_false hW_ne, hnormZ]; ring
  have hsum_neg : signedMarginSum
      (fun s ↦ disturbanceResidual fSys gSys (1 / 2) (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) 1 s)
      (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) 1 s)) 1 T Z =
      ∑ _t ∈ Finset.Ico 1 T, (-1 : ℝ) := by
    rw [signedMarginSum_def]; exact Finset.sum_congr rfl hterm_neg
  rw [hsum_neg]; simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_neg, mul_one,
    Left.neg_neg_iff]; exact Nat.cast_pos.mpr (by omega)

/-- Counterexample showing why `IndepFun ξ u` cannot be omitted from `HasBoundedAttackProb`:
for every `T ≥ 2`, there exist `f, g, φ, x₀, u, w` and `p = 2 / 5 < 1 / 2` satisfying all
contractive, basis-excitation (`Lφ = 1`, `lam = 1 / √2`), sub-Gaussian input/disturbance,
independent `Bernoulli(p)` gating (`iIndepFun ξ`), adapted independence
(`Indep (comap (ξ t) _) (ioSigmaAlgebra x₀ u w t)` for all `t < T`), and `{ξ_t = 0} ⊆ {w_t = 0}`
hypotheses (omitting only `IndepFun ξ u`), yet for `Z = 1 ∈ frobeniusSphere 1 1` the expected
signed margin sum is strictly negative: `∫ ω, signedMarginSum ... 1 T Z ∂μ = -3 / 10 * (T - 1)`. -/
theorem exists_neg_integral_signedMarginSum_without_indepFun_xi_u (T : ℕ) (hT : 2 ≤ T) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (φ : Fin 1 → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) → ℝ)
      (x₀ : Ω → EuclideanSpace ℝ (Fin 1)) (u : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (w : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (ξ : ℕ → Ω → ℝ) (C L p : ℝ)
      (Z : Matrix (Fin 1) (Fin 1) ℝ),
      0 ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      IsContractiveIOModel Set.univ f g C L (1 / 2) ∧
      IsExcitingBasis μ Set.univ φ u T 1 (1 / Real.sqrt 2) ∧
      HasDirSubgaussianInputs μ Set.univ u T 2 ∧
      HasNormSubgaussianInputs μ Set.univ u T 2 ∧
      HasDirSubgaussianDisturbances μ x₀ u w T 2 ∧
      HasNormSubgaussianDisturbances μ x₀ u w T 2 ∧
      0 ≤ p ∧ p < 1 / (2 * (1 : ℝ)) ∧
      (∀ t < T, Measurable (ξ t)) ∧
      (∀ t < T, (∀ ω, ξ t ω = 0 ∨ ξ t ω = 1) ∧ μ.real {ω | ξ t ω = 1} = p) ∧
      iIndepFun (fun i : Fin T ↦ ξ i.val) μ ∧
      (∀ t < T, Indep (MeasurableSpace.comap (ξ t) inferInstance) (ioSigmaAlgebra x₀ u w t) μ) ∧
      (∀ t < T, ∀ ω, ξ t ω = 0 → w t ω = 0) ∧
      Z ∈ frobeniusSphere 1 1 ∧
      ∫ ω : Ω, signedMarginSum
        (fun s ↦ disturbanceResidual f g (1 / 2) (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) 1 s)
        (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) 1 s)) 1 T Z ∂μ < 0 := by
  let μ10 : Measure (Fin 10) := (1 / 10 : ℝ≥0∞) • Measure.count
  have hμ10_prob : IsProbabilityMeasure μ10 := ⟨by
    simp only [μ10, smul_apply, Measure.count_apply MeasurableSet.univ, Set.encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin, smul_eq_mul, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let Ω := Fin (T + 1) → Fin 10
  let μ : Measure Ω := Measure.pi (fun _ : Fin (T + 1) ↦ μ10)
  let rad : Fin 10 → EuclideanSpace ℝ (Fin 1) :=
    fun a ↦ WithLp.toLp 2 (fun _ ↦ if a.val < 5 then (1 : ℝ) else -1)
  let bern : Fin 10 → ℝ := fun a ↦ if a.val < 4 then (1 : ℝ) else 0
  let x₀ : Ω → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let u : ℕ → Ω → EuclideanSpace ℝ (Fin 1) :=
    fun t ω ↦ if ht : t < T then rad (ω ⟨t, Nat.lt_succ_of_lt ht⟩) else 0
  let ξ : ℕ → Ω → ℝ :=
    fun t ω ↦ if ht : t < T then bern (ω ⟨t + 1, Nat.succ_lt_succ ht⟩) else 0
  let w : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ WithLp.toLp 2 (fun _ ↦ ξ t ω)
  let φ : Fin 1 → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) → ℝ :=
    fun _ v ↦ max ((v.ofLp 0).ofLp 0) 0
  let coord : Fin (T + 1) → Ω → Fin 10 := fun idx ω ↦ ω idx
  have hcoord_meas : ∀ idx, Measurable (coord idx) := measurable_pi_apply
  have hcoord_indep : iIndepFun coord μ :=
    iIndepFun_pi (X := fun _ (a : Fin 10) ↦ a) fun _ ↦ measurable_id.aemeasurable
  have hrad_meas : Measurable rad := measurable_of_finite rad
  have hbern_meas : Measurable bern := measurable_of_finite bern
  have hu_eq : ∀ {t : ℕ} (ht : t < T), u t = rad ∘ coord ⟨t, Nat.lt_succ_of_lt ht⟩ :=
    fun ht ↦ funext fun _ ↦ dite_eq_left ht
  have hξ_eq : ∀ {t : ℕ} (ht : t < T), ξ t = bern ∘ coord ⟨t + 1, Nat.succ_lt_succ ht⟩ :=
    fun ht ↦ funext fun _ ↦ dite_eq_left ht
  have hu_meas : ∀ t < T, Measurable (u t) :=
    fun t ht ↦ hu_eq ht ▸ hrad_meas.comp (hcoord_meas _)
  have hξ_meas : ∀ t < T, Measurable (ξ t) :=
    fun t ht ↦ hξ_eq ht ▸ hbern_meas.comp (hcoord_meas _)
  have hw_meas : ∀ t < T, Measurable (w t) := fun t ht ↦
    (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun _ ↦ hξ_meas t ht)
  have hu_norm1 : ∀ {t : ℕ} (ht : t < T) (ω : Ω), ‖u t ω‖ = 1 := fun ht ω ↦ by
    rw [congrFun (hu_eq ht) ω, PiLp.norm_eq_of_L2]
    simp only [Function.comp_apply, rad, coord, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Real.norm_eq_abs]; split_ifs <;> norm_num
  have hInputs : HasNormSubgaussianInputs μ Set.univ u T 2 := by
    refine ⟨two_pos, hu_meas, fun _ _ _ ↦ Set.mem_univ _, ?_,
      fun t ht ↦ bounded_abs_one_psi2 (hu_meas t ht).norm fun ω ↦ by
        rw [abs_of_nonneg (norm_nonneg _), hu_norm1 ht ω]⟩
    let g_idx : Fin T → Fin (T + 1) := fun i ↦ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hg_inj : Function.Injective g_idx :=
      fun a b h ↦ Fin.ext (by simpa [g_idx] using congrArg Fin.val h)
    exact ((hcoord_indep.precomp hg_inj).comp (fun _ ↦ rad) (fun _ ↦ hrad_meas)).congr
      fun i ↦ ae_of_all _ fun ω ↦ (congrFun (hu_eq i.isLt) ω).symm
  have hBasis : IsExcitingBasis μ Set.univ φ u T 1 (1 / Real.sqrt 2) := by
    refine ⟨one_pos, div_pos one_pos (Real.sqrt_pos.mpr two_pos), fun _ ↦ ?_,
      fun _ ↦ by simp [φ], fun _ v v' _ _ ↦ ?_, fun t ht ↦ ?_⟩
    · exact (((EuclideanSpace.proj 0).continuous.comp
        (PiLp.continuous_apply 2 _ 0)).max continuous_const).measurable
    · rw [one_mul]
      have hmax : |max ((v.ofLp 0).ofLp 0) 0 - max ((v'.ofLp 0).ofLp 0) 0| ≤
          ‖(v - v').ofLp 0‖ := by
        rw [PiLp.norm_eq_of_L2]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          PiLp.sub_apply, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
        rcases le_total ((v.ofLp 0).ofLp 0) 0 with hv | hv <;>
          rcases le_total ((v'.ofLp 0).ofLp 0) 0 with hv' | hv'
        · simp [hv, hv']
        · rw [max_eq_right hv, max_eq_left hv', zero_sub, abs_neg, abs_of_nonneg hv',
            abs_of_nonpos (by linarith), neg_sub]
          linarith
        · rw [max_eq_left hv, max_eq_right hv', sub_zero, abs_of_nonneg hv,
            abs_of_nonneg (by linarith)]
          linarith
        · simp [hv, hv']
      refine hmax.trans (le_of_sq_le_sq ?_ (norm_nonneg _))
      conv_rhs => rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(v - v').ofLp j‖) (Finset.mem_univ 0)
    · have htT : t < T := (Finset.mem_Ico.mp ht).2
      have hgram : secondMomentMatrix μ
          (fun ω ↦ basisMap φ (inputWindow (fun s ↦ u s ω) 1 t)) = (1 / 2 : ℝ) • 1 := by
        ext i j; fin_cases i; fin_cases j; dsimp only
        rw [secondMomentMatrix_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        let hsq : Fin 10 → ℝ := fun a ↦ if a.val < 5 then 1 else 0
        have hintegrand_eq : ∀ ω : Ω,
            (basisMap φ (inputWindow (fun s ↦ u s ω) 1 t)).ofLp 0 *
              (basisMap φ (inputWindow (fun s ↦ u s ω) 1 t)).ofLp 0 =
            hsq (coord ⟨t, Nat.lt_succ_of_lt htT⟩ ω) := by
          intro ω; simp only [basisMap_ofLp, φ, inputWindow_ofLp, Fin.val_zero, Nat.sub_zero,
            congrFun (hu_eq htT) ω, Function.comp_apply, rad, coord, hsq]
          split_ifs <;> norm_num
        have hzero_fin : (⟨0, Nat.succ_pos 0⟩ : Fin 1) = 0 := rfl
        simp_rw [hzero_fin, hintegrand_eq]
        have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin (T + 1) ↦ μ10)
          (⟨t, Nat.lt_succ_of_lt htT⟩ : Fin (T + 1))
        dsimp only [μ, coord]
        rw [← integral_map
            (measurable_pi_apply (⟨t, Nat.lt_succ_of_lt htT⟩ : Fin (T + 1))).aemeasurable
            (measurable_of_finite hsq).aestronglyMeasurable,
          show (fun ω : Ω ↦ ω (⟨t, Nat.lt_succ_of_lt htT⟩ : Fin (T + 1))) =
            Function.eval ⟨t, Nat.lt_succ_of_lt htT⟩ from rfl, hmp.map_eq]
        simp only [μ10, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
          ENNReal.toReal_ofNat, integral_count]
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hsq, Fin.val_zero, Fin.val_succ]
        norm_num
      rw [hgram, _root_.one_div_pow, Real.sq_sqrt two_pos.le, sub_self]
      exact Matrix.PosSemidef.zero
  have hw_bdd : ∀ t ω, ‖w t ω‖ ≤ 1 := fun t ω ↦ by
    rw [PiLp.norm_eq_of_L2]
    simp only [w, ξ, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
    split_ifs <;> (try dsimp only [bern]; split_ifs) <;> norm_num
  have hDist : HasNormSubgaussianDisturbances μ x₀ u w T 2 := by
    refine ⟨two_pos, measurable_const, hw_meas,
      bounded_abs_one_psi2 measurable_const.norm (fun _ ↦ by simp [x₀]), fun t ht ↦ ?_⟩
    have hm_le := ioSigmaAlgebra_le (x₀ := x₀) (u := u) (w := w) (t := t) measurable_const
      (fun s hs ↦ hu_meas s (lt_of_le_of_lt hs ht)) (fun s hs ↦ hw_meas s (lt_trans hs ht))
    have hpt : ∀ ω, Real.exp (‖w t ω‖ ^ 2 / 2 ^ 2) ≤ 2 := fun ω ↦ by
      have hsq : ‖w t ω‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hw_bdd t ω)
      exact (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hsq
        (by norm_num : (0 : ℝ) ≤ 2 ^ 2))).trans
        ((Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) / 2 ^ 2 ≤ 1 / 2)).trans exp_half_le_two)
    have hint : Integrable (fun ω ↦ Real.exp (‖w t ω‖ ^ 2 / 2 ^ 2)) μ :=
      (integrable_const (2 : ℝ)).mono' ((Real.continuous_exp.comp
        ((continuous_pow 2).div_const (2 ^ 2))).comp_aestronglyMeasurable
        (hw_meas t ht).norm.aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hpt ω)
    exact ⟨hm_le, two_pos, (hw_meas t ht).norm.aestronglyMeasurable, hint,
      (condExp_mono hint (integrable_const 2) (ae_of_all _ hpt)).trans_eq
        (EventuallyEq.of_eq (condExp_const hm_le (2 : ℝ)))⟩
  have hξ_bern : ∀ t < T, (∀ ω, ξ t ω = 0 ∨ ξ t ω = 1) ∧ μ.real {ω | ξ t ω = 1} = 2 / 5 :=
    fun t ht ↦ by
      constructor
      · intro ω
        rw [congrFun (hξ_eq ht) ω]
        dsimp only [Function.comp_apply, bern]
        split_ifs <;> [right; left] <;> rfl
      let S4 : Finset (Fin 10) := Finset.univ.filter fun a : Fin 10 ↦ a.val < 4
      have hset : {ω : Ω | ξ t ω = 1} =
          (coord ⟨t + 1, Nat.succ_lt_succ ht⟩) ⁻¹' (S4 : Set (Fin 10)) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, S4, Finset.mem_filter,
          Finset.mem_univ, true_and, congrFun (hξ_eq ht) ω, Function.comp_apply, bern, coord]
        split_ifs with hlt
        · exact iff_of_true rfl hlt
        · exact iff_of_false (by norm_num) hlt
      have hmeas_set : MeasurableSet (S4 : Set (Fin 10)) := S4.measurableSet
      rw [hset, measureReal_def,
        ← Measure.map_apply (hcoord_meas ⟨t + 1, Nat.succ_lt_succ ht⟩) hmeas_set,
        (MeasureTheory.measurePreserving_eval (fun _ : Fin (T + 1) ↦ μ10)
          ⟨t + 1, Nat.succ_lt_succ ht⟩).map_eq]
      simp only [μ10, smul_apply, Measure.count_apply_finite _ (Set.toFinite _),
        show (Set.toFinite (S4 : Set (Fin 10))).toFinset = S4 by ext x; simp,
        smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one,
        ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
      have hcard : (S4.card : ℝ) = 4 := by norm_cast
      rw [hcard]; norm_num
  have hξ_indep : iIndepFun (fun i : Fin T ↦ ξ i.val) μ := by
    let g_idx : Fin T → Fin (T + 1) := fun i ↦ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hg_inj : Function.Injective g_idx :=
      fun a b h ↦ Fin.ext (Nat.succ.inj (congrArg Fin.val h))
    exact ((hcoord_indep.precomp hg_inj).comp (fun _ ↦ bern) (fun _ ↦ hbern_meas)).congr
      fun i ↦ ae_of_all _ fun ω ↦ (congrFun (hξ_eq i.isLt) ω).symm
  have hξ_io : ∀ t < T,
      Indep (MeasurableSpace.comap (ξ t) inferInstance) (ioSigmaAlgebra x₀ u w t) μ :=
    fun t ht ↦ by
      let S_t : Finset (Fin (T + 1)) := {⟨t + 1, Nat.succ_lt_succ ht⟩}
      let S_hist : Finset (Fin (T + 1)) :=
        Finset.univ.filter (fun idx : Fin (T + 1) ↦ idx.val ≤ t)
      have hdisj : Disjoint S_t S_hist :=
        Finset.disjoint_singleton_left.mpr (by simp [S_hist])
      let hist : Ω → S_hist → Fin 10 := fun ω idx ↦ coord idx.1 ω
      have hio_le : ioSigmaAlgebra x₀ u w t ≤ MeasurableSpace.comap hist inferInstance := by
        rw [ioSigmaAlgebra_def]
        refine sup_le (sup_le ?_ (iSup_le fun s ↦ ?_)) (iSup_le fun s ↦ ?_)
        · rw [show x₀ = (fun _ ↦ 0) ∘ hist from rfl, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono measurable_const.comap_le
        · have hsT : s.val < T := lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) ht
          have hmem : (⟨s.val, Nat.lt_succ_of_lt hsT⟩ : Fin (T + 1)) ∈ S_hist :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp s.isLt⟩
          let qidx : S_hist := ⟨⟨s.val, Nat.lt_succ_of_lt hsT⟩, hmem⟩
          let fu : (S_hist → Fin 10) → EuclideanSpace ℝ (Fin 1) := fun q ↦ rad (q qidx)
          have hfu : Measurable fu := hrad_meas.comp (measurable_pi_apply qidx)
          rw [show u s.val = fu ∘ hist from hu_eq hsT, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono hfu.comap_le
        · have hsT : s.val < T := lt_trans s.isLt ht
          have hmem : (⟨s.val + 1, Nat.succ_lt_succ hsT⟩ : Fin (T + 1)) ∈ S_hist :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_le_of_lt s.isLt⟩
          let qidx : S_hist := ⟨⟨s.val + 1, Nat.succ_lt_succ hsT⟩, hmem⟩
          let fw : (S_hist → Fin 10) → EuclideanSpace ℝ (Fin 1) :=
            fun q ↦ WithLp.toLp 2 (fun _ ↦ bern (q qidx))
          have hfw : Measurable fw :=
            (WithLp.measurable_toLp 2 _).comp
              (Measurable.of_eval fun _ ↦ hbern_meas.comp (measurable_pi_apply qidx))
          rw [show w s.val = fw ∘ hist from funext fun ω ↦ by
                simp only [fw, w, congrFun (hξ_eq hsT) ω, Function.comp_apply, qidx, hist, coord],
            ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono hfw.comap_le
      refine indep_of_indep_of_le_right ?_ hio_le; rw [← IndepFun_iff_Indep]
      have hfin := (hcoord_indep.indepFun_finset S_t S_hist hdisj hcoord_meas).comp
        (hbern_meas.comp (measurable_pi_apply ⟨⟨t + 1, Nat.succ_lt_succ ht⟩,
          Finset.mem_singleton_self _⟩)) measurable_id
      exact hfin.congr (ae_of_all _ fun ω ↦ (congrFun (hξ_eq ht) ω).symm) EventuallyEq.rfl
  let A : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := (1 / 4 : ℝ) • 1
  have hA_norm : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 / 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ by
      rw [LinearMap.coe_toContinuousLinearMap', show A.toEuclideanLin v = (1 / 2 : ℝ) • v from
        by ext; simp [A], norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hModel := isContractiveIOModel_linear_of_norm_le (U := Set.univ) (Set.mem_univ 0) A B
    (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hA_norm
  let fSys := fun x u_v w_v ↦ A.toEuclideanLin x + B.toEuclideanLin u_v + w_v
  let gSys : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x u_v ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x +
      (0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin u_v
  let Z : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hZ_mem : Z ∈ frobeniusSphere 1 1 := mem_frobeniusSphere_iff.mpr <| by
    nlinarith [norm_nonneg Z, show ‖Z‖ ^ 2 = 1 by rw [frobenius_norm_sq_eq_sum]; simp [Z]]
  have hroll_ge : ∀ (ω : Ω) (s : ℕ),
      -(1 / 2 : ℝ) ≤ (disturbedRollout fSys (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) s).ofLp 0 := by
    intro ω s
    induction s with
    | zero => simp [x₀]
    | succ s ih =>
      have hu_ge : -1 ≤ (u s ω).ofLp 0 := by
        by_cases hs : s < T
        · simp only [congrFun (hu_eq hs) ω, Function.comp_apply, rad]; split_ifs <;> norm_num
        · simp [u, hs]
      have hw_nn : 0 ≤ (w s ω).ofLp 0 := by
        simp only [w, ξ]; split_ifs <;> (try dsimp only [bern]; split_ifs) <;> norm_num
      have hstep : (disturbedRollout fSys (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) (s + 1)).ofLp 0 =
          (1 / 2 : ℝ) * (disturbedRollout fSys (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) s).ofLp 0 +
            (1 / 4 : ℝ) * (u s ω).ofLp 0 + (w s ω).ofLp 0 := by
        simp [disturbedRollout_succ, fSys, A, B]
      linarith
  let hterm : Fin 10 → ℝ :=
    fun a ↦ (if bern a = 0 then (1 : ℝ) else -1) * (if a.val < 5 then 1 else 0)
  have hterm_eq : ∀ t (ht : t ∈ Finset.Ico 1 T), ∀ ω : Ω,
      signedIndicator (disturbanceResidual fSys gSys (1 / 2) (x₀ ω)
          (fun k ↦ u k ω) (fun k ↦ w k ω) 1 t = 0) *
        ‖Z.toEuclideanLin (basisMap φ (inputWindow (fun k ↦ u k ω) 1 t))‖ =
      hterm (coord ⟨t, Nat.lt_succ_of_lt (Finset.mem_Ico.mp ht).2⟩ ω) := by
    intro t ht ω
    have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1
    have htT : t < T := (Finset.mem_Ico.mp ht).2
    have htm1 : t - 1 < T := by omega
    have hW_iff : disturbanceResidual fSys gSys (1 / 2) (x₀ ω)
        (fun k ↦ u k ω) (fun k ↦ w k ω) 1 t = 0 ↔ ξ (t - 1) ω = 0 := by
      constructor
      · intro hzero
        by_contra hne
        have hxi1 : ξ (t - 1) ω = 1 := ((hξ_bern (t - 1) htm1).1 ω).resolve_left hne
        have hw1 : (w (t - 1) ω).ofLp 0 = 1 := by simp [w, hxi1]
        have hwnorm : ‖w (t - 1) ω‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [w, hxi1]
        rw [disturbanceResidual_def] at hzero; dsimp only at hzero
        rw [show ∑ k ∈ Finset.Icc 1 1, ((1 / 2 : ℝ) ^ k * ‖w (t - k) ω‖) = 1 / 2 by
          simp [hwnorm]] at hzero
        have hden_pos : 0 < (1 / 2 : ℝ) ^ 1 *
            ‖disturbedRollout fSys (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) (t - 1)‖ + 1 / 2 :=
          by positivity
        rw [ite_eq_right fun h ↦ (hden_pos.ne' h).elim] at hzero
        have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0)
          ((smul_eq_zero.mp hzero).resolve_left (div_pos (by norm_num) hden_pos).ne')
        have hout0 : (disturbedOutput fSys gSys (x₀ ω) (fun k ↦ u k ω)
            (fun k ↦ w k ω) t).ofLp 0 =
            (1 / 2 : ℝ) * (disturbedRollout fSys (x₀ ω) (fun k ↦ u k ω)
              (fun k ↦ w k ω) (t - 1)).ofLp 0 + (1 / 4 : ℝ) * (u (t - 1) ω).ofLp 0 + 1 := by
          conv_lhs =>
            rw [disturbedOutput_apply, show t = (t - 1) + 1 by omega, disturbedRollout_succ]
          simp [fSys, gSys, A, B, hw1]
        have hcl0 : (cleanOutput fSys gSys (fun k ↦ u k ω) 1 t).ofLp 0 =
            (1 / 4 : ℝ) * (u (t - 1) ω).ofLp 0 := by
          simp [cleanOutput_apply, iterStep_succ, iterStep_zero, fSys, gSys, A, B]
        simp only [PiLp.sub_apply, hout0, hcl0, PiLp.zero_apply] at hcoord
        linarith [hroll_ge ω (t - 1)]
      · intro hxi0
        exact disturbanceResidual_eq_zero_of_window_zero fSys gSys (1 / 2) (x₀ ω)
          (fun k ↦ u k ω) (fun k ↦ w k ω) fun k hk ↦ by
            have hk1 : k = 1 := by have := Finset.mem_Icc.mp hk; omega
            subst hk1; ext i; simp [w, hxi0]
    have hnormZ : ‖Z.toEuclideanLin (basisMap φ (inputWindow (fun k ↦ u k ω) 1 t))‖ =
        if (coord ⟨t, Nat.lt_succ_of_lt htT⟩ ω).val < 5 then 1 else 0 := by
      rw [show Z = 1 from rfl, Matrix.toLpLin_one, LinearMap.id_apply, PiLp.norm_eq_of_L2]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
        Real.sqrt_sq_eq_abs, abs_abs, basisMap_ofLp, φ, inputWindow_ofLp, Fin.val_zero,
        Nat.sub_zero, congrFun (hu_eq htT) ω, Function.comp_apply, rad, coord]
      split_ifs <;> norm_num
    have hxi_m1 : ξ (t - 1) ω = bern (coord ⟨t, Nat.lt_succ_of_lt htT⟩ ω) := by
      have hsub : (⟨t - 1 + 1, Nat.succ_lt_succ htm1⟩ : Fin (T + 1)) =
          ⟨t, Nat.lt_succ_of_lt htT⟩ := Fin.ext (Nat.sub_add_cancel ht1)
      rw [congrFun (hξ_eq htm1) ω, Function.comp_apply, hsub]
    simp only [signedIndicator_def, hW_iff, hxi_m1, hnormZ, hterm]
  have hsum_eq : (fun ω : Ω ↦ signedMarginSum
      (fun s ↦ disturbanceResidual fSys gSys (1 / 2) (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) 1 s)
      (fun s ↦ basisMap φ (inputWindow (fun k ↦ u k ω) 1 s)) 1 T Z) =
      fun ω ↦ ∑ t ∈ Finset.Ico 1 T,
        if ht : t ∈ Finset.Ico 1 T then
          hterm (coord ⟨t, Nat.lt_succ_of_lt (Finset.mem_Ico.mp ht).2⟩ ω)
        else 0 := by
    ext ω; rw [signedMarginSum_def]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [dite_eq_left ht]; exact hterm_eq t ht ω
  refine ⟨Ω, inferInstance, μ, inferInstance, fSys, gSys, φ, x₀, u, w, ξ, _, _, 2 / 5, Z,
    Set.mem_univ 0, hModel, hBasis, hInputs.to_hasDirSubgaussianInputs, hInputs,
    hDist.to_hasDirSubgaussianDisturbances, hDist, by norm_num, by norm_num, hξ_meas, hξ_bern,
    hξ_indep, hξ_io, fun t ht ω h0 ↦ by ext; simp [w, h0], hZ_mem, ?_⟩
  rw [hsum_eq, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hterm_int : ∀ t ∈ Finset.Ico 1 T, ∫ ω : Ω, (if ht' : t ∈ Finset.Ico 1 T then
      hterm (coord ⟨t, Nat.lt_succ_of_lt (Finset.mem_Ico.mp ht').2⟩ ω) else 0) ∂μ =
      -(3 / 10 : ℝ) := fun t ht ↦ by
    have htT : t < T := (Finset.mem_Ico.mp ht).2
    simp_rw [dite_eq_left ht]
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin (T + 1) ↦ μ10)
      (⟨t, Nat.lt_succ_of_lt htT⟩ : Fin (T + 1))
    dsimp only [μ, coord]
    rw [← integral_map
        (measurable_pi_apply (⟨t, Nat.lt_succ_of_lt htT⟩ : Fin (T + 1))).aemeasurable
        (measurable_of_finite hterm).aestronglyMeasurable,
      show (fun ω : Ω ↦ ω (⟨t, Nat.lt_succ_of_lt htT⟩ : Fin (T + 1))) =
        Function.eval ⟨t, Nat.lt_succ_of_lt htT⟩ from rfl, hmp.map_eq]
    simp only [μ10, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, integral_count]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hterm, bern, Fin.val_zero, Fin.val_succ]
    norm_num
  rw [Finset.sum_congr rfl hterm_int, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < (T - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  nlinarith

end FixedDirectionMargin

end Papers.arxiv_2505_11688

end
