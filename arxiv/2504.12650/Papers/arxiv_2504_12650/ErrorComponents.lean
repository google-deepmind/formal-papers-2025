module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Tangent Space
   Parametrization for Stochastic Differential Equations on SO(n)", arXiv:2504.12650 (v1),
   https://arxiv.org/abs/2504.12650v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12650.MartingaleMoments

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Discrete Maximal Error Component Bounds for Lemma 1

This module proves the three discrete-time maximal $L^2$ bounds (`Appendix B`, `lines 494–532`)
for the error decomposition between the S-TaSP trajectory $\hat{R}(t)$ and the intermediate
Euler–Itô grid process $R_\delta(t)$ in Xi Wang and Victor Solo,
*Tangent Space Parametrization for Stochastic Differential Equations on SO(n)*
(`arXiv:2504.12650v1`):

* `Papers.arxiv_2504_12650.integral_taspErrorQuadDiagSup_le`: diagonal quadratic Brownian
  martingale term ($\mathcal{O}(\delta)$).
* `Papers.arxiv_2504_12650.integral_taspErrorCrossHigherSup_le`: off-diagonal Brownian
  cross-terms and higher-order $\delta^{3/2}$, $\delta^2$ terms
  ($\mathcal{O}(\delta) + \mathcal{O}(\delta^2)$).
* `Papers.arxiv_2504_12650.integral_taspErrorCorrectionSup_le`: fourth-order S-TaSP manifold
  correction remainder ($\mathcal{O}(\delta^2)$).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_12650

private lemma measurable_matrix_entry {n : ℕ} (i j : Fin n) :
    Measurable (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma measurable_matrix_of_entries {n : ℕ} {α : Type*} {mα : MeasurableSpace α}
    {f : α → Matrix (Fin n) (Fin n) ℝ}
    (hf : ∀ i j : Fin n, Measurable fun a ↦ f a i j) : Measurable f :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hf i j

private lemma measurable_frobenius_norm_sq {n : ℕ} {α : Type*} {mα : MeasurableSpace α}
    {f : α → Matrix (Fin n) (Fin n) ℝ} (hf : Measurable f) :
    Measurable (fun a ↦ ‖f a‖ ^ 2) := by
  have heq : (fun a ↦ ‖f a‖ ^ 2) = fun a ↦ ∑ p : Fin n, ∑ q : Fin n, (f a p q) ^ 2 :=
    funext fun a ↦ frobenius_norm_sq_eq_sum_entries (f a)
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun p _ ↦
    Finset.measurable_sum Finset.univ fun q _ ↦
      ((measurable_matrix_entry p q).comp hf).pow_const 2

private lemma measurable_matrix_add {n : ℕ} :
    Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 + p.2) :=
  measurable_matrix_of_entries fun i j ↦
    ((measurable_matrix_entry i j).comp measurable_fst).add
      ((measurable_matrix_entry i j).comp measurable_snd)

private lemma measurable_matrix_sub {n : ℕ} :
    Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 - p.2) :=
  measurable_matrix_of_entries fun i j ↦
    ((measurable_matrix_entry i j).comp measurable_fst).sub
      ((measurable_matrix_entry i j).comp measurable_snd)

private lemma measurable_matrix_smul {n : ℕ} :
    Measurable (fun p : ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 • p.2) :=
  measurable_matrix_of_entries fun i j ↦
    measurable_fst.mul ((measurable_matrix_entry i j).comp measurable_snd)

private lemma measurable_matrix_const_smul {n : ℕ} (c : ℝ) :
    Measurable (fun A : Matrix (Fin n) (Fin n) ℝ ↦ c • A) :=
  measurable_matrix_smul.comp (measurable_const.prodMk measurable_id)

private lemma measurable_matrix_mul {n : ℕ} :
    Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 * p.2) :=
  measurable_matrix_of_entries fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun l _ ↦
      ((measurable_matrix_entry i l).comp measurable_fst).mul
        ((measurable_matrix_entry l j).comp measurable_snd)

section ErrorSupDefinitions

/-- Maximal squared Frobenius norm over grid steps $0 \le m \le M$ of the diagonal quadratic
Brownian error sum (`term a` in `Appendix B`, `line 495`). -/
def taspErrorQuadDiagSup {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  (Finset.Iic M).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le M)⟩ fun m ↦
    ‖∑ k ∈ Finset.range m, errorQuadDiag BoI B R₀ T M W k ω‖ ^ 2

/-- Maximal squared Frobenius norm over grid steps $0 \le m \le M$ of the off-diagonal Brownian
cross-terms and higher-order drift/diffusion remainder sum (`term b`, `Appendix B`, `line 496`). -/
def taspErrorCrossHigherSup {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  (Finset.Iic M).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le M)⟩ fun m ↦
    ‖∑ k ∈ Finset.range m, errorCrossAndHigher BoI B R₀ T M W k ω‖ ^ 2

/-- Maximal squared Frobenius norm over grid steps $0 \le m \le M$ of the fourth-order S-TaSP
manifold correction remainder sum (`term c` in `Appendix B`, `line 497`). -/
def taspErrorCorrectionSup {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  (Finset.Iic M).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le M)⟩ fun m ↦
    ‖∑ k ∈ Finset.range m, errorCorrectionRem BoI B R₀ T M W k ω‖ ^ 2

/-- Definitional expansion of `taspErrorQuadDiagSup`. -/
theorem taspErrorQuadDiagSup_def {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    taspErrorQuadDiagSup BoI B R₀ T M W ω =
      (Finset.Iic M).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le M)⟩ fun m ↦
        ‖∑ k ∈ Finset.range m, errorQuadDiag BoI B R₀ T M W k ω‖ ^ 2 := by
  unfold taspErrorQuadDiagSup; rfl

/-- Definitional expansion of `taspErrorCrossHigherSup`. -/
theorem taspErrorCrossHigherSup_def {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    taspErrorCrossHigherSup BoI B R₀ T M W ω =
      (Finset.Iic M).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le M)⟩ fun m ↦
        ‖∑ k ∈ Finset.range m, errorCrossAndHigher BoI B R₀ T M W k ω‖ ^ 2 := by
  unfold taspErrorCrossHigherSup; rfl

/-- Definitional expansion of `taspErrorCorrectionSup`. -/
theorem taspErrorCorrectionSup_def {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    taspErrorCorrectionSup BoI B R₀ T M W ω =
      (Finset.Iic M).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le M)⟩ fun m ↦
        ‖∑ k ∈ Finset.range m, errorCorrectionRem BoI B R₀ T M W k ω‖ ^ 2 := by
  unfold taspErrorCorrectionSup; rfl

end ErrorSupDefinitions

section ErrorSupBounds

private lemma measurable_taspGridData {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hBoI_meas : Measurable BoI) (hB_meas : ∀ j : Fin d, Measurable (B j))
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {T : ℝ} (hT : 0 ≤ T) (M : ℕ) :
    (∀ k, Measurable[(taspGridFiltration ℱ T M hT) k]
      (fun ω ↦ (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ))) ∧
    (∀ j k, Measurable[(taspGridFiltration ℱ T M hT) (k + 1)]
      (fun ω ↦ W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω)) := by
  refine ⟨measurable_taspIterate_grid hW hBoI_meas hB_meas R₀ hT M, fun j k ↦ ?_⟩
  let 𝒢 := taspGridFiltration ℱ T M hT
  have h1 := (hW.coord_isFilteredPreBrownianReal j).adapted (taspGridTime T M (k + 1))
  have h0 := ((hW.coord_isFilteredPreBrownianReal j).adapted (taspGridTime T M k)).mono
    (𝒢.mono (Nat.le_succ k)) le_rfl
  exact h1.sub h0

/-- Bound on `taspErrorQuadDiagSup` (`term a`, `Appendix B`, `lines 499–509`). -/
theorem integral_taspErrorQuadDiagSup_le {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hmeas : ∀ j : Fin d, ∀ u : ℝ≥0, StronglyMeasurable (W j u))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hBoI_meas : Measurable BoI) (hB_meas : ∀ j : Fin d, Measurable (B j))
    {C : ℝ} (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 1 ≤ M) :
    Integrable (taspErrorQuadDiagSup BoI B R₀ T M W) P ∧
      ∫ ω, taspErrorQuadDiagSup BoI B R₀ T M W ω ∂P ≤
        (18 * (n : ℝ) ^ 2 * (d : ℝ) ^ 2 * C ^ 4 * T) * (taspStepSize T M) := by
  have hC_nn : 0 ≤ C := hC.1
  let δ := taspStepSize T M
  let 𝒢 := taspGridFiltration ℱ T M hT.le
  let dW (j : Fin d) (k : ℕ) (ω : Ω) : ℝ :=
    W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω
  obtain ⟨hRk_meas, hdW_meas⟩ := measurable_taspGridData hW hBoI_meas hB_meas R₀ hT.le M
  have hdt : ∀ k, (taspGridTime T M (k + 1) : ℝ) - (taspGridTime T M k : ℝ) = δ :=
    coe_taspGridTime_succ_sub hT.le M
  let sumA (m : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
    ∑ k ∈ Finset.range m, errorQuadDiag BoI B R₀ T M W k ω
  let Ha (j : Fin d) (p q : Fin n) (k : ℕ) (ω : Ω) : ℝ :=
    let Rk := (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
    ((1 / 2 : ℝ) • (Rk * (B j Rk ^ 2))) p q
  let ξa (j : Fin d) (k : ℕ) (ω : Ω) : ℝ := dW j k ω ^ 2 - δ
  have hHa_meas : ∀ j p q k, Measurable[𝒢 k] (Ha j p q k) := by
    intro j p q k
    let _ : MeasurableSpace Ω := 𝒢 k
    have hB2 : Measurable (fun ω ↦
        (B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) ^ 2) := by
      simp_rw [sq]
      exact measurable_matrix_mul.comp
        (((hB_meas j).comp (hRk_meas k)).prodMk ((hB_meas j).comp (hRk_meas k)))
    have hprod : Measurable (fun ω ↦
        (1 / 2 : ℝ) • ((taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
          (B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) ^ 2)) :=
      measurable_matrix_smul.comp
        (measurable_const.prodMk (measurable_matrix_mul.comp ((hRk_meas k).prodMk hB2)))
    exact (measurable_matrix_entry p q).comp hprod
  have hHa_bdd : ∀ j p q k ω, |Ha j p q k ω| ≤ (1 / 2 : ℝ) * C ^ 2 := by
    intro j p q k ω
    dsimp only [Ha]
    refine (matrix_entry_abs_le_frobenius _ p q).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num),
      frobenius_norm_so_mul (taspIterate BoI B R₀ T M W k ω)]
    have hB_norm := hC.2.2 j (taspIterate BoI B R₀ T M W k ω)
    have hsq : ‖(B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) ^ 2‖ ≤ C ^ 2 := by
      rw [sq, sq]
      exact (norm_mul_le _ _).trans (mul_le_mul hB_norm hB_norm (norm_nonneg _) hC_nn)
    linarith
  have hξa_meas : ∀ j k, Measurable[𝒢 (k + 1)] (ξa j k) := fun j k ↦
    ((hdW_meas j k).pow_const 2).sub measurable_const
  have hξa_indep : ∀ j k, Indep (MeasurableSpace.comap (ξa j k) inferInstance) (𝒢 k) P := by
    intro j k
    have hle : MeasurableSpace.comap (ξa j k) inferInstance ≤
        MeasurableSpace.comap (dW j k) inferInstance := by
      have hcomp : ξa j k = (fun x : ℝ ↦ x ^ 2 - δ) ∘ dW j k := rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2 - δ).comap_le
    exact indep_of_indep_of_le_left
      ((hW.coord_isFilteredPreBrownianReal j).indep_sub
        (taspGridTime_mono hT.le M (Nat.le_succ k))) hle
  have hξa_props : ∀ j k, MemLp (ξa j k) 2 P ∧ ∫ ω, ξa j k ω ∂P = 0 ∧
      ∫ ω, ξa j k ω ^ 2 ∂P ≤ 18 * δ ^ 2 := by
    intro j k
    have hst := taspGridTime_mono hT.le M (Nat.le_succ k)
    obtain ⟨hlp, hvar⟩ := preBrownian_memLp_sub_sq_sub
      (hW.coord_isFilteredPreBrownianReal j).toIsPreBrownianReal (hmeas j) hst
    rw [hdt k] at hlp hvar
    have hlp' : MemLp (ξa j k) 2 P := by
      convert hlp using 1
    have hvar' : ∫ ω, ξa j k ω ^ 2 ∂P ≤ 18 * δ ^ 2 := by
      convert hvar using 3
    have hmean : ∫ ω, ξa j k ω ∂P = 0 := by
      have hsub_int : Integrable (fun ω ↦ dW j k ω ^ 2) P :=
        (((hW.coord_isFilteredPreBrownianReal j).hasLaw_sub_of_le hst).memLp
          (memLp_id_gaussianReal' 2 (by simp))).integrable_sq
      have heq_sq : ∫ ω, dW j k ω ^ 2 ∂P = δ := by
        calc
          ∫ ω, dW j k ω ^ 2 ∂P
            = ∫ ω, (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) ^ 2 ∂P := rfl
          _ = (taspGridTime T M (k + 1) : ℝ) - (taspGridTime T M k : ℝ) :=
              preBrownian_integral_sub_sq_eq
                (hW.coord_isFilteredPreBrownianReal j).toIsPreBrownianReal hst
          _ = δ := hdt k
      dsimp only [ξa]
      rw [integral_sub hsub_int (integrable_const δ), heq_sq, integral_const]
      simp [smul_eq_mul]
    exact ⟨hlp', hmean, hvar'⟩
  have hsumA_entry : ∀ p q m ω,
      sumA m ω p q = ∑ j : Fin d, discretePredictableSum (Ha j p q) (ξa j) m ω := by
    intro p q m ω
    simp only [sumA, discretePredictableSum_def, errorQuadDiag_def, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.mul_sum, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [Ha, ξa]
    simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    ring
  let Pa (j : Fin d) (p q : Fin n) (ω : Ω) : ℝ :=
    (partialSups (fun k ω ↦ |discretePredictableSum (Ha j p q) (ξa j) k ω|) M ω) ^ 2
  have hPa_props : ∀ j p q, Integrable (Pa j p q) P ∧
      ∫ ω, Pa j p q ω ∂P ≤ 4 * ((M : ℝ) * ((1 / 2 : ℝ) * C ^ 2) ^ 2 * (18 * δ ^ 2)) :=
    fun j p q ↦ integral_partialSups_sq_discretePredictableSum_le (by positivity)
      (hHa_meas j p q) (hHa_bdd j p q) (hξa_meas j) (hξa_indep j)
      (fun k ↦ (hξa_props j k).1) (fun k ↦ (hξa_props j k).2.1)
      (fun k ↦ (hξa_props j k).2.2) M
  let domA (ω : Ω) : ℝ := (d : ℝ) * ∑ p : Fin n, ∑ q : Fin n, ∑ j : Fin d, Pa j p q ω
  have hdomA_int : Integrable domA P := by
    refine Integrable.const_mul ?_ (d : ℝ)
    refine integrable_finset_sum_idx _ fun p _ ↦ integrable_finset_sum_idx _ fun q _ ↦
      integrable_finset_sum_idx _ fun j _ ↦ (hPa_props j p q).1
  have hsupA_le : ∀ ω, taspErrorQuadDiagSup BoI B R₀ T M W ω ≤ domA ω := by
    intro ω
    refine Finset.sup'_le _ _ fun m hm ↦ ?_
    rw [frobenius_norm_sq_eq_sum_entries]
    dsimp only [domA]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    change sumA m ω p q ^ 2 ≤ _
    rw [hsumA_entry]
    refine (sq_sum_le_card_mul_sum_sq _).trans ?_
    simp only [Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg d)
    have hle : |discretePredictableSum (Ha j p q) (ξa j) m ω| ≤
        partialSups (fun k ω ↦ |discretePredictableSum (Ha j p q) (ξa j) k ω|) M ω := by
      rw [partialSups_apply, Finset.sup'_apply]
      exact Finset.le_sup' (f := fun k ↦ |discretePredictableSum (Ha j p q) (ξa j) k ω|) hm
    calc
      discretePredictableSum (Ha j p q) (ξa j) m ω ^ 2
        = |discretePredictableSum (Ha j p q) (ξa j) m ω| ^ 2 := (sq_abs _).symm
      _ ≤ Pa j p q ω := pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hsupA_meas : Measurable (taspErrorQuadDiagSup BoI B R₀ T M W) := by
    have hfn : taspErrorQuadDiagSup BoI B R₀ T M W =
        (Finset.Iic M).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le M)⟩ (fun m ω ↦ ‖sumA m ω‖ ^ 2) := by
      ext ω
      exact (Finset.sup'_apply (f := fun m ω ↦ ‖sumA m ω‖ ^ 2) _ ω).symm
    rw [hfn]
    refine Finset.measurable_sup' (s := Finset.Iic M)
      ⟨0, Finset.mem_Iic.mpr (Nat.zero_le M)⟩ fun m _ ↦ ?_
    have hsumA_m : Measurable (sumA m) := by
      refine measurable_matrix_of_entries fun p q ↦ ?_
      have heq_e : (fun ω ↦ sumA m ω p q) =
          fun ω ↦ ∑ j : Fin d, discretePredictableSum (Ha j p q) (ξa j) m ω :=
        funext fun ω ↦ hsumA_entry p q m ω
      rw [heq_e]
      refine Finset.measurable_sum Finset.univ fun j _ ↦
        Finset.measurable_sum (Finset.range m) fun k _ ↦ ?_
      exact ((hHa_meas j p q k).mono (𝒢.le k) le_rfl).mul
        ((hξa_meas j k).mono (𝒢.le (k + 1)) le_rfl)
    exact measurable_frobenius_norm_sq hsumA_m
  have hsupA_int : Integrable (taspErrorQuadDiagSup BoI B R₀ T M W) P :=
    hdomA_int.mono' hsupA_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      have hnn : 0 ≤ taspErrorQuadDiagSup BoI B R₀ T M W ω :=
        (sq_nonneg _).trans (Finset.le_sup' (f := fun m ↦ ‖sumA m ω‖ ^ 2)
          (Finset.mem_Iic.mpr (Nat.zero_le M)))
      rw [Real.norm_of_nonneg hnn]
      exact hsupA_le ω)
  refine ⟨hsupA_int, (integral_mono hsupA_int hdomA_int hsupA_le).trans ?_⟩
  dsimp only [domA]
  rw [integral_const_mul, integral_finset_sum_idx _ fun p _ ↦
    integrable_finset_sum_idx _ fun q _ ↦
      integrable_finset_sum_idx _ fun j _ ↦ (hPa_props j p q).1]
  simp_rw [integral_finset_sum_idx _ fun q _ ↦
    integrable_finset_sum_idx _ fun j _ ↦ (hPa_props j _ q).1]
  simp_rw [integral_finset_sum_idx _ fun j _ ↦ (hPa_props j _ _).1]
  have hsum_bound :
      ∑ p : Fin n, ∑ q : Fin n, ∑ j : Fin d, ∫ ω, Pa j p q ω ∂P ≤
        (n : ℝ) ^ 2 * (d : ℝ) * (4 * ((M : ℝ) * ((1 / 2 : ℝ) * C ^ 2) ^ 2 * (18 * δ ^ 2))) := by
    have hj_le : ∀ p : Fin n, ∀ q : Fin n,
        ∑ j : Fin d, ∫ ω, Pa j p q ω ∂P ≤
          (d : ℝ) * (4 * ((M : ℝ) * ((1 / 2 : ℝ) * C ^ 2) ^ 2 * (18 * δ ^ 2))) := fun p q ↦ by
      calc
        ∑ j : Fin d, ∫ ω, Pa j p q ω ∂P
          ≤ ∑ _j : Fin d, (4 * ((M : ℝ) * ((1 / 2 : ℝ) * C ^ 2) ^ 2 * (18 * δ ^ 2))) :=
            Finset.sum_le_sum fun j _ ↦ (hPa_props j p q).2
        _ = (d : ℝ) * (4 * ((M : ℝ) * ((1 / 2 : ℝ) * C ^ 2) ^ 2 * (18 * δ ^ 2))) := by simp
    calc
      ∑ p : Fin n, ∑ q : Fin n, ∑ j : Fin d, ∫ ω, Pa j p q ω ∂P
        ≤ ∑ _p : Fin n, ∑ _q : Fin n,
            ((d : ℝ) * (4 * ((M : ℝ) * ((1 / 2 : ℝ) * C ^ 2) ^ 2 * (18 * δ ^ 2)))) :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hj_le p q
      _ = (n : ℝ) ^ 2 * (d : ℝ) *
            (4 * ((M : ℝ) * ((1 / 2 : ℝ) * C ^ 2) ^ 2 * (18 * δ ^ 2))) := by
          simp [sq]
          ring
  calc
    (d : ℝ) * ∑ p : Fin n, ∑ q : Fin n, ∑ j : Fin d, ∫ ω, Pa j p q ω ∂P
      ≤ (d : ℝ) * ((n : ℝ) ^ 2 * (d : ℝ) *
          (4 * ((M : ℝ) * ((1 / 2 : ℝ) * C ^ 2) ^ 2 * (18 * δ ^ 2)))) :=
        mul_le_mul_of_nonneg_left hsum_bound (Nat.cast_nonneg d)
    _ = 18 * (n : ℝ) ^ 2 * (d : ℝ) ^ 2 * C ^ 4 * ((M : ℝ) * δ) * δ := by ring
    _ = (18 * (n : ℝ) ^ 2 * (d : ℝ) ^ 2 * C ^ 4 * T) * δ := by
        rw [mul_taspStepSize_self T hM]

/-- Bound on `taspErrorCrossHigherSup` (`term b`, `Appendix B`, `lines 510–524`). -/
theorem integral_taspErrorCrossHigherSup_le {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hBoI_meas : Measurable BoI) (hB_meas : ∀ j : Fin d, Measurable (B j))
    {C : ℝ} (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 1 ≤ M) :
    Integrable (taspErrorCrossHigherSup BoI B R₀ T M W) P ∧
      ∫ ω, taspErrorCrossHigherSup BoI B R₀ T M W ω ∂P ≤
        3 * ((4 * (n : ℝ) ^ 2 * (d : ℝ) ^ 4 * C ^ 4 * T) * (taspStepSize T M) +
          (8 * (n : ℝ) ^ 2 * (d : ℝ) ^ 2 *
            ((C + (1 / 2 : ℝ) * (d : ℝ) * C ^ 2) * C) ^ 2 * T) * (taspStepSize T M) ^ 2 +
          ((1 / 4 : ℝ) * T ^ 2 * (C + (1 / 2 : ℝ) * (d : ℝ) * C ^ 2) ^ 4) *
            (taspStepSize T M) ^ 2) := by
  have hC_nn : 0 ≤ C := hC.1
  let Ce : ℝ := C + (1 / 2 : ℝ) * (d : ℝ) * C ^ 2
  have hCe_nn : 0 ≤ Ce := by positivity
  let Kb1 : ℝ := 4 * (n : ℝ) ^ 2 * (d : ℝ) ^ 4 * C ^ 4 * T
  let Kb2 : ℝ := 8 * (n : ℝ) ^ 2 * (d : ℝ) ^ 2 * (Ce * C) ^ 2 * T
  let Kb3 : ℝ := (1 / 4 : ℝ) * T ^ 2 * Ce ^ 4
  let δ := taspStepSize T M
  have hδ_pos : 0 < δ := taspStepSize_pos hT hM
  let 𝒢 := taspGridFiltration ℱ T M hT.le
  let dW (j : Fin d) (k : ℕ) (ω : Ω) : ℝ :=
    W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω
  obtain ⟨hRk_meas, hdW_meas⟩ := measurable_taspGridData hW hBoI_meas hB_meas R₀ hT.le M
  have hdW_indep_vec : ∀ k, Indep
      (MeasurableSpace.comap (fun ω (j : Fin d) ↦ dW j k ω) inferInstance) (𝒢 k) P :=
    fun k ↦ (hW.2.2.2 (taspGridTime_mono hT.le M (Nat.le_succ k))).2
  have hdW_iIndep : ∀ k, iIndepFun (fun j ω ↦ dW j k ω) P :=
    fun k ↦ (hW.2.2.2 (taspGridTime_mono hT.le M (Nat.le_succ k))).1
  have hdt : ∀ k, (taspGridTime T M (k + 1) : ℝ) - (taspGridTime T M k : ℝ) = δ :=
    coe_taspGridTime_succ_sub hT.le M
  let termB1 (k : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
    let Rk := (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
    (1 / 2 : ℝ) • (Rk * ∑ j : Fin d, ∑ j' ∈ Finset.univ.erase j,
      (dW j k ω * dW j' k ω) • (B j Rk * B j' Rk))
  let termB2 (k : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
    let Rk := (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
    let Bek := effectiveTangentDrift BoI B Rk
    (1 / 2 : ℝ) • (Rk * (δ • ∑ j : Fin d, dW j k ω • (Bek * B j Rk + B j Rk * Bek)))
  let termB3 (k : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
    let Rk := (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
    let Bek := effectiveTangentDrift BoI B Rk
    (1 / 2 : ℝ) • (Rk * ((δ ^ 2) • (Bek ^ 2)))
  have hsplitB : ∀ k ω, errorCrossAndHigher BoI B R₀ T M W k ω =
      termB1 k ω + termB2 k ω + termB3 k ω := fun k ω ↦ by
    dsimp only [termB1, termB2, termB3, δ, dW]
    rw [errorCrossAndHigher_def]
    simp only [Matrix.mul_add, smul_add]
  let supB1 (ω : Ω) : ℝ := (Finset.Iic M).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le M)⟩
    fun m ↦ ‖∑ k ∈ Finset.range m, termB1 k ω‖ ^ 2
  let supB2 (ω : Ω) : ℝ := (Finset.Iic M).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le M)⟩
    fun m ↦ ‖∑ k ∈ Finset.range m, termB2 k ω‖ ^ 2
  let supB3 (ω : Ω) : ℝ := (Finset.Iic M).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le M)⟩
    fun m ↦ ‖∑ k ∈ Finset.range m, termB3 k ω‖ ^ 2
  -- Subterm B1: off-diagonal Brownian products dW_j * dW_{j'} (j ≠ j')
  have hB1_bound : Integrable supB1 P ∧ ∫ ω, supB1 ω ∂P ≤ Kb1 * δ := by
    let Hb1 (u : Fin d × Fin d) (p q : Fin n) (k : ℕ) (ω : Ω) : ℝ :=
      if u.1 ≠ u.2 then
        let Rk := (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
        ((1 / 2 : ℝ) • (Rk * (B u.1 Rk * B u.2 Rk))) p q
      else 0
    let ξb1 (u : Fin d × Fin d) (k : ℕ) (ω : Ω) : ℝ :=
      if u.1 ≠ u.2 then dW u.1 k ω * dW u.2 k ω else 0
    have hHb1_meas : ∀ u p q k, Measurable[𝒢 k] (Hb1 u p q k) := by
      intro u p q k
      by_cases hu : u.1 ≠ u.2
      · have hHb1_eq : Hb1 u p q k = fun ω ↦
            let Rk := (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
            ((1 / 2 : ℝ) • (Rk * (B u.1 Rk * B u.2 Rk))) p q := by
          ext ω; simp [Hb1, hu]
        rw [hHb1_eq]
        let _ : MeasurableSpace Ω := 𝒢 k
        have hprod : Measurable (fun ω ↦
            (1 / 2 : ℝ) • ((taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
              (B u.1 (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
                B u.2 (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)))) :=
          measurable_matrix_smul.comp (measurable_const.prodMk
            (measurable_matrix_mul.comp ((hRk_meas k).prodMk
              (measurable_matrix_mul.comp
                (((hB_meas u.1).comp (hRk_meas k)).prodMk ((hB_meas u.2).comp (hRk_meas k)))))))
        exact (measurable_matrix_entry p q).comp hprod
      · have hHb1_eq : Hb1 u p q k = fun _ ↦ 0 := by
          ext ω; simp [Hb1, hu]
        rw [hHb1_eq]
        exact measurable_const
    have hHb1_bdd : ∀ u p q k ω, |Hb1 u p q k ω| ≤ (1 / 2 : ℝ) * C ^ 2 := by
      intro u p q k ω
      by_cases hu : u.1 ≠ u.2
      · have hval : Hb1 u p q k ω =
            ((1 / 2 : ℝ) • ((taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
              (B u.1 (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
                B u.2 (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)))) p q := by
          simp [Hb1, hu]
        rw [hval]
        refine (matrix_entry_abs_le_frobenius _ p q).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (by norm_num),
          frobenius_norm_so_mul (taspIterate BoI B R₀ T M W k ω)]
        have h1 := hC.2.2 u.1 (taspIterate BoI B R₀ T M W k ω)
        have h2 := hC.2.2 u.2 (taspIterate BoI B R₀ T M W k ω)
        have hmul : ‖B u.1 (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
            B u.2 (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)‖ ≤ C ^ 2 := by
          rw [sq]
          exact (norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) hC_nn)
        linarith
      · simp only [Hb1, hu, ↓reduceIte, abs_zero]
        positivity
    have hξb1_meas : ∀ u k, Measurable[𝒢 (k + 1)] (ξb1 u k) := fun u k ↦ by
      by_cases hu : u.1 ≠ u.2
      · have hξ_eq : ξb1 u k = fun ω ↦ dW u.1 k ω * dW u.2 k ω := by
          ext ω; simp [ξb1, hu]
        rw [hξ_eq]
        exact (hdW_meas u.1 k).mul (hdW_meas u.2 k)
      · have hξ_eq : ξb1 u k = fun _ ↦ 0 := by
          ext ω; simp [ξb1, hu]
        rw [hξ_eq]
        exact measurable_const
    have hξb1_indep : ∀ u k, Indep (MeasurableSpace.comap (ξb1 u k) inferInstance) (𝒢 k) P := by
      intro u k
      have hcomp : ξb1 u k = (fun f : Fin d → ℝ ↦ if u.1 ≠ u.2 then f u.1 * f u.2 else 0) ∘
          (fun ω (j : Fin d) ↦ dW j k ω) := by
        ext ω
        rfl
      have hmeas_fn : Measurable (fun f : Fin d → ℝ ↦
          if u.1 ≠ u.2 then f u.1 * f u.2 else 0) := by
        by_cases hu : u.1 ≠ u.2
        · have heq : (fun f : Fin d → ℝ ↦ if u.1 ≠ u.2 then f u.1 * f u.2 else 0) =
              fun f ↦ f u.1 * f u.2 := funext fun _ ↦ by simp [hu]
          rw [heq]
          exact (measurable_pi_apply u.1).mul (measurable_pi_apply u.2)
        · have heq : (fun f : Fin d → ℝ ↦ if u.1 ≠ u.2 then f u.1 * f u.2 else 0) =
              fun _ ↦ 0 := funext fun _ ↦ by simp [hu]
          rw [heq]
          exact measurable_const
      have hle : MeasurableSpace.comap (ξb1 u k) inferInstance ≤
          MeasurableSpace.comap (fun ω (j : Fin d) ↦ dW j k ω) inferInstance := by
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hmeas_fn.comap_le
      exact indep_of_indep_of_le_left (hdW_indep_vec k) hle
    have hξb1_props : ∀ u k, MemLp (ξb1 u k) 2 P ∧ ∫ ω, ξb1 u k ω ∂P = 0 ∧
        ∫ ω, ξb1 u k ω ^ 2 ∂P ≤ 4 * δ ^ 2 := by
      intro u k
      by_cases hu : u.1 ≠ u.2
      · have hξ_eq : ξb1 u k = fun ω ↦ dW u.1 k ω * dW u.2 k ω := by
          ext ω; simp [ξb1, hu]
        rw [hξ_eq]
        have hst := taspGridTime_mono hT.le M (Nat.le_succ k)
        have hind12 : IndepFun (dW u.1 k) (dW u.2 k) P := (hdW_iIndep k).indepFun hu
        have hlp1 : MemLp (dW u.1 k) 2 P :=
          ((hW.coord_isFilteredPreBrownianReal u.1).hasLaw_sub_of_le hst).memLp
            (memLp_id_gaussianReal' 2 (by simp))
        have hlp2 : MemLp (dW u.2 k) 2 P :=
          ((hW.coord_isFilteredPreBrownianReal u.2).hasLaw_sub_of_le hst).memLp
            (memLp_id_gaussianReal' 2 (by simp))
        have hmean1 : ∫ ω, dW u.1 k ω ∂P = 0 :=
          preBrownian_integral_sub_eq_zero
            (hW.coord_isFilteredPreBrownianReal u.1).toIsPreBrownianReal hst
        have hmean2 : ∫ ω, dW u.2 k ω ∂P = 0 :=
          preBrownian_integral_sub_eq_zero
            (hW.coord_isFilteredPreBrownianReal u.2).toIsPreBrownianReal hst
        have hmean : ∫ ω, dW u.1 k ω * dW u.2 k ω ∂P = 0 := by
          have hmul := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hind12
            ((hdW_meas u.1 k).mono (𝒢.le (k + 1)) le_rfl).aestronglyMeasurable
            ((hdW_meas u.2 k).mono (𝒢.le (k + 1)) le_rfl).aestronglyMeasurable
          change ∫ ω, (dW u.1 k * dW u.2 k) ω ∂P = 0
          rw [hmul, hmean1, hmean2, mul_zero]
        have hsq_lp : MemLp (fun ω ↦ dW u.1 k ω * dW u.2 k ω) 2 P := by
          have hsm : AEStronglyMeasurable (fun ω ↦ dW u.1 k ω * dW u.2 k ω) P :=
            (((hdW_meas u.1 k).mono (𝒢.le (k + 1)) le_rfl).mul
              ((hdW_meas u.2 k).mono (𝒢.le (k + 1)) le_rfl)).aestronglyMeasurable
          have hind_sq : IndepFun (fun ω ↦ dW u.1 k ω ^ 2) (fun ω ↦ dW u.2 k ω ^ 2) P :=
            ProbabilityTheory.IndepFun.comp hind12
              (measurable_id.pow_const 2) (measurable_id.pow_const 2)
          have hint_sq : Integrable (fun ω ↦ (dW u.1 k ω * dW u.2 k ω) ^ 2) P := by
            have heq : (fun ω ↦ (dW u.1 k ω * dW u.2 k ω) ^ 2) =
                (fun ω ↦ dW u.1 k ω ^ 2) * (fun ω ↦ dW u.2 k ω ^ 2) := by
              ext ω; simp [mul_pow]
            rw [heq]
            exact ProbabilityTheory.IndepFun.integrable_mul hind_sq
              hlp1.integrable_sq hlp2.integrable_sq
          exact (memLp_two_iff_integrable_sq hsm).mpr hint_sq
        have hvar : ∫ ω, (dW u.1 k ω * dW u.2 k ω) ^ 2 ∂P ≤ 4 * δ ^ 2 := by
          have hind_sq : IndepFun (fun ω ↦ dW u.1 k ω ^ 2) (fun ω ↦ dW u.2 k ω ^ 2) P :=
            ProbabilityTheory.IndepFun.comp hind12
              (measurable_id.pow_const 2) (measurable_id.pow_const 2)
          have heq : (fun ω ↦ (dW u.1 k ω * dW u.2 k ω) ^ 2) =
              (fun ω ↦ dW u.1 k ω ^ 2) * (fun ω ↦ dW u.2 k ω ^ 2) := by
            ext ω; simp [mul_pow]
          rw [heq, ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hind_sq
            (((hdW_meas u.1 k).mono (𝒢.le (k + 1)) le_rfl).pow_const 2).aestronglyMeasurable
            (((hdW_meas u.2 k).mono (𝒢.le (k + 1)) le_rfl).pow_const 2).aestronglyMeasurable,
            preBrownian_integral_sub_sq_eq
              (hW.coord_isFilteredPreBrownianReal u.1).toIsPreBrownianReal hst,
            preBrownian_integral_sub_sq_eq
              (hW.coord_isFilteredPreBrownianReal u.2).toIsPreBrownianReal hst, hdt k]
          nlinarith [sq_nonneg δ]
        exact ⟨hsq_lp, hmean, hvar⟩
      · have hξ_eq : ξb1 u k = fun _ ↦ 0 := by
          ext ω; simp [ξb1, hu]
        rw [hξ_eq]
        exact ⟨MemLp.zero, by simp, by
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
          positivity⟩
    have hB1_entry : ∀ p q m ω,
        (∑ k ∈ Finset.range m, termB1 k ω) p q =
          ∑ u : Fin d × Fin d, discretePredictableSum (Hb1 u p q) (ξb1 u) m ω := by
      intro p q m ω
      simp only [termB1, discretePredictableSum_def, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.mul_sum, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fintype.sum_prod_type]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      have hdiag : Hb1 (j, j) p q k ω * ξb1 (j, j) k ω = 0 := by simp [Hb1, ξb1]
      rw [hdiag, add_zero]
      refine Finset.sum_congr rfl fun j' hj' ↦ ?_
      have hne : j ≠ j' := (Finset.ne_of_mem_erase hj').symm
      simp only [Hb1, ξb1, hne, ne_eq, not_false_eq_true, ↓reduceIte, Matrix.mul_smul,
        Matrix.smul_apply, smul_eq_mul]
      ring
    let Pb1 (u : Fin d × Fin d) (p q : Fin n) (ω : Ω) : ℝ :=
      (partialSups (fun k ω ↦ |discretePredictableSum (Hb1 u p q) (ξb1 u) k ω|) M ω) ^ 2
    have hPb1_props : ∀ u p q, Integrable (Pb1 u p q) P ∧
        ∫ ω, Pb1 u p q ω ∂P ≤ 4 * ((M : ℝ) * ((1 / 2 : ℝ) * C ^ 2) ^ 2 * (4 * δ ^ 2)) :=
      fun u p q ↦ integral_partialSups_sq_discretePredictableSum_le (by positivity)
        (hHb1_meas u p q) (hHb1_bdd u p q) (hξb1_meas u) (hξb1_indep u)
        (fun k ↦ (hξb1_props u k).1) (fun k ↦ (hξb1_props u k).2.1)
        (fun k ↦ (hξb1_props u k).2.2) M
    let domB1 (ω : Ω) : ℝ :=
      (d : ℝ) ^ 2 * ∑ p : Fin n, ∑ q : Fin n, ∑ u : Fin d × Fin d, Pb1 u p q ω
    have hdomB1_int : Integrable domB1 P :=
      Integrable.const_mul (integrable_finset_sum_idx _ fun p _ ↦
        integrable_finset_sum_idx _ fun q _ ↦
          integrable_finset_sum_idx _ fun u _ ↦ (hPb1_props u p q).1) ((d : ℝ) ^ 2)
    have hsupB1_le : ∀ ω, supB1 ω ≤ domB1 ω := by
      intro ω
      refine Finset.sup'_le _ _ fun m hm ↦ ?_
      rw [frobenius_norm_sq_eq_sum_entries]
      dsimp only [domB1]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      rw [hB1_entry]
      refine (sq_sum_le_card_mul_sum_sq _).trans ?_
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, sq]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ ?_) (by positivity)
      have hle : |discretePredictableSum (Hb1 u p q) (ξb1 u) m ω| ≤
          partialSups (fun k ω ↦ |discretePredictableSum (Hb1 u p q) (ξb1 u) k ω|) M ω := by
        rw [partialSups_apply, Finset.sup'_apply]
        exact Finset.le_sup' (fun k ↦ |discretePredictableSum (Hb1 u p q) (ξb1 u) k ω|) hm
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    have hsupB1_meas : Measurable supB1 := by
      have hfn : supB1 = (Finset.Iic M).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le M)⟩
          (fun m ω ↦ ‖∑ k ∈ Finset.range m, termB1 k ω‖ ^ 2) := by
        ext ω
        exact (Finset.sup'_apply (f := fun m ω ↦ ‖∑ k ∈ Finset.range m, termB1 k ω‖ ^ 2) _ ω).symm
      rw [hfn]
      refine Finset.measurable_sup' (s := Finset.Iic M)
        ⟨0, Finset.mem_Iic.mpr (Nat.zero_le M)⟩ fun m _ ↦ ?_
      have hm_meas : Measurable (fun ω ↦ ∑ k ∈ Finset.range m, termB1 k ω) := by
        refine measurable_matrix_of_entries fun p q ↦ ?_
        have heq_e : (fun ω ↦ (∑ k ∈ Finset.range m, termB1 k ω) p q) =
            fun ω ↦ ∑ u : Fin d × Fin d, discretePredictableSum (Hb1 u p q) (ξb1 u) m ω :=
          funext fun ω ↦ hB1_entry p q m ω
        rw [heq_e]
        refine Finset.measurable_sum Finset.univ fun u _ ↦
          Finset.measurable_sum (Finset.range m) fun k _ ↦ ?_
        exact ((hHb1_meas u p q k).mono (𝒢.le k) le_rfl).mul
          ((hξb1_meas u k).mono (𝒢.le (k + 1)) le_rfl)
      exact measurable_frobenius_norm_sq hm_meas
    have hsupB1_int : Integrable supB1 P :=
      hdomB1_int.mono' hsupB1_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
        have hnn : 0 ≤ supB1 ω :=
          (sq_nonneg _).trans (Finset.le_sup' (fun m ↦ ‖∑ k ∈ Finset.range m, termB1 k ω‖ ^ 2)
            (Finset.mem_Iic.mpr (Nat.zero_le M)))
        rw [Real.norm_of_nonneg hnn]
        exact hsupB1_le ω)
    refine ⟨hsupB1_int, (integral_mono hsupB1_int hdomB1_int hsupB1_le).trans ?_⟩
    dsimp only [domB1]
    rw [integral_const_mul, integral_finset_sum_idx _ fun p _ ↦
      integrable_finset_sum_idx _ fun q _ ↦
        integrable_finset_sum_idx _ fun u _ ↦ (hPb1_props u p q).1]
    simp_rw [integral_finset_sum_idx _ fun q _ ↦
      integrable_finset_sum_idx _ fun u _ ↦ (hPb1_props u _ q).1]
    simp_rw [integral_finset_sum_idx _ fun u _ ↦ (hPb1_props u _ _).1]
    have hsum_b1 :
        ∑ p : Fin n, ∑ q : Fin n, ∑ u : Fin d × Fin d, ∫ ω, Pb1 u p q ω ∂P ≤
          (n : ℝ) ^ 2 * (d : ℝ) ^ 2 *
            (4 * ((M : ℝ) * ((1 / 2 : ℝ) * C ^ 2) ^ 2 * (4 * δ ^ 2))) := by
      have hu_le : ∀ p : Fin n, ∀ q : Fin n,
          ∑ u : Fin d × Fin d, ∫ ω, Pb1 u p q ω ∂P ≤
            (d : ℝ) ^ 2 * (4 * ((M : ℝ) * ((1 / 2 : ℝ) * C ^ 2) ^ 2 * (4 * δ ^ 2))) := fun p q ↦ by
        calc
          ∑ u : Fin d × Fin d, ∫ ω, Pb1 u p q ω ∂P
            ≤ ∑ _u : Fin d × Fin d, (4 * ((M : ℝ) * ((1 / 2 : ℝ) * C ^ 2) ^ 2 * (4 * δ ^ 2))) :=
              Finset.sum_le_sum fun u _ ↦ (hPb1_props u p q).2
          _ = (d : ℝ) ^ 2 *
                (4 * ((M : ℝ) * ((1 / 2 : ℝ) * C ^ 2) ^ 2 * (4 * δ ^ 2))) := by
              simp [Fintype.card_prod, sq]
      calc
        ∑ p : Fin n, ∑ q : Fin n, ∑ u : Fin d × Fin d, ∫ ω, Pb1 u p q ω ∂P
          ≤ ∑ _p : Fin n, ∑ _q : Fin n,
              ((d : ℝ) ^ 2 * (4 * ((M : ℝ) * ((1 / 2 : ℝ) * C ^ 2) ^ 2 * (4 * δ ^ 2)))) :=
            Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hu_le p q
        _ = (n : ℝ) ^ 2 * (d : ℝ) ^ 2 *
              (4 * ((M : ℝ) * ((1 / 2 : ℝ) * C ^ 2) ^ 2 * (4 * δ ^ 2))) := by
            simp [sq]
            ring
    calc
      (d : ℝ) ^ 2 * ∑ p : Fin n, ∑ q : Fin n, ∑ u : Fin d × Fin d, ∫ ω, Pb1 u p q ω ∂P
        ≤ (d : ℝ) ^ 2 * ((n : ℝ) ^ 2 * (d : ℝ) ^ 2 *
            (4 * ((M : ℝ) * ((1 / 2 : ℝ) * C ^ 2) ^ 2 * (4 * δ ^ 2)))) :=
          mul_le_mul_of_nonneg_left hsum_b1 (by positivity)
      _ = 4 * (n : ℝ) ^ 2 * (d : ℝ) ^ 4 * C ^ 4 * ((M : ℝ) * δ) * δ := by ring
      _ = Kb1 * δ := by
          rw [mul_taspStepSize_self T hM]
  -- Subterm B2: O(δ^{3/2}) drift-Brownian cross martingale bound
  have hB2_bound : Integrable supB2 P ∧ ∫ ω, supB2 ω ∂P ≤ Kb2 * δ ^ 2 := by
    let Hb2 (j : Fin d) (p q : Fin n) (k : ℕ) (ω : Ω) : ℝ :=
      let Rk := (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
      let Bek := effectiveTangentDrift BoI B Rk
      ((1 / 2 : ℝ) • (Rk * (δ • (Bek * B j Rk + B j Rk * Bek)))) p q
    let ξb2 (j : Fin d) (k : ℕ) (ω : Ω) : ℝ := dW j k ω
    have hHb2_meas : ∀ j p q k, Measurable[𝒢 k] (Hb2 j p q k) := by
      intro j p q k
      let _ : MeasurableSpace Ω := 𝒢 k
      have hBe_meas : Measurable (fun ω ↦ effectiveTangentDrift BoI B
          (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) := by
        have hdef : (fun ω ↦ effectiveTangentDrift BoI B
            (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) =
            fun ω ↦ BoI (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) -
              (1 / 2 : ℝ) • ∑ i : Fin d,
                (B i (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) ^ 2 :=
          funext fun _ ↦ rfl
        rw [hdef]
        refine Measurable.comp measurable_matrix_sub ((hBoI_meas.comp (hRk_meas k)).prodMk ?_)
        refine Measurable.comp (measurable_matrix_const_smul (1 / 2 : ℝ)) ?_
        refine measurable_matrix_of_entries fun r s ↦ ?_
        have hsum_e : (fun ω ↦ (∑ i : Fin d,
            (B i (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) ^ 2) r s) =
            fun ω ↦ ∑ i : Fin d,
              ((B i (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) ^ 2) r s :=
          funext fun _ ↦ Matrix.sum_apply r s Finset.univ _
        change Measurable (fun ω ↦ (∑ i : Fin d,
            (B i (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) ^ 2) r s)
        rw [hsum_e]
        refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
        have hsq : Measurable (fun ω ↦
            (B i (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) ^ 2) := by
          simp_rw [sq]
          exact Measurable.comp measurable_matrix_mul
            (((hB_meas i).comp (hRk_meas k)).prodMk ((hB_meas i).comp (hRk_meas k)))
        exact (measurable_matrix_entry r s).comp hsq
      have hanti : Measurable (fun ω ↦
          effectiveTangentDrift BoI B (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
            B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) +
          B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
            effectiveTangentDrift BoI B
              (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) :=
        Measurable.comp measurable_matrix_add
          ((Measurable.comp measurable_matrix_mul
              (hBe_meas.prodMk ((hB_meas j).comp (hRk_meas k)))).prodMk
            (Measurable.comp measurable_matrix_mul
              (((hB_meas j).comp (hRk_meas k)).prodMk hBe_meas)))
      have hfull : Measurable (fun ω ↦
          (1 / 2 : ℝ) • ((taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
            (δ • (effectiveTangentDrift BoI B
                (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
              B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) +
            B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
              effectiveTangentDrift BoI B
                (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ))))) :=
        Measurable.comp (measurable_matrix_const_smul (1 / 2 : ℝ))
          (Measurable.comp measurable_matrix_mul ((hRk_meas k).prodMk
            (Measurable.comp (measurable_matrix_const_smul δ) hanti)))
      exact (measurable_matrix_entry p q).comp hfull
    have hHb2_bdd : ∀ j p q k ω, |Hb2 j p q k ω| ≤ δ * Ce * C := by
      intro j p q k ω
      dsimp only [Hb2]
      refine (matrix_entry_abs_le_frobenius _ p q).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by norm_num),
        frobenius_norm_so_mul (taspIterate BoI B R₀ T M W k ω),
        norm_smul, Real.norm_of_nonneg hδ_pos.le]
      have hBe_n : ‖effectiveTangentDrift BoI B
          (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)‖ ≤ Ce :=
        frobenius_norm_effectiveTangentDrift_le hC (taspIterate BoI B R₀ T M W k ω)
      have hBj_n : ‖B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)‖ ≤ C :=
        hC.2.2 j (taspIterate BoI B R₀ T M W k ω)
      have htri : ‖effectiveTangentDrift BoI B
            (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
          B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) +
          B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
          effectiveTangentDrift BoI B
            (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 2 * (Ce * C) := by
        have hm1 : ‖effectiveTangentDrift BoI B
              (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
            B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)‖ ≤ Ce * C :=
          (norm_mul_le _ _).trans (mul_le_mul hBe_n hBj_n (norm_nonneg _) hCe_nn)
        have hm2 : ‖B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
            effectiveTangentDrift BoI B
              (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)‖ ≤ C * Ce :=
          (norm_mul_le _ _).trans (mul_le_mul hBj_n hBe_n (norm_nonneg _) hC_nn)
        linarith [norm_add_le
          (effectiveTangentDrift BoI B
            (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
            B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ))
          (B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
            effectiveTangentDrift BoI B
              (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ))]
      nlinarith
    have hξb2_props : ∀ j k, MemLp (ξb2 j k) 2 P ∧ ∫ ω, ξb2 j k ω ∂P = 0 ∧
        ∫ ω, ξb2 j k ω ^ 2 ∂P ≤ 2 * δ := by
      intro j k
      have hst := taspGridTime_mono hT.le M (Nat.le_succ k)
      have hlp : MemLp (dW j k) 2 P :=
        ((hW.coord_isFilteredPreBrownianReal j).hasLaw_sub_of_le hst).memLp
          (memLp_id_gaussianReal' 2 (by simp))
      have hmean : ∫ ω, dW j k ω ∂P = 0 :=
        preBrownian_integral_sub_eq_zero
          (hW.coord_isFilteredPreBrownianReal j).toIsPreBrownianReal hst
      have hvar : ∫ ω, dW j k ω ^ 2 ∂P ≤ 2 * δ := by
        rw [preBrownian_integral_sub_sq_eq
          (hW.coord_isFilteredPreBrownianReal j).toIsPreBrownianReal hst, hdt k]
        linarith
      exact ⟨hlp, hmean, hvar⟩
    have hB2_entry : ∀ p q m ω,
        (∑ k ∈ Finset.range m, termB2 k ω) p q =
          ∑ j : Fin d, discretePredictableSum (Hb2 j p q) (ξb2 j) m ω := by
      intro p q m ω
      simp only [termB2, discretePredictableSum_def, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.mul_smul, Matrix.mul_sum, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [Hb2, ξb2]
      simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
      ring
    let Pb2 (j : Fin d) (p q : Fin n) (ω : Ω) : ℝ :=
      (partialSups (fun k ω ↦ |discretePredictableSum (Hb2 j p q) (ξb2 j) k ω|) M ω) ^ 2
    have hPb2_props : ∀ j p q, Integrable (Pb2 j p q) P ∧
        ∫ ω, Pb2 j p q ω ∂P ≤ 4 * ((M : ℝ) * (δ * Ce * C) ^ 2 * (2 * δ)) :=
      fun j p q ↦ integral_partialSups_sq_discretePredictableSum_le (by positivity)
        (hHb2_meas j p q) (hHb2_bdd j p q) (hdW_meas j)
        (fun k ↦ (hW.coord_isFilteredPreBrownianReal j).indep_sub
          (taspGridTime_mono hT.le M (Nat.le_succ k)))
        (fun k ↦ (hξb2_props j k).1) (fun k ↦ (hξb2_props j k).2.1)
        (fun k ↦ (hξb2_props j k).2.2) M
    let domB2 (ω : Ω) : ℝ := (d : ℝ) * ∑ p : Fin n, ∑ q : Fin n, ∑ j : Fin d, Pb2 j p q ω
    have hdomB2_int : Integrable domB2 P :=
      Integrable.const_mul (integrable_finset_sum_idx _ fun p _ ↦
        integrable_finset_sum_idx _ fun q _ ↦
          integrable_finset_sum_idx _ fun j _ ↦ (hPb2_props j p q).1) (d : ℝ)
    have hsupB2_le : ∀ ω, supB2 ω ≤ domB2 ω := by
      intro ω
      refine Finset.sup'_le _ _ fun m hm ↦ ?_
      rw [frobenius_norm_sq_eq_sum_entries]
      dsimp only [domB2]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      rw [hB2_entry]
      refine (sq_sum_le_card_mul_sum_sq _).trans ?_
      simp only [Fintype.card_fin]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg d)
      have hle : |discretePredictableSum (Hb2 j p q) (ξb2 j) m ω| ≤
          partialSups (fun k ω ↦ |discretePredictableSum (Hb2 j p q) (ξb2 j) k ω|) M ω := by
        rw [partialSups_apply, Finset.sup'_apply]
        exact Finset.le_sup' (fun k ↦ |discretePredictableSum (Hb2 j p q) (ξb2 j) k ω|) hm
      calc
        discretePredictableSum (Hb2 j p q) (ξb2 j) m ω ^ 2
          = |discretePredictableSum (Hb2 j p q) (ξb2 j) m ω| ^ 2 := (sq_abs _).symm
        _ ≤ Pb2 j p q ω := pow_le_pow_left₀ (abs_nonneg _) hle 2
    have hsupB2_meas : Measurable supB2 := by
      have hfn : supB2 = (Finset.Iic M).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le M)⟩
          (fun m ω ↦ ‖∑ k ∈ Finset.range m, termB2 k ω‖ ^ 2) := by
        ext ω
        exact (Finset.sup'_apply (f := fun m ω ↦ ‖∑ k ∈ Finset.range m, termB2 k ω‖ ^ 2) _ ω).symm
      rw [hfn]
      refine Finset.measurable_sup' (s := Finset.Iic M)
        ⟨0, Finset.mem_Iic.mpr (Nat.zero_le M)⟩ fun m _ ↦ ?_
      have hm_meas : Measurable (fun ω ↦ ∑ k ∈ Finset.range m, termB2 k ω) := by
        refine measurable_matrix_of_entries fun p q ↦ ?_
        have heq_e : (fun ω ↦ (∑ k ∈ Finset.range m, termB2 k ω) p q) =
            fun ω ↦ ∑ j : Fin d, discretePredictableSum (Hb2 j p q) (ξb2 j) m ω :=
          funext fun ω ↦ hB2_entry p q m ω
        rw [heq_e]
        refine Finset.measurable_sum Finset.univ fun j _ ↦
          Finset.measurable_sum (Finset.range m) fun k _ ↦ ?_
        exact ((hHb2_meas j p q k).mono (𝒢.le k) le_rfl).mul
          ((hdW_meas j k).mono (𝒢.le (k + 1)) le_rfl)
      exact measurable_frobenius_norm_sq hm_meas
    have hsupB2_int : Integrable supB2 P :=
      hdomB2_int.mono' hsupB2_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
        have hnn : 0 ≤ supB2 ω :=
          (sq_nonneg _).trans (Finset.le_sup' (fun m ↦ ‖∑ k ∈ Finset.range m, termB2 k ω‖ ^ 2)
            (Finset.mem_Iic.mpr (Nat.zero_le M)))
        rw [Real.norm_of_nonneg hnn]
        exact hsupB2_le ω)
    refine ⟨hsupB2_int, (integral_mono hsupB2_int hdomB2_int hsupB2_le).trans ?_⟩
    dsimp only [domB2]
    rw [integral_const_mul, integral_finset_sum_idx _ fun p _ ↦
      integrable_finset_sum_idx _ fun q _ ↦
        integrable_finset_sum_idx _ fun j _ ↦ (hPb2_props j p q).1]
    simp_rw [integral_finset_sum_idx _ fun q _ ↦
      integrable_finset_sum_idx _ fun j _ ↦ (hPb2_props j _ q).1]
    simp_rw [integral_finset_sum_idx _ fun j _ ↦ (hPb2_props j _ _).1]
    have hsum_b2 :
        ∑ p : Fin n, ∑ q : Fin n, ∑ j : Fin d, ∫ ω, Pb2 j p q ω ∂P ≤
          (n : ℝ) ^ 2 * (d : ℝ) * (4 * ((M : ℝ) * (δ * Ce * C) ^ 2 * (2 * δ))) := by
      have hj_le : ∀ p : Fin n, ∀ q : Fin n,
          ∑ j : Fin d, ∫ ω, Pb2 j p q ω ∂P ≤
            (d : ℝ) * (4 * ((M : ℝ) * (δ * Ce * C) ^ 2 * (2 * δ))) := fun p q ↦ by
        calc
          ∑ j : Fin d, ∫ ω, Pb2 j p q ω ∂P
            ≤ ∑ _j : Fin d, (4 * ((M : ℝ) * (δ * Ce * C) ^ 2 * (2 * δ))) :=
              Finset.sum_le_sum fun j _ ↦ (hPb2_props j p q).2
          _ = (d : ℝ) * (4 * ((M : ℝ) * (δ * Ce * C) ^ 2 * (2 * δ))) := by simp
      calc
        ∑ p : Fin n, ∑ q : Fin n, ∑ j : Fin d, ∫ ω, Pb2 j p q ω ∂P
          ≤ ∑ _p : Fin n, ∑ _q : Fin n,
              ((d : ℝ) * (4 * ((M : ℝ) * (δ * Ce * C) ^ 2 * (2 * δ)))) :=
            Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hj_le p q
        _ = (n : ℝ) ^ 2 * (d : ℝ) * (4 * ((M : ℝ) * (δ * Ce * C) ^ 2 * (2 * δ))) := by
            simp [sq]
            ring
    calc
      (d : ℝ) * ∑ p : Fin n, ∑ q : Fin n, ∑ j : Fin d, ∫ ω, Pb2 j p q ω ∂P
        ≤ (d : ℝ) * ((n : ℝ) ^ 2 * (d : ℝ) * (4 * ((M : ℝ) * (δ * Ce * C) ^ 2 * (2 * δ)))) :=
          mul_le_mul_of_nonneg_left hsum_b2 (Nat.cast_nonneg d)
      _ = 8 * (n : ℝ) ^ 2 * (d : ℝ) ^ 2 * (Ce * C) ^ 2 * ((M : ℝ) * δ) * δ ^ 2 := by ring
      _ = Kb2 * δ ^ 2 := by
          rw [mul_taspStepSize_self T hM]
  -- Subterm B3: deterministic O(δ²) drift-squared bound
  have hB3_le : ∀ ω, supB3 ω ≤ Kb3 * δ ^ 2 := by
    intro ω
    refine Finset.sup'_le _ _ fun m hm ↦ ?_
    have hm_le : m ≤ M := Finset.mem_Iic.mp hm
    have hnorm_sum : ‖∑ k ∈ Finset.range m, termB3 k ω‖ ≤
        (m : ℝ) * ((1 / 2 : ℝ) * δ ^ 2 * Ce ^ 2) := by
      have htri : ‖∑ k ∈ Finset.range m, termB3 k ω‖ ≤
          ∑ k ∈ Finset.range m, ‖termB3 k ω‖ := norm_sum_le _ _
      have hterm : ∀ k ∈ Finset.range m, ‖termB3 k ω‖ ≤ (1 / 2 : ℝ) * δ ^ 2 * Ce ^ 2 := by
        intro k _
        dsimp only [termB3]
        rw [norm_smul, Real.norm_of_nonneg (by norm_num),
          frobenius_norm_so_mul (taspIterate BoI B R₀ T M W k ω),
          norm_smul, Real.norm_of_nonneg (sq_nonneg δ)]
        have hBe_n := frobenius_norm_effectiveTangentDrift_le hC
          (taspIterate BoI B R₀ T M W k ω)
        have hBe2 : ‖effectiveTangentDrift BoI B
            (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) ^ 2‖ ≤ Ce ^ 2 := by
          rw [sq, sq]
          exact (norm_mul_le _ _).trans (mul_le_mul hBe_n hBe_n (norm_nonneg _) hCe_nn)
        nlinarith
      calc
        ‖∑ k ∈ Finset.range m, termB3 k ω‖
          ≤ ∑ _k ∈ Finset.range m, ((1 / 2 : ℝ) * δ ^ 2 * Ce ^ 2) :=
            htri.trans (Finset.sum_le_sum hterm)
        _ = (m : ℝ) * ((1 / 2 : ℝ) * δ ^ 2 * Ce ^ 2) := by simp
    have hnorm_M : ‖∑ k ∈ Finset.range m, termB3 k ω‖ ≤
        (M : ℝ) * ((1 / 2 : ℝ) * δ ^ 2 * Ce ^ 2) :=
      hnorm_sum.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_le) (by positivity))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_M 2
    have hMδ : (M : ℝ) * ((1 / 2 : ℝ) * δ ^ 2 * Ce ^ 2) = (1 / 2 : ℝ) * T * Ce ^ 2 * δ := by
      calc
        (M : ℝ) * ((1 / 2 : ℝ) * δ ^ 2 * Ce ^ 2)
          = (1 / 2 : ℝ) * ((M : ℝ) * δ) * Ce ^ 2 * δ := by ring
        _ = (1 / 2 : ℝ) * T * Ce ^ 2 * δ := by rw [mul_taspStepSize_self T hM]
    rw [hMδ] at hsq
    calc
      ‖∑ k ∈ Finset.range m, termB3 k ω‖ ^ 2
        ≤ ((1 / 2 : ℝ) * T * Ce ^ 2 * δ) ^ 2 := hsq
      _ = Kb3 * δ ^ 2 := by
          dsimp only [Kb3]
          ring
  let sumB (m : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
    ∑ k ∈ Finset.range m, errorCrossAndHigher BoI B R₀ T M W k ω
  have hsupB_le : ∀ ω, taspErrorCrossHigherSup BoI B R₀ T M W ω ≤
      3 * (supB1 ω + supB2 ω + Kb3 * δ ^ 2) := by
    intro ω
    refine Finset.sup'_le _ _ fun m hm ↦ ?_
    have heq : sumB m ω = (∑ k ∈ Finset.range m, termB1 k ω) +
        (∑ k ∈ Finset.range m, termB2 k ω) + (∑ k ∈ Finset.range m, termB3 k ω) := by
      simp only [sumB, hsplitB, Finset.sum_add_distrib]
    change ‖sumB m ω‖ ^ 2 ≤ _
    rw [heq]
    refine (norm_add_three_sq_le _ _ _).trans ?_
    have h1 : ‖∑ k ∈ Finset.range m, termB1 k ω‖ ^ 2 ≤ supB1 ω :=
      Finset.le_sup' (f := fun m ↦ ‖∑ k ∈ Finset.range m, termB1 k ω‖ ^ 2) hm
    have h2 : ‖∑ k ∈ Finset.range m, termB2 k ω‖ ^ 2 ≤ supB2 ω :=
      Finset.le_sup' (f := fun m ↦ ‖∑ k ∈ Finset.range m, termB2 k ω‖ ^ 2) hm
    have h3 : ‖∑ k ∈ Finset.range m, termB3 k ω‖ ^ 2 ≤ Kb3 * δ ^ 2 :=
      (Finset.le_sup' (f := fun m ↦ ‖∑ k ∈ Finset.range m, termB3 k ω‖ ^ 2) hm).trans
        (hB3_le ω)
    linarith
  have hsupB_meas : Measurable (taspErrorCrossHigherSup BoI B R₀ T M W) := by
    have hfn : taspErrorCrossHigherSup BoI B R₀ T M W =
        (Finset.Iic M).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le M)⟩ (fun m ω ↦ ‖sumB m ω‖ ^ 2) := by
      ext ω
      exact (Finset.sup'_apply (f := fun m ω ↦ ‖sumB m ω‖ ^ 2) _ ω).symm
    rw [hfn]
    refine Finset.measurable_sup' (s := Finset.Iic M)
      ⟨0, Finset.mem_Iic.mpr (Nat.zero_le M)⟩ fun m _ ↦ ?_
    have hm_meas : Measurable (sumB m) := by
      refine measurable_matrix_of_entries fun p q ↦ ?_
      have hsum_e : (fun ω ↦ sumB m ω p q) =
          fun ω ↦ ∑ k ∈ Finset.range m, errorCrossAndHigher BoI B R₀ T M W k ω p q :=
        funext fun _ ↦ Matrix.sum_apply p q (Finset.range m) _
      rw [hsum_e]
      refine Finset.measurable_sum (Finset.range m) fun k _ ↦ ?_
      have hRk : Measurable[𝒢 (k + 1)] (fun ω ↦
          (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) :=
        (hRk_meas k).mono (𝒢.mono (Nat.le_succ k)) le_rfl
      have hk_meas : Measurable (errorCrossAndHigher BoI B R₀ T M W k) := by
        let _ : MeasurableSpace Ω := 𝒢 (k + 1)
        have hBe : Measurable (fun ω ↦ effectiveTangentDrift BoI B
            (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) := by
          have hdef : (fun ω ↦ effectiveTangentDrift BoI B
              (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) =
              fun ω ↦ BoI (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) -
                (1 / 2 : ℝ) • ∑ i : Fin d,
                  (B i (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) ^ 2 :=
            funext fun _ ↦ rfl
          rw [hdef]
          refine Measurable.comp measurable_matrix_sub ((hBoI_meas.comp hRk).prodMk ?_)
          refine Measurable.comp (measurable_matrix_const_smul (1 / 2 : ℝ)) ?_
          refine measurable_matrix_of_entries fun r s ↦ ?_
          have hsum_i : (fun ω ↦ (∑ i : Fin d,
              (B i (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) ^ 2) r s) =
              fun ω ↦ ∑ i : Fin d,
                ((B i (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) ^ 2) r s :=
            funext fun _ ↦ Matrix.sum_apply r s Finset.univ _
          change Measurable (fun ω ↦ (∑ i : Fin d,
              (B i (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) ^ 2) r s)
          rw [hsum_i]
          refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
          have hsq : Measurable (fun ω ↦
              (B i (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) ^ 2) := by
            simp_rw [sq]
            exact Measurable.comp measurable_matrix_mul
              (((hB_meas i).comp hRk).prodMk ((hB_meas i).comp hRk))
          exact (measurable_matrix_entry r s).comp hsq
        have ht1 : Measurable (fun ω ↦
            ∑ j : Fin d, ∑ j' ∈ Finset.univ.erase j,
              (dW j k ω * dW j' k ω) •
                (B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
                  B j' (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ))) := by
          refine measurable_matrix_of_entries fun r s ↦ ?_
          have hsum_j : (fun ω ↦ (∑ j : Fin d, ∑ j' ∈ Finset.univ.erase j,
              (dW j k ω * dW j' k ω) •
                (B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
                  B j' (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ))) r s) =
              fun ω ↦ ∑ j : Fin d, ∑ j' ∈ Finset.univ.erase j,
                ((dW j k ω * dW j' k ω) •
                  (B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
                    B j' (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ))) r s := by
            ext ω
            rw [Matrix.sum_apply]
            exact Finset.sum_congr rfl fun j _ ↦ Matrix.sum_apply r s _ _
          change Measurable (fun ω ↦ (∑ j : Fin d, ∑ j' ∈ Finset.univ.erase j,
              (dW j k ω * dW j' k ω) •
                (B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
                  B j' (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ))) r s)
          rw [hsum_j]
          refine Finset.measurable_sum Finset.univ fun j _ ↦
            Finset.measurable_sum (Finset.univ.erase j) fun j' _ ↦ ?_
          have hm1 : Measurable (fun ω ↦
              (dW j k ω * dW j' k ω) •
                (B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
                  B j' (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ))) :=
            Measurable.comp measurable_matrix_smul (((hdW_meas j k).mul (hdW_meas j' k)).prodMk
              (Measurable.comp measurable_matrix_mul
                (((hB_meas j).comp hRk).prodMk ((hB_meas j').comp hRk))))
          exact (measurable_matrix_entry r s).comp hm1
        have ht2 : Measurable (fun ω ↦
            δ • ∑ j : Fin d, dW j k ω •
              (effectiveTangentDrift BoI B
                  (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
                B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) +
              B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
                effectiveTangentDrift BoI B
                  (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ))) := by
          refine Measurable.comp (measurable_matrix_const_smul δ) ?_
          refine measurable_matrix_of_entries fun r s ↦ ?_
          have hsum_j : (fun ω ↦ (∑ j : Fin d, dW j k ω •
              (effectiveTangentDrift BoI B
                  (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
                B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) +
              B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
                effectiveTangentDrift BoI B
                  (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ))) r s) =
              fun ω ↦ ∑ j : Fin d, (dW j k ω •
                (effectiveTangentDrift BoI B
                    (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
                  B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) +
                B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
                  effectiveTangentDrift BoI B
                    (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ))) r s :=
            funext fun _ ↦ Matrix.sum_apply r s Finset.univ _
          change Measurable (fun ω ↦ (∑ j : Fin d, dW j k ω •
              (effectiveTangentDrift BoI B
                  (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
                B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) +
              B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
                effectiveTangentDrift BoI B
                  (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ))) r s)
          rw [hsum_j]
          refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
          have hm2 : Measurable (fun ω ↦ dW j k ω •
              (effectiveTangentDrift BoI B
                  (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
                B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) +
              B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
                effectiveTangentDrift BoI B
                  (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ))) :=
            Measurable.comp measurable_matrix_smul
              ((hdW_meas j k).prodMk (Measurable.comp measurable_matrix_add
                ((Measurable.comp measurable_matrix_mul (hBe.prodMk ((hB_meas j).comp hRk))).prodMk
                  (Measurable.comp measurable_matrix_mul (((hB_meas j).comp hRk).prodMk hBe)))))
          exact (measurable_matrix_entry r s).comp hm2
        have ht3 : Measurable (fun ω ↦
            (δ ^ 2) • (effectiveTangentDrift BoI B
              (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) ^ 2)) := by
          refine Measurable.comp (measurable_matrix_const_smul (δ ^ 2)) ?_
          simp_rw [sq]
          exact Measurable.comp measurable_matrix_mul (hBe.prodMk hBe)
        have hfull : Measurable (errorCrossAndHigher BoI B R₀ T M W k) := by
          change Measurable (fun ω ↦ errorCrossAndHigher BoI B R₀ T M W k ω)
          simp_rw [errorCrossAndHigher_def]
          exact Measurable.comp (measurable_matrix_const_smul (1 / 2 : ℝ))
            (Measurable.comp measurable_matrix_mul (hRk.prodMk
              (Measurable.comp measurable_matrix_add
                ((Measurable.comp measurable_matrix_add (ht1.prodMk ht2)).prodMk ht3))))
        exact hfull.mono (𝒢.le (k + 1)) le_rfl
      exact (measurable_matrix_entry p q).comp hk_meas
    exact measurable_frobenius_norm_sq hm_meas
  have hdomB_int : Integrable (fun ω ↦ 3 * (supB1 ω + supB2 ω + Kb3 * δ ^ 2)) P :=
    ((hB1_bound.1.add hB2_bound.1).add (integrable_const _)).const_mul 3
  have hsupB_int : Integrable (taspErrorCrossHigherSup BoI B R₀ T M W) P :=
    hdomB_int.mono' hsupB_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      have hnn : 0 ≤ taspErrorCrossHigherSup BoI B R₀ T M W ω :=
        (sq_nonneg _).trans (Finset.le_sup' (fun m ↦ ‖sumB m ω‖ ^ 2)
          (Finset.mem_Iic.mpr (Nat.zero_le M)))
      rw [Real.norm_of_nonneg hnn]
      exact hsupB_le ω)
  refine ⟨hsupB_int, (integral_mono hsupB_int hdomB_int hsupB_le).trans ?_⟩
  have hadd1 := integral_add (hB1_bound.1.add hB2_bound.1) (integrable_const (Kb3 * δ ^ 2))
  have hadd2 := integral_add hB1_bound.1 hB2_bound.1
  have hconst : ∫ _ω : Ω, Kb3 * δ ^ 2 ∂P = Kb3 * δ ^ 2 := by
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  rw [integral_const_mul]
  dsimp only [Pi.add_apply] at hadd1
  have hsum_int_le : ∫ ω, (supB1 ω + supB2 ω + Kb3 * δ ^ 2) ∂P ≤
      Kb1 * δ + Kb2 * δ ^ 2 + Kb3 * δ ^ 2 := by
    linarith [hB1_bound.2, hB2_bound.2]
  exact mul_le_mul_of_nonneg_left hsum_int_le (by norm_num)

/-- Bound on `taspErrorCorrectionSup` (`term c`, `Appendix B`, `lines 525–532`). -/
theorem integral_taspErrorCorrectionSup_le {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hBoI_meas : Measurable BoI) (hB_meas : ∀ j : Fin d, Measurable (B j))
    (hSkew : IsSkewTangentCoeff BoI B)
    {C : ℝ} (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 1 ≤ M) :
    Integrable (taspErrorCorrectionSup BoI B R₀ T M W) P ∧
      ∫ ω, taspErrorCorrectionSup BoI B R₀ T M W ω ∂P ≤
        ((2 * Real.sqrt n + 3 / 2) ^ 2 * ((d : ℝ) + 1) ^ 8 * T ^ 2 *
          ((C + (1 / 2 : ℝ) * (d : ℝ) * C ^ 2) ^ 8 * T ^ 4 + 384 * (d : ℝ) * C ^ 8)) *
          (taspStepSize T M) ^ 2 := by
  have hC_nn : 0 ≤ C := hC.1
  let Ce : ℝ := C + (1 / 2 : ℝ) * (d : ℝ) * C ^ 2
  let αc : ℝ := 2 * Real.sqrt n + 3 / 2
  have hαc_nn : 0 ≤ αc := by positivity
  let δ := taspStepSize T M
  have hδ_pos : 0 < δ := taspStepSize_pos hT hM
  have hδ_le_T : δ ≤ T := taspStepSize_le_self hT.le hM
  let 𝒢 := taspGridFiltration ℱ T M hT.le
  let dW (j : Fin d) (k : ℕ) (ω : Ω) : ℝ :=
    W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω
  obtain ⟨hRk_meas, hdW_meas⟩ := measurable_taspGridData hW hBoI_meas hB_meas R₀ hT.le M
  have hdt : ∀ k, (taspGridTime T M (k + 1) : ℝ) - (taspGridTime T M k : ℝ) = δ :=
    coe_taspGridTime_succ_sub hT.le M
  let Zk_bound (k : ℕ) (ω : Ω) : ℝ :=
    αc ^ 2 * ((d : ℝ) + 1) ^ 8 *
      ((δ * Ce) ^ 8 + ∑ j : Fin d, (C * |dW j k ω|) ^ 8)
  have hZk_int : ∀ k, Integrable (Zk_bound k) P ∧
      ∫ ω, Zk_bound k ω ∂P ≤
        αc ^ 2 * ((d : ℝ) + 1) ^ 8 * (Ce ^ 8 * δ ^ 8 + 384 * (d : ℝ) * C ^ 8 * δ ^ 4) := by
    intro k
    have hst := taspGridTime_mono hT.le M (Nat.le_succ k)
    have hj_int : ∀ j : Fin d, Integrable (fun ω ↦ (C * |dW j k ω|) ^ 8) P ∧
        ∫ ω, (C * |dW j k ω|) ^ 8 ∂P ≤ C ^ 8 * (384 * δ ^ 4) := by
      intro j
      obtain ⟨h8i, h8b⟩ := preBrownian_integral_sub_pow_eight_le
        (hW.coord_isFilteredPreBrownianReal j).toIsPreBrownianReal hst
      rw [hdt k] at h8b
      have heq : (fun ω ↦ (C * |dW j k ω|) ^ 8) = fun ω ↦ C ^ 8 * |dW j k ω| ^ 8 := by
        ext ω; ring
      rw [heq]
      refine ⟨h8i.const_mul (C ^ 8), ?_⟩
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left h8b (pow_nonneg hC_nn 8)
    have hsum_int : Integrable (fun ω ↦ (δ * Ce) ^ 8 + ∑ j : Fin d, (C * |dW j k ω|) ^ 8) P :=
      (integrable_const _).add (integrable_finset_sum_idx _ fun j _ ↦ (hj_int j).1)
    refine ⟨hsum_int.const_mul _, ?_⟩
    dsimp only [Zk_bound]
    rw [integral_const_mul, integral_add (integrable_const _)
      (integrable_finset_sum_idx _ fun j _ ↦ (hj_int j).1),
      integral_const, integral_finset_sum_idx _ fun j _ ↦ (hj_int j).1]
    simp only [smul_eq_mul, probReal_univ, one_mul]
    have hsum_j : ∑ j : Fin d, ∫ ω, (C * |dW j k ω|) ^ 8 ∂P ≤
        (d : ℝ) * (C ^ 8 * (384 * δ ^ 4)) := by
      calc
        ∑ j : Fin d, ∫ ω, (C * |dW j k ω|) ^ 8 ∂P
          ≤ ∑ _j : Fin d, (C ^ 8 * (384 * δ ^ 4)) := Finset.sum_le_sum fun j _ ↦ (hj_int j).2
        _ = (d : ℝ) * (C ^ 8 * (384 * δ ^ 4)) := by simp
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      (δ * Ce) ^ 8 + ∑ j : Fin d, ∫ ω, (C * |dW j k ω|) ^ 8 ∂P
        ≤ (δ * Ce) ^ 8 + (d : ℝ) * (C ^ 8 * (384 * δ ^ 4)) := by linarith
      _ = Ce ^ 8 * δ ^ 8 + 384 * (d : ℝ) * C ^ 8 * δ ^ 4 := by ring
  let domC (ω : Ω) : ℝ := (M : ℝ) * ∑ k ∈ Finset.range M, Zk_bound k ω
  have hdomC_int : Integrable domC P :=
    (integrable_finset_sum_idx _ fun k _ ↦ (hZk_int k).1).const_mul (M : ℝ)
  have hrem_le : ∀ k ω,
      ‖errorCorrectionRem BoI B R₀ T M W k ω‖ ^ 2 ≤ Zk_bound k ω := by
    intro k ω
    let Rk := taspIterate BoI B R₀ T M W k ω
    let Zk := taspTangentIncrement BoI B (Rk : Matrix (Fin n) (Fin n) ℝ) δ
      (fun j ↦ dW j k ω)
    have hZk_skew : Zk ∈ skewSymmSubmodule (Fin n) :=
      taspTangentIncrement_mem_skewSymmSubmodule (hSkew Rk).1 (hSkew Rk).2 _ _
    have hrem_step : errorCorrectionRem BoI B R₀ T M W k ω =
        (taspStep Rk Zk : Matrix (Fin n) (Fin n) ℝ) -
          (Rk : Matrix (Fin n) (Fin n) ℝ) * (1 + Zk + (1 / 2 : ℝ) • (Zk ^ 2)) := by
      rw [errorCorrectionRem_def, taspIterate_succ]
    have h1 : ‖errorCorrectionRem BoI B R₀ T M W k ω‖ ≤ αc * ‖Zk‖ ^ 4 := by
      rw [hrem_step]
      exact frobenius_norm_taspStep_sub_taylor_le Rk hZk_skew
    have hZk_norm : ‖Zk‖ ≤ δ * Ce + ∑ j : Fin d, C * |dW j k ω| := by
      have hle := frobenius_norm_taspTangentIncrement_le hC Rk δ (fun j ↦ dW j k ω)
      rw [abs_of_nonneg hδ_pos.le] at hle
      dsimp only [Zk, Ce]
      nlinarith [Finset.mul_sum Finset.univ (fun j : Fin d ↦ |dW j k ω|) C]
    have hZk_pow8 : ‖Zk‖ ^ 8 ≤ ((d : ℝ) + 1) ^ 8 *
        ((δ * Ce) ^ 8 + ∑ j : Fin d, (C * |dW j k ω|) ^ 8) := by
      let g : Option (Fin d) → ℝ
        | none => δ * Ce
        | some j => C * |dW j k ω|
      have hg_nn : ∀ i, 0 ≤ g i := fun i ↦ by cases i <;> positivity
      have hsum_g : ∑ i : Option (Fin d), g i = δ * Ce + ∑ j : Fin d, C * |dW j k ω| := by
        rw [Fintype.sum_option]
      have hsum_g8 : ∑ i : Option (Fin d), g i ^ 8 =
          (δ * Ce) ^ 8 + ∑ j : Fin d, (C * |dW j k ω|) ^ 8 := by
        rw [Fintype.sum_option]
      calc
        ‖Zk‖ ^ 8 ≤ (∑ i : Option (Fin d), g i) ^ 8 := by
          rw [hsum_g]
          exact pow_le_pow_left₀ (norm_nonneg _) hZk_norm 8
        _ ≤ (Fintype.card (Option (Fin d)) : ℝ) ^ 8 * ∑ i : Option (Fin d), g i ^ 8 :=
          sum_pow_eight_le_card_pow_mul_sum hg_nn
        _ = ((d : ℝ) + 1) ^ 8 * ((δ * Ce) ^ 8 + ∑ j : Fin d, (C * |dW j k ω|) ^ 8) := by
          rw [hsum_g8, Fintype.card_option, Fintype.card_fin]
          push_cast
          ring
    dsimp only [Zk_bound]
    calc
      ‖errorCorrectionRem BoI B R₀ T M W k ω‖ ^ 2
        ≤ (αc * ‖Zk‖ ^ 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = αc ^ 2 * ‖Zk‖ ^ 8 := by ring
      _ ≤ αc ^ 2 * (((d : ℝ) + 1) ^ 8 *
          ((δ * Ce) ^ 8 + ∑ j : Fin d, (C * |dW j k ω|) ^ 8)) :=
          mul_le_mul_of_nonneg_left hZk_pow8 (sq_nonneg αc)
      _ = αc ^ 2 * ((d : ℝ) + 1) ^ 8 *
          ((δ * Ce) ^ 8 + ∑ j : Fin d, (C * |dW j k ω|) ^ 8) := by ring
  let sumC (m : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
    ∑ k ∈ Finset.range m, errorCorrectionRem BoI B R₀ T M W k ω
  have hsupC_le : ∀ ω, taspErrorCorrectionSup BoI B R₀ T M W ω ≤ domC ω := by
    intro ω
    refine Finset.sup'_le _ _ fun m hm ↦ ?_
    have hm_le : m ≤ M := Finset.mem_Iic.mp hm
    change ‖sumC m ω‖ ^ 2 ≤ _
    have htri : ‖sumC m ω‖ ≤ ∑ k ∈ Finset.range m, ‖errorCorrectionRem BoI B R₀ T M W k ω‖ :=
      norm_sum_le _ _
    have hcs : (∑ k ∈ Finset.range m, ‖errorCorrectionRem BoI B R₀ T M W k ω‖) ^ 2 ≤
        (m : ℝ) * ∑ k ∈ Finset.range m, ‖errorCorrectionRem BoI B R₀ T M W k ω‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m)
        (fun _ : ℕ ↦ (1 : ℝ)) (fun k ↦ ‖errorCorrectionRem BoI B R₀ T M W k ω‖)
      simpa using h
    have hsub : ∑ k ∈ Finset.range m, ‖errorCorrectionRem BoI B R₀ T M W k ω‖ ^ 2 ≤
        ∑ k ∈ Finset.range M, Zk_bound k ω := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm_le)
        fun _ _ _ ↦ sq_nonneg _).trans ?_
      exact Finset.sum_le_sum fun k _ ↦ hrem_le k ω
    calc
      ‖sumC m ω‖ ^ 2
        ≤ (∑ k ∈ Finset.range m, ‖errorCorrectionRem BoI B R₀ T M W k ω‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (m : ℝ) * ∑ k ∈ Finset.range m, ‖errorCorrectionRem BoI B R₀ T M W k ω‖ ^ 2 := hcs
      _ ≤ (M : ℝ) * ∑ k ∈ Finset.range M, Zk_bound k ω :=
          mul_le_mul (Nat.cast_le.mpr hm_le) hsub
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg M)
  have hsupC_meas : Measurable (taspErrorCorrectionSup BoI B R₀ T M W) := by
    have hfn : taspErrorCorrectionSup BoI B R₀ T M W =
        (Finset.Iic M).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le M)⟩ (fun m ω ↦ ‖sumC m ω‖ ^ 2) := by
      ext ω
      exact (Finset.sup'_apply (f := fun m ω ↦ ‖sumC m ω‖ ^ 2) _ ω).symm
    rw [hfn]
    refine Finset.measurable_sup' (s := Finset.Iic M)
      ⟨0, Finset.mem_Iic.mpr (Nat.zero_le M)⟩ fun m _ ↦ ?_
    have hm_meas : Measurable (sumC m) := by
      refine measurable_matrix_of_entries fun p q ↦ ?_
      have hsum_e : (fun ω ↦ sumC m ω p q) =
          fun ω ↦ ∑ k ∈ Finset.range m, errorCorrectionRem BoI B R₀ T M W k ω p q :=
        funext fun _ ↦ Matrix.sum_apply p q (Finset.range m) _
      rw [hsum_e]
      refine Finset.measurable_sum (Finset.range m) fun k _ ↦ ?_
      have hRk : Measurable[𝒢 (k + 1)] (fun ω ↦
          (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) :=
        (hRk_meas k).mono (𝒢.mono (Nat.le_succ k)) le_rfl
      have hRk1 : Measurable[𝒢 (k + 1)] (fun ω ↦
          (taspIterate BoI B R₀ T M W (k + 1) ω : Matrix (Fin n) (Fin n) ℝ)) := hRk_meas (k + 1)
      have hZ : Measurable[𝒢 (k + 1)] (fun ω ↦ taspTangentIncrement BoI B
          (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) δ
          (fun j ↦ dW j k ω)) := by
        let _ : MeasurableSpace Ω := 𝒢 (k + 1)
        have hdef : (fun ω ↦ taspTangentIncrement BoI B
            (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) δ
            (fun j ↦ dW j k ω)) =
            fun ω ↦ δ • (BoI (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) -
              (1 / 2 : ℝ) • ∑ j : Fin d,
                (B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) ^ 2) +
              ∑ j : Fin d, dW j k ω •
                B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) :=
          by funext ω; rw [taspTangentIncrement_def]; rfl
        rw [hdef]
        refine Measurable.comp measurable_matrix_add (Measurable.prodMk ?_ ?_)
        · refine Measurable.comp (measurable_matrix_const_smul δ) ?_
          refine Measurable.comp measurable_matrix_sub ((hBoI_meas.comp hRk).prodMk ?_)
          refine Measurable.comp (measurable_matrix_const_smul (1 / 2 : ℝ)) ?_
          refine measurable_matrix_of_entries fun r s ↦ ?_
          have hsum_j : (fun ω ↦ (∑ j : Fin d,
              (B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) ^ 2) r s) =
              fun ω ↦ ∑ j : Fin d,
                ((B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) ^ 2) r s :=
            funext fun _ ↦ Matrix.sum_apply r s Finset.univ _
          change Measurable (fun ω ↦ (∑ j : Fin d,
              (B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) ^ 2) r s)
          rw [hsum_j]
          refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
          have hsq : Measurable (fun ω ↦
              (B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) ^ 2) := by
            simp_rw [sq]
            exact Measurable.comp measurable_matrix_mul
              (((hB_meas j).comp hRk).prodMk ((hB_meas j).comp hRk))
          exact (measurable_matrix_entry r s).comp hsq
        · refine measurable_matrix_of_entries fun r s ↦ ?_
          have hsum_j : (fun ω ↦ (∑ j : Fin d, dW j k ω •
              B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) r s) =
              fun ω ↦ ∑ j : Fin d, (dW j k ω •
                B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) r s :=
            funext fun _ ↦ Matrix.sum_apply r s Finset.univ _
          change Measurable (fun ω ↦ (∑ j : Fin d, dW j k ω •
              B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) r s)
          rw [hsum_j]
          refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
          have hterm : Measurable (fun ω ↦ dW j k ω •
              B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) :=
            Measurable.comp measurable_matrix_smul ((hdW_meas j k).prodMk ((hB_meas j).comp hRk))
          exact (measurable_matrix_entry r s).comp hterm
      have hrem_m : Measurable[𝒢 (k + 1)] (errorCorrectionRem BoI B R₀ T M W k) := by
        let _ : MeasurableSpace Ω := 𝒢 (k + 1)
        have hZ2 : Measurable (fun ω ↦ (taspTangentIncrement BoI B
            (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) δ
            (fun j ↦ dW j k ω)) ^ 2) := by
          simp_rw [sq]
          exact Measurable.comp measurable_matrix_mul (hZ.prodMk hZ)
        have hpoly : Measurable (fun ω ↦
            (1 : Matrix (Fin n) (Fin n) ℝ) +
              taspTangentIncrement BoI B
                (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) δ
                (fun j ↦ dW j k ω) +
              (1 / 2 : ℝ) • ((taspTangentIncrement BoI B
                (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) δ
                (fun j ↦ dW j k ω)) ^ 2)) :=
          Measurable.comp measurable_matrix_add
            ((Measurable.comp measurable_matrix_add (measurable_const.prodMk hZ)).prodMk
              (Measurable.comp (measurable_matrix_const_smul (1 / 2 : ℝ)) hZ2))
        change Measurable (fun ω ↦ errorCorrectionRem BoI B R₀ T M W k ω)
        simp_rw [errorCorrectionRem_def]
        exact Measurable.comp measurable_matrix_sub
          (hRk1.prodMk (Measurable.comp measurable_matrix_mul (hRk.prodMk hpoly)))
      exact (measurable_matrix_entry p q).comp
        (hrem_m.mono (𝒢.le (k + 1)) le_rfl)
    exact measurable_frobenius_norm_sq hm_meas
  have hsupC_int : Integrable (taspErrorCorrectionSup BoI B R₀ T M W) P :=
    hdomC_int.mono' hsupC_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      have hnn : 0 ≤ taspErrorCorrectionSup BoI B R₀ T M W ω :=
        (sq_nonneg _).trans (Finset.le_sup' (fun m ↦ ‖sumC m ω‖ ^ 2)
          (Finset.mem_Iic.mpr (Nat.zero_le M)))
      rw [Real.norm_of_nonneg hnn]
      exact hsupC_le ω)
  refine ⟨hsupC_int, (integral_mono hsupC_int hdomC_int hsupC_le).trans ?_⟩
  dsimp only [domC]
  rw [integral_const_mul, integral_finset_sum_idx _ fun k _ ↦ (hZk_int k).1]
  have hsum_k : ∑ k ∈ Finset.range M, ∫ ω, Zk_bound k ω ∂P ≤
      (M : ℝ) * (αc ^ 2 * ((d : ℝ) + 1) ^ 8 *
        (Ce ^ 8 * δ ^ 8 + 384 * (d : ℝ) * C ^ 8 * δ ^ 4)) := by
    calc
      ∑ k ∈ Finset.range M, ∫ ω, Zk_bound k ω ∂P
        ≤ ∑ _k ∈ Finset.range M, (αc ^ 2 * ((d : ℝ) + 1) ^ 8 *
            (Ce ^ 8 * δ ^ 8 + 384 * (d : ℝ) * C ^ 8 * δ ^ 4)) :=
          Finset.sum_le_sum fun k _ ↦ (hZk_int k).2
      _ = (M : ℝ) * (αc ^ 2 * ((d : ℝ) + 1) ^ 8 *
            (Ce ^ 8 * δ ^ 8 + 384 * (d : ℝ) * C ^ 8 * δ ^ 4)) := by simp
  calc
    (M : ℝ) * ∑ k ∈ Finset.range M, ∫ ω, Zk_bound k ω ∂P
      ≤ (M : ℝ) * ((M : ℝ) * (αc ^ 2 * ((d : ℝ) + 1) ^ 8 *
          (Ce ^ 8 * δ ^ 8 + 384 * (d : ℝ) * C ^ 8 * δ ^ 4))) :=
        mul_le_mul_of_nonneg_left hsum_k (Nat.cast_nonneg M)
    _ = αc ^ 2 * ((d : ℝ) + 1) ^ 8 *
          (Ce ^ 8 * (((M : ℝ) * δ) ^ 2 * δ ^ 6) +
            384 * (d : ℝ) * C ^ 8 * (((M : ℝ) * δ) ^ 2 * δ ^ 2)) := by ring
    _ = αc ^ 2 * ((d : ℝ) + 1) ^ 8 * T ^ 2 *
          (Ce ^ 8 * δ ^ 6 + 384 * (d : ℝ) * C ^ 8 * δ ^ 2) := by
        rw [mul_taspStepSize_self T hM]
        ring
    _ ≤ αc ^ 2 * ((d : ℝ) + 1) ^ 8 * T ^ 2 *
          (Ce ^ 8 * (T ^ 4 * δ ^ 2) + 384 * (d : ℝ) * C ^ 8 * δ ^ 2) := by
        have hδ6 : δ ^ 6 ≤ T ^ 4 * δ ^ 2 := by
          have h4 : δ ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ hδ_pos.le hδ_le_T 4
          calc
            δ ^ 6 = δ ^ 4 * δ ^ 2 := by ring
            _ ≤ T ^ 4 * δ ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg δ)
        gcongr
    _ = (αc ^ 2 * ((d : ℝ) + 1) ^ 8 * T ^ 2 *
          (Ce ^ 8 * T ^ 4 + 384 * (d : ℝ) * C ^ 8)) * δ ^ 2 := by ring

end ErrorSupBounds

end Papers.arxiv_2504_12650
