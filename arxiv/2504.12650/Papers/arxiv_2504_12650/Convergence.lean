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

public import Papers.arxiv_2504_12650.Lemma2Bound
public import Papers.arxiv_2504_12650.SdeInvariance

import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import Papers.arxiv_2504_12650.SdeExtension

/-!
# Strong Convergence of the S-TaSP Scheme on $\mathrm{SO}(n)$ (Lemma 2 & Theorem 2)

This module proves the main strong convergence results of the paper, combining global strong
existence and pathwise uniqueness on $\mathrm{SO}(n)$ (`SdeInvariance`) with the Euler–Itô vs.
strong solution error bound (`Lemma2Bound`) and the S-TaSP vs. Euler–Itô error bound
(`Lemma1Bound`):

* `Papers.arxiv_2504_12650.lemma2_eulerIto_sub_sol_bound`: unconditional **Lemma 2**
  (`main_new.tex`, `lines 262–268`) on the ambient null augmentation `ℱ.ambientNullAugmentation P`,
  establishing existence and uniqueness of the strong solution $R(t)$ on $\mathrm{SO}(n)$ together
  with $\mathbb{E}[\sup_{0 \le t \le T} \|R_\delta(t) - R(t)\|_F^2] \le
  C_{\mathrm{lem2}}\, \delta^{1-\epsilon}$.
* `Papers.arxiv_2504_12650.lemma2_eulerIto_sub_sol_bound_of_nullComplete`: unconditional
  **Lemma 2** directly on `ℱ` when `ℱ` contains all ambient-measurable $P$-null sets.
* `Papers.arxiv_2504_12650.theorem2_tasp_strong_convergence_of_solution`: **Theorem 2**
  (`main_new.tex`, `lines 270–276`) given any strong solution $R(t)$ of `Eq. (2)`, bounding
  $\mathbb{E}[\sup_{0 \le t \le T} \|\hat{R}(t) - R(t)\|_F^2] \le C_{\mathrm{thm2}}\,
  \delta^{1-\epsilon}$.
* `Papers.arxiv_2504_12650.theorem2_tasp_strong_convergence`: unconditional **Theorem 2**
  (`main_new.tex`, `lines 270–276`) on `ℱ.ambientNullAugmentation P`, establishing existence and
  uniqueness of the strong solution $R(t)$ on $\mathrm{SO}(n)$ and strong convergence of the S-TaSP
  scheme with order $\frac{1-\epsilon}{2}$ for every $\epsilon \in (0, 1)$.
* `Papers.arxiv_2504_12650.theorem2_tasp_strong_convergence_of_nullComplete`: unconditional
  **Theorem 2** directly on `ℱ` when `ℱ` contains all ambient-measurable $P$-null sets.
* `Papers.arxiv_2504_12650.theorem2_tasp_strong_convergence_alg1_of_solution`,
  `Papers.arxiv_2504_12650.theorem2_tasp_strong_convergence_alg1`,
  `Papers.arxiv_2504_12650.theorem2_tasp_strong_convergence_alg1_of_nullComplete`:
  **Theorem 2** for the literal left-continuous `Algorithm 1` (`line 219`) trajectory
  `taspTrajAlg1` on `((m - 1)δ, mδ]`.
* `Papers.arxiv_2504_12650.prob_exists_not_posDef_taspTangentIncrement_le`:
  $\mathcal{O}(\delta^3)$ bound on the probability that any step fails $(I - Z_k^T Z_k) \succ 0$,
  with step-for-step agreement with `Algorithm 1` (`lines 215–216`) on the complement event.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_12650

section MainConvergenceProofs

/-- Unconditional **Lemma 2** (`main_new.tex`, `lines 262–268`): under `Assumptions 1 and 2`
(`IsFrobeniusLipschitzCoeff` and `IsFrobeniusBoundedCoeff`) and the skew-symmetry condition
(`IsSkewTangentCoeff`), there exists a pathwise unique strong solution $R(t)$ of `Eq. (2)` on
$\mathrm{SO}(n)$ (adapted to `ℱ.ambientNullAugmentation P`) such that for every
$\epsilon \in (0, 1)$, there exists $C_{\mathrm{lem2}} \ge 0$ independent of $M \ge 1$ with
$$\mathbb{E}\left[\sup_{0 \le t \le T} \|R_\delta(t) - R(t)\|_F^2\right]
  \le C_{\mathrm{lem2}}\, \delta^{1 - \epsilon}.$$ -/
theorem lemma2_eulerIto_sub_sol_bound {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
      Nonempty (IsSOItoSDESolution (ℱ.ambientNullAugmentation P) W P BoI B R₀ R) ∧
      (∀ R' : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
        IsSOItoSDESolution (ℱ.ambientNullAugmentation P) W P BoI B R₀ R' →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω = R' t ω) ∧
      ∃ C_lem2 : ℝ, 0 ≤ C_lem2 ∧ ∀ {M : ℕ}, 1 ≤ M →
        Integrable (fun ω ↦ sSup ((fun t ↦
          ‖eulerItoGridProcess BoI B R₀ T M W t ω -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)) P ∧
        ∫ ω, sSup ((fun t ↦
          ‖eulerItoGridProcess BoI B R₀ T M W t ω -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) ∂P ≤
          C_lem2 * (taspStepSize T M) ^ (1 - ε) := by
  obtain ⟨R, ⟨hR⟩, huniq⟩ :=
    exists_unique_isSOItoSDESolution_ambientNullAugmentation hW hcont hSkew hLip hC R₀
  exact ⟨R, ⟨hR⟩, huniq, lemma2_eulerIto_sub_sol_bound_of_solution
    hW.ambientNullAugmentation hcont hSkew hLip hC R₀ hR hT hε0 hε1⟩

/-- Unconditional **Lemma 2** (`main_new.tex`, `lines 262–268`) directly on `ℱ` when `ℱ` contains
all ambient-measurable $P$-null sets. -/
theorem lemma2_eulerIto_sub_sol_bound_of_nullComplete
    {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    (hℱ_null : ∀ (t : ℝ≥0) (s : Set Ω), MeasurableSet s → P s = 0 → MeasurableSet[ℱ t] s)
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
      Nonempty (IsSOItoSDESolution ℱ W P BoI B R₀ R) ∧
      (∀ R' : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
        IsSOItoSDESolution ℱ W P BoI B R₀ R' →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω = R' t ω) ∧
      ∃ C_lem2 : ℝ, 0 ≤ C_lem2 ∧ ∀ {M : ℕ}, 1 ≤ M →
        Integrable (fun ω ↦ sSup ((fun t ↦
          ‖eulerItoGridProcess BoI B R₀ T M W t ω -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)) P ∧
        ∫ ω, sSup ((fun t ↦
          ‖eulerItoGridProcess BoI B R₀ T M W t ω -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) ∂P ≤
          C_lem2 * (taspStepSize T M) ^ (1 - ε) := by
  obtain ⟨R, ⟨hR⟩, huniq⟩ :=
    exists_unique_isSOItoSDESolution_of_nullComplete hℱ_null hW hcont hSkew hLip hC R₀
  exact ⟨R, ⟨hR⟩, huniq, lemma2_eulerIto_sub_sol_bound_of_solution
    hW hcont hSkew hLip hC R₀ hR hT hε0 hε1⟩

/-- **Theorem 2** (`main_new.tex`, `lines 270–276`) given a strong solution $R(t)$ of `Eq. (2)`:
under `Assumptions 1 and 2` (`IsFrobeniusLipschitzCoeff` and `IsFrobeniusBoundedCoeff`) and the
skew-symmetry condition (`IsSkewTangentCoeff`), for every $\epsilon \in (0, 1)$, there exists an
explicit constant $C_{\mathrm{thm2}} \ge 0$ independent of $M \ge 1$ such that the continuous-time
S-TaSP approximation $\hat{R}(t)$ and $R(t)$ satisfy
$$\mathbb{E}\left[\sup_{0 \le t \le T} \|\hat{R}(t) - R(t)\|_F^2\right]
  \le C_{\mathrm{thm2}}\, \delta^{1 - \epsilon}.$$ -/
theorem theorem2_tasp_strong_convergence_of_solution
    {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hR : IsSOItoSDESolution ℱ W P BoI B R₀ R)
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C_thm2 : ℝ, 0 ≤ C_thm2 ∧ ∀ {M : ℕ}, 1 ≤ M →
      Integrable (fun ω ↦ sSup ((fun t ↦
        ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)) P ∧
      ∫ ω, sSup ((fun t ↦
        ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) ∂P ≤
        C_thm2 * (taspStepSize T M) ^ (1 - ε) := by
  obtain ⟨C_lem1, hC_lem1_nn, hlem1⟩ := lemma1_tasp_sub_eulerIto_bound
    hW hcont hSkew hLip hC R₀ hT hε0 hε1
  obtain ⟨C_lem2, hC_lem2_nn, hlem2⟩ := lemma2_eulerIto_sub_sol_bound_of_solution
    hW hcont hSkew hLip hC R₀ hR hT hε0 hε1
  refine ⟨2 * (C_lem1 + C_lem2), by positivity, fun {M} hM ↦ ?_⟩
  let S₁ (ω : Ω) : ℝ := sSup ((fun t ↦
    ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
      eulerItoGridProcess BoI B R₀ T M W t ω‖ ^ 2) '' Set.Icc 0 T)
  let S₂ (ω : Ω) : ℝ := sSup ((fun t ↦
    ‖eulerItoGridProcess BoI B R₀ T M W t ω -
      (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)
  let S_tot (ω : Ω) : ℝ := sSup ((fun t ↦
    ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
      (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)
  let BoI' := mcShaneClampMatrix
    (fun Q : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦ BoI Q) C L
  let B' := fun j : Fin d ↦ mcShaneClampMatrix
    (fun Q : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦ B j Q) C L
  have hBoI_eq : ∀ Q : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      BoI' (Q : Matrix (Fin n) (Fin n) ℝ) = BoI Q :=
    fun Q ↦ mcShaneClampMatrix_eq_on_SO hC.1 hLip.1 hC.2.1 hLip.2.1 Q
  have hB_eq : ∀ (j : Fin d) (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ),
      B' j (Q : Matrix (Fin n) (Fin n) ℝ) = B j Q :=
    fun j Q ↦ mcShaneClampMatrix_eq_on_SO hC.1 hLip.1 (hC.2.2 j) (hLip.2.2 j) Q
  have hBoI'_meas : Measurable BoI' := measurable_mcShaneClampMatrix _ C hLip.1
  have hB'_meas : ∀ j : Fin d, Measurable (B' j) :=
    fun j ↦ measurable_mcShaneClampMatrix _ C hLip.1
  have hRk_meas : ∀ k, Measurable (fun ω ↦
      (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) := fun k ↦ by
    have heq : (fun ω ↦ (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) =
        fun ω ↦ (taspIterate BoI' B' R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) := by
      funext ω
      exact congrArg Subtype.val (taspIterate_eq_of_eq_on_SO hBoI_eq hB_eq R₀ T M W k ω).symm
    rw [heq]
    exact measurable_taspIterate_omega hW hBoI'_meas hB'_meas R₀ hT.le M k
  have hR_meas : ∀ u : ℝ≥0, Measurable (fun ω ↦ (R u ω : Matrix (Fin n) (Fin n) ℝ)) :=
    fun u ↦ (hR.adapted u).mono (ℱ.le u) le_rfl
  have hStot_meas : Measurable S_tot :=
    measurable_sSup_taspTraj_sub_sol R₀ hR_meas hR.continuous_paths hT hM W hRk_meas
  have hStot_bounds : ∀ ω : Ω, 0 ≤ S_tot ω ∧ S_tot ω ≤ 2 * S₁ ω + 2 * S₂ ω := by
    intro ω
    have hbdd_tot : BddAbove ((fun t ↦
        ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) := by
      refine ⟨(2 * Real.sqrt n) ^ 2, ?_⟩
      rintro _ ⟨t, _, rfl⟩
      have h1 : ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ)‖ = Real.sqrt n :=
        frobenius_norm_specialOrthogonalGroup _
      have h2 : ‖(R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ = Real.sqrt n :=
        frobenius_norm_specialOrthogonalGroup _
      have hdiff : ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 2 * Real.sqrt n :=
        (norm_sub_le _ _).trans (by linarith)
      exact pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    have hnn : 0 ≤ S_tot ω :=
      (sq_nonneg _).trans (le_csSup hbdd_tot ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩)
    have hle : S_tot ω ≤ 2 * S₁ ω + 2 * S₂ ω := by
      refine csSup_le ⟨_, 0, ⟨le_rfl, hT.le⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      have htri : ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ≤
          ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            eulerItoGridProcess BoI B R₀ T M W t ω‖ +
          ‖eulerItoGridProcess BoI B R₀ T M W t ω -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le
          ((taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            eulerItoGridProcess BoI B R₀ T M W t ω)
          (eulerItoGridProcess BoI B R₀ T M W t ω -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ))
      have hsq : ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ≤
          2 * ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            eulerItoGridProcess BoI B R₀ T M W t ω‖ ^ 2 +
          2 * ‖eulerItoGridProcess BoI B R₀ T M W t ω -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 := by
        have hp := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            eulerItoGridProcess BoI B R₀ T M W t ω‖ -
          ‖eulerItoGridProcess BoI B R₀ T M W t ω -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖)]
      have h1 : ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          eulerItoGridProcess BoI B R₀ T M W t ω‖ ^ 2 ≤ S₁ ω :=
        le_csSup (bddAbove_taspTraj_sub_eulerIto_sq hcont hC R₀ hT hM ω) ⟨t, ht, rfl⟩
      have h2 : ‖eulerItoGridProcess BoI B R₀ T M W t ω -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ≤ S₂ ω := by
        refine le_csSup ?_ ⟨t, ht, rfl⟩
        refine ⟨2 * (2 * Real.sqrt n + ((M : ℝ) + 1) * taspStepSize T M *
            (Real.sqrt n * C)) ^ 2 +
          2 * ((2 * ((M : ℝ) + 1) * Real.sqrt n * C) ^ 2 * (d : ℝ)) *
            ∑ j : Fin d, (incrementRunningMaxAbs (W j) 0 (Real.toNNReal T) ω) ^ 2, ?_⟩
        rintro _ ⟨v, hv, rfl⟩
        exact frobenius_norm_sq_eulerIto_sub_sol_le hcont hC R₀ R hT hM hv.1 hv.2 ω
      linarith
    exact ⟨hnn, hle⟩
  have hint_dom : Integrable (fun ω ↦ 2 * S₁ ω + 2 * S₂ ω) P :=
    ((hlem1 hM).1.const_mul 2).add ((hlem2 hM).1.const_mul 2)
  have hint_tot : Integrable S_tot P :=
    hint_dom.mono' hStot_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hStot_bounds ω).1]
        exact (hStot_bounds ω).2)
  refine ⟨hint_tot, ?_⟩
  change ∫ ω, S_tot ω ∂P ≤ 2 * (C_lem1 + C_lem2) * (taspStepSize T M) ^ (1 - ε)
  calc
    ∫ ω, S_tot ω ∂P ≤ ∫ ω, (2 * S₁ ω + 2 * S₂ ω) ∂P :=
      integral_mono hint_tot hint_dom fun ω ↦ (hStot_bounds ω).2
    _ = 2 * ∫ ω, S₁ ω ∂P + 2 * ∫ ω, S₂ ω ∂P := by
      rw [integral_add ((hlem1 hM).1.const_mul 2) ((hlem2 hM).1.const_mul 2),
        integral_const_mul, integral_const_mul]
    _ ≤ 2 * (C_lem1 * (taspStepSize T M) ^ (1 - ε)) +
          2 * (C_lem2 * (taspStepSize T M) ^ (1 - ε)) := by
      have h1 := (hlem1 hM).2
      have h2 := (hlem2 hM).2
      linarith
    _ = 2 * (C_lem1 + C_lem2) * (taspStepSize T M) ^ (1 - ε) := by ring

/-- Unconditional **Theorem 2** (`main_new.tex`, `lines 270–276`): under `Assumptions 1 and 2`
(`IsFrobeniusLipschitzCoeff` and `IsFrobeniusBoundedCoeff`) and the skew-symmetry condition
(`IsSkewTangentCoeff`), there exists a pathwise unique strong solution $R(t)$ of `Eq. (2)` on
$\mathrm{SO}(n)$ (adapted to `ℱ.ambientNullAugmentation P`) such that for every
$\epsilon \in (0, 1)$, there exists $C_{\mathrm{thm2}} \ge 0$ independent of $M \ge 1$ with
$$\mathbb{E}\left[\sup_{0 \le t \le T} \|\hat{R}(t) - R(t)\|_F^2\right]
  \le C_{\mathrm{thm2}}\, \delta^{1 - \epsilon}.$$ -/
theorem theorem2_tasp_strong_convergence {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
      Nonempty (IsSOItoSDESolution (ℱ.ambientNullAugmentation P) W P BoI B R₀ R) ∧
      (∀ R' : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
        IsSOItoSDESolution (ℱ.ambientNullAugmentation P) W P BoI B R₀ R' →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω = R' t ω) ∧
      ∃ C_thm2 : ℝ, 0 ≤ C_thm2 ∧ ∀ {M : ℕ}, 1 ≤ M →
        Integrable (fun ω ↦ sSup ((fun t ↦
          ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)) P ∧
        ∫ ω, sSup ((fun t ↦
          ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) ∂P ≤
          C_thm2 * (taspStepSize T M) ^ (1 - ε) := by
  obtain ⟨R, ⟨hR⟩, huniq⟩ :=
    exists_unique_isSOItoSDESolution_ambientNullAugmentation hW hcont hSkew hLip hC R₀
  exact ⟨R, ⟨hR⟩, huniq, theorem2_tasp_strong_convergence_of_solution
    hW.ambientNullAugmentation hcont hSkew hLip hC R₀ hR hT hε0 hε1⟩

/-- Unconditional **Theorem 2** (`main_new.tex`, `lines 270–276`) directly on `ℱ` when `ℱ` contains
all ambient-measurable $P$-null sets. -/
theorem theorem2_tasp_strong_convergence_of_nullComplete
    {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    (hℱ_null : ∀ (t : ℝ≥0) (s : Set Ω), MeasurableSet s → P s = 0 → MeasurableSet[ℱ t] s)
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
      Nonempty (IsSOItoSDESolution ℱ W P BoI B R₀ R) ∧
      (∀ R' : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
        IsSOItoSDESolution ℱ W P BoI B R₀ R' →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω = R' t ω) ∧
      ∃ C_thm2 : ℝ, 0 ≤ C_thm2 ∧ ∀ {M : ℕ}, 1 ≤ M →
        Integrable (fun ω ↦ sSup ((fun t ↦
          ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)) P ∧
        ∫ ω, sSup ((fun t ↦
          ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) ∂P ≤
          C_thm2 * (taspStepSize T M) ^ (1 - ε) := by
  obtain ⟨R, ⟨hR⟩, huniq⟩ :=
    exists_unique_isSOItoSDESolution_of_nullComplete hℱ_null hW hcont hSkew hLip hC R₀
  exact ⟨R, ⟨hR⟩, huniq, theorem2_tasp_strong_convergence_of_solution
    hW hcont hSkew hLip hC R₀ hR hT hε0 hε1⟩

private lemma frobenius_norm_taspStep_sub_self_le {n : ℕ}
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z ∈ skewSymmSubmodule (Fin n)) :
    ‖(taspStep R Z : Matrix (Fin n) (Fin n) ℝ) - (R : Matrix (Fin n) (Fin n) ℝ)‖ ≤
      max 2 (2 * Real.sqrt n) * ‖Z‖ := by
  by_cases hnorm : ‖Z‖ < 1
  · have hpd : (1 - Zᵀ * Z).PosDef :=
      posDef_one_sub_transpose_mul_of_frobenius_norm_lt_one Z hnorm
    have hstep : (taspStep R Z : Matrix (Fin n) (Fin n) ℝ) - (R : Matrix (Fin n) (Fin n) ℝ) =
        (R : Matrix (Fin n) (Fin n) ℝ) * (Z + taspCorrection Z) := by
      rw [taspStep_coe_of_posDef R hZ hpd, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one,
        add_assoc, add_sub_cancel_left, ← Matrix.mul_add]
    rw [hstep, frobenius_norm_so_mul]
    have hsplit : Z + taspCorrection Z =
        Z + (1 / 2 : ℝ) • (Z ^ 2) + (taspCorrection Z - (1 / 2 : ℝ) • (Z ^ 2)) := by abel
    have hZ2 : ‖(1 / 2 : ℝ) • (Z ^ 2)‖ ≤ (1 / 2 : ℝ) * ‖Z‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), sq]
      exact mul_le_mul_of_nonneg_left ((norm_mul_le Z Z).trans_eq (sq ‖Z‖).symm) (by norm_num)
    have hrem := frobenius_norm_taspCorrection_sub_half_sq_le hZ hpd
    have hZ_nn : 0 ≤ ‖Z‖ := norm_nonneg Z
    have hpow2 : ‖Z‖ ^ 2 ≤ ‖Z‖ := by nlinarith
    have hpow4 : ‖Z‖ ^ 4 ≤ ‖Z‖ := by
      have : ‖Z‖ ^ 4 ≤ ‖Z‖ ^ 2 := by nlinarith [sq_nonneg ‖Z‖]
      linarith
    calc
      ‖Z + taspCorrection Z‖
        = ‖Z + (1 / 2 : ℝ) • (Z ^ 2) + (taspCorrection Z - (1 / 2 : ℝ) • (Z ^ 2))‖ := by
          rw [hsplit]
      _ ≤ ‖Z + (1 / 2 : ℝ) • (Z ^ 2)‖ + ‖taspCorrection Z - (1 / 2 : ℝ) • (Z ^ 2)‖ :=
          norm_add_le _ _
      _ ≤ (‖Z‖ + ‖(1 / 2 : ℝ) • (Z ^ 2)‖) + (1 / 2 : ℝ) * ‖Z‖ ^ 4 := by
          gcongr
          exact norm_add_le _ _
      _ ≤ ‖Z‖ + (1 / 2 : ℝ) * ‖Z‖ ^ 2 + (1 / 2 : ℝ) * ‖Z‖ ^ 4 := by linarith
      _ ≤ 2 * ‖Z‖ := by linarith
      _ ≤ max 2 (2 * Real.sqrt n) * ‖Z‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hZ_nn
  · have h1 : 1 ≤ ‖Z‖ := not_lt.mp hnorm
    have hdiff : ‖(taspStep R Z : Matrix (Fin n) (Fin n) ℝ) - (R : Matrix (Fin n) (Fin n) ℝ)‖ ≤
        2 * Real.sqrt n := by
      have htri := norm_sub_le (taspStep R Z : Matrix (Fin n) (Fin n) ℝ)
        (R : Matrix (Fin n) (Fin n) ℝ)
      rw [frobenius_norm_specialOrthogonalGroup, frobenius_norm_specialOrthogonalGroup] at htri
      linarith
    calc
      ‖(taspStep R Z : Matrix (Fin n) (Fin n) ℝ) - (R : Matrix (Fin n) (Fin n) ℝ)‖
        ≤ 2 * Real.sqrt n := hdiff
      _ ≤ (2 * Real.sqrt n) * ‖Z‖ := by
          have : 0 ≤ 2 * Real.sqrt n := by positivity
          nlinarith
      _ ≤ max 2 (2 * Real.sqrt n) * ‖Z‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg Z)

/-- **Theorem 2 (`Algorithm 1`, line 219 left-continuous trajectory `taspTrajAlg1`)** given a
strong solution $R(t)$ of `Eq. (2)` on `ℱ`: for every $\epsilon \in (0, 1)$,
$\mathbb{E}[\sup_{0 \le t \le T} \|\hat{R}_{\mathrm{alg}}(t) - R(t)\|_F^2] \le
C_{\mathrm{thm2}}\, \delta^{1 - \epsilon}$. -/
theorem theorem2_tasp_strong_convergence_alg1_of_solution
    {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hR : IsSOItoSDESolution ℱ W P BoI B R₀ R)
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C_thm2 : ℝ, 0 ≤ C_thm2 ∧ ∀ {M : ℕ}, 1 ≤ M →
      Integrable (fun ω ↦ sSup ((fun t ↦
        ‖(taspTrajAlg1 BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)) P ∧
      ∫ ω, sSup ((fun t ↦
        ‖(taspTrajAlg1 BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) ∂P ≤
        C_thm2 * (taspStepSize T M) ^ (1 - ε) := by
  obtain ⟨C_cad, hC_cad_nn, hcad⟩ := theorem2_tasp_strong_convergence_of_solution
    hW hcont hSkew hLip hC R₀ hR hT hε0 hε1
  have hW_pb : ∀ j : Fin d, IsPreBrownianReal (W j) P :=
    fun j ↦ (hW.coord_isFilteredPreBrownianReal j).toIsPreBrownianReal
  have hW_meas : ∀ j : Fin d, ∀ u : ℝ≥0, StronglyMeasurable (W j u) :=
    fun j u ↦ (hW.coord_isFilteredPreBrownianReal j).adapted u |>.mono (ℱ.le u) le_rfl
      |>.stronglyMeasurable
  obtain ⟨C₁, hC₁_nn, hinc⟩ :=
    integral_brownianMaxGridIncSq_le hW_pb hW_meas hcont hT hε0 hε1
  let Ce : ℝ := C + (1 / 2 : ℝ) * (d : ℝ) * C ^ 2
  let αstep : ℝ := max 2 (2 * Real.sqrt n)
  let C_step : ℝ := 2 * αstep ^ 2 * (2 * Ce ^ 2 * T ^ (1 + ε) + 2 * (d : ℝ) * C ^ 2 * C₁)
  refine ⟨2 * C_cad + C_step, by positivity, fun {M} hM ↦ ?_⟩
  let δ := taspStepSize T M
  have hδ_pos : 0 < δ := taspStepSize_pos hT hM
  have hδ_le_T : δ ≤ T := taspStepSize_le_self hT.le hM
  have hC_nn : 0 ≤ C := hC.1
  let S_cad (ω : Ω) : ℝ := sSup ((fun t ↦
    ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
      (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)
  let S_alg (ω : Ω) : ℝ := sSup ((fun t ↦
    ‖(taspTrajAlg1 BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
      (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)
  let Bmax (ω : Ω) : ℝ := brownianMaxGridIncSq W T M ω
  let BoI' := mcShaneClampMatrix
    (fun Q : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦ BoI Q) C L
  let B' := fun j : Fin d ↦ mcShaneClampMatrix
    (fun Q : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦ B j Q) C L
  have hBoI_eq : ∀ Q : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      BoI' (Q : Matrix (Fin n) (Fin n) ℝ) = BoI Q :=
    fun Q ↦ mcShaneClampMatrix_eq_on_SO hC.1 hLip.1 hC.2.1 hLip.2.1 Q
  have hB_eq : ∀ (j : Fin d) (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ),
      B' j (Q : Matrix (Fin n) (Fin n) ℝ) = B j Q :=
    fun j Q ↦ mcShaneClampMatrix_eq_on_SO hC.1 hLip.1 (hC.2.2 j) (hLip.2.2 j) Q
  have hBoI'_meas : Measurable BoI' := measurable_mcShaneClampMatrix _ C hLip.1
  have hB'_meas : ∀ j : Fin d, Measurable (B' j) :=
    fun j ↦ measurable_mcShaneClampMatrix _ C hLip.1
  have hRk_meas : ∀ k, Measurable (fun ω ↦
      (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) := fun k ↦ by
    have heq : (fun ω ↦ (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) =
        fun ω ↦ (taspIterate BoI' B' R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) := by
      funext ω
      exact congrArg Subtype.val (taspIterate_eq_of_eq_on_SO hBoI_eq hB_eq R₀ T M W k ω).symm
    rw [heq]
    exact measurable_taspIterate_omega hW hBoI'_meas hB'_meas R₀ hT.le M k
  have hR_meas : ∀ u : ℝ≥0, Measurable (fun ω ↦ (R u ω : Matrix (Fin n) (Fin n) ℝ)) :=
    fun u ↦ (hR.adapted u).mono (ℱ.le u) le_rfl
  have hSalg_meas : Measurable S_alg :=
    measurable_sSup_taspTrajAlg1_sub_sol R₀ hR_meas hR.continuous_paths hT hM W hRk_meas
  have hstep_bound : ∀ m < M, ∀ ω : Ω,
      ‖(taspIterate BoI B R₀ T M W (m + 1) ω : Matrix (Fin n) (Fin n) ℝ) -
        (taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ≤
        αstep ^ 2 * (2 * Ce ^ 2 * δ ^ 2 + 2 * (d : ℝ) * C ^ 2 * Bmax ω) := by
    intro m hm ω
    let Rm := taspIterate BoI B R₀ T M W m ω
    let dW : Fin d → ℝ := fun j ↦
      W j (taspGridTime T M (m + 1)) ω - W j (taspGridTime T M m) ω
    let Zm := taspTangentIncrement BoI B (Rm : Matrix (Fin n) (Fin n) ℝ) δ dW
    have hZm_skew : Zm ∈ skewSymmSubmodule (Fin n) :=
      taspTangentIncrement_mem_skewSymmSubmodule (hSkew Rm).1 (hSkew Rm).2 δ dW
    have hstep_le : ‖(taspIterate BoI B R₀ T M W (m + 1) ω : Matrix (Fin n) (Fin n) ℝ) -
        (Rm : Matrix (Fin n) (Fin n) ℝ)‖ ≤ αstep * ‖Zm‖ := by
      rw [taspIterate_succ]
      exact frobenius_norm_taspStep_sub_self_le Rm hZm_skew
    have hZm_le : ‖Zm‖ ≤ Ce * δ + C * ∑ j : Fin d, |dW j| := by
      have h1 := frobenius_norm_taspTangentIncrement_le hC Rm δ dW
      rwa [abs_of_nonneg hδ_pos.le] at h1
    have hdW_sq : ∑ j : Fin d, |dW j| ^ 2 ≤ Bmax ω := by
      have hsub := sum_sq_sub_le_brownianMaxGridIncSq hcont hT hm
        (t := ((m + 1 : ℕ) : ℝ) * taspStepSize T M)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ m)) hδ_pos.le)
        le_rfl ω
      have heq : (∑ j : Fin d, |dW j| ^ 2) = ∑ j : Fin d,
          (W j (Real.toNNReal (((m + 1 : ℕ) : ℝ) * taspStepSize T M)) ω -
            W j (taspGridTime T M m) ω) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sq_abs]
        rfl
      rwa [heq]
    have hsum_sq : (∑ j : Fin d, |dW j|) ^ 2 ≤ (d : ℝ) * Bmax ω := by
      have hcs := sq_sum_le_card_mul_sum_sq (fun j : Fin d ↦ |dW j|)
      rw [Fintype.card_fin] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left hdW_sq (Nat.cast_nonneg d))
    have hZm_sq : ‖Zm‖ ^ 2 ≤ 2 * Ce ^ 2 * δ ^ 2 + 2 * (d : ℝ) * C ^ 2 * Bmax ω := by
      have hp := pow_le_pow_left₀ (norm_nonneg Zm) hZm_le 2
      have h2 : (Ce * δ + C * ∑ j : Fin d, |dW j|) ^ 2 ≤
          2 * (Ce * δ) ^ 2 + 2 * (C * ∑ j : Fin d, |dW j|) ^ 2 := by
        nlinarith [sq_nonneg (Ce * δ - C * ∑ j : Fin d, |dW j|)]
      calc
        ‖Zm‖ ^ 2 ≤ 2 * (Ce * δ) ^ 2 + 2 * (C * ∑ j : Fin d, |dW j|) ^ 2 := hp.trans h2
        _ = 2 * Ce ^ 2 * δ ^ 2 + 2 * C ^ 2 * (∑ j : Fin d, |dW j|) ^ 2 := by ring
        _ ≤ 2 * Ce ^ 2 * δ ^ 2 + 2 * C ^ 2 * ((d : ℝ) * Bmax ω) := by
            gcongr
        _ = 2 * Ce ^ 2 * δ ^ 2 + 2 * (d : ℝ) * C ^ 2 * Bmax ω := by ring
    calc
      ‖(taspIterate BoI B R₀ T M W (m + 1) ω : Matrix (Fin n) (Fin n) ℝ) -
          (Rm : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2
        ≤ (αstep * ‖Zm‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hstep_le 2
      _ = αstep ^ 2 * ‖Zm‖ ^ 2 := by ring
      _ ≤ αstep ^ 2 * (2 * Ce ^ 2 * δ ^ 2 + 2 * (d : ℝ) * C ^ 2 * Bmax ω) :=
          mul_le_mul_of_nonneg_left hZm_sq (sq_nonneg αstep)
  have hSalg_bounds : ∀ ω : Ω, 0 ≤ S_alg ω ∧ S_alg ω ≤ 2 * S_cad ω +
      2 * αstep ^ 2 * (2 * Ce ^ 2 * δ ^ 2 + 2 * (d : ℝ) * C ^ 2 * Bmax ω) := by
    intro ω
    have hbdd_alg : BddAbove ((fun t ↦
        ‖(taspTrajAlg1 BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) := by
      refine ⟨(2 * Real.sqrt n) ^ 2, ?_⟩
      rintro _ ⟨t, _, rfl⟩
      have h1 := norm_sub_le (taspTrajAlg1 BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ)
        (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)
      rw [frobenius_norm_specialOrthogonalGroup, frobenius_norm_specialOrthogonalGroup] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    have hbdd_cad : BddAbove ((fun t ↦
        ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) := by
      refine ⟨(2 * Real.sqrt n) ^ 2, ?_⟩
      rintro _ ⟨t, _, rfl⟩
      have h1 := norm_sub_le (taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ)
        (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)
      rw [frobenius_norm_specialOrthogonalGroup, frobenius_norm_specialOrthogonalGroup] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    have hnn : 0 ≤ S_alg ω :=
      (sq_nonneg _).trans (le_csSup hbdd_alg ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩)
    have hBmax_nn : 0 ≤ Bmax ω := brownianMaxGridIncSq_nonneg W T M ω
    have hle : S_alg ω ≤ 2 * S_cad ω +
        2 * αstep ^ 2 * (2 * Ce ^ 2 * δ ^ 2 + 2 * (d : ℝ) * C ^ 2 * Bmax ω) := by
      refine csSup_le ⟨_, 0, ⟨le_rfl, hT.le⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      have htri : ‖(taspTrajAlg1 BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ≤
          ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ +
          ‖(taspTrajAlg1 BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            (taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ)‖ := by
        have hadd := norm_add_le
          ((taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ))
          ((taspTrajAlg1 BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            (taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ))
        simpa [sub_add_sub_cancel, add_comm] using hadd
      have hsq : ‖(taspTrajAlg1 BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ≤
          2 * ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 +
          2 * ‖(taspTrajAlg1 BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            (taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 := by
        have hp := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ -
          ‖(taspTrajAlg1 BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            (taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ)‖)]
      have h1 : ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ≤ S_cad ω :=
        le_csSup hbdd_cad ⟨t, ht, rfl⟩
      have h2 : ‖(taspTrajAlg1 BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          (taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ≤
          αstep ^ 2 * (2 * Ce ^ 2 * δ ^ 2 + 2 * (d : ℝ) * C ^ 2 * Bmax ω) := by
        rcases taspGridIndexAlg1_eq_taspGridIndex_or_succ hT hM ht.1 ht.2 with heq | ⟨hlt, hsucc⟩
        · have heq' : (taspTrajAlg1 BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) =
              (taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) := by
            rw [taspTrajAlg1_def, taspTraj_def, heq]
          rw [heq', sub_self, norm_zero, sq, mul_zero]
          positivity
        · have hdiff : (taspTrajAlg1 BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
              (taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) =
              (taspIterate BoI B R₀ T M W (taspGridIndex T M t + 1) ω : Matrix (Fin n) (Fin n) ℝ) -
              (taspIterate BoI B R₀ T M W (taspGridIndex T M t) ω : Matrix (Fin n) (Fin n) ℝ) := by
            rw [taspTrajAlg1_def, taspTraj_def, hsucc]
          rw [hdiff]
          exact hstep_bound (taspGridIndex T M t) hlt ω
      linarith
    exact ⟨hnn, hle⟩
  let dom (ω : Ω) : ℝ :=
    2 * S_cad ω + 2 * αstep ^ 2 * (2 * Ce ^ 2 * δ ^ 2 + 2 * (d : ℝ) * C ^ 2 * Bmax ω)
  have hdom_int : Integrable dom P :=
    ((hcad hM).1.const_mul 2).add
      (((integrable_const _).add ((hinc hM).1.const_mul (2 * (d : ℝ) * C ^ 2))).const_mul
        (2 * αstep ^ 2))
  have hint_alg : Integrable S_alg P :=
    hdom_int.mono' hSalg_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hSalg_bounds ω).1]
        exact (hSalg_bounds ω).2)
  refine ⟨hint_alg, ?_⟩
  have hδ2 : δ ^ 2 ≤ T ^ (1 + ε) * δ ^ (1 - ε) := by
    have hpow : δ ^ 2 = δ ^ (1 + ε) * δ ^ (1 - ε) := by
      have hexp : (1 + ε) + (1 - ε) = (2 : ℝ) := by ring
      rw [← Real.rpow_add hδ_pos, hexp, Real.rpow_two]
    rw [hpow]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hδ_pos.le hδ_le_T (by linarith))
      (Real.rpow_nonneg hδ_pos.le _)
  have hint_scad2 : Integrable (fun ω ↦ 2 * S_cad ω) P := (hcad hM).1.const_mul 2
  have hint_bmax_lin : Integrable (fun ω ↦ 2 * Ce ^ 2 * δ ^ 2 + 2 * (d : ℝ) * C ^ 2 * Bmax ω) P :=
    (integrable_const _).add ((hinc hM).1.const_mul (2 * (d : ℝ) * C ^ 2))
  have hint_bmax_scaled : Integrable (fun ω ↦
      2 * αstep ^ 2 * (2 * Ce ^ 2 * δ ^ 2 + 2 * (d : ℝ) * C ^ 2 * Bmax ω)) P :=
    hint_bmax_lin.const_mul (2 * αstep ^ 2)
  have hdom_int_le : ∫ ω, dom ω ∂P = 2 * ∫ ω, S_cad ω ∂P +
      2 * αstep ^ 2 * (2 * Ce ^ 2 * δ ^ 2 + 2 * (d : ℝ) * C ^ 2 * ∫ ω, Bmax ω ∂P) := by
    dsimp only [dom]
    rw [integral_add hint_scad2 hint_bmax_scaled,
      integral_const_mul, integral_const_mul,
      integral_add (integrable_const _) ((hinc hM).1.const_mul (2 * (d : ℝ) * C ^ 2)),
      integral_const, integral_const_mul, smul_eq_mul, probReal_univ, one_mul]
  calc
    ∫ ω, S_alg ω ∂P ≤ ∫ ω, dom ω ∂P :=
      integral_mono hint_alg hdom_int fun ω ↦ (hSalg_bounds ω).2
    _ = 2 * ∫ ω, S_cad ω ∂P +
          2 * αstep ^ 2 * (2 * Ce ^ 2 * δ ^ 2 + 2 * (d : ℝ) * C ^ 2 * ∫ ω, Bmax ω ∂P) :=
        hdom_int_le
    _ ≤ 2 * (C_cad * δ ^ (1 - ε)) +
          2 * αstep ^ 2 * (2 * Ce ^ 2 * (T ^ (1 + ε) * δ ^ (1 - ε)) +
            2 * (d : ℝ) * C ^ 2 * (C₁ * δ ^ (1 - ε))) := by
        have h1 := (hcad hM).2
        have h2 := (hinc hM).2
        gcongr
    _ = (2 * C_cad + C_step) * δ ^ (1 - ε) := by
        dsimp only [C_step]
        ring

/-- Unconditional **Theorem 2 (`Algorithm 1`, line 219 left-continuous trajectory `taspTrajAlg1`)**
on `ℱ.ambientNullAugmentation P`. -/
theorem theorem2_tasp_strong_convergence_alg1 {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
      Nonempty (IsSOItoSDESolution (ℱ.ambientNullAugmentation P) W P BoI B R₀ R) ∧
      (∀ R' : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
        IsSOItoSDESolution (ℱ.ambientNullAugmentation P) W P BoI B R₀ R' →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω = R' t ω) ∧
      ∃ C_thm2 : ℝ, 0 ≤ C_thm2 ∧ ∀ {M : ℕ}, 1 ≤ M →
        Integrable (fun ω ↦ sSup ((fun t ↦
          ‖(taspTrajAlg1 BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)) P ∧
        ∫ ω, sSup ((fun t ↦
          ‖(taspTrajAlg1 BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) ∂P ≤
          C_thm2 * (taspStepSize T M) ^ (1 - ε) := by
  obtain ⟨R, ⟨hR⟩, huniq⟩ :=
    exists_unique_isSOItoSDESolution_ambientNullAugmentation hW hcont hSkew hLip hC R₀
  exact ⟨R, ⟨hR⟩, huniq, theorem2_tasp_strong_convergence_alg1_of_solution
    hW.ambientNullAugmentation hcont hSkew hLip hC R₀ hR hT hε0 hε1⟩

/-- Unconditional **Theorem 2 (`Algorithm 1`, line 219 left-continuous trajectory `taspTrajAlg1`)**
directly on `ℱ` when `ℱ` contains all ambient-measurable $P$-null sets. -/
theorem theorem2_tasp_strong_convergence_alg1_of_nullComplete
    {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    (hℱ_null : ∀ (t : ℝ≥0) (s : Set Ω), MeasurableSet s → P s = 0 → MeasurableSet[ℱ t] s)
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
      Nonempty (IsSOItoSDESolution ℱ W P BoI B R₀ R) ∧
      (∀ R' : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
        IsSOItoSDESolution ℱ W P BoI B R₀ R' →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω = R' t ω) ∧
      ∃ C_thm2 : ℝ, 0 ≤ C_thm2 ∧ ∀ {M : ℕ}, 1 ≤ M →
        Integrable (fun ω ↦ sSup ((fun t ↦
          ‖(taspTrajAlg1 BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)) P ∧
        ∫ ω, sSup ((fun t ↦
          ‖(taspTrajAlg1 BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) ∂P ≤
          C_thm2 * (taspStepSize T M) ^ (1 - ε) := by
  obtain ⟨R, ⟨hR⟩, huniq⟩ :=
    exists_unique_isSOItoSDESolution_of_nullComplete hℱ_null hW hcont hSkew hLip hC R₀
  exact ⟨R, ⟨hR⟩, huniq, theorem2_tasp_strong_convergence_alg1_of_solution
    hW hcont hSkew hLip hC R₀ hR hT hε0 hε1⟩

/-- Rare-event bound for `Algorithm 1` (`lines 212–217`): the probability that any step $k < M$
violates $(I - Z_k^T Z_k) \succ 0$ is $\mathcal{O}(\delta^3)$, and on the complement event every
step executes the exact normal correction $\hat{R}_{k+1} = \hat{R}_k(I + Z_k + \mathbf{C}_k)$
without triggering the no-op fallback. -/
theorem prob_exists_not_posDef_taspTangentIncrement_le
    {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {C : ℝ} (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ C_pd : ℝ, 0 ≤ C_pd ∧ ∀ {M : ℕ}, 1 ≤ M →
      let Z : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ := fun k ω ↦
        taspTangentIncrement BoI B
          (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
          (taspStepSize T M) fun j ↦
            W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω
      let bad : Set Ω := {ω | ∃ k ∈ Finset.range M, ¬ (1 - (Z k ω)ᵀ * Z k ω).PosDef}
      P.real bad ≤ C_pd * (taspStepSize T M) ^ 3 ∧
        ∀ ω ∈ badᶜ, ∀ k ∈ Finset.range M,
          (1 - (Z k ω)ᵀ * Z k ω).PosDef ∧
          (taspIterate BoI B R₀ T M W (k + 1) ω : Matrix (Fin n) (Fin n) ℝ) =
            (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
              (1 + Z k ω + taspCorrection (Z k ω)) := by
  let Ce : ℝ := C + (1 / 2 : ℝ) * (d : ℝ) * C ^ 2
  let C_pd : ℝ := T * ((d : ℝ) + 1) ^ 8 * (Ce ^ 8 * T ^ 4 + 384 * (d : ℝ) * C ^ 8)
  have hC_nn : 0 ≤ C := hC.1
  refine ⟨C_pd, by positivity, fun {M} hM ↦ ?_⟩
  let δ := taspStepSize T M
  have hδ_pos : 0 < δ := taspStepSize_pos hT hM
  have hδ_le_T : δ ≤ T := taspStepSize_le_self hT.le hM
  let dW : Fin d → ℕ → Ω → ℝ := fun j k ω ↦
    W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω
  let Z : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ := fun k ω ↦
    taspTangentIncrement BoI B
      (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) δ (fun j ↦ dW j k ω)
  let Zk_bound (k : ℕ) (ω : Ω) : ℝ :=
    ((d : ℝ) + 1) ^ 8 * ((δ * Ce) ^ 8 + ∑ j : Fin d, (C * |dW j k ω|) ^ 8)
  let bad : Set Ω := {ω | ∃ k ∈ Finset.range M, ¬ (1 - (Z k ω)ᵀ * Z k ω).PosDef}
  have hdt : ∀ k : ℕ, (taspGridTime T M (k + 1) : ℝ) - (taspGridTime T M k : ℝ) = δ :=
    fun k ↦ coe_taspGridTime_succ_sub hT.le M k
  have hZk_int : ∀ k : ℕ, Integrable (Zk_bound k) P ∧
      ∫ ω, Zk_bound k ω ∂P ≤ ((d : ℝ) + 1) ^ 8 *
        (Ce ^ 8 * δ ^ 8 + 384 * (d : ℝ) * C ^ 8 * δ ^ 4) := by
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
  have hZk_pow8 : ∀ k ω, ‖Z k ω‖ ^ 8 ≤ Zk_bound k ω := by
    intro k ω
    let Rk := taspIterate BoI B R₀ T M W k ω
    have hZk_norm : ‖Z k ω‖ ≤ δ * Ce + ∑ j : Fin d, C * |dW j k ω| := by
      have hle := frobenius_norm_taspTangentIncrement_le hC Rk δ (fun j ↦ dW j k ω)
      rw [abs_of_nonneg hδ_pos.le] at hle
      dsimp only [Z, Rk, Ce]
      nlinarith [Finset.mul_sum Finset.univ (fun j : Fin d ↦ |dW j k ω|) C]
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
      ‖Z k ω‖ ^ 8 ≤ (∑ i : Option (Fin d), g i) ^ 8 := by
        rw [hsum_g]
        exact pow_le_pow_left₀ (norm_nonneg _) hZk_norm 8
      _ ≤ (Fintype.card (Option (Fin d)) : ℝ) ^ 8 * ∑ i : Option (Fin d), g i ^ 8 :=
        sum_pow_eight_le_card_pow_mul_sum hg_nn
      _ = Zk_bound k ω := by
        rw [hsum_g8, Fintype.card_option, Fintype.card_fin]
        push_cast
        ring
  let sumZ (ω : Ω) : ℝ := ∑ k ∈ Finset.range M, Zk_bound k ω
  have hsumZ_nn : ∀ ω, 0 ≤ sumZ ω := fun ω ↦
    Finset.sum_nonneg fun k _ ↦ by dsimp only [Zk_bound]; positivity
  have hsumZ_int : Integrable sumZ P :=
    integrable_finset_sum_idx _ fun k _ ↦ (hZk_int k).1
  have hbad_sub : bad ⊆ {ω | (1 : ℝ) ≤ sumZ ω} := by
    intro ω hω
    rcases hω with ⟨k, hk, hnpd⟩
    have hge1 : 1 ≤ ‖Z k ω‖ := by
      by_contra hlt
      exact hnpd (posDef_one_sub_transpose_mul_of_frobenius_norm_lt_one _ (not_le.mp hlt))
    have hpow : (1 : ℝ) ≤ Zk_bound k ω := by
      have h1 : (1 : ℝ) ≤ ‖Z k ω‖ ^ 8 := by simpa using pow_le_pow_left₀ zero_le_one hge1 8
      exact h1.trans (hZk_pow8 k ω)
    exact hpow.trans (by
      dsimp only [sumZ]
      exact Finset.single_le_sum (f := fun m ↦ Zk_bound m ω)
        (fun m _ ↦ by dsimp only [Zk_bound]; positivity) hk)
  refine ⟨?_, ?_⟩
  · have hmeas_le : P.real bad ≤ P.real {ω | (1 : ℝ) ≤ sumZ ω} :=
      measureReal_mono hbad_sub
    have hmarkov : P.real {ω | (1 : ℝ) ≤ sumZ ω} ≤ ∫ ω, sumZ ω ∂P := by
      have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all P hsumZ_nn) hsumZ_int 1
      simpa [Measure.real, one_mul] using hm
    have hint_le : ∫ ω, sumZ ω ∂P ≤ C_pd * δ ^ 3 := by
      dsimp only [sumZ]
      rw [integral_finset_sum_idx _ fun k _ ↦ (hZk_int k).1]
      have hsum_k : ∑ k ∈ Finset.range M, ∫ ω, Zk_bound k ω ∂P ≤
          (M : ℝ) * (((d : ℝ) + 1) ^ 8 *
            (Ce ^ 8 * δ ^ 8 + 384 * (d : ℝ) * C ^ 8 * δ ^ 4)) := by
        calc
          ∑ k ∈ Finset.range M, ∫ ω, Zk_bound k ω ∂P
            ≤ ∑ _k ∈ Finset.range M, (((d : ℝ) + 1) ^ 8 *
                (Ce ^ 8 * δ ^ 8 + 384 * (d : ℝ) * C ^ 8 * δ ^ 4)) :=
              Finset.sum_le_sum fun k _ ↦ (hZk_int k).2
          _ = (M : ℝ) * (((d : ℝ) + 1) ^ 8 *
                (Ce ^ 8 * δ ^ 8 + 384 * (d : ℝ) * C ^ 8 * δ ^ 4)) := by simp
      calc
        ∑ k ∈ Finset.range M, ∫ ω, Zk_bound k ω ∂P
          ≤ (M : ℝ) * (((d : ℝ) + 1) ^ 8 *
              (Ce ^ 8 * δ ^ 8 + 384 * (d : ℝ) * C ^ 8 * δ ^ 4)) := hsum_k
        _ = ((M : ℝ) * δ) * ((d : ℝ) + 1) ^ 8 *
              (Ce ^ 8 * δ ^ 7 + 384 * (d : ℝ) * C ^ 8 * δ ^ 3) := by ring
        _ = T * ((d : ℝ) + 1) ^ 8 * (Ce ^ 8 * (δ ^ 4 * δ ^ 3) + 384 * (d : ℝ) * C ^ 8 * δ ^ 3) := by
            rw [mul_taspStepSize_self T hM]
            ring
        _ ≤ T * ((d : ℝ) + 1) ^ 8 *
              (Ce ^ 8 * (T ^ 4 * δ ^ 3) + 384 * (d : ℝ) * C ^ 8 * δ ^ 3) := by
            have h4 : δ ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ hδ_pos.le hδ_le_T 4
            gcongr
        _ = C_pd * δ ^ 3 := by
            dsimp only [C_pd]
            ring
    exact hmeas_le.trans (hmarkov.trans hint_le)
  · intro ω hω k hk
    have hpd : (1 - (Z k ω)ᵀ * Z k ω).PosDef := by
      by_contra hnpd
      exact hω ⟨k, hk, hnpd⟩
    refine ⟨hpd, ?_⟩
    have hZk_skew : Z k ω ∈ skewSymmSubmodule (Fin n) :=
      taspTangentIncrement_mem_skewSymmSubmodule
        (hSkew (taspIterate BoI B R₀ T M W k ω)).1
        (hSkew (taspIterate BoI B R₀ T M W k ω)).2 _ _
    rw [taspIterate_succ]
    exact taspStep_coe_of_posDef (taspIterate BoI B R₀ T M W k ω) hZk_skew hpd

end MainConvergenceProofs

end Papers.arxiv_2504_12650
