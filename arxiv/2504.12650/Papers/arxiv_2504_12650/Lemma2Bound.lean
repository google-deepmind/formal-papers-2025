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

public import Papers.arxiv_2504_12650.SdeIntegralHelpers

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Papers.arxiv_2504_12650.SdeExtension

/-!
# Strong Convergence Bound for Euler–Itô vs. Strong Solution (Lemma 2)

This module proves **Lemma 2** (`main_new.tex`, `lines 262–268`) given an arbitrary strong
solution $R$ (`IsSOItoSDESolution`) of `Eq. (2)`:
* `Papers.arxiv_2504_12650.lemma2_eulerIto_sub_sol_bound_of_solution`: bounds
  $\mathbb{E}[\sup_{0 \le t \le T} \|R_\delta(t) - R(t)\|_F^2] \le
  C_{\mathrm{lem2}}\, \delta^{1-\epsilon}$ via Doob's $L^2$ maximal inequality, the Itô
  isometry, Lemma 1 (`lemma1_tasp_sub_eulerIto_bound`), and Grönwall's inequality.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_12650

private def taspTrajPiecewise {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ) (s : ℝ) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
  if s = T then (taspIterate BoI B R₀ T M W M ω : Matrix (Fin n) (Fin n) ℝ)
  else ∑ k ∈ Finset.range M,
    if (k : ℝ) * taspStepSize T M ≤ s ∧ s < ((k + 1 : ℕ) : ℝ) * taspStepSize T M then
      (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
    else 0

private theorem taspTrajPiecewise_eq {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 1 ≤ M)
    (W : Fin d → ℝ≥0 → Ω → ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T) (ω : Ω) :
    taspTrajPiecewise BoI B R₀ T M W s ω =
      (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) := by
  unfold taspTrajPiecewise
  by_cases hs_eq : s = T
  · subst hs_eq
    simp only [↓reduceIte, taspTraj_def, taspGridIndex_self hT M]
  · simp only [hs_eq, ↓reduceIte]
    have hs_lt : s < T := lt_of_le_of_ne hsT hs_eq
    have hmem := taspGridIndex_mem_Icc hT hM hs0 hsT
    set m := taspGridIndex T M s
    have hM_mul : (M : ℝ) * taspStepSize T M = T := by
      have hM_pos : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [taspStepSize_def]
      field_simp
    have hm_lt : m < M := by
      by_contra hle
      have hm_eq : m = M := Nat.le_antisymm hmem.1 (Nat.le_of_not_lt hle)
      have hT_le : T ≤ s := by simpa [hm_eq, hM_mul] using hmem.2.1
      linarith
    have hs_hi : s < ((m + 1 : ℕ) : ℝ) * taspStepSize T M := by
      by_contra hle
      have hge : ((m + 1 : ℕ) : ℝ) * taspStepSize T M ≤ s := le_of_not_gt hle
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hm_lt) with hm1_lt | hm1_eq
      · have hhi' : s < ((m + 1 + 1 : ℕ) : ℝ) * taspStepSize T M := by
          have hδ : 0 < taspStepSize T M := taspStepSize_pos hT hM
          have h2 : ((m + 1 : ℕ) : ℝ) * taspStepSize T M <
              ((m + 1 + 1 : ℕ) : ℝ) * taspStepSize T M := by
            push_cast; linarith
          exact lt_of_le_of_lt hmem.2.2 h2
        have hidx := taspGridIndex_eq_of_mem_Ico hT hm1_lt hge hhi'
        have : m = m + 1 := hidx
        omega
      · have hm1_r : ((m + 1 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast hm1_eq
        rw [hm1_r, hM_mul] at hge
        linarith
    rw [Finset.sum_eq_single m]
    · simp only [hmem.2.1, hs_hi, and_self, ↓reduceIte, taspTraj_def]; rfl
    · intro k hk_mem hkm
      rw [ite_eq_right_iff]
      rintro ⟨hk_lo, hk_hi⟩
      have hk_lt : k < M := Finset.mem_range.mp hk_mem
      have hidx : taspGridIndex T M s = k := taspGridIndex_eq_of_mem_Ico hT hk_lt hk_lo hk_hi
      exact absurd hidx.symm hkm
    · intro hm_not
      exact absurd (Finset.mem_range.mpr hm_lt) hm_not

private theorem measurable_taspTrajPiecewise {n d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω}
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (W : Fin d → ℝ≥0 → Ω → ℝ)
    (hRk_meas : ∀ k, Measurable (fun ω ↦
      (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ))) :
    Measurable (fun s_ω : ℝ × Ω ↦ taspTrajPiecewise BoI B R₀ T M W s_ω.1 s_ω.2) := by
  unfold taspTrajPiecewise
  have hTeq : MeasurableSet {p : ℝ × Ω | p.1 = T} :=
    (measurableSet_singleton T).preimage measurable_fst
  refine Measurable.ite hTeq ((hRk_meas M).comp measurable_snd) ?_
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  have h_sum_eq : (fun p : ℝ × Ω ↦ (∑ k ∈ Finset.range M,
      if (k : ℝ) * taspStepSize T M ≤ p.1 ∧ p.1 < ((k + 1 : ℕ) : ℝ) * taspStepSize T M then
        (taspIterate BoI B R₀ T M W k p.2 : Matrix (Fin n) (Fin n) ℝ) else 0) i j) =
      fun p : ℝ × Ω ↦ ∑ k ∈ Finset.range M,
        if (k : ℝ) * taspStepSize T M ≤ p.1 ∧ p.1 < ((k + 1 : ℕ) : ℝ) * taspStepSize T M then
          (taspIterate BoI B R₀ T M W k p.2 : Matrix (Fin n) (Fin n) ℝ) i j else 0 := by
    ext p
    simp only [Matrix.sum_apply, apply_ite (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i j),
      Matrix.zero_apply]
  rw [h_sum_eq]
  refine Finset.measurable_sum (Finset.range M) fun k _ ↦ ?_
  have hs_set : MeasurableSet {p : ℝ × Ω |
      (k : ℝ) * taspStepSize T M ≤ p.1 ∧ p.1 < ((k + 1 : ℕ) : ℝ) * taspStepSize T M} :=
    (measurableSet_Ici.preimage measurable_fst).inter
      (measurableSet_Iio.preimage measurable_fst)
  exact Measurable.ite hs_set
    ((measurable_matrix_entry_local i j).comp ((hRk_meas k).comp measurable_snd))
    measurable_const

private theorem lemma2_eulerIto_sub_sol_bound_of_solution_measurable {n d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hBoI_meas : Measurable BoI) (hB_meas : ∀ j : Fin d, Measurable (B j))
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hR : IsSOItoSDESolution ℱ W P BoI B R₀ R)
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C_lem2 : ℝ, 0 ≤ C_lem2 ∧ ∀ {M : ℕ}, 1 ≤ M →
      Integrable (fun ω ↦ sSup ((fun t ↦
        ‖eulerItoGridProcess BoI B R₀ T M W t ω -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)) P ∧
      ∫ ω, sSup ((fun t ↦
        ‖eulerItoGridProcess BoI B R₀ T M W t ω -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) ∂P ≤
        C_lem2 * (taspStepSize T M) ^ (1 - ε) := by
  have hmeas : ∀ j : Fin d, ∀ u : ℝ≥0, StronglyMeasurable (W j u) := fun j u ↦
    ((hW.2.2.1 j u).mono (ℱ.le u) le_rfl).stronglyMeasurable
  have hL_nn : 0 ≤ L := hLip.1
  have hC_nn : 0 ≤ C := hC.1
  obtain ⟨C_lem1, hC_lem1_nn, hlem1⟩ := lemma1_tasp_sub_eulerIto_bound
    hW hcont hSkew hLip hC R₀ hT hε0 hε1
  let K_gron : ℝ := (4 * T + 16 * (d : ℝ) ^ 2) * (L + C) ^ 2
  let C₀_factor : ℝ := (4 * T ^ 2 + 16 * (d : ℝ) ^ 2 * T) * (L + C) ^ 2 * C_lem1
  let C_lem2 : ℝ := C₀_factor * Real.exp (K_gron * T)
  have hK_nn : 0 ≤ K_gron := by positivity
  have hC₀_fac_nn : 0 ≤ C₀_factor := by positivity
  refine ⟨C_lem2, by positivity, fun {M} hM ↦ ?_⟩
  let δ := taspStepSize T M
  have hδ_pos : 0 < δ := taspStepSize_pos hT hM
  have hRk_meas : ∀ k, Measurable (fun ω ↦
      (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) :=
    measurable_taspIterate_omega hW hBoI_meas hB_meas R₀ hT.le M
  have hR_meas : ∀ u : ℝ≥0, Measurable (fun ω ↦ (R u ω : Matrix (Fin n) (Fin n) ℝ)) :=
    fun u ↦ (hR.adapted u).mono (ℱ.le u) le_rfl
  have hint_T : Integrable (fun ω ↦ sSup ((fun t ↦
      ‖eulerItoGridProcess BoI B R₀ T M W t ω -
        (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)) P :=
    integrable_sSup_eulerIto_sub_sol hW hcont hBoI_meas hB_meas hC
      R₀ hR_meas hR.continuous_paths hT hM hRk_meas
  refine ⟨hint_T, ?_⟩
  let S₂ (r : ℝ) (ω : Ω) : ℝ := sSup ((fun u ↦
    ‖eulerItoGridProcess BoI B R₀ T M W u ω -
      (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 (max 0 (min r T)))
  let S₁ (ω : Ω) : ℝ := sSup ((fun u ↦
    ‖(taspTraj BoI B R₀ T M W u ω : Matrix (Fin n) (Fin n) ℝ) -
      eulerItoGridProcess BoI B R₀ T M W u ω‖ ^ 2) '' Set.Icc 0 T)
  let h (r : ℝ) : ℝ := ∫ ω, S₂ r ω ∂P
  have hS₂_clamp : ∀ {r : ℝ}, 0 ≤ r → r ≤ T → S₂ r = fun ω ↦ sSup ((fun u ↦
      ‖eulerItoGridProcess BoI B R₀ T M W u ω -
        (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 r) := by
    intro r hr0 hrT
    ext ω
    dsimp only [S₂]
    rw [min_eq_left hrT, max_eq_right hr0]
  have hh_T : h T = ∫ ω, sSup ((fun t ↦
      ‖eulerItoGridProcess BoI B R₀ T M W t ω -
        (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) ∂P := by
    dsimp only [h]; rw [hS₂_clamp hT.le le_rfl]
  have hS₂_meas : ∀ r : ℝ, Measurable (S₂ r) := fun r ↦
    measurable_sSup_eulerIto_sub_sol hmeas hcont hBoI_meas hB_meas R₀ hR_meas
      hR.continuous_paths hT hM hRk_meas (le_max_left 0 _) (max_le hT.le (min_le_right r T))
  have hint_S₂ : ∀ r : ℝ, Integrable (S₂ r) P := by
    intro r
    have hcl0 : 0 ≤ max 0 (min r T) := le_max_left 0 _
    have hclT : max 0 (min r T) ≤ T := max_le hT.le (min_le_right r T)
    refine hint_T.mono' (hS₂_meas r).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hb := sSup_eulerIto_sub_sol_bounds (R := R) hcont hC R₀ hT hM hcl0 hclT le_rfl ω
    dsimp only [S₂]
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2
  have hh_mono : Monotone h := by
    intro r₁ r₂ hr12
    refine integral_mono (hint_S₂ r₁) (hint_S₂ r₂) fun ω ↦ ?_
    have hle1 : max 0 (min r₁ T) ≤ max 0 (min r₂ T) :=
      max_le_max_left 0 (min_le_min_right T hr12)
    have hcl0 : 0 ≤ max 0 (min r₁ T) := le_max_left 0 _
    have hclT : max 0 (min r₂ T) ≤ T := max_le hT.le (min_le_right r₂ T)
    exact (sSup_eulerIto_sub_sol_bounds (R := R) hcont hC R₀ hT hM hcl0 hle1 hclT ω).2
  have hh_nn : ∀ r ∈ Set.Ioc 0 T, 0 ≤ h r := by
    intro r hr
    refine integral_nonneg fun ω ↦ ?_
    rw [hS₂_clamp hr.1.le hr.2]
    exact (sSup_eulerIto_sub_sol_bounds (R := R) hcont hC R₀ hT hM hr.1.le hr.2 le_rfl ω).1
  have hh_bdd : ∀ r ∈ Set.Ioc 0 T, h r ≤ h T := fun _ hr ↦ hh_mono hr.2
  have hS₁_nonneg : ∀ ω, 0 ≤ S₁ ω := fun ω ↦
    (sq_nonneg _).trans (le_csSup (bddAbove_taspTraj_sub_eulerIto_sq hcont hC R₀ hT hM ω)
      ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩)
  have hS₁_le : ∀ {s : ℝ}, 0 ≤ s → s ≤ T → ∀ ω,
      ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
        eulerItoGridProcess BoI B R₀ T M W s ω‖ ^ 2 ≤ S₁ ω := fun {s} hs0 hsT ω ↦
    le_csSup (bddAbove_taspTraj_sub_eulerIto_sq hcont hC R₀ hT hM ω) ⟨s, ⟨hs0, hsT⟩, rfl⟩
  let a : Fin d → Fin n → Fin n → ℕ → Ω → ℝ := fun j p q k ω ↦
    ((taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
      B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) p q
  let Hδ : Fin d → Fin n → Fin n → ℝ≥0 → Ω → ℝ := fun j p q ↦
    simpleHolding (taspGridTime T M) M (a j p q)
  let HR : Fin d → Fin n → Fin n → ℝ≥0 → Ω → ℝ := fun j p q s ω ↦
    ((R s ω : Matrix (Fin n) (Fin n) ℝ) * B j (R s ω : Matrix (Fin n) (Fin n) ℝ)) p q
  obtain ⟨hHδ_bi, hae_E⟩ := eulerItoGridProcess_entry_eq_integral_ae
    hW hcont hBoI_meas hB_meas hC R₀ hT hM
  have hae_R := sde_integral_eq_ae_all hBoI_meas hC hR hT
  have hae_ito_diff : ∀ᵐ ω ∂P, ∀ (j : Fin d) (p q : Fin n) (v : ℝ≥0),
      (hW.coord_isFilteredPreBrownianReal j).itoIntegral (Hδ j p q) v ω -
        hR.itoTerm j p q v ω =
      (hW.coord_isFilteredPreBrownianReal j).itoIntegral (Hδ j p q - HR j p q) v ω := by
    rw [ae_all_iff]; intro j
    rw [ae_all_iff]; intro p
    rw [ae_all_iff]; intro q
    let W_j := hW.coord_isFilteredPreBrownianReal j
    have hc_j : ∀ᵐ ω ∂P, Continuous (fun v ↦ W j v ω) := Filter.Eventually.of_forall (hcont j)
    have hsub := W_j.itoIntegral_sub_indist hc_j (hHδ_bi j p q) (hR.ito_integrable j p q)
    have huniq := (W_j.isBrownianItoIntegral_itoIntegral hc_j (hR.ito_integrable j p q)).indist
      W_j (hR.ito_integrable j p q) (hR.is_ito_integral j p q)
    filter_upwards [hsub, huniq] with ω h1 h2 v
    dsimp only [Hδ, HR, a]
    rw [h1 v, Pi.sub_apply]
    congr 1
    exact (h2 v).symm
  have hae_ito_cont : ∀ᵐ ω ∂P, ∀ (j : Fin d) (p q : Fin n),
      Continuous (fun v : ℝ≥0 ↦
        (hW.coord_isFilteredPreBrownianReal j).itoIntegral (Hδ j p q - HR j p q) v ω) := by
    rw [ae_all_iff]; intro j
    rw [ae_all_iff]; intro p
    rw [ae_all_iff]; intro q
    exact (hW.coord_isFilteredPreBrownianReal j).ae_continuous_itoIntegral
      (Filter.Eventually.of_forall (hcont j))
      (brownianIntegrable_sub_local (hHδ_bi j p q) (hR.ito_integrable j p q))
  have hineq_gron : ∀ t ∈ Set.Ioc 0 T,
      h t ≤ C₀_factor * δ ^ (1 - ε) + K_gron * ∫ r in Set.Ioo 0 t, h r := by
    intro t ht
    let t_nn := Real.toNNReal t
    have hpt_bound : ∀ᵐ ω ∂P, S₂ t ω ≤
        4 * T ^ 2 * (L + C) ^ 2 * S₁ ω +
          4 * T * (L + C) ^ 2 * (∫ s in Set.Ioc (0 : ℝ) t, S₂ s ω) +
          2 * (d : ℝ) * ∑ p : Fin n, ∑ q : Fin n, ∑ j : Fin d,
            (sSup ((fun v ↦ |(hW.coord_isFilteredPreBrownianReal j).itoIntegral
              (Hδ j p q - HR j p q) v ω|) '' Set.Icc 0 t_nn)) ^ 2 := by
      filter_upwards [hae_E, hae_R, hae_ito_diff, hae_ito_cont] with ω hω_E hω_R hω_diff hω_ic
      rw [hS₂_clamp ht.1.le ht.2]
      refine csSup_le ⟨_, 0, ⟨le_rfl, ht.1.le⟩, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      have huT : u ≤ T := hu.2.trans ht.2
      have h_entry : ∀ p q : Fin n,
          ((eulerItoGridProcess BoI B R₀ T M W u ω -
            (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)) p q) ^ 2 ≤
          2 * (∫ s in Set.Ioc (0 : ℝ) u,
            (((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
              BoI (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q -
              ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                BoI (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q)) ^ 2 +
          2 * (d : ℝ) * ∑ j : Fin d,
            (sSup ((fun v ↦ |(hW.coord_isFilteredPreBrownianReal j).itoIntegral
              (Hδ j p q - HR j p q) v ω|) '' Set.Icc 0 t_nn)) ^ 2 := by
        intro p q
        let g1 : ℝ → ℝ := fun s ↦
          ((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
            BoI (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q
        let g1_m : ℝ → ℝ := fun s ↦
          (taspTrajPiecewise BoI B R₀ T M W s ω *
            BoI (taspTrajPiecewise BoI B R₀ T M W s ω)) p q
        let g2 : ℝ → ℝ := fun s ↦
          ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
            BoI (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q
        have hg1_m_meas : Measurable g1_m := by
          have ht_meas : Measurable (fun s : ℝ ↦
              taspTrajPiecewise BoI B R₀ T M W s ω) :=
            (measurable_taspTrajPiecewise R₀ T M W hRk_meas).comp
              (measurable_id.prodMk measurable_const)
          have hBoI_t : Measurable (fun s : ℝ ↦
              BoI (taspTrajPiecewise BoI B R₀ T M W s ω)) :=
            hBoI_meas.comp ht_meas
          dsimp only [g1_m]
          simp only [Matrix.mul_apply]
          exact Finset.measurable_sum Finset.univ fun l _ ↦
            ((measurable_matrix_entry_local p l).comp ht_meas).mul
              ((measurable_matrix_entry_local l q).comp hBoI_t)
        have hg1_eq : Set.EqOn g1_m g1 (Set.Ioc (0 : ℝ) u) := fun s hs ↦ by
          dsimp only [g1_m, g1]
          simp only [taspTrajPiecewise_eq BoI B R₀ hT hM W hs.1.le (hs.2.trans huT) ω]
        have hg2_meas : Measurable g2 := by
          have hR_c : Measurable (fun s : ℝ ↦ (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) :=
            ((hR.continuous_paths ω).comp continuous_real_toNNReal).measurable
          have hBoI_c : Measurable (fun s : ℝ ↦
              BoI (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) :=
            hBoI_meas.comp hR_c
          dsimp only [g2]
          simp only [Matrix.mul_apply]
          exact Finset.measurable_sum Finset.univ fun l _ ↦
            ((measurable_matrix_entry_local p l).comp hR_c).mul
              ((measurable_matrix_entry_local l q).comp hBoI_c)
        have hg1_int : IntegrableOn g1 (Set.Ioc (0 : ℝ) u) := by
          refine IntegrableOn.congr_fun
            ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C)).mono'
              hg1_m_meas.aestronglyMeasurable ?_)
            hg1_eq measurableSet_Ioc
          rw [ae_restrict_iff' measurableSet_Ioc]
          refine Filter.Eventually.of_forall fun s hs ↦ ?_
          rw [hg1_eq hs, Real.norm_eq_abs]
          have h1 := matrix_entry_abs_le_frobenius
            ((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
              BoI (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q
          rw [frobenius_norm_so_mul (taspTraj BoI B R₀ T M W s ω)] at h1
          exact h1.trans (hC.2.1 _)
        have hg2_int : IntegrableOn g2 (Set.Ioc (0 : ℝ) u) :=
          (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C)).mono'
            hg2_meas.aestronglyMeasurable
            (Filter.Eventually.of_forall fun s ↦ by
              rw [Real.norm_eq_abs]
              have h1 := matrix_entry_abs_le_frobenius
                ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                  BoI (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q
              rw [frobenius_norm_so_mul (R (Real.toNNReal s) ω)] at h1
              exact h1.trans (hC.2.1 _))
        have hdiff_eq : ((eulerItoGridProcess BoI B R₀ T M W u ω -
            (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)) p q) =
            (∫ s in Set.Ioc (0 : ℝ) u, (g1 s - g2 s)) +
              ∑ j : Fin d, (hW.coord_isFilteredPreBrownianReal j).itoIntegral
                (Hδ j p q - HR j p q) (Real.toNNReal u) ω := by
          rw [Matrix.sub_apply, hω_E u hu.1 huT p q, hω_R u hu.1 huT p q,
            integral_sub hg1_int hg2_int]
          simp_rw [← hω_diff _ p q (Real.toNNReal u), Finset.sum_sub_distrib]
          ring
        have hsq_split : ((eulerItoGridProcess BoI B R₀ T M W u ω -
            (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)) p q) ^ 2 ≤
            2 * (∫ s in Set.Ioc (0 : ℝ) u, (g1 s - g2 s)) ^ 2 +
            2 * (∑ j : Fin d, (hW.coord_isFilteredPreBrownianReal j).itoIntegral
              (Hδ j p q - HR j p q) (Real.toNNReal u) ω) ^ 2 := by
          rw [hdiff_eq]
          set x₀ := ∫ s in Set.Ioc (0 : ℝ) u, (g1 s - g2 s)
          set y₀ := ∑ j : Fin d, (hW.coord_isFilteredPreBrownianReal j).itoIntegral
            (Hδ j p q - HR j p q) (Real.toNNReal u) ω
          nlinarith [sq_nonneg (x₀ - y₀)]
        have hito_sq : (∑ j : Fin d, (hW.coord_isFilteredPreBrownianReal j).itoIntegral
            (Hδ j p q - HR j p q) (Real.toNNReal u) ω) ^ 2 ≤
            (d : ℝ) * ∑ j : Fin d,
              (sSup ((fun v ↦ |(hW.coord_isFilteredPreBrownianReal j).itoIntegral
                (Hδ j p q - HR j p q) v ω|) '' Set.Icc 0 t_nn)) ^ 2 := by
          have hcs := sq_sum_le_card_mul_sum_sq (fun j : Fin d ↦
            (hW.coord_isFilteredPreBrownianReal j).itoIntegral
              (Hδ j p q - HR j p q) (Real.toNNReal u) ω)
          simp only [Fintype.card_fin] at hcs
          refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
            (Nat.cast_nonneg d))
          have hu_nn : Real.toNNReal u ∈ Set.Icc 0 t_nn :=
            ⟨zero_le, Real.toNNReal_le_toNNReal hu.2⟩
          have hbdd_j : BddAbove ((fun v ↦ |(hW.coord_isFilteredPreBrownianReal j).itoIntegral
              (Hδ j p q - HR j p q) v ω|) '' Set.Icc 0 t_nn) :=
            (isCompact_Icc.image (hω_ic j p q).abs).bddAbove
          have habs_le : |(hW.coord_isFilteredPreBrownianReal j).itoIntegral
              (Hδ j p q - HR j p q) (Real.toNNReal u) ω| ≤
              sSup ((fun v ↦ |(hW.coord_isFilteredPreBrownianReal j).itoIntegral
                (Hδ j p q - HR j p q) v ω|) '' Set.Icc 0 t_nn) :=
            le_csSup hbdd_j ⟨Real.toNNReal u, hu_nn, rfl⟩
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
        nlinarith
      have hdrift_sum : 2 * ∑ p : Fin n, ∑ q : Fin n,
          (∫ s in Set.Ioc (0 : ℝ) u,
            (((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
              BoI (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q -
              ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                BoI (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q)) ^ 2 ≤
          4 * T ^ 2 * (L + C) ^ 2 * S₁ ω +
            4 * T * (L + C) ^ 2 * ∫ s in Set.Ioc (0 : ℝ) t, S₂ s ω := by
        let ΔBoI : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦
          (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
            BoI (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
            BoI (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)
        let ΔBoI_m : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦
          taspTrajPiecewise BoI B R₀ T M W s ω *
            BoI (taspTrajPiecewise BoI B R₀ T M W s ω) -
          (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
            BoI (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)
        have hΔ_m_meas : Measurable ΔBoI_m := by
          have ht_meas : Measurable (fun s : ℝ ↦
              taspTrajPiecewise BoI B R₀ T M W s ω) :=
            (measurable_taspTrajPiecewise R₀ T M W hRk_meas).comp
              (measurable_id.prodMk measurable_const)
          have hR_c : Measurable (fun s : ℝ ↦ (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) :=
            ((hR.continuous_paths ω).comp continuous_real_toNNReal).measurable
          have hmul_m : Measurable (fun P : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
              P.1 * P.2) :=
            Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ by
              simp only [Matrix.mul_apply]
              exact Finset.measurable_sum Finset.univ fun l _ ↦
                ((measurable_matrix_entry_local i l).comp measurable_fst).mul
                  ((measurable_matrix_entry_local l j).comp measurable_snd)
          exact measurable_matrix_sub_local.comp
            ((hmul_m.comp (ht_meas.prodMk (hBoI_meas.comp ht_meas))).prodMk
              (hmul_m.comp (hR_c.prodMk (hBoI_meas.comp hR_c))))
        have hΔ_eq : Set.EqOn ΔBoI_m ΔBoI (Set.Ioc 0 t) := fun s hs ↦ by
          dsimp only [ΔBoI_m, ΔBoI]
          simp only [taspTrajPiecewise_eq BoI B R₀ hT hM W hs.1.le (hs.2.trans ht.2) ω]
        have hΔ_norm_bdd : ∀ s : ℝ, ‖ΔBoI s‖ ≤ 2 * C := by
          intro s
          have h1 : ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
              BoI (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)‖ ≤ C := by
            rw [frobenius_norm_so_mul (taspTraj BoI B R₀ T M W s ω)]
            exact hC.2.1 _
          have h2 : ‖(R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
              BoI (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ ≤ C := by
            rw [frobenius_norm_so_mul (R (Real.toNNReal s) ω)]
            exact hC.2.1 _
          exact (norm_sub_le _ _).trans (by linarith)
        have hΔ_sq_int : ∀ p q : Fin n, IntegrableOn (fun s ↦ (ΔBoI s p q) ^ 2) (Set.Ioc 0 t) := by
          intro p q
          have hm_sq : Measurable (fun s ↦ (ΔBoI_m s p q) ^ 2) :=
            ((measurable_matrix_entry_local p q).comp hΔ_m_meas).pow_const 2
          refine IntegrableOn.congr_fun
            ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (2 * C) ^ 2)).mono'
              hm_sq.aestronglyMeasurable ?_)
            (fun s hs ↦ by simp only [hΔ_eq hs]) measurableSet_Ioc
          rw [ae_restrict_iff' measurableSet_Ioc]
          refine Filter.Eventually.of_forall fun s hs ↦ ?_
          rw [hΔ_eq hs, Real.norm_of_nonneg (sq_nonneg _)]
          have he := (matrix_entry_abs_le_frobenius (ΔBoI s) p q).trans (hΔ_norm_bdd s)
          rw [← sq_abs (ΔBoI s p q)]
          exact pow_le_pow_left₀ (abs_nonneg _) he 2
        have hcs_sum : ∑ p : Fin n, ∑ q : Fin n, (∫ s in Set.Ioc 0 u, ΔBoI s p q) ^ 2 ≤
            t * ∫ s in Set.Ioc 0 t, ‖ΔBoI s‖ ^ 2 := by
          have h1 : ∑ p : Fin n, ∑ q : Fin n, (∫ s in Set.Ioc 0 u, ΔBoI s p q) ^ 2 ≤
              t * ∑ p : Fin n, ∑ q : Fin n, ∫ s in Set.Ioc 0 t, (ΔBoI s p q) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun p _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun q _ ↦ ?_
            have hint_u : IntegrableOn (fun s ↦ ΔBoI s p q) (Set.Ioc 0 u) := by
              have hm_pq : Measurable (fun s ↦ ΔBoI_m s p q) :=
                (measurable_matrix_entry_local p q).comp hΔ_m_meas
              refine IntegrableOn.congr_fun
                ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 2 * C)).mono'
                  hm_pq.aestronglyMeasurable ?_)
                (fun s hs ↦ by simp only [hΔ_eq (Set.Ioc_subset_Ioc_right hu.2 hs)])
                measurableSet_Ioc
              rw [ae_restrict_iff' measurableSet_Ioc]
              refine Filter.Eventually.of_forall fun s hs ↦ ?_
              rw [hΔ_eq (Set.Ioc_subset_Ioc_right hu.2 hs), Real.norm_eq_abs]
              exact (matrix_entry_abs_le_frobenius (ΔBoI s) p q).trans (hΔ_norm_bdd s)
            have hcs := sq_setIntegral_Ioc_le hu.1 hint_u
              ((hΔ_sq_int p q).mono_set (Set.Ioc_subset_Ioc_right hu.2))
            have hmono := setIntegral_mono_set (hΔ_sq_int p q)
              (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
              (Filter.Eventually.of_forall fun _ h ↦ Set.Ioc_subset_Ioc_right hu.2 h)
            exact hcs.trans (mul_le_mul hu.2 hmono
              (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _) ht.1.le)
          have hswap_sum : ∑ p : Fin n, ∑ q : Fin n, ∫ s in Set.Ioc 0 t, (ΔBoI s p q) ^ 2 =
              ∫ s in Set.Ioc 0 t, ‖ΔBoI s‖ ^ 2 := by
            let _ : IsFiniteMeasure (volume.restrict (Set.Ioc 0 t)) := ⟨by simp⟩
            simp_rw [← integral_finset_sum_idx _ fun q _ ↦ hΔ_sq_int _ q]
            rw [← integral_finset_sum_idx _ fun p _ ↦
              integrable_finset_sum_idx _ fun q _ ↦ hΔ_sq_int p q]
            refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
            exact (frobenius_norm_sq_eq_sum_entries (ΔBoI s)).symm
          rwa [hswap_sum] at h1
        have hΔ_pw : ∀ s ∈ Set.Ioc 0 t,
            ‖ΔBoI s‖ ^ 2 ≤ 2 * (L + C) ^ 2 * (S₁ ω + S₂ s ω) := by
          intro s hs
          have hsT : s ≤ T := hs.2.trans ht.2
          have hlip := matrix_mul_coeff_sub_norm_le
            (taspTraj BoI B R₀ T M W s ω) (R (Real.toNNReal s) ω) hLip.2.1 hC.2.1
          have htri : ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
              (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ ≤
              ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
                eulerItoGridProcess BoI B R₀ T M W s ω‖ +
              ‖eulerItoGridProcess BoI B R₀ T M W s ω -
                (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le
              ((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
                eulerItoGridProcess BoI B R₀ T M W s ω)
              (eulerItoGridProcess BoI B R₀ T M W s ω -
                (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ))
          have hsq_tri : ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
              (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ≤
              2 * ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
                eulerItoGridProcess BoI B R₀ T M W s ω‖ ^ 2 +
              2 * ‖eulerItoGridProcess BoI B R₀ T M W s ω -
                (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 := by
            have hp := pow_le_pow_left₀ (norm_nonneg _) htri 2
            nlinarith [sq_nonneg (‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
                eulerItoGridProcess BoI B R₀ T M W s ω‖ -
              ‖eulerItoGridProcess BoI B R₀ T M W s ω -
                (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖)]
          have hS₂_s : ‖eulerItoGridProcess BoI B R₀ T M W s ω -
              (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ≤ S₂ s ω := by
            rw [hS₂_clamp hs.1.le hsT]
            refine le_csSup ?_ ⟨s, ⟨hs.1.le, le_rfl⟩, rfl⟩
            refine ⟨2 * (2 * Real.sqrt n + ((M : ℝ) + 1) * δ * (Real.sqrt n * C)) ^ 2 +
              2 * ((2 * ((M : ℝ) + 1) * Real.sqrt n * C) ^ 2 * (d : ℝ)) *
                ∑ j : Fin d, (incrementRunningMaxAbs (W j) 0 (Real.toNNReal T) ω) ^ 2, ?_⟩
            rintro _ ⟨v, hv, rfl⟩
            exact frobenius_norm_sq_eulerIto_sub_sol_le hcont hC R₀ R hT hM hv.1 (hv.2.trans hsT) ω
          have hS₁_s := hS₁_le hs.1.le hsT ω
          have hΔ_sq : ‖ΔBoI s‖ ^ 2 ≤
              ((L + C) * ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
                (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hlip 2
          calc
            ‖ΔBoI s‖ ^ 2 ≤ ((L + C) * ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
                (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖) ^ 2 := hΔ_sq
            _ = (L + C) ^ 2 * ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
                (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 := by ring
            _ ≤ (L + C) ^ 2 * (2 * (S₁ ω + S₂ s ω)) := by
                gcongr; linarith
            _ = 2 * (L + C) ^ 2 * (S₁ ω + S₂ s ω) := by ring
        have hΔ_int : IntegrableOn (fun s ↦ ‖ΔBoI s‖ ^ 2) (Set.Ioc 0 t) := by
          refine IntegrableOn.congr_fun
            ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (2 * C) ^ 2)).mono'
              (measurable_frobenius_norm_sq_local hΔ_m_meas).aestronglyMeasurable ?_)
            (fun s hs ↦ by rw [hΔ_eq hs]) measurableSet_Ioc
          rw [ae_restrict_iff' measurableSet_Ioc]
          refine Filter.Eventually.of_forall fun s hs ↦ ?_
          rw [hΔ_eq hs, Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hΔ_norm_bdd s) 2
        have hS₂_int_s : IntegrableOn (fun s ↦ S₂ s ω) (Set.Ioc 0 t) := by
          refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := S₂ T ω)).mono'
            (Monotone.measurable fun r₁ r₂ hr12 ↦
              (sSup_eulerIto_sub_sol_bounds (R := R) hcont hC R₀ hT hM (le_max_left 0 _)
                (max_le_max_left 0 (min_le_min_right T hr12))
                (max_le hT.le (min_le_right r₂ T)) ω).2).aestronglyMeasurable
            (Filter.Eventually.of_forall fun s ↦ ?_)
          have hb := sSup_eulerIto_sub_sol_bounds (R := R) hcont hC R₀ hT hM (le_max_left 0 _)
            (max_le hT.le (min_le_right s T)) le_rfl ω
          rw [Real.norm_of_nonneg hb.1]
          have hbr := hb.2
          dsimp only [S₂]
          rwa [min_self, max_eq_right hT.le]
        have hint_mono : ∫ s in Set.Ioc 0 t, ‖ΔBoI s‖ ^ 2 ≤
            2 * (L + C) ^ 2 * (T * S₁ ω + ∫ s in Set.Ioc 0 t, S₂ s ω) := by
          calc
            ∫ s in Set.Ioc 0 t, ‖ΔBoI s‖ ^ 2
              ≤ ∫ s in Set.Ioc 0 t, 2 * (L + C) ^ 2 * (S₁ ω + S₂ s ω) :=
                setIntegral_mono_on hΔ_int
                  (((integrableOn_const measure_Ioc_lt_top.ne).add hS₂_int_s).const_mul _)
                  measurableSet_Ioc hΔ_pw
            _ = 2 * (L + C) ^ 2 * (∫ s in Set.Ioc 0 t, (S₁ ω + S₂ s ω)) :=
                integral_const_mul _ _
            _ = 2 * (L + C) ^ 2 * (t * S₁ ω + ∫ s in Set.Ioc 0 t, S₂ s ω) := by
                rw [integral_add (integrableOn_const measure_Ioc_lt_top.ne) hS₂_int_s,
                  setIntegral_const, smul_eq_mul]
                simp [measureReal_def, Real.volume_Ioc, ht.1.le]
            _ ≤ 2 * (L + C) ^ 2 * (T * S₁ ω + ∫ s in Set.Ioc 0 t, S₂ s ω) := by
                have hmul : t * S₁ ω ≤ T * S₁ ω :=
                  mul_le_mul_of_nonneg_right ht.2 (hS₁_nonneg ω)
                gcongr
        have hmul_t : 2 * (t * ∫ s in Set.Ioc 0 t, ‖ΔBoI s‖ ^ 2) ≤
            4 * T ^ 2 * (L + C) ^ 2 * S₁ ω +
              4 * T * (L + C) ^ 2 * ∫ s in Set.Ioc 0 t, S₂ s ω := by
          have hnn_int : 0 ≤ ∫ s in Set.Ioc 0 t, ‖ΔBoI s‖ ^ 2 :=
            setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
          have h1 : t * ∫ s in Set.Ioc 0 t, ‖ΔBoI s‖ ^ 2 ≤
              T * (2 * (L + C) ^ 2 * (T * S₁ ω + ∫ s in Set.Ioc 0 t, S₂ s ω)) :=
            mul_le_mul ht.2 hint_mono hnn_int hT.le
          nlinarith
        dsimp only [ΔBoI] at hcs_sum
        simp only [Matrix.sub_apply] at hcs_sum
        linarith [hcs_sum, hmul_t]
      dsimp only
      rw [frobenius_norm_sq_eq_sum_entries]
      calc
        ∑ p : Fin n, ∑ q : Fin n,
            ((eulerItoGridProcess BoI B R₀ T M W u ω -
              (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)) p q) ^ 2
          ≤ ∑ p : Fin n, ∑ q : Fin n,
              (2 * (∫ s in Set.Ioc (0 : ℝ) u,
                (((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
                  BoI (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q -
                  ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                    BoI (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q)) ^ 2 +
              2 * (d : ℝ) * ∑ j : Fin d,
                (sSup ((fun v ↦ |(hW.coord_isFilteredPreBrownianReal j).itoIntegral
                  (Hδ j p q - HR j p q) v ω|) '' Set.Icc 0 t_nn)) ^ 2) :=
            Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ h_entry p q
        _ = 2 * ∑ p : Fin n, ∑ q : Fin n,
              (∫ s in Set.Ioc (0 : ℝ) u,
                (((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
                  BoI (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q -
                  ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                    BoI (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q)) ^ 2 +
            2 * (d : ℝ) * ∑ p : Fin n, ∑ q : Fin n, ∑ j : Fin d,
              (sSup ((fun v ↦ |(hW.coord_isFilteredPreBrownianReal j).itoIntegral
                (Hδ j p q - HR j p q) v ω|) '' Set.Icc 0 t_nn)) ^ 2 := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ 4 * T ^ 2 * (L + C) ^ 2 * S₁ ω +
              4 * T * (L + C) ^ 2 * (∫ s in Set.Ioc (0 : ℝ) t, S₂ s ω) +
              2 * (d : ℝ) * ∑ p : Fin n, ∑ q : Fin n, ∑ j : Fin d,
                (sSup ((fun v ↦ |(hW.coord_isFilteredPreBrownianReal j).itoIntegral
                  (Hδ j p q - HR j p q) v ω|) '' Set.Icc 0 t_nn)) ^ 2 := by
            have hadd := add_le_add_left hdrift_sum
              (2 * (d : ℝ) * ∑ p : Fin n, ∑ q : Fin n, ∑ j : Fin d,
                (sSup ((fun v ↦ |(hW.coord_isFilteredPreBrownianReal j).itoIntegral
                  (Hδ j p q - HR j p q) v ω|) '' Set.Icc 0 t_nn)) ^ 2)
            convert hadd using 1
    have hdoob_sum : ∑ p : Fin n, ∑ q : Fin n, ∑ j : Fin d,
        ∫ ω, (sSup ((fun v ↦ |(hW.coord_isFilteredPreBrownianReal j).itoIntegral
          (Hδ j p q - HR j p q) v ω|) '' Set.Icc 0 t_nn)) ^ 2 ∂P ≤
        8 * (d : ℝ) * (L + C) ^ 2 * (T * ∫ ω, S₁ ω ∂P + ∫ s in Set.Ioc 0 t, h s) := by
      have hterm : ∀ (p q : Fin n) (j : Fin d),
          ∫ ω, (sSup ((fun v ↦ |(hW.coord_isFilteredPreBrownianReal j).itoIntegral
            (Hδ j p q - HR j p q) v ω|) '' Set.Icc 0 t_nn)) ^ 2 ∂P ≤
          4 * ∫ s in Set.Ioc (0 : ℝ) t, ∫ ω,
            (((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
              B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q -
              ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q) ^ 2 ∂P :=
        fun p q j ↦ doob_ito_diff_integral_bound hW hcont hT hM j p q
          (hHδ_bi j p q) (hR.ito_integrable j p q) ht.1 ht.2
      have hb_entry_int : ∀ (s : ℝ) (p q : Fin n) (j : Fin d),
          Integrable (fun ω ↦ (((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
            B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q -
            ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
              B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q) ^ 2) P := by
        intro s p q j
        refine (integrable_const ((2 * C) ^ 2)).mono' ?_
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        · have ht_m : Measurable (fun ω ↦
              (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) := by
            simp_rw [taspTraj_def]
            exact hRk_meas (taspGridIndex T M s)
          have hR_m := hR_meas (Real.toNNReal s)
          have hmul_m : Measurable (fun P : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
              (P.1 * P.2) p q) :=
            Finset.measurable_sum Finset.univ fun l _ ↦
              ((measurable_matrix_entry_local p l).comp measurable_fst).mul
                ((measurable_matrix_entry_local l q).comp measurable_snd)
          exact (((hmul_m.comp (ht_m.prodMk ((hB_meas j).comp ht_m))).sub
            (hmul_m.comp (hR_m.prodMk ((hB_meas j).comp hR_m)))).pow_const 2).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hn1 := frobenius_norm_so_mul (taspTraj BoI B R₀ T M W s ω)
            (B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ))
          have hn2 := frobenius_norm_so_mul (R (Real.toNNReal s) ω)
            (B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ))
          have h1 := hC.2.2 j (taspTraj BoI B R₀ T M W s ω)
          have h2 := hC.2.2 j (R (Real.toNNReal s) ω)
          have hnorm_sub : ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
              B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
            (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
              B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 2 * C := by
            calc
              _ ≤ ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
                    B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)‖ +
                  ‖(R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                    B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ := norm_sub_le _ _
              _ = ‖B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)‖ +
                  ‖B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ := by rw [hn1, hn2]
              _ ≤ C + C := add_le_add h1 h2
              _ = 2 * C := by ring
          have hdiff := (matrix_entry_abs_le_frobenius
            ((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
              B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
            (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
              B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q).trans hnorm_sub
          simp only [Matrix.sub_apply] at hdiff
          rw [← sq_abs (((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
            B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q -
            ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
              B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q)]
          exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      have hb_s_int : ∀ (p q : Fin n) (j : Fin d),
          IntegrableOn (fun s : ℝ ↦ ∫ ω,
            (((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
              B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q -
              ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q) ^ 2 ∂P)
            (Set.Ioc 0 t) := by
        intro p q j
        let F : ℝ → ℝ := fun s ↦ ∫ ω,
          (((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
            B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q -
            ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
              B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q) ^ 2 ∂P
        let F_m : ℝ → ℝ := fun s ↦ ∫ ω,
          ((taspTrajPiecewise BoI B R₀ T M W s ω *
            B j (taspTrajPiecewise BoI B R₀ T M W s ω)) p q -
            ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
              B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q) ^ 2 ∂P
        have hF_eq : Set.EqOn F_m F (Set.Ioc 0 t) := fun s hs ↦ by
          dsimp only [F_m, F]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
          simp only [taspTrajPiecewise_eq BoI B R₀ hT hM W hs.1.le (hs.2.trans ht.2) ω]
        refine IntegrableOn.congr_fun
          ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (2 * C) ^ 2)).mono' ?_ ?_)
          hF_eq measurableSet_Ioc
        · have hjoint : Measurable (fun s_ω : ℝ × Ω ↦
              ((taspTrajPiecewise BoI B R₀ T M W s_ω.1 s_ω.2 *
                B j (taspTrajPiecewise BoI B R₀ T M W s_ω.1 s_ω.2)) p q -
                ((R (Real.toNNReal s_ω.1) s_ω.2 : Matrix (Fin n) (Fin n) ℝ) *
                  B j (R (Real.toNNReal s_ω.1) s_ω.2 : Matrix (Fin n) (Fin n) ℝ)) p q) ^ 2) := by
            have htraj_j : Measurable (fun s_ω : ℝ × Ω ↦
                taspTrajPiecewise BoI B R₀ T M W s_ω.1 s_ω.2) :=
              measurable_taspTrajPiecewise R₀ T M W hRk_meas
            have hR_j : Measurable (fun s_ω : ℝ × Ω ↦
                (R (Real.toNNReal s_ω.1) s_ω.2 : Matrix (Fin n) (Fin n) ℝ)) :=
              Measurable.of_eval fun p' ↦ Measurable.of_eval fun q' ↦ by
                let R_entry : ℝ≥0 → Ω → ℝ := fun u ω ↦ (R u ω : Matrix (Fin n) (Fin n) ℝ) p' q'
                have hRe_cont : ∀ ω, Continuous (fun u ↦ R_entry u ω) := fun ω ↦
                  (continuous_apply q').comp
                    ((continuous_apply (A := fun _ : Fin n ↦ Fin n → ℝ) p').comp
                      (hR.continuous_paths ω))
                have hRe_meas : ∀ u, Measurable (R_entry u) := fun u ↦
                  (measurable_matrix_entry_local p' q').comp (hR_meas u)
                exact (measurable_uncurry_of_continuous_of_measurable hRe_cont hRe_meas).comp
                  (measurable_real_toNNReal.prodMap measurable_id)
            have hmul_m : Measurable (fun P : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
                (P.1 * P.2) p q) :=
              Finset.measurable_sum Finset.univ fun l _ ↦
                ((measurable_matrix_entry_local p l).comp measurable_fst).mul
                  ((measurable_matrix_entry_local l q).comp measurable_snd)
            exact (((hmul_m.comp (htraj_j.prodMk ((hB_meas j).comp htraj_j))).sub
              (hmul_m.comp (hR_j.prodMk ((hB_meas j).comp hR_j)))).pow_const 2)
          exact hjoint.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        · rw [ae_restrict_iff' measurableSet_Ioc]
          refine Filter.Eventually.of_forall fun s hs ↦ ?_
          rw [hF_eq hs]
          dsimp only [F]
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
          calc
            ∫ ω, (((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
                B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q -
                ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                  B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q) ^ 2 ∂P
              ≤ ∫ _, (2 * C) ^ 2 ∂P :=
                integral_mono (hb_entry_int s p q j) (integrable_const ((2 * C) ^ 2)) fun ω ↦ by
                  have hn1 := frobenius_norm_so_mul (taspTraj BoI B R₀ T M W s ω)
                    (B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ))
                  have hn2 := frobenius_norm_so_mul (R (Real.toNNReal s) ω)
                    (B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ))
                  have h1 := hC.2.2 j (taspTraj BoI B R₀ T M W s ω)
                  have h2 := hC.2.2 j (R (Real.toNNReal s) ω)
                  have hnorm_sub : ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
                      B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
                    (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                      B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 2 * C := by
                    calc
                      _ ≤ ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
                            B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)‖ +
                          ‖(R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                            B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ :=
                        norm_sub_le _ _
                      _ = ‖B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)‖ +
                          ‖B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ := by
                        rw [hn1, hn2]
                      _ ≤ C + C := add_le_add h1 h2
                      _ = 2 * C := by ring
                  have hdiff := (matrix_entry_abs_le_frobenius
                    ((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
                      B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
                    (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                      B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q).trans hnorm_sub
                  simp only [Matrix.sub_apply] at hdiff
                  rw [← sq_abs (((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
                    B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q -
                    ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                      B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q)]
                  exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
            _ = (2 * C) ^ 2 := by simp
      have h_frob_pw : ∀ s ∈ Set.Ioc 0 t, ∀ (ω : Ω), ∑ j : Fin d,
          ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
              B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
            (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
              B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ≤
          2 * (d : ℝ) * (L + C) ^ 2 * (S₁ ω + S₂ s ω) := by
        intro s hs ω
        have hs0 : 0 ≤ s := hs.1.le
        have hsT : s ≤ T := hs.2.trans ht.2
        calc
          ∑ j : Fin d,
              ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
                  B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
                (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                  B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2
            ≤ ∑ _j : Fin d, 2 * (L + C) ^ 2 * (S₁ ω + S₂ s ω) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hlip := matrix_mul_coeff_sub_norm_le
                (taspTraj BoI B R₀ T M W s ω) (R (Real.toNNReal s) ω) (hLip.2.2 j) (hC.2.2 j)
              have htri : ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
                  (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ ≤
                  ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
                    eulerItoGridProcess BoI B R₀ T M W s ω‖ +
                  ‖eulerItoGridProcess BoI B R₀ T M W s ω -
                    (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ := by
                simpa [sub_add_sub_cancel] using norm_add_le
                  ((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
                    eulerItoGridProcess BoI B R₀ T M W s ω)
                  (eulerItoGridProcess BoI B R₀ T M W s ω -
                    (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ))
              have hsq_tri : ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
                  (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ≤
                  2 * ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
                    eulerItoGridProcess BoI B R₀ T M W s ω‖ ^ 2 +
                  2 * ‖eulerItoGridProcess BoI B R₀ T M W s ω -
                    (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 := by
                have hp := pow_le_pow_left₀ (norm_nonneg _) htri 2
                nlinarith [sq_nonneg (‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
                    eulerItoGridProcess BoI B R₀ T M W s ω‖ -
                  ‖eulerItoGridProcess BoI B R₀ T M W s ω -
                    (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖)]
              have hS₂_s : ‖eulerItoGridProcess BoI B R₀ T M W s ω -
                  (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ≤ S₂ s ω := by
                rw [hS₂_clamp hs0 hsT]
                refine le_csSup ?_ ⟨s, ⟨hs0, le_rfl⟩, rfl⟩
                refine ⟨2 * (2 * Real.sqrt n + ((M : ℝ) + 1) * δ * (Real.sqrt n * C)) ^ 2 +
                  2 * ((2 * ((M : ℝ) + 1) * Real.sqrt n * C) ^ 2 * (d : ℝ)) *
                    ∑ j' : Fin d, (incrementRunningMaxAbs (W j') 0 (Real.toNNReal T) ω) ^ 2, ?_⟩
                rintro _ ⟨v, hv, rfl⟩
                exact frobenius_norm_sq_eulerIto_sub_sol_le hcont hC R₀ R hT hM
                  hv.1 (hv.2.trans hsT) ω
              have hS₁_s := hS₁_le hs0 hsT ω
              have hΔ_sq : ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
                  B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
                (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                  B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ≤
                  ((L + C) * ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
                    (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hlip 2
              calc
                _ ≤ ((L + C) * ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
                      (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖) ^ 2 := hΔ_sq
                _ = (L + C) ^ 2 * ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
                      (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 := by ring
                _ ≤ (L + C) ^ 2 * (2 * (S₁ ω + S₂ s ω)) := by gcongr; linarith
                _ = 2 * (L + C) ^ 2 * (S₁ ω + S₂ s ω) := by ring
          _ = 2 * (d : ℝ) * (L + C) ^ 2 * (S₁ ω + S₂ s ω) := by
              simp [Finset.sum_const]; ring
      have h_int_frob : ∀ s ∈ Set.Ioc 0 t, ∫ ω, ∑ j : Fin d,
          ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
              B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
            (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
              B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ∂P ≤
          2 * (d : ℝ) * (L + C) ^ 2 * (∫ ω, S₁ ω ∂P + h s) := by
        intro s hs
        have h_lhs_int : Integrable (fun ω ↦ ∑ j : Fin d,
            ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
                B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
              (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) P := by
          refine integrable_finset_sum_idx _ fun j _ ↦ ?_
          simp_rw [frobenius_norm_sq_eq_sum_entries]
          exact integrable_finset_sum_idx _ fun p _ ↦
            integrable_finset_sum_idx _ fun q _ ↦ hb_entry_int s p q j
        have h_rhs_int : Integrable (fun ω ↦ 2 * (d : ℝ) * (L + C) ^ 2 * (S₁ ω + S₂ s ω)) P :=
          ((hlem1 hM).1.add (hint_S₂ s)).const_mul _
        calc
          ∫ ω, ∑ j : Fin d,
              ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
                  B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
                (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                  B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ∂P
            ≤ ∫ ω, 2 * (d : ℝ) * (L + C) ^ 2 * (S₁ ω + S₂ s ω) ∂P :=
              integral_mono h_lhs_int h_rhs_int (h_frob_pw s hs)
          _ = 2 * (d : ℝ) * (L + C) ^ 2 * ∫ ω, (S₁ ω + S₂ s ω) ∂P :=
              integral_const_mul _ _
          _ = 2 * (d : ℝ) * (L + C) ^ 2 * (∫ ω, S₁ ω ∂P + h s) := by
              rw [integral_add (hlem1 hM).1 (hint_S₂ s)]
      have h_s_rhs_int : IntegrableOn
          (fun s : ℝ ↦ 2 * (d : ℝ) * (L + C) ^ 2 * (∫ ω, S₁ ω ∂P + h s)) (Set.Ioc 0 t) := by
        have hh_int_s : IntegrableOn h (Set.Ioc 0 t) :=
          (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := h T)).mono'
            hh_mono.measurable.aestronglyMeasurable
            (Filter.Eventually.of_forall fun s ↦ by
              have hb := sSup_eulerIto_sub_sol_bounds (R := R) hcont hC R₀ hT hM
                (le_max_left 0 _) (max_le hT.le (min_le_right s T)) le_rfl
              rw [Real.norm_of_nonneg (integral_nonneg fun ω ↦ (hb ω).1)]
              have hle_h : h (max 0 (min s T)) ≤ h T :=
                hh_mono (max_le hT.le (min_le_right s T))
              dsimp only [h, S₂] at hle_h
              rwa [min_eq_left (max_le hT.le (min_le_right s T)),
                max_eq_right (le_max_left 0 _)] at hle_h)
        exact ((integrableOn_const measure_Ioc_lt_top.ne).add hh_int_s).const_mul _
      have h_s_lhs_int : IntegrableOn (fun s : ℝ ↦ ∫ ω, ∑ j : Fin d,
          ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
              B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
            (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
              B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ∂P) (Set.Ioc 0 t) := by
        let _ : IsFiniteMeasure (volume.restrict (Set.Ioc 0 t)) := ⟨by simp⟩
        have heq : (fun s : ℝ ↦ ∫ ω, ∑ j : Fin d,
            ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
                B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
              (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ∂P) =
            fun s : ℝ ↦ ∑ j : Fin d, ∑ p : Fin n, ∑ q : Fin n, ∫ ω,
              (((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
                B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q -
                ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                  B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q) ^ 2 ∂P := by
          ext s
          simp_rw [frobenius_norm_sq_eq_sum_entries, Matrix.sub_apply]
          rw [integral_finset_sum_idx _ fun j _ ↦ integrable_finset_sum_idx _ fun p _ ↦
            integrable_finset_sum_idx _ fun q _ ↦ hb_entry_int s p q j]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_finset_sum_idx _ fun p _ ↦ integrable_finset_sum_idx _ fun q _ ↦
            hb_entry_int s p q j]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          exact integral_finset_sum_idx _ fun q _ ↦ hb_entry_int s p q j
        rw [heq]
        exact integrable_finset_sum_idx _ fun j _ ↦ integrable_finset_sum_idx _ fun p _ ↦
          integrable_finset_sum_idx _ fun q _ ↦ hb_s_int p q j
      calc
        ∑ p : Fin n, ∑ q : Fin n, ∑ j : Fin d,
            ∫ ω, (sSup ((fun v ↦ |(hW.coord_isFilteredPreBrownianReal j).itoIntegral
              (Hδ j p q - HR j p q) v ω|) '' Set.Icc 0 t_nn)) ^ 2 ∂P
          ≤ ∑ p : Fin n, ∑ q : Fin n, ∑ j : Fin d,
              4 * ∫ s in Set.Ioc (0 : ℝ) t, ∫ ω,
                (((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
                  B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q -
                  ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                    B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q) ^ 2 ∂P :=
            Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦
              Finset.sum_le_sum fun j _ ↦ hterm p q j
        _ = 4 * ∫ s in Set.Ioc (0 : ℝ) t, ∫ ω, ∑ j : Fin d,
              ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
                  B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
                (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                  B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ∂P := by
            let _ : IsFiniteMeasure (volume.restrict (Set.Ioc 0 t)) := ⟨by simp⟩
            simp_rw [← Finset.mul_sum]
            congr 1
            have hswap_all :
                (∑ p : Fin n, ∑ q : Fin n, ∑ j : Fin d, ∫ s in Set.Ioc (0 : ℝ) t, ∫ ω,
                  (((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
                    B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q -
                    ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                      B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q) ^ 2 ∂P) =
                ∑ j : Fin d, ∑ p : Fin n, ∑ q : Fin n, ∫ s in Set.Ioc (0 : ℝ) t, ∫ ω,
                  (((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
                    B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q -
                    ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                      B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q) ^ 2 ∂P := by
              rw [Finset.sum_comm]
              have h1 : ∀ q : Fin n,
                  (∑ p : Fin n, ∑ j : Fin d, ∫ s in Set.Ioc (0 : ℝ) t, ∫ ω,
                    (((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
                      B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q -
                      ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                        B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q) ^ 2 ∂P) =
                  ∑ j : Fin d, ∑ p : Fin n, ∫ s in Set.Ioc (0 : ℝ) t, ∫ ω,
                    (((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
                      B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q -
                      ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                        B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q) ^ 2 ∂P :=
                fun _ ↦ Finset.sum_comm
              simp_rw [h1]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
            rw [hswap_all]
            have hswap_pq : ∀ j : Fin d,
                ∑ p : Fin n, ∑ q : Fin n, ∫ s in Set.Ioc (0 : ℝ) t, ∫ ω,
                  (((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
                    B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q -
                    ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                      B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q) ^ 2 ∂P =
                ∫ s in Set.Ioc (0 : ℝ) t, ∫ ω,
                  ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
                      B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
                    (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                      B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ∂P := by
              intro j
              simp_rw [← integral_finset_sum_idx _ fun q _ ↦ hb_s_int _ q j]
              rw [← integral_finset_sum_idx _ fun p _ ↦
                integrable_finset_sum_idx _ fun q _ ↦ hb_s_int p q j]
              refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
              simp_rw [frobenius_norm_sq_eq_sum_entries, Matrix.sub_apply]
              rw [integral_finset_sum_idx _ fun p _ ↦
                integrable_finset_sum_idx _ fun q _ ↦ hb_entry_int s p q j]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              exact (integral_finset_sum_idx _ fun q _ ↦ hb_entry_int s p q j).symm
            simp_rw [hswap_pq]
            rw [← integral_finset_sum_idx _ fun j _ ↦ by
              have hint_j : IntegrableOn (fun s ↦ ∑ p : Fin n, ∑ q : Fin n,
                  ∫ ω, (((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
                    B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q -
                    ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
                      B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q) ^ 2 ∂P)
                  (Set.Ioc 0 t) :=
                integrable_finset_sum_idx _ fun p _ ↦
                  integrable_finset_sum_idx _ fun q _ ↦ hb_s_int p q j
              exact hint_j.congr_fun (fun s _ ↦ by
                simp_rw [frobenius_norm_sq_eq_sum_entries, Matrix.sub_apply]
                rw [integral_finset_sum_idx _ fun p _ ↦
                  integrable_finset_sum_idx _ fun q _ ↦ hb_entry_int s p q j]
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                exact (integral_finset_sum_idx _ fun q _ ↦ hb_entry_int s p q j).symm)
                measurableSet_Ioc]
            congr 1
            ext s
            exact (integral_finset_sum_idx _ fun j _ ↦ by
              simp_rw [frobenius_norm_sq_eq_sum_entries]
              exact integrable_finset_sum_idx _ fun p _ ↦
                integrable_finset_sum_idx _ fun q _ ↦ hb_entry_int s p q j).symm
        _ ≤ 4 * ∫ s in Set.Ioc (0 : ℝ) t,
              2 * (d : ℝ) * (L + C) ^ 2 * (∫ ω, S₁ ω ∂P + h s) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_on h_s_lhs_int h_s_rhs_int measurableSet_Ioc h_int_frob)
              (by norm_num)
        _ = 4 * (2 * (d : ℝ) * (L + C) ^ 2 *
              ∫ s in Set.Ioc (0 : ℝ) t, (∫ ω, S₁ ω ∂P + h s)) := by
            rw [integral_const_mul]
        _ = 4 * (2 * (d : ℝ) * (L + C) ^ 2 *
              (t * ∫ ω, S₁ ω ∂P + ∫ s in Set.Ioc (0 : ℝ) t, h s)) := by
            have hh_int_s : IntegrableOn h (Set.Ioc 0 t) :=
              (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := h T)).mono'
                hh_mono.measurable.aestronglyMeasurable
                (Filter.Eventually.of_forall fun s ↦ by
                  have hb := sSup_eulerIto_sub_sol_bounds (R := R) hcont hC R₀ hT hM
                    (le_max_left 0 _) (max_le hT.le (min_le_right s T)) le_rfl
                  rw [Real.norm_of_nonneg (integral_nonneg fun ω ↦ (hb ω).1)]
                  have hle_h : h (max 0 (min s T)) ≤ h T :=
                    hh_mono (max_le hT.le (min_le_right s T))
                  dsimp only [h, S₂] at hle_h
                  rwa [min_eq_left (max_le hT.le (min_le_right s T)),
                    max_eq_right (le_max_left 0 _)] at hle_h)
            rw [integral_add (integrableOn_const measure_Ioc_lt_top.ne) hh_int_s,
              setIntegral_const, smul_eq_mul]
            simp [measureReal_def, Real.volume_Ioc, ht.1.le]
        _ ≤ 8 * (d : ℝ) * (L + C) ^ 2 * (T * ∫ ω, S₁ ω ∂P + ∫ s in Set.Ioc 0 t, h s) := by
            have hS₁_int_nn : 0 ≤ ∫ ω, S₁ ω ∂P := integral_nonneg hS₁_nonneg
            have hmul : t * ∫ ω, S₁ ω ∂P ≤ T * ∫ ω, S₁ ω ∂P :=
              mul_le_mul_of_nonneg_right ht.2 hS₁_int_nn
            have hsum_le : t * ∫ ω, S₁ ω ∂P + ∫ s in Set.Ioc 0 t, h s ≤
                T * ∫ ω, S₁ ω ∂P + ∫ s in Set.Ioc 0 t, h s := add_le_add_left hmul _
            have hscaled := mul_le_mul_of_nonneg_left hsum_le
              (by positivity : 0 ≤ 8 * (d : ℝ) * (L + C) ^ 2)
            linarith
    -- Joint measurability of `(s, ω) ↦ S₂ s ω` on `Set.Ioc 0 t × Ω` via right-continuous
    -- dyadic step approximations, enabling Fubini's theorem (`integral_integral_swap`).
    have hS₂_rc : ∀ (ω : Ω), ∀ s₀ ∈ Set.Ioo 0 T,
        ContinuousWithinAt (fun r ↦ S₂ r ω) (Set.Ici s₀) s₀ := by
      intro ω s₀ hs₀
      let g : ℝ → ℝ := fun u ↦
        ‖eulerItoGridProcess BoI B R₀ T M W u ω -
          (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2
      have hg_rc : ContinuousWithinAt g (Set.Ici s₀) s₀ := by
        have hs0_div_lt : s₀ / δ < (M : ℝ) := by
          dsimp only [δ]
          rw [div_lt_iff₀ (taspStepSize_pos hT hM), taspStepSize_def,
            mul_div_cancel₀ T (Nat.cast_ne_zero.mpr (by omega))]
          exact hs₀.2
        let m := ⌊s₀ / δ⌋₊
        have hm_lt_M : m < M := (Nat.floor_lt (div_nonneg hs₀.1.le hδ_pos.le)).mpr hs0_div_lt
        have hm_lo : (m : ℝ) * δ ≤ s₀ :=
          (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg hs₀.1.le hδ_pos.le))
        have hm_hi : s₀ < ((m + 1 : ℕ) : ℝ) * δ := by
          rw [Nat.cast_add, Nat.cast_one]
          exact (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one _)
        let Rhat := fun k ↦ (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
        let E_m : ℝ → Matrix (Fin n) (Fin n) ℝ := fun u ↦
          (R₀ : Matrix (Fin n) (Fin n) ℝ) +
            (∑ k ∈ Finset.range m, δ • (Rhat k * BoI (Rhat k))) +
            (∑ k ∈ Finset.range m,
              Rhat k * ∑ j : Fin d,
                (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) • B j (Rhat k)) +
            (u - (m : ℝ) * δ) • (Rhat m * BoI (Rhat m)) +
            Rhat m * ∑ j : Fin d,
              (W j (Real.toNNReal u) ω - W j (taspGridTime T M m) ω) • B j (Rhat m)
        have hsum_cont : Continuous (fun u : ℝ ↦ ∑ j : Fin d,
            (W j (Real.toNNReal u) ω - W j (taspGridTime T M m) ω) • B j (Rhat m)) := by
          induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
          | empty => simp [continuous_const]
          | @insert j s hj ih =>
            simp_rw [Finset.sum_insert hj]
            exact (((((hcont j ω).comp continuous_real_toNNReal).sub continuous_const).smul
              continuous_const).add ih)
        have hEm_cont : Continuous E_m :=
          (((continuous_const.add continuous_const).add continuous_const).add
            ((continuous_id.sub continuous_const).smul continuous_const)).add
            (continuous_const.mul hsum_cont)
        have hgm_cont : Continuous (fun u ↦
            ‖E_m u - (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) :=
          ((hEm_cont.sub ((hR.continuous_paths ω).comp continuous_real_toNNReal)).norm).pow 2
        refine hgm_cont.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [Ico_mem_nhdsGE hm_hi] with u hu
          have hidx : taspGridIndex T M u = m :=
            taspGridIndex_eq_of_mem_Ico hT hm_lt_M (hm_lo.trans hu.1) hu.2
          dsimp only [g, E_m]
          rw [eulerItoGridProcess_def, hidx]
        · have hidx0 : taspGridIndex T M s₀ = m :=
            taspGridIndex_eq_of_mem_Ico hT hm_lt_M hm_lo hm_hi
          dsimp only [g, E_m]
          rw [eulerItoGridProcess_def, hidx0]
      rw [Metric.continuousWithinAt_iff]
      intro ε' hε'
      obtain ⟨η, hη, hclose⟩ := Metric.continuousWithinAt_iff.mp hg_rc (ε' / 2) (half_pos hε')
      refine ⟨min (T - s₀) η, lt_min (sub_pos.mpr hs₀.2) hη, fun r hr_mem hr_dist ↦ ?_⟩
      have hr_ge : s₀ ≤ r := hr_mem
      have hr_lt_T : r < T := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr_ge)] at hr_dist
        linarith [(lt_min_iff.mp hr_dist).1]
      have hr_lt_η : r - s₀ < η := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr_ge)] at hr_dist
        exact (lt_min_iff.mp hr_dist).2
      have hS₂_ge : S₂ s₀ ω ≤ S₂ r ω :=
        (sSup_eulerIto_sub_sol_bounds (R := R) hcont hC R₀ hT hM (le_max_left 0 _)
          (max_le_max_left 0 (min_le_min_right T hr_ge))
          (max_le hT.le (min_le_right r T)) ω).2
      have hS₂_le : S₂ r ω ≤ S₂ s₀ ω + ε' / 2 := by
        rw [hS₂_clamp (hs₀.1.le.trans hr_ge) hr_lt_T.le]
        refine csSup_le ⟨_, 0, ⟨le_rfl, hs₀.1.le.trans hr_ge⟩, rfl⟩ ?_
        rintro _ ⟨u, hu, rfl⟩
        rcases le_or_gt u s₀ with hus | hsu
        · have h1 : g u ≤ S₂ s₀ ω := by
            rw [hS₂_clamp hs₀.1.le hs₀.2.le]
            refine le_csSup ?_ ⟨u, ⟨hu.1, hus⟩, rfl⟩
            refine ⟨2 * (2 * Real.sqrt n + ((M : ℝ) + 1) * δ * (Real.sqrt n * C)) ^ 2 +
              2 * ((2 * ((M : ℝ) + 1) * Real.sqrt n * C) ^ 2 * (d : ℝ)) *
                ∑ j' : Fin d, (incrementRunningMaxAbs (W j') 0 (Real.toNNReal T) ω) ^ 2, ?_⟩
            rintro _ ⟨v, hv, rfl⟩
            exact frobenius_norm_sq_eulerIto_sub_sol_le hcont hC R₀ R hT hM
              hv.1 (hv.2.trans hs₀.2.le) ω
          linarith
        · have hu_dist : dist u s₀ < η := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsu.le)]
            linarith [hu.2]
          have hgu := hclose hsu.le hu_dist
          rw [Real.dist_eq] at hgu
          have hgs0 : g s₀ ≤ S₂ s₀ ω := by
            rw [hS₂_clamp hs₀.1.le hs₀.2.le]
            refine le_csSup ?_ ⟨s₀, ⟨hs₀.1.le, le_rfl⟩, rfl⟩
            refine ⟨2 * (2 * Real.sqrt n + ((M : ℝ) + 1) * δ * (Real.sqrt n * C)) ^ 2 +
              2 * ((2 * ((M : ℝ) + 1) * Real.sqrt n * C) ^ 2 * (d : ℝ)) *
                ∑ j' : Fin d, (incrementRunningMaxAbs (W j') 0 (Real.toNNReal T) ω) ^ 2, ?_⟩
            rintro _ ⟨v, hv, rfl⟩
            exact frobenius_norm_sq_eulerIto_sub_sol_le hcont hC R₀ R hT hM
              hv.1 (hv.2.trans hs₀.2.le) ω
          linarith [(abs_lt.mp hgu).2]
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hS₂_ge)]
      linarith
    have hS₂_prod_meas : Measurable (fun s_ω : Set.Ioc (0 : ℝ) t × Ω ↦ S₂ s_ω.1.1 s_ω.2) := by
      let idx : ℕ → ℝ → ℕ := fun N s ↦ min (2 ^ N) ⌊s / t * (2 ^ N : ℝ)⌋₊
      let b_step : ℕ → ℕ → ℝ := fun N k ↦ min t (((k + 1 : ℕ) : ℝ) / (2 ^ N : ℝ) * t)
      let approx : ℕ → ℝ × Ω → ℝ := fun N s_ω ↦ S₂ (b_step N (idx N s_ω.1)) s_ω.2
      have hfloor_m : Measurable (Nat.floor : ℝ → ℕ) :=
        Monotone.measurable fun _ _ h ↦ Nat.floor_mono h
      have happrox_meas : ∀ N : ℕ, Measurable (approx N) := by
        intro N
        have hidx_m : Measurable (fun s_ω : ℝ × Ω ↦ idx N s_ω.1) :=
          measurable_const.min (hfloor_m.comp ((measurable_fst.div_const t).mul_const _))
        have hsum_eq : approx N = fun s_ω : ℝ × Ω ↦
            ∑ k ∈ Finset.range (2 ^ N + 1),
              if idx N s_ω.1 = k then S₂ (b_step N k) s_ω.2 else 0 := by
          ext s_ω
          have hmem : idx N s_ω.1 ∈ Finset.range (2 ^ N + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_left _ _))
          dsimp only [approx]
          simp [Finset.sum_ite_eq, hmem]
        rw [hsum_eq]
        exact Finset.measurable_sum (Finset.range (2 ^ N + 1)) fun k _ ↦
          ((hS₂_meas (b_step N k)).comp measurable_snd).ite
            ((measurableSet_singleton k).preimage hidx_m) measurable_const
      have hlim : ∀ s_ω : Set.Ioc (0 : ℝ) t × Ω,
          S₂ s_ω.1.1 s_ω.2 = ⨅ N : ℕ, approx N (s_ω.1.1, s_ω.2) := by
        rintro ⟨⟨s, hs⟩, ω⟩
        have hb_ge : ∀ N : ℕ, s ≤ b_step N (idx N s) := by
          intro N
          have h2N_pos : (0 : ℝ) < (2 ^ N : ℝ) := pow_pos (by norm_num) N
          refine le_min hs.2 ?_
          rcases le_or_gt (2 ^ N) ⌊s / t * (2 ^ N : ℝ)⌋₊ with hge | hlt
          · dsimp only [idx]
            rw [min_eq_left hge]
            have h1 : (1 : ℝ) ≤ ((2 ^ N + 1 : ℕ) : ℝ) / (2 ^ N : ℝ) := by
              rw [one_le_div h2N_pos]; norm_cast; omega
            calc
              s ≤ t := hs.2
              _ = 1 * t := (one_mul t).symm
              _ ≤ ((2 ^ N + 1 : ℕ) : ℝ) / (2 ^ N : ℝ) * t :=
                  mul_le_mul_of_nonneg_right h1 ht.1.le
          · dsimp only [idx]
            rw [min_eq_right hlt.le]
            have hlt1 : s / t * (2 ^ N : ℝ) < (⌊s / t * (2 ^ N : ℝ)⌋₊ : ℝ) + 1 :=
              Nat.lt_floor_add_one _
            have h1 : s / t < ((⌊s / t * (2 ^ N : ℝ)⌋₊ + 1 : ℕ) : ℝ) / (2 ^ N : ℝ) := by
              rw [lt_div_iff₀ h2N_pos]; push_cast; linarith
            exact ((div_lt_iff₀ ht.1).mp h1).le
        have hb_le : ∀ N : ℕ, b_step N (idx N s) ≤ s + t / (2 ^ N : ℝ) := by
          intro N
          have h2N_pos : (0 : ℝ) < (2 ^ N : ℝ) := pow_pos (by norm_num) N
          refine (min_le_right _ _).trans ?_
          have hidx_le : (idx N s : ℝ) ≤ s / t * (2 ^ N : ℝ) :=
            (Nat.cast_le.mpr (min_le_right _ _)).trans
              (Nat.floor_le (mul_nonneg (div_nonneg hs.1.le ht.1.le) h2N_pos.le))
          have h1 : ((idx N s + 1 : ℕ) : ℝ) / (2 ^ N : ℝ) * t ≤
              (s / t * (2 ^ N : ℝ) + 1) / (2 ^ N : ℝ) * t := by
            push_cast
            gcongr
            exact ht.1.le
          have h2 : (s / t * (2 ^ N : ℝ) + 1) / (2 ^ N : ℝ) * t = s + t / (2 ^ N : ℝ) := by
            field_simp [ht.1.ne', h2N_pos.ne']
          linarith
        have hS₂_le_inf : S₂ s ω ≤ ⨅ N : ℕ, approx N (s, ω) := by
          refine le_ciInf fun N ↦ ?_
          exact (sSup_eulerIto_sub_sol_bounds (R := R) hcont hC R₀ hT hM (le_max_left 0 _)
            (max_le_max_left 0 (min_le_min_right T (hb_ge N)))
            (max_le hT.le (min_le_right (b_step N (idx N s)) T)) ω).2
        have hinf_le_S₂ : ⨅ N : ℕ, approx N (s, ω) ≤ S₂ s ω := by
          rcases eq_or_lt_of_le hs.2 with hst_eq | hst
          · have hb0 : b_step 0 (idx 0 s) = s := by
              rw [hst_eq]
              have heq : idx 0 t = 2 ^ 0 := by
                dsimp only [idx]
                rw [div_self ht.1.ne', one_mul]
                norm_num
              dsimp only [b_step]
              rw [heq]
              refine min_eq_left ?_
              have h1 : (1 : ℝ) ≤ ((2 ^ 0 + 1 : ℕ) : ℝ) / (2 ^ 0 : ℝ) := by norm_num
              norm_num at h1
              linarith [ht.1]
            exact (ciInf_le ⟨0, by rintro _ ⟨N, rfl⟩; exact (sSup_eulerIto_sub_sol_bounds
              (R := R) hcont hC R₀ hT hM (le_max_left 0 _)
              (max_le hT.le (min_le_right _ T)) le_rfl ω).1⟩ 0).trans (by dsimp [approx]; rw [hb0])
          · refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
            obtain ⟨η, hη, hrc⟩ := Metric.continuousWithinAt_iff.mp
              (hS₂_rc ω s ⟨hs.1, hst.trans_le ht.2⟩) ε' hε'
            obtain ⟨N, hN⟩ :=
              exists_pow_lt_of_lt_one (div_pos hη ht.1) (by norm_num : (1 / 2 : ℝ) < 1)
            have hstep_lt : t / (2 ^ N : ℝ) < η := by
              have h1 := (lt_div_iff₀ ht.1).mp hN
              rw [one_div, inv_pow] at h1
              rwa [div_eq_inv_mul]
            have hdist : dist (b_step N (idx N s)) s < η := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hb_ge N))]
              linarith [hb_le N]
            have hclose := hrc (hb_ge N) hdist
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
              ((sSup_eulerIto_sub_sol_bounds (R := R) hcont hC R₀ hT hM (le_max_left 0 _)
                (max_le_max_left 0 (min_le_min_right T (hb_ge N)))
                (max_le hT.le (min_le_right (b_step N (idx N s)) T)) ω).2))] at hclose
            have hbdd_inf : BddBelow (Set.range fun N ↦ approx N (s, ω)) :=
              ⟨0, by rintro _ ⟨k, rfl⟩; exact (sSup_eulerIto_sub_sol_bounds
                (R := R) hcont hC R₀ hT hM (le_max_left 0 _)
                (max_le hT.le (min_le_right _ T)) le_rfl ω).1⟩
            exact (ciInf_le hbdd_inf N).trans (by dsimp [approx]; linarith)
        exact le_antisymm hS₂_le_inf hinf_le_S₂
      have heq_fn : (fun s_ω : Set.Ioc (0 : ℝ) t × Ω ↦ S₂ s_ω.1.1 s_ω.2) =
          fun s_ω : Set.Ioc (0 : ℝ) t × Ω ↦ ⨅ N : ℕ, approx N (s_ω.1.1, s_ω.2) :=
        funext hlim
      rw [heq_fn]
      exact Measurable.iInf fun N ↦
        (happrox_meas N).comp (measurable_subtype_coe.prodMap measurable_id)
    let μI : Measure (Set.Ioc (0 : ℝ) t) :=
      Measure.comap Subtype.val MeasureTheory.volume
    have hfin_Ioc : IsFiniteMeasure μI := by
      refine ⟨?_⟩
      dsimp only [μI]
      rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioc).comap_apply]
      simp only [Set.image_univ, Subtype.range_coe_subtype]
      exact measure_Ioc_lt_top
    have hS₂_prod_int : Integrable (fun s_ω : Set.Ioc (0 : ℝ) t × Ω ↦ S₂ s_ω.1.1 s_ω.2)
        (μI.prod P) := by
      have hdom : Integrable (fun s_ω : Set.Ioc (0 : ℝ) t × Ω ↦ S₂ T s_ω.2) (μI.prod P) :=
        (hint_S₂ T).comp_snd μI
      refine hdom.mono' hS₂_prod_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun s_ω ↦ ?_)
      have hb := sSup_eulerIto_sub_sol_bounds (R := R) hcont hC R₀ hT hM (le_max_left 0 _)
        (max_le hT.le (min_le_right s_ω.1.1 T)) le_rfl s_ω.2
      rw [Real.norm_of_nonneg hb.1]
      dsimp only [S₂]
      rw [min_self, max_eq_right hT.le]
      exact hb.2
    have h_swap_S₂ : (∫ ω, (∫ s in Set.Ioc (0 : ℝ) t, S₂ s ω) ∂P) =
        ∫ s in Set.Ioc (0 : ℝ) t, h s := by
      have h1 : (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ) t, S₂ s ω) =
          fun ω ↦ ∫ s : Set.Ioc (0 : ℝ) t, S₂ s.1 ω ∂μI :=
        funext fun ω ↦ (integral_subtype_comap (s := Set.Ioc (0 : ℝ) t)
          (μ := MeasureTheory.volume) measurableSet_Ioc (fun s ↦ S₂ s ω)).symm
      have h2 : ∫ s in Set.Ioc (0 : ℝ) t, h s =
          ∫ s : Set.Ioc (0 : ℝ) t, h s.1 ∂μI :=
        (integral_subtype_comap (s := Set.Ioc (0 : ℝ) t)
          (μ := MeasureTheory.volume) measurableSet_Ioc h).symm
      rw [h1, h2]
      exact (MeasureTheory.integral_integral_swap hS₂_prod_int).symm
    have h_int_S₂_s_int : Integrable (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ) t, S₂ s ω) P := by
      have heq : (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ) t, S₂ s ω) =
          fun ω ↦ ∫ s : Set.Ioc (0 : ℝ) t, S₂ s.1 ω ∂μI :=
        funext fun ω ↦ (integral_subtype_comap (s := Set.Ioc (0 : ℝ) t)
          (μ := MeasureTheory.volume) measurableSet_Ioc (fun s ↦ S₂ s ω)).symm
      rw [heq]
      exact hS₂_prod_int.integral_prod_right
    have h_doob_int : Integrable (fun ω ↦ ∑ p : Fin n, ∑ q : Fin n, ∑ j : Fin d,
        (sSup ((fun v ↦ |(hW.coord_isFilteredPreBrownianReal j).itoIntegral
          (Hδ j p q - HR j p q) v ω|) '' Set.Icc 0 t_nn)) ^ 2) P :=
      integrable_finset_sum_idx _ fun p _ ↦ integrable_finset_sum_idx _ fun q _ ↦
        integrable_finset_sum_idx _ fun j _ ↦
          ((hW.coord_isFilteredPreBrownianReal j).memLp_sSup_abs_itoIntegral
            (Filter.Eventually.of_forall (hcont j))
            (brownianIntegrable_sub_local (hHδ_bi j p q) (hR.ito_integrable j p q))
            t_nn).integrable_sq
    let f1 (ω : Ω) : ℝ := 4 * T ^ 2 * (L + C) ^ 2 * S₁ ω
    let f2 (ω : Ω) : ℝ := 4 * T * (L + C) ^ 2 * ∫ s in Set.Ioc (0 : ℝ) t, S₂ s ω
    let f3 (ω : Ω) : ℝ := 2 * (d : ℝ) * ∑ p : Fin n, ∑ q : Fin n, ∑ j : Fin d,
      (sSup ((fun v ↦ |(hW.coord_isFilteredPreBrownianReal j).itoIntegral
        (Hδ j p q - HR j p q) v ω|) '' Set.Icc 0 t_nn)) ^ 2
    have h_t1_int : Integrable f1 P :=
      (hlem1 hM).1.const_mul (4 * T ^ 2 * (L + C) ^ 2)
    have h_t2_int : Integrable f2 P :=
      h_int_S₂_s_int.const_mul (4 * T * (L + C) ^ 2)
    have h_t3_int : Integrable f3 P :=
      h_doob_int.const_mul (2 * (d : ℝ))
    have h_rhs_pt_int : Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω) P := by
      convert (h_t1_int.add h_t2_int).add h_t3_int
    calc
      h t ≤ ∫ ω, (f1 ω + f2 ω + f3 ω) ∂P :=
            integral_mono_ae (hint_S₂ t) h_rhs_pt_int
              (hpt_bound.mono fun _ h ↦ by dsimp only [f1, f2, f3]; exact h)
      _ = 4 * T ^ 2 * (L + C) ^ 2 * ∫ ω, S₁ ω ∂P +
            4 * T * (L + C) ^ 2 * (∫ ω, (∫ s in Set.Ioc (0 : ℝ) t, S₂ s ω) ∂P) +
            2 * (d : ℝ) * ∑ p : Fin n, ∑ q : Fin n, ∑ j : Fin d,
              ∫ ω, (sSup ((fun v ↦ |(hW.coord_isFilteredPreBrownianReal j).itoIntegral
                (Hδ j p q - HR j p q) v ω|) '' Set.Icc 0 t_nn)) ^ 2 ∂P := by
            have h_eq1 : ∫ ω, (f1 ω + f2 ω + f3 ω) ∂P =
                (∫ ω, (f1 ω + f2 ω) ∂P) + ∫ ω, f3 ω ∂P := by
              convert integral_add (h_t1_int.add h_t2_int) h_t3_int
            have h_eq2 : ∫ ω, (f1 ω + f2 ω) ∂P =
                (∫ ω, f1 ω ∂P) + ∫ ω, f2 ω ∂P := by
              convert integral_add h_t1_int h_t2_int
            rw [h_eq1, h_eq2]
            dsimp only [f1, f2, f3]
            rw [integral_const_mul, integral_const_mul, integral_const_mul,
                integral_finset_sum_idx _ fun p _ ↦ integrable_finset_sum_idx _ fun q _ ↦
                  integrable_finset_sum_idx _ fun j _ ↦
                    ((hW.coord_isFilteredPreBrownianReal j).memLp_sSup_abs_itoIntegral
                      (Filter.Eventually.of_forall (hcont j))
                      (brownianIntegrable_sub_local (hHδ_bi j p q) (hR.ito_integrable j p q))
                      t_nn).integrable_sq]
            congr 1; congr 1
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [integral_finset_sum_idx _ fun q _ ↦ integrable_finset_sum_idx _ fun j _ ↦
              ((hW.coord_isFilteredPreBrownianReal j).memLp_sSup_abs_itoIntegral
                (Filter.Eventually.of_forall (hcont j))
                (brownianIntegrable_sub_local (hHδ_bi j p q) (hR.ito_integrable j p q))
                t_nn).integrable_sq]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            exact integral_finset_sum_idx _ fun j _ ↦
              ((hW.coord_isFilteredPreBrownianReal j).memLp_sSup_abs_itoIntegral
                (Filter.Eventually.of_forall (hcont j))
                (brownianIntegrable_sub_local (hHδ_bi j p q) (hR.ito_integrable j p q))
                t_nn).integrable_sq
      _ ≤ (4 * T ^ 2 * (L + C) ^ 2 * ∫ ω, S₁ ω ∂P +
            4 * T * (L + C) ^ 2 * ∫ s in Set.Ioc 0 t, h s) +
            2 * (d : ℝ) * (8 * (d : ℝ) * (L + C) ^ 2 *
              (T * ∫ ω, S₁ ω ∂P + ∫ s in Set.Ioc 0 t, h s)) := by
            rw [h_swap_S₂]
            exact add_le_add le_rfl
              (mul_le_mul_of_nonneg_left hdoob_sum
                (mul_nonneg zero_le_two (Nat.cast_nonneg d)))
      _ = (4 * T ^ 2 + 16 * (d : ℝ) ^ 2 * T) * (L + C) ^ 2 * ∫ ω, S₁ ω ∂P +
            K_gron * ∫ s in Set.Ioc 0 t, h s := by
            dsimp only [K_gron]; ring
      _ ≤ C₀_factor * δ ^ (1 - ε) + K_gron * ∫ r in Set.Ioo 0 t, h r := by
            rw [← integral_Ioc_eq_integral_Ioo]
            have hS₁_bound := (hlem1 hM).2
            have hfac_nn : 0 ≤ (4 * T ^ 2 + 16 * (d : ℝ) ^ 2 * T) * (L + C) ^ 2 := by positivity
            have h1 := mul_le_mul_of_nonneg_left hS₁_bound hfac_nn
            dsimp only [C₀_factor]
            linarith
  have hT_bound := gronwall_linear_Ioc (by positivity) hK_nn
    hh_mono.measurable.aestronglyMeasurable hh_nn hh_bdd hineq_gron T ⟨hT, le_rfl⟩
  rw [hh_T] at hT_bound
  dsimp only [C_lem2, δ] at hT_bound ⊢
  linarith

/-- **Lemma 2** (`main_new.tex`, `lines 262–268`): under `Assumptions 1 and 2`
(`IsFrobeniusLipschitzCoeff` and `IsFrobeniusBoundedCoeff`), for every $\epsilon \in (0, 1)$,
there exists an explicit constant $C_{\mathrm{lem2}} \ge 0$ independent of $M \ge 1$ such that
the Euler–Itô grid process $R_\delta(t)$ and the strong solution $R(t)$ of `Eq. (2)` satisfy
$$\mathbb{E}\left[\sup_{0 \le t \le T} \|R_\delta(t) - R(t)\|_F^2\right]
  \le C_{\mathrm{lem2}}\, \delta^{1 - \epsilon}.$$ -/
theorem lemma2_eulerIto_sub_sol_bound_of_solution {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    ∃ C_lem2 : ℝ, 0 ≤ C_lem2 ∧ ∀ {M : ℕ}, 1 ≤ M →
      Integrable (fun ω ↦ sSup ((fun t ↦
        ‖eulerItoGridProcess BoI B R₀ T M W t ω -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)) P ∧
      ∫ ω, sSup ((fun t ↦
        ‖eulerItoGridProcess BoI B R₀ T M W t ω -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) ∂P ≤
        C_lem2 * (taspStepSize T M) ^ (1 - ε) := by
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
  have hSkew' : IsSkewTangentCoeff BoI' B' :=
    isSkewTangentCoeff_of_eq_on_SO hBoI_eq hB_eq hSkew
  have hLip' : IsFrobeniusLipschitzCoeff BoI' B' L :=
    isFrobeniusLipschitzCoeff_of_eq_on_SO hBoI_eq hB_eq hLip
  have hC' : IsFrobeniusBoundedCoeff BoI' B' C :=
    isFrobeniusBoundedCoeff_of_eq_on_SO hBoI_eq hB_eq hC
  have hR' : IsSOItoSDESolution ℱ W P BoI' B' R₀ R :=
    hR.ofEqOnSO hBoI_eq hB_eq
  obtain ⟨C_lem2, hC_lem2_nn, hbound⟩ := lemma2_eulerIto_sub_sol_bound_of_solution_measurable
    hW hcont hBoI'_meas hB'_meas hSkew' hLip' hC' R₀ hR' hT hε0 hε1
  refine ⟨C_lem2, hC_lem2_nn, fun {M} hM ↦ ?_⟩
  have hM_bound := hbound hM
  have heuler : ∀ t ω, eulerItoGridProcess BoI' B' R₀ T M W t ω =
      eulerItoGridProcess BoI B R₀ T M W t ω :=
    eulerItoGridProcess_eq_of_eq_on_SO hBoI_eq hB_eq R₀ T M W
  simp_rw [heuler] at hM_bound
  exact hM_bound

end Papers.arxiv_2504_12650

