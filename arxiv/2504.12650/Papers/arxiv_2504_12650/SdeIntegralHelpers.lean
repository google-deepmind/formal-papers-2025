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

public import Papers.arxiv_2504_12650.ConvergenceHelpers

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal

/-!
# SDE Integral Identities and Doob–Itô Difference Bounds

This module provides pathwise and $L^2$ bounds connecting the strong solution $R(t)$ of
`Eq. (2)` (`IsSOItoSDESolution`) and the S-TaSP trajectory $\hat{R}(t)$:
* `Papers.arxiv_2504_12650.bddAbove_taspTraj_sub_eulerIto_sq` and
  `Papers.arxiv_2504_12650.measurable_sSup_taspTraj_sub_sol`: pathwise upper bounds and
  measurability for $\sup_{0 \le t \le T} \|\hat{R}(t) - R(t)\|_F^2$.
* `Papers.arxiv_2504_12650.sde_integral_eq_ae_all`: simultaneous a.s. integral identity for $R(t)$
  across all $t \in [0, T]$ and all matrix entries $(p, q)$.
* `Papers.arxiv_2504_12650.doob_ito_diff_integral_bound`: Doob $L^2$ maximal inequality and Itô
  isometry bound for the stochastic integral difference between $R_\delta(t)$ and $R(t)$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_12650

section SdeIntegralHelpers

lemma measurable_taspIterate_omega {n d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hBoI_meas : Measurable BoI) (hB_meas : ∀ j : Fin d, Measurable (B j))
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {T : ℝ} (hT : 0 ≤ T) (M k : ℕ) :
    Measurable (fun ω ↦ (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) :=
  (measurable_taspIterate_grid hW hBoI_meas hB_meas R₀ hT M k).mono
    ((taspGridFiltration ℱ T M hT).le k) le_rfl

lemma measurable_matrix_entry_local {n : ℕ} (i j : Fin n) :
    Measurable (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

lemma measurable_matrix_sub_local {n : ℕ} :
    Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 - p.2) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    ((measurable_matrix_entry_local i j).comp measurable_fst).sub
      ((measurable_matrix_entry_local i j).comp measurable_snd)

lemma measurable_frobenius_norm_sq_local {n : ℕ} {α : Type*} {mα : MeasurableSpace α}
    {f : α → Matrix (Fin n) (Fin n) ℝ} (hf : Measurable f) :
    Measurable (fun a ↦ ‖f a‖ ^ 2) := by
  have heq : (fun a ↦ ‖f a‖ ^ 2) = fun a ↦ ∑ p : Fin n, ∑ q : Fin n, (f a p q) ^ 2 :=
    funext fun a ↦ frobenius_norm_sq_eq_sum_entries (f a)
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun p _ ↦
    Finset.measurable_sum Finset.univ fun q _ ↦
      ((measurable_matrix_entry_local p q).comp hf).pow_const 2

lemma continuous_matrix_mul_entry {n : ℕ} (p q : Fin n) :
    Continuous (fun P : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      (P.1 * P.2) p q) := by
  simp only [Matrix.mul_apply]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert l s hl ih =>
    simp_rw [Finset.sum_insert hl]
    have h1 : Continuous (fun P : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
        P.1 p l) :=
      (continuous_apply l).comp ((continuous_apply p).comp continuous_fst)
    have h2 : Continuous (fun P : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
        P.2 l q) :=
      (continuous_apply q).comp ((continuous_apply l).comp continuous_snd)
    exact (h1.mul h2).add ih

private lemma continuousOn_finset_sum_local {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {S : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

lemma brownianIntegrable_sub_local {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H K : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K) :
    BrownianIntegrable ℱ P (H - K) := by
  have heq : (fun t ω ↦ H t ω + (-1 : ℝ) * K t ω) = H - K := by
    ext t ω; simp [sub_eq_add_neg]
  exact heq ▸ hH.add (hK.const_mul (-1))

/-- Pathwise boundedness above of `{‖R̂(u, ω) - R_δ(u, ω)‖_F^2 : u ∈ [0, T]}` for every `ω`. -/
theorem bddAbove_taspTraj_sub_eulerIto_sq {n d : ℕ} {Ω : Type*}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {C : ℝ} (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 1 ≤ M) (ω : Ω) :
    BddAbove ((fun u ↦
      ‖(taspTraj BoI B R₀ T M W u ω : Matrix (Fin n) (Fin n) ℝ) -
        eulerItoGridProcess BoI B R₀ T M W u ω‖ ^ 2) '' Set.Icc 0 T) := by
  let Rconst : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ := fun _ _ ↦ R₀
  refine ⟨2 * (2 * Real.sqrt n) ^ 2 +
    2 * (2 * (2 * Real.sqrt n + ((M : ℝ) + 1) * taspStepSize T M * (Real.sqrt n * C)) ^ 2 +
      2 * ((2 * ((M : ℝ) + 1) * Real.sqrt n * C) ^ 2 * (d : ℝ)) *
        ∑ j : Fin d, (incrementRunningMaxAbs (W j) 0 (Real.toNNReal T) ω) ^ 2), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have h1 := frobenius_norm_sq_eulerIto_sub_sol_le hcont hC R₀ Rconst hT hM hu.1 hu.2 ω
  dsimp only at h1
  have htr : ‖(taspTraj BoI B R₀ T M W u ω : Matrix (Fin n) (Fin n) ℝ) -
      eulerItoGridProcess BoI B R₀ T M W u ω‖ ≤
      ‖(taspTraj BoI B R₀ T M W u ω : Matrix (Fin n) (Fin n) ℝ) -
        (R₀ : Matrix (Fin n) (Fin n) ℝ)‖ +
      ‖eulerItoGridProcess BoI B R₀ T M W u ω -
        (R₀ : Matrix (Fin n) (Fin n) ℝ)‖ := by
    simpa using norm_sub_le
      ((taspTraj BoI B R₀ T M W u ω : Matrix (Fin n) (Fin n) ℝ) -
        (R₀ : Matrix (Fin n) (Fin n) ℝ))
      (eulerItoGridProcess BoI B R₀ T M W u ω -
        (R₀ : Matrix (Fin n) (Fin n) ℝ))
  have hR_le : ‖(taspTraj BoI B R₀ T M W u ω : Matrix (Fin n) (Fin n) ℝ) -
      (R₀ : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 2 * Real.sqrt n := by
    have h2 := norm_sub_le (taspTraj BoI B R₀ T M W u ω : Matrix (Fin n) (Fin n) ℝ)
      (R₀ : Matrix (Fin n) (Fin n) ℝ)
    rw [frobenius_norm_specialOrthogonalGroup, frobenius_norm_specialOrthogonalGroup] at h2
    linarith
  have hsq : ‖(taspTraj BoI B R₀ T M W u ω : Matrix (Fin n) (Fin n) ℝ) -
      eulerItoGridProcess BoI B R₀ T M W u ω‖ ^ 2 ≤
      2 * ‖(taspTraj BoI B R₀ T M W u ω : Matrix (Fin n) (Fin n) ℝ) -
        (R₀ : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 +
      2 * ‖eulerItoGridProcess BoI B R₀ T M W u ω -
        (R₀ : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) htr 2
    nlinarith [sq_nonneg (‖(taspTraj BoI B R₀ T M W u ω : Matrix (Fin n) (Fin n) ℝ) -
        (R₀ : Matrix (Fin n) (Fin n) ℝ)‖ -
      ‖eulerItoGridProcess BoI B R₀ T M W u ω -
        (R₀ : Matrix (Fin n) (Fin n) ℝ)‖)]
  have hR_sq : ‖(taspTraj BoI B R₀ T M W u ω : Matrix (Fin n) (Fin n) ℝ) -
      (R₀ : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ≤ (2 * Real.sqrt n) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hR_le 2
  nlinarith

/-- Measurability of the pathwise supremum `ω ↦ sSup_{t ∈ [0, T]} ‖R̂(t, ω) - R(t, ω)‖_F^2`. -/
theorem measurable_sSup_taspTraj_sub_sol {n d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω}
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hR_meas : ∀ u : ℝ≥0, Measurable (fun ω ↦ (R u ω : Matrix (Fin n) (Fin n) ℝ)))
    (hR_cont : ∀ ω : Ω, Continuous (fun u : ℝ≥0 ↦ (R u ω : Matrix (Fin n) (Fin n) ℝ)))
    {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 1 ≤ M)
    (W : Fin d → ℝ≥0 → Ω → ℝ)
    (hRk_meas : ∀ k, Measurable (fun ω ↦
      (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ))) :
    Measurable (fun ω ↦ sSup ((fun u ↦
      ‖(taspTraj BoI B R₀ T M W u ω : Matrix (Fin n) (Fin n) ℝ) -
        (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)) := by
  let δ := taspStepSize T M
  have hδ_pos : 0 < δ := taspStepSize_pos hT hM
  let q_pt (k m : ℕ) : ℝ :=
    (k : ℝ) * δ +
      ((min (m.unpair.1) (max 1 m.unpair.2) : ℕ) : ℝ) / ((max 1 m.unpair.2 : ℕ) : ℝ) * δ
  have hq_mem : ∀ (k m : ℕ), q_pt k m ∈ Set.Icc ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ) := by
    intro k m
    dsimp only [q_pt]
    have hden : (0 : ℝ) < ((max 1 m.unpair.2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnum_le : ((min (m.unpair.1) (max 1 m.unpair.2) : ℕ) : ℝ) ≤
        ((max 1 m.unpair.2 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.min_le_right _ _)
    have hfrac_nn : 0 ≤ ((min (m.unpair.1) (max 1 m.unpair.2) : ℕ) : ℝ) /
        ((max 1 m.unpair.2 : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) hden.le
    have hfrac_le : ((min (m.unpair.1) (max 1 m.unpair.2) : ℕ) : ℝ) /
        ((max 1 m.unpair.2 : ℕ) : ℝ) ≤ 1 := (div_le_one hden).mpr hnum_le
    have hstep : ((k + 1 : ℕ) : ℝ) * δ = (k : ℝ) * δ + δ := by push_cast; ring
    rw [hstep]
    exact ⟨by nlinarith, by nlinarith⟩
  have hne_range : (Finset.range M).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have htraj_T : ∀ ω, taspTraj BoI B R₀ T M W T ω = taspIterate BoI B R₀ T M W M ω := by
    intro ω
    rw [taspTraj_def, taspGridIndex_self hT M]
  have hsup_eq : ∀ ω, sSup ((fun u ↦
      ‖(taspTraj BoI B R₀ T M W u ω : Matrix (Fin n) (Fin n) ℝ) -
        (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) =
      max (Finset.sup' (Finset.range M) hne_range fun k ↦ ⨆ m : ℕ,
        ‖(taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal (q_pt k m)) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2)
        (‖(taspIterate BoI B R₀ T M W M ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal T) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) := by
    intro ω
    have hbdd_all : BddAbove ((fun u ↦
        ‖(taspTraj BoI B R₀ T M W u ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) := by
      refine ⟨(2 * Real.sqrt n) ^ 2, ?_⟩
      rintro _ ⟨u, _, rfl⟩
      have h1 := norm_sub_le (taspTraj BoI B R₀ T M W u ω : Matrix (Fin n) (Fin n) ℝ)
        (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)
      rw [frobenius_norm_specialOrthogonalGroup, frobenius_norm_specialOrthogonalGroup] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    have hcont_k : ∀ k : ℕ, Continuous (fun u : ℝ ↦
        ‖(taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) := fun k ↦
      (continuous_const.sub ((hR_cont ω).comp continuous_real_toNNReal)).norm.pow 2
    have hbdd_q : ∀ k : ℕ, BddAbove (Set.range fun m : ℕ ↦
        ‖(taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal (q_pt k m)) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) := fun k ↦ by
      refine ⟨(2 * Real.sqrt n) ^ 2, ?_⟩
      rintro _ ⟨m, rfl⟩
      have h1 := norm_sub_le (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
        (R (Real.toNNReal (q_pt k m)) ω : Matrix (Fin n) (Fin n) ℝ)
      rw [frobenius_norm_specialOrthogonalGroup, frobenius_norm_specialOrthogonalGroup] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, 0, ⟨le_rfl, hT.le⟩, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      rcases eq_or_lt_of_le hu.2 with hu_eq | hu_lt
      · dsimp only
        rw [hu_eq, htraj_T ω]
        exact le_max_right _ _
      · dsimp only
        refine le_trans ?_ (le_max_left _ _)
        let k := taspGridIndex T M u
        have hmem_u := taspGridIndex_mem_Icc hT hM hu.1 hu.2
        have hk_lt : k < M := by
          refine lt_of_le_of_ne hmem_u.1 fun heq ↦ ?_
          have h1 : (k : ℝ) * δ ≤ u := hmem_u.2.1
          rw [heq, mul_taspStepSize_self T hM] at h1
          exact not_le_of_gt hu_lt h1
        have hu_lo : (k : ℝ) * δ ≤ u := hmem_u.2.1
        have hu_hi : u < ((k + 1 : ℕ) : ℝ) * δ := by
          refine lt_of_le_of_ne hmem_u.2.2 fun heq ↦ ?_
          rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk_lt) with hk1_lt | hk1_eq
          · have hstep : ((k + 1 : ℕ) : ℝ) * δ < (((k + 1) + 1 : ℕ) : ℝ) * δ := by
              push_cast; linarith
            have hidx : k = k + 1 := taspGridIndex_eq_of_mem_Ico hT hk1_lt heq.ge (heq ▸ hstep)
            omega
          · have hk1_eq' : k + 1 = M := hk1_eq
            have hT_eq : u = T := by
              rw [heq, hk1_eq', mul_taspStepSize_self T hM]
            linarith
        rw [taspTraj_eq_of_mem_Ico BoI B R₀ hT hk_lt W hu_lo hu_hi ω]
        refine le_trans ?_ (Finset.le_sup' (f := fun l ↦ ⨆ m : ℕ,
          ‖(taspIterate BoI B R₀ T M W l ω : Matrix (Fin n) (Fin n) ℝ) -
            (R (Real.toNNReal (q_pt l m)) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2)
          (Finset.mem_range.mpr hk_lt))
        refine le_of_forall_pos_lt_add fun η hη ↦ ?_
        obtain ⟨r, hr, hclose⟩ := Metric.continuous_iff.mp (hcont_k k) u η hη
        obtain ⟨N, hN⟩ := exists_nat_gt (δ / r)
        let N' := max 1 N
        have hN'_pos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr (by omega)
        let a := Nat.floor ((u - (k : ℝ) * δ) / δ * (N' : ℝ))
        let m := Nat.pair a N'
        have ha_le_N' : a ≤ N' := by
          refine Nat.floor_le_of_le ?_
          have hfrac : (u - (k : ℝ) * δ) / δ ≤ 1 := (div_le_one hδ_pos).mpr (by
            have hstep : ((k + 1 : ℕ) : ℝ) * δ = (k : ℝ) * δ + δ := by push_cast; ring
            linarith)
          nlinarith
        have hq_eq : q_pt k m = (k : ℝ) * δ + (a : ℝ) / (N' : ℝ) * δ := by
          have hmax1 : max 1 N' = N' := max_eq_right (le_max_left 1 N)
          simp only [q_pt, m, Nat.unpair_pair, hmax1, Nat.min_eq_left ha_le_N']
        have hdist : dist (q_pt k m) u < r := by
          rw [Real.dist_eq, hq_eq]
          have hfl_lo : (a : ℝ) ≤ (u - (k : ℝ) * δ) / δ * (N' : ℝ) :=
            Nat.floor_le (mul_nonneg (div_nonneg (sub_nonneg.mpr hu_lo) hδ_pos.le) hN'_pos.le)
          have hfl_hi : (u - (k : ℝ) * δ) / δ * (N' : ℝ) < (a : ℝ) + 1 := Nat.lt_floor_add_one _
          have hlo : (k : ℝ) * δ + (a : ℝ) / (N' : ℝ) * δ ≤ u := by
            have h1 : (a : ℝ) / (N' : ℝ) ≤ (u - (k : ℝ) * δ) / δ := (div_le_iff₀ hN'_pos).mpr hfl_lo
            have h2 := (le_div_iff₀ hδ_pos).mp h1
            linarith
          have hhi : u < (k : ℝ) * δ + (a : ℝ) / (N' : ℝ) * δ + δ / (N' : ℝ) := by
            have h1 : (u - (k : ℝ) * δ) / δ < ((a : ℝ) + 1) / (N' : ℝ) :=
              (lt_div_iff₀ hN'_pos).mpr hfl_hi
            have h2 := (div_lt_iff₀ hδ_pos).mp h1
            have h3 : (((a : ℝ) + 1) / (N' : ℝ)) * δ = (a : ℝ) / (N' : ℝ) * δ + δ / (N' : ℝ) := by
              ring
            linarith
          rw [abs_of_nonpos (by linarith)]
          have hδN : δ / (N' : ℝ) < r := by
            rw [div_lt_iff₀ hN'_pos]
            have hN_le : (N : ℝ) ≤ (N' : ℝ) := Nat.cast_le.mpr (le_max_right 1 N)
            have h1 := (div_lt_iff₀ hr).mp hN
            nlinarith
          linarith
        have hval := abs_lt.mp (hclose (q_pt k m) hdist)
        have hle_sup := le_ciSup (hbdd_q k) m
        linarith
    · refine max_le ?_ ?_
      · refine Finset.sup'_le _ _ fun k hk ↦ ciSup_le fun m ↦ ?_
        have hk_lt : k < M := Finset.mem_range.mp hk
        have hqm := hq_mem k m
        have hk1_le_T : ((k + 1 : ℕ) : ℝ) * δ ≤ T := by
          rw [← mul_taspStepSize_self T hM]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hk_lt)) hδ_pos.le
        have hqm_mem_T : q_pt k m ∈ Set.Icc 0 T :=
          ⟨(mul_nonneg (Nat.cast_nonneg k) hδ_pos.le).trans hqm.1, hqm.2.trans hk1_le_T⟩
        rcases eq_or_lt_of_le hqm.2 with _ | hqm_lt
        · refine le_of_forall_pos_lt_add fun η hη ↦ ?_
          obtain ⟨r, hr, hclose⟩ := Metric.continuous_iff.mp (hcont_k k) (q_pt k m) η hη
          let v := max ((k : ℝ) * δ) (q_pt k m - r / 2)
          have hv_lo : (k : ℝ) * δ ≤ v := le_max_left _ _
          have hv_hi : v < ((k + 1 : ℕ) : ℝ) * δ := by
            have hstep : ((k + 1 : ℕ) : ℝ) * δ = (k : ℝ) * δ + δ := by push_cast; ring
            exact max_lt (by linarith) (by linarith [hqm.2])
          have hv_mem_T : v ∈ Set.Icc 0 T :=
            ⟨(mul_nonneg (Nat.cast_nonneg k) hδ_pos.le).trans hv_lo, hv_hi.le.trans hk1_le_T⟩
          have hv_dist : dist v (q_pt k m) < r := by
            rw [Real.dist_eq, abs_of_nonpos (by
              have : v ≤ q_pt k m := max_le hqm.1 (by linarith)
              linarith)]
            have : q_pt k m - r / 2 ≤ v := le_max_right _ _
            linarith
          have hval := abs_lt.mp (hclose v hv_dist)
          have htr_v : taspTraj BoI B R₀ T M W v ω = taspIterate BoI B R₀ T M W k ω :=
            taspTraj_eq_of_mem_Ico BoI B R₀ hT hk_lt W hv_lo hv_hi ω
          have hle_T := le_csSup hbdd_all ⟨v, hv_mem_T, rfl⟩
          dsimp only at hle_T
          rw [htr_v] at hle_T
          linarith
        · have htr_q : taspTraj BoI B R₀ T M W (q_pt k m) ω = taspIterate BoI B R₀ T M W k ω :=
            taspTraj_eq_of_mem_Ico BoI B R₀ hT hk_lt W hqm.1 hqm_lt ω
          have hle_T := le_csSup hbdd_all ⟨q_pt k m, hqm_mem_T, rfl⟩
          dsimp only at hle_T
          rwa [htr_q] at hle_T
      · rw [← htraj_T ω]
        exact le_csSup hbdd_all ⟨T, ⟨hT.le, le_rfl⟩, rfl⟩
  rw [funext hsup_eq]
  have hsup_fn : (fun ω ↦ Finset.sup' (Finset.range M) hne_range fun k ↦ ⨆ m : ℕ,
      ‖(taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) -
        (R (Real.toNNReal (q_pt k m)) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) =
      Finset.sup' (Finset.range M) hne_range fun k (ω : Ω) ↦ ⨆ m : ℕ,
        ‖(taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal (q_pt k m)) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 := by
    ext ω; simp only [Finset.sup'_apply]
  refine Measurable.max ?_ ?_
  · rw [hsup_fn]
    refine Finset.measurable_sup' hne_range fun k _ ↦ Measurable.iSup fun m ↦ ?_
    exact measurable_frobenius_norm_sq_local
      (measurable_matrix_sub_local.comp ((hRk_meas k).prodMk (hR_meas (Real.toNNReal (q_pt k m)))))
  · exact measurable_frobenius_norm_sq_local
      (measurable_matrix_sub_local.comp ((hRk_meas M).prodMk (hR_meas (Real.toNNReal T))))

/-- Measurability of the pathwise supremum
`ω ↦ sSup_{t ∈ [0, T]} ‖taspTrajAlg1 ... t ω - R(t, ω)‖_F^2`. -/
theorem measurable_sSup_taspTrajAlg1_sub_sol {n d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω}
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hR_meas : ∀ u : ℝ≥0, Measurable (fun ω ↦ (R u ω : Matrix (Fin n) (Fin n) ℝ)))
    (hR_cont : ∀ ω : Ω, Continuous (fun u : ℝ≥0 ↦ (R u ω : Matrix (Fin n) (Fin n) ℝ)))
    {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 1 ≤ M)
    (W : Fin d → ℝ≥0 → Ω → ℝ)
    (hRk_meas : ∀ k, Measurable (fun ω ↦
      (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ))) :
    Measurable (fun ω ↦ sSup ((fun u ↦
      ‖(taspTrajAlg1 BoI B R₀ T M W u ω : Matrix (Fin n) (Fin n) ℝ) -
        (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)) := by
  let δ := taspStepSize T M
  have hδ_pos : 0 < δ := taspStepSize_pos hT hM
  let q_pt (k m : ℕ) : ℝ :=
    (k : ℝ) * δ +
      ((min (m.unpair.1) (max 1 m.unpair.2) : ℕ) : ℝ) / ((max 1 m.unpair.2 : ℕ) : ℝ) * δ
  have hq_mem : ∀ (k m : ℕ), q_pt k m ∈ Set.Icc ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ) := by
    intro k m
    dsimp only [q_pt]
    have hden : (0 : ℝ) < ((max 1 m.unpair.2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnum_le : ((min (m.unpair.1) (max 1 m.unpair.2) : ℕ) : ℝ) ≤
        ((max 1 m.unpair.2 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.min_le_right _ _)
    have hfrac_nn : 0 ≤ ((min (m.unpair.1) (max 1 m.unpair.2) : ℕ) : ℝ) /
        ((max 1 m.unpair.2 : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) hden.le
    have hfrac_le : ((min (m.unpair.1) (max 1 m.unpair.2) : ℕ) : ℝ) /
        ((max 1 m.unpair.2 : ℕ) : ℝ) ≤ 1 := (div_le_one hden).mpr hnum_le
    have hstep : ((k + 1 : ℕ) : ℝ) * δ = (k : ℝ) * δ + δ := by push_cast; ring
    rw [hstep]
    exact ⟨by nlinarith, by nlinarith⟩
  have hne_range : (Finset.range M).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hsup_eq : ∀ ω, sSup ((fun u ↦
      ‖(taspTrajAlg1 BoI B R₀ T M W u ω : Matrix (Fin n) (Fin n) ℝ) -
        (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) =
      max (‖(R₀ : Matrix (Fin n) (Fin n) ℝ) - (R 0 ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2)
        (Finset.sup' (Finset.range M) hne_range fun k ↦ ⨆ m : ℕ,
          ‖(taspIterate BoI B R₀ T M W (k + 1) ω : Matrix (Fin n) (Fin n) ℝ) -
            (R (Real.toNNReal (q_pt k m)) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) := by
    intro ω
    have hbdd_all : BddAbove ((fun u ↦
        ‖(taspTrajAlg1 BoI B R₀ T M W u ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) := by
      refine ⟨(2 * Real.sqrt n) ^ 2, ?_⟩
      rintro _ ⟨u, _, rfl⟩
      have h1 := norm_sub_le (taspTrajAlg1 BoI B R₀ T M W u ω : Matrix (Fin n) (Fin n) ℝ)
        (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)
      rw [frobenius_norm_specialOrthogonalGroup, frobenius_norm_specialOrthogonalGroup] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    have hcont_k : ∀ k : ℕ, Continuous (fun u : ℝ ↦
        ‖(taspIterate BoI B R₀ T M W (k + 1) ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) := fun k ↦
      (continuous_const.sub ((hR_cont ω).comp continuous_real_toNNReal)).norm.pow 2
    have hbdd_q : ∀ k : ℕ, BddAbove (Set.range fun m : ℕ ↦
        ‖(taspIterate BoI B R₀ T M W (k + 1) ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal (q_pt k m)) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) := fun k ↦ by
      refine ⟨(2 * Real.sqrt n) ^ 2, ?_⟩
      rintro _ ⟨m, rfl⟩
      have h1 := norm_sub_le (taspIterate BoI B R₀ T M W (k + 1) ω : Matrix (Fin n) (Fin n) ℝ)
        (R (Real.toNNReal (q_pt k m)) ω : Matrix (Fin n) (Fin n) ℝ)
      rw [frobenius_norm_specialOrthogonalGroup, frobenius_norm_specialOrthogonalGroup] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, 0, ⟨le_rfl, hT.le⟩, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
      · dsimp only
        rw [taspTrajAlg1_zero, Real.toNNReal_zero]
        exact le_max_left _ _
      · dsimp only
        refine le_trans ?_ (le_max_right _ _)
        have hdiv_pos : 0 < u / δ := div_pos hu_pos hδ_pos
        have hdiv_le : u / δ ≤ (M : ℝ) := by
          rw [div_le_iff₀ hδ_pos, mul_taspStepSize_self T hM]; exact hu.2
        have hceil_pos : 1 ≤ ⌈u / δ⌉₊ := Nat.ceil_pos.mpr hdiv_pos
        have hceil_le : ⌈u / δ⌉₊ ≤ M := Nat.ceil_le.mpr hdiv_le
        let k := ⌈u / δ⌉₊ - 1
        have hk_lt : k < M := by omega
        have hk_succ : k + 1 = ⌈u / δ⌉₊ := by omega
        have hu_lo : (k : ℝ) * δ < u := by
          rw [← lt_div_iff₀ hδ_pos]
          have hlt := Nat.lt_ceil.mp (by omega : k < ⌈u / δ⌉₊)
          exact hlt
        have hu_hi : u ≤ ((k + 1 : ℕ) : ℝ) * δ := by
          rw [← div_le_iff₀ hδ_pos, hk_succ]
          exact Nat.le_ceil _
        rw [taspTrajAlg1_eq_of_mem_Ioc BoI B R₀ hT hk_lt W hu_lo hu_hi ω]
        refine le_trans ?_ (Finset.le_sup' (f := fun l ↦ ⨆ m : ℕ,
          ‖(taspIterate BoI B R₀ T M W (l + 1) ω : Matrix (Fin n) (Fin n) ℝ) -
            (R (Real.toNNReal (q_pt l m)) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2)
          (Finset.mem_range.mpr hk_lt))
        refine le_of_forall_pos_lt_add fun η hη ↦ ?_
        obtain ⟨r, hr, hclose⟩ := Metric.continuous_iff.mp (hcont_k k) u η hη
        obtain ⟨N, hN⟩ := exists_nat_gt (δ / r)
        let N' := max 1 N
        have hN'_pos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr (by omega)
        let a := Nat.floor ((u - (k : ℝ) * δ) / δ * (N' : ℝ))
        let m := Nat.pair a N'
        have ha_le_N' : a ≤ N' := by
          refine Nat.floor_le_of_le ?_
          have hfrac : (u - (k : ℝ) * δ) / δ ≤ 1 := (div_le_one hδ_pos).mpr (by
            have hstep : ((k + 1 : ℕ) : ℝ) * δ = (k : ℝ) * δ + δ := by push_cast; ring
            linarith)
          nlinarith
        have hq_eq : q_pt k m = (k : ℝ) * δ + (a : ℝ) / (N' : ℝ) * δ := by
          have hmax1 : max 1 N' = N' := max_eq_right (le_max_left 1 N)
          simp only [q_pt, m, Nat.unpair_pair, hmax1, Nat.min_eq_left ha_le_N']
        have hdist : dist (q_pt k m) u < r := by
          rw [Real.dist_eq, hq_eq]
          have hfl_lo : (a : ℝ) ≤ (u - (k : ℝ) * δ) / δ * (N' : ℝ) :=
            Nat.floor_le (mul_nonneg (div_nonneg (sub_nonneg.mpr hu_lo.le) hδ_pos.le) hN'_pos.le)
          have hfl_hi : (u - (k : ℝ) * δ) / δ * (N' : ℝ) < (a : ℝ) + 1 := Nat.lt_floor_add_one _
          have hlo : (k : ℝ) * δ + (a : ℝ) / (N' : ℝ) * δ ≤ u := by
            have h1 : (a : ℝ) / (N' : ℝ) ≤ (u - (k : ℝ) * δ) / δ := (div_le_iff₀ hN'_pos).mpr hfl_lo
            have h2 := (le_div_iff₀ hδ_pos).mp h1
            linarith
          have hhi : u < (k : ℝ) * δ + (a : ℝ) / (N' : ℝ) * δ + δ / (N' : ℝ) := by
            have h1 : (u - (k : ℝ) * δ) / δ < ((a : ℝ) + 1) / (N' : ℝ) :=
              (lt_div_iff₀ hN'_pos).mpr hfl_hi
            have h2 := (div_lt_iff₀ hδ_pos).mp h1
            have h3 : (((a : ℝ) + 1) / (N' : ℝ)) * δ = (a : ℝ) / (N' : ℝ) * δ + δ / (N' : ℝ) := by
              ring
            linarith
          rw [abs_of_nonpos (by linarith)]
          have hδN : δ / (N' : ℝ) < r := by
            rw [div_lt_iff₀ hN'_pos]
            have hN_le : (N : ℝ) ≤ (N' : ℝ) := Nat.cast_le.mpr (le_max_right 1 N)
            have h1 := (div_lt_iff₀ hr).mp hN
            nlinarith
          linarith
        have hval := abs_lt.mp (hclose (q_pt k m) hdist)
        have hle_sup := le_ciSup (hbdd_q k) m
        linarith
    · refine max_le ?_ ?_
      · have h0 := le_csSup hbdd_all ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩
        dsimp only at h0
        rwa [taspTrajAlg1_zero, Real.toNNReal_zero] at h0
      · refine Finset.sup'_le _ _ fun k hk ↦ ciSup_le fun m ↦ ?_
        have hk_lt : k < M := Finset.mem_range.mp hk
        have hqm := hq_mem k m
        have hk1_le_T : ((k + 1 : ℕ) : ℝ) * δ ≤ T := by
          rw [← mul_taspStepSize_self T hM]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hk_lt)) hδ_pos.le
        have hqm_mem_T : q_pt k m ∈ Set.Icc 0 T :=
          ⟨(mul_nonneg (Nat.cast_nonneg k) hδ_pos.le).trans hqm.1, hqm.2.trans hk1_le_T⟩
        rcases eq_or_lt_of_le hqm.1 with hqm_eq | hqm_gt
        · refine le_of_forall_pos_lt_add fun η hη ↦ ?_
          obtain ⟨r, hr, hclose⟩ := Metric.continuous_iff.mp (hcont_k k) (q_pt k m) η hη
          let v := min (((k + 1 : ℕ) : ℝ) * δ) (q_pt k m + r / 2)
          have hv_lo : (k : ℝ) * δ < v := by
            have hstep : ((k + 1 : ℕ) : ℝ) * δ = (k : ℝ) * δ + δ := by push_cast; ring
            exact lt_min (by linarith) (by linarith)
          have hv_hi : v ≤ ((k + 1 : ℕ) : ℝ) * δ := min_le_left _ _
          have hv_mem_T : v ∈ Set.Icc 0 T :=
            ⟨(mul_nonneg (Nat.cast_nonneg k) hδ_pos.le).trans hv_lo.le, hv_hi.trans hk1_le_T⟩
          have hv_dist : dist v (q_pt k m) < r := by
            rw [Real.dist_eq, abs_of_nonneg (by
              have : q_pt k m ≤ v := le_min (by linarith [hqm.2]) (by linarith)
              linarith)]
            have : v ≤ q_pt k m + r / 2 := min_le_right _ _
            linarith
          have hval := abs_lt.mp (hclose v hv_dist)
          have htr_v : taspTrajAlg1 BoI B R₀ T M W v ω =
              taspIterate BoI B R₀ T M W (k + 1) ω :=
            taspTrajAlg1_eq_of_mem_Ioc BoI B R₀ hT hk_lt W hv_lo hv_hi ω
          have hle_T := le_csSup hbdd_all ⟨v, hv_mem_T, rfl⟩
          dsimp only at hle_T
          rw [htr_v] at hle_T
          linarith
        · have htr_q : taspTrajAlg1 BoI B R₀ T M W (q_pt k m) ω =
              taspIterate BoI B R₀ T M W (k + 1) ω :=
            taspTrajAlg1_eq_of_mem_Ioc BoI B R₀ hT hk_lt W hqm_gt hqm.2 ω
          have hle_T := le_csSup hbdd_all ⟨q_pt k m, hqm_mem_T, rfl⟩
          dsimp only at hle_T
          rwa [htr_q] at hle_T
  rw [funext hsup_eq]
  have hsup_fn : (fun ω ↦ Finset.sup' (Finset.range M) hne_range fun k ↦ ⨆ m : ℕ,
      ‖(taspIterate BoI B R₀ T M W (k + 1) ω : Matrix (Fin n) (Fin n) ℝ) -
        (R (Real.toNNReal (q_pt k m)) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) =
      Finset.sup' (Finset.range M) hne_range fun k (ω : Ω) ↦ ⨆ m : ℕ,
        ‖(taspIterate BoI B R₀ T M W (k + 1) ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal (q_pt k m)) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 := by
    ext ω; simp only [Finset.sup'_apply]
  refine Measurable.max ?_ ?_
  · exact measurable_frobenius_norm_sq_local
      (measurable_matrix_sub_local.comp (measurable_const.prodMk (hR_meas 0)))
  · rw [hsup_fn]
    refine Finset.measurable_sup' hne_range fun k _ ↦ Measurable.iSup fun m ↦ ?_
    exact measurable_frobenius_norm_sq_local
      (measurable_matrix_sub_local.comp
        ((hRk_meas (k + 1)).prodMk (hR_meas (Real.toNNReal (q_pt k m)))))

/-- Simultaneous a.s. integral identity for the SDE solution `R` on `[0, T]` and all entries
`(p, q)`, obtained from `hR.integral_eq` on a countable dense subset of `[0, T]` and pathwise
continuity of both sides. -/
theorem sde_integral_eq_ae_all {n d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hBoI_meas : Measurable BoI)
    {C : ℝ} (hC : IsFrobeniusBoundedCoeff BoI B C)
    {R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ}
    {R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hR : IsSOItoSDESolution ℱ W P BoI B R₀ R) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂P, ∀ (u : ℝ) (_ : 0 ≤ u) (_ : u ≤ T) (p q : Fin n),
      (R (Real.toNNReal u) ω : Matrix (Fin n) (Fin n) ℝ) p q =
        (R₀ : Matrix (Fin n) (Fin n) ℝ) p q +
          (∫ s in Set.Ioc (0 : ℝ) u,
            ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
              BoI (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q) +
          ∑ j : Fin d, hR.itoTerm j p q (Real.toNNReal u) ω := by
  let q_pt (k : ℕ) : ℝ :=
    ((min (k.unpair.1) (max 1 k.unpair.2) : ℕ) : ℝ) / ((max 1 k.unpair.2 : ℕ) : ℝ) * T
  have hq_mem : ∀ k : ℕ, q_pt k ∈ Set.Icc 0 T := by
    intro k
    dsimp only [q_pt]
    have hden : (0 : ℝ) < ((max 1 k.unpair.2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnum_le : ((min (k.unpair.1) (max 1 k.unpair.2) : ℕ) : ℝ) ≤
        ((max 1 k.unpair.2 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.min_le_right _ _)
    have hfrac_nn : 0 ≤ ((min (k.unpair.1) (max 1 k.unpair.2) : ℕ) : ℝ) /
        ((max 1 k.unpair.2 : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) hden.le
    have hfrac_le : ((min (k.unpair.1) (max 1 k.unpair.2) : ℕ) : ℝ) /
        ((max 1 k.unpair.2 : ℕ) : ℝ) ≤ 1 := (div_le_one hden).mpr hnum_le
    exact ⟨mul_nonneg hfrac_nn hT.le, by nlinarith⟩
  have hae_q : ∀ᵐ ω ∂P, ∀ (k : ℕ) (p q : Fin n),
      (R (Real.toNNReal (q_pt k)) ω : Matrix (Fin n) (Fin n) ℝ) p q =
        (R₀ : Matrix (Fin n) (Fin n) ℝ) p q +
          (∫ s in Set.Ioc (0 : ℝ) (q_pt k),
            ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
              BoI (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q) +
          ∑ j : Fin d, hR.itoTerm j p q (Real.toNNReal (q_pt k)) ω := by
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro p
    rw [ae_all_iff]; intro q
    have h1 := hR.integral_eq (Real.toNNReal (q_pt k)) p q
    rwa [Real.coe_toNNReal (q_pt k) (hq_mem k).1] at h1
  have hae_ito_cont : ∀ᵐ ω ∂P, ∀ (j : Fin d) (p q : Fin n),
      Continuous (fun s : ℝ≥0 ↦ hR.itoTerm j p q s ω) := by
    rw [ae_all_iff]; intro j
    rw [ae_all_iff]; intro p
    rw [ae_all_iff]; intro q
    exact (hR.is_ito_integral j p q).ae_continuous
  filter_upwards [hae_q, hae_ito_cont] with ω hω_q hω_ito u hu0 huT p q
  let f : ℝ → ℝ := fun s ↦
    ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
      BoI (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q
  have hf_meas : Measurable f := by
    have hR_c : Measurable (fun s : ℝ ↦ (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) :=
      ((hR.continuous_paths ω).comp continuous_real_toNNReal).measurable
    have hBoI_c : Measurable (fun s : ℝ ↦
        BoI (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) :=
      hBoI_meas.comp hR_c
    dsimp only [f]
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun l _ ↦
      ((measurable_matrix_entry_local p l).comp hR_c).mul
        ((measurable_matrix_entry_local l q).comp hBoI_c)
  have hf_bdd : ∀ s : ℝ, |f s| ≤ C := by
    intro s
    have h1 := matrix_entry_abs_le_frobenius
      ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
        BoI (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q
    rw [frobenius_norm_so_mul (R (Real.toNNReal s) ω)] at h1
    exact h1.trans (hC.2.1 (R (Real.toNNReal s) ω))
  have hdrift_cont : ContinuousOn (fun v : ℝ ↦ ∫ s in Set.Ioc (0 : ℝ) v, f s) (Set.Icc 0 T) := by
    rw [Metric.continuousOn_iff]
    intro v₁ hv₁ η hη
    let B₀ : ℝ := C + 1
    have hB₀ : 0 < B₀ := by have := hC.1; positivity
    refine ⟨η / B₀, div_pos hη hB₀, fun v₂ hv₂ hdist ↦ ?_⟩
    have hdiff_le : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
        |(∫ s in Set.Ioc (0 : ℝ) b, f s) - (∫ s in Set.Ioc (0 : ℝ) a, f s)| ≤
          C * (b - a) := by
      intro a b ha hab
      have hsub : Set.Ioc (0 : ℝ) a ⊆ Set.Ioc (0 : ℝ) b := Set.Ioc_subset_Ioc_right hab
      have hint_b : IntegrableOn f (Set.Ioc (0 : ℝ) b) :=
        (integrableOn_const measure_Ioc_lt_top.ne).mono' hf_meas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun s ↦ (Real.norm_eq_abs (f s)).trans_le (hf_bdd s))
      have hdiff_set : Set.Ioc (0 : ℝ) b \ Set.Ioc (0 : ℝ) a = Set.Ioc a b := by
        ext s; simp only [Set.mem_sdiff, Set.mem_Ioc]; constructor
        · rintro ⟨⟨_, hsb⟩, hnot⟩
          exact ⟨by by_contra hle; exact hnot ⟨by linarith, not_lt.mp hle⟩, hsb⟩
        · rintro ⟨has, hsb⟩; exact ⟨⟨ha.trans_lt has, hsb⟩, fun h ↦ not_lt.mpr h.2 has⟩
      rw [← setIntegral_sdiff measurableSet_Ioc hint_b hsub, hdiff_set]
      calc
        ‖∫ s in Set.Ioc a b, f s‖
          ≤ C * volume.real (Set.Ioc a b) :=
            norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
              (fun s _ ↦ (Real.norm_eq_abs (f s)).trans_le (hf_bdd s))
        _ = C * (b - a) := by
            simp [measureReal_def, Real.volume_Ioc, hab]
    rw [Real.dist_eq] at hdist ⊢
    rcases le_total v₁ v₂ with hle | hle
    · have h1 := hdiff_le hv₁.1 hle
      have h2 : v₂ - v₁ < η / B₀ := by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
      calc
        |(∫ s in Set.Ioc (0 : ℝ) v₂, f s) - (∫ s in Set.Ioc (0 : ℝ) v₁, f s)|
          ≤ C * (v₂ - v₁) := h1
        _ ≤ B₀ * (v₂ - v₁) := mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hle)
        _ < B₀ * (η / B₀) := mul_lt_mul_of_pos_left h2 hB₀
        _ = η := mul_div_cancel₀ _ hB₀.ne'
    · have h1 := hdiff_le hv₂.1 hle
      have habs : |v₂ - v₁| = -(v₂ - v₁) := abs_of_nonpos (sub_nonpos.mpr hle)
      have h2 : v₁ - v₂ < η / B₀ := by linarith
      rw [abs_sub_comm]
      calc
        |(∫ s in Set.Ioc (0 : ℝ) v₁, f s) - (∫ s in Set.Ioc (0 : ℝ) v₂, f s)|
          ≤ C * (v₁ - v₂) := h1
        _ ≤ B₀ * (v₁ - v₂) := mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hle)
        _ < B₀ * (η / B₀) := mul_lt_mul_of_pos_left h2 hB₀
        _ = η := mul_div_cancel₀ _ hB₀.ne'
  let LHS : ℝ → ℝ := fun v ↦ (R (Real.toNNReal v) ω : Matrix (Fin n) (Fin n) ℝ) p q
  let RHS : ℝ → ℝ := fun v ↦
    (R₀ : Matrix (Fin n) (Fin n) ℝ) p q + (∫ s in Set.Ioc (0 : ℝ) v, f s) +
      ∑ j : Fin d, hR.itoTerm j p q (Real.toNNReal v) ω
  have hLHS_cont : ContinuousOn LHS (Set.Icc 0 T) :=
    ((continuous_apply q).comp ((continuous_apply p).comp
      ((hR.continuous_paths ω).comp continuous_real_toNNReal))).continuousOn
  have hRHS_cont : ContinuousOn RHS (Set.Icc 0 T) := by
    refine (continuousOn_const.add hdrift_cont).add ?_
    exact continuousOn_finset_sum_local Finset.univ fun j _ ↦
      ((hω_ito j p q).comp continuous_real_toNNReal).continuousOn
  refine eq_of_forall_dist_le fun η hη ↦ ?_
  obtain ⟨r, hr, hclose⟩ := Metric.continuousOn_iff.mp (hLHS_cont.sub hRHS_cont) u ⟨hu0, huT⟩ η hη
  obtain ⟨N, hN⟩ := exists_nat_gt (T / r)
  let N' := max 1 N
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr (by omega)
  let a := Nat.floor (u / T * (N' : ℝ))
  let k := Nat.pair a N'
  have ha_le_N' : a ≤ N' := by
    refine Nat.floor_le_of_le ?_
    have hfrac : u / T ≤ 1 := (div_le_one hT).mpr huT
    nlinarith
  have hq_eq : q_pt k = (a : ℝ) / (N' : ℝ) * T := by
    have hmax1 : max 1 N' = N' := max_eq_right (le_max_left 1 N)
    simp only [q_pt, k, Nat.unpair_pair, hmax1, Nat.min_eq_left ha_le_N']
  have hdist : dist (q_pt k) u < r := by
    rw [Real.dist_eq, hq_eq]
    have hfl_lo : (a : ℝ) ≤ u / T * (N' : ℝ) :=
      Nat.floor_le (mul_nonneg (div_nonneg hu0 hT.le) hN'_pos.le)
    have hfl_hi : u / T * (N' : ℝ) < (a : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlo : (a : ℝ) / (N' : ℝ) * T ≤ u := by
      have h1 : (a : ℝ) / (N' : ℝ) ≤ u / T := (div_le_iff₀ hN'_pos).mpr hfl_lo
      exact (le_div_iff₀ hT).mp h1
    have hhi : u < (a : ℝ) / (N' : ℝ) * T + T / (N' : ℝ) := by
      have h1 : u / T < ((a : ℝ) + 1) / (N' : ℝ) := (lt_div_iff₀ hN'_pos).mpr hfl_hi
      have h2 : u < (((a : ℝ) + 1) / (N' : ℝ)) * T := (div_lt_iff₀ hT).mp h1
      have h3 : (((a : ℝ) + 1) / (N' : ℝ)) * T = (a : ℝ) / (N' : ℝ) * T + T / (N' : ℝ) := by ring
      linarith
    rw [abs_of_nonpos (by linarith)]
    have hTN : T / (N' : ℝ) < r := by
      rw [div_lt_iff₀ hN'_pos]
      have hN_le : (N : ℝ) ≤ (N' : ℝ) := Nat.cast_le.mpr (le_max_right 1 N)
      have h1 := (div_lt_iff₀ hr).mp hN
      nlinarith
    linarith
  have hval := hclose (q_pt k) (hq_mem k) hdist
  have hzero : (LHS - RHS) (q_pt k) = 0 := sub_eq_zero.mpr (hω_q k p q)
  rw [Real.dist_eq, hzero, zero_sub, abs_neg, Pi.sub_apply] at hval
  exact hval.le

/-- Doob `L²` maximal + Itô isometry bound for the diffusion difference integral on `[0, t]`. -/
theorem doob_ito_diff_integral_bound {n d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ}
    {R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ}
    {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 1 ≤ M)
    (j : Fin d) (p q : Fin n)
    (hHδ : BrownianIntegrable ℱ P (simpleHolding (taspGridTime T M) M
      (fun k ω ↦ ((taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
        B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) p q)))
    (hHR : BrownianIntegrable ℱ P (fun s ω ↦
      ((R s ω : Matrix (Fin n) (Fin n) ℝ) * B j (R s ω : Matrix (Fin n) (Fin n) ℝ)) p q))
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) :
    let Hδ := simpleHolding (taspGridTime T M) M
      (fun k ω ↦ ((taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
        B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) p q)
    let HR := fun s ω ↦
      ((R s ω : Matrix (Fin n) (Fin n) ℝ) * B j (R s ω : Matrix (Fin n) (Fin n) ℝ)) p q
    ∫ ω, (sSup ((fun v ↦
      |(hW.coord_isFilteredPreBrownianReal j).itoIntegral (Hδ - HR) v ω|) ''
        Set.Icc 0 (Real.toNNReal t))) ^ 2 ∂P ≤
      4 * ∫ s in Set.Ioc (0 : ℝ) t, ∫ ω,
        (((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
          B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q -
          ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
            B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q) ^ 2 ∂P := by
  intro Hδ HR
  let W_j := hW.coord_isFilteredPreBrownianReal j
  have hc_j : ∀ᵐ ω ∂P, Continuous (fun v ↦ W j v ω) := Filter.Eventually.of_forall (hcont j)
  let t_nn := Real.toNNReal t
  have hsub_bi := brownianIntegrable_sub_local hHδ hHR
  have hdoob := W_j.integral_sq_sSup_abs_itoIntegral_le hc_j hsub_bi t_nn
  have hmem_sq : Integrable (fun r_ω : ℝ≥0 × Ω ↦ (Hδ r_ω.1 r_ω.2 - HR r_ω.1 r_ω.2) ^ 2)
      ((timeMeasure t_nn).prod P) := by
    have h1 := (hsub_bi.2 t_nn).integrable_sq
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] at h1
    exact h1
  simp only [Pi.sub_apply] at hdoob
  rw [MeasureTheory.integral_prod
    (fun r_ω : ℝ≥0 × Ω ↦ (Hδ r_ω.1 r_ω.2 - HR r_ω.1 r_ω.2) ^ 2) hmem_sq] at hdoob
  have hmeas_inner : StronglyMeasurable (fun s : ℝ ↦ ∫ ω : Ω,
      (Hδ (Real.toNNReal s) ω - HR (Real.toNNReal s) ω) ^ 2 ∂P) := by
    have hsm : StronglyMeasurable (fun s_ω : ℝ × Ω ↦
        (Hδ (Real.toNNReal s_ω.1) s_ω.2 - HR (Real.toNNReal s_ω.1) s_ω.2) ^ 2) :=
      ((hsub_bi.1.mono ℱ.predictable_le_prod).pow 2).comp_measurable
        (measurable_real_toNNReal.prodMap measurable_id)
    exact hsm.integral_prod_right'
  have hmap : ∫ s : ℝ≥0, ∫ ω : Ω, (Hδ s ω - HR s ω) ^ 2 ∂P ∂(timeMeasure t_nn) =
      ∫ s in Set.Ioc (0 : ℝ) t, ∫ ω : Ω,
        (Hδ (Real.toNNReal s) ω - HR (Real.toNNReal s) ω) ^ 2 ∂P := by
    have h1 : ∫ s in Set.Ioc (0 : ℝ) t, ∫ ω : Ω,
        (Hδ (Real.toNNReal s) ω - HR (Real.toNNReal s) ω) ^ 2 ∂P =
        ∫ s : ℝ, ∫ ω : Ω, (Hδ (Real.toNNReal s) ω - HR (Real.toNNReal s) ω) ^ 2 ∂P
          ∂(Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure t_nn)) := by
      rw [TauCeti.Probability.map_coe_timeMeasure t_nn, Real.coe_toNNReal t ht0.le]
    rw [h1, MeasureTheory.integral_map (NNReal.continuous_coe.measurable.aemeasurable)
      hmeas_inner.aestronglyMeasurable]
    simp only [Real.toNNReal_coe]
  have hae_grid : (fun s : ℝ ↦ ∫ ω : Ω,
      (Hδ (Real.toNNReal s) ω - HR (Real.toNNReal s) ω) ^ 2 ∂P) =ᵐ[
      volume.restrict (Set.Ioc (0 : ℝ) t)]
      fun s : ℝ ↦ ∫ ω : Ω,
        (((taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) *
          B j (taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ)) p q -
          ((R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ) *
            B j (R (Real.toNNReal s) ω : Matrix (Fin n) (Fin n) ℝ)) p q) ^ 2 ∂P := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    have hnull : (⋃ k : ℕ, {((k : ℝ) * taspStepSize T M)})ᶜ ∈ ae volume := by
      rw [compl_mem_ae_iff]
      exact measure_iUnion_null fun k ↦ Real.volume_singleton
    filter_upwards [hnull] with s hs_not ⟨hs0, hst⟩
    have hne_grid : ∀ k : ℕ, s ≠ (k : ℝ) * taspStepSize T M := by
      intro k heq
      exact hs_not (Set.mem_iUnion.mpr ⟨k, heq⟩)
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Hδ, HR]
    rw [simpleHolding_taspGrid_eq_traj BoI B R₀ hT hM W j p q hs0 (hst.trans htT) hne_grid ω]
  rw [hmap, integral_congr_ae hae_grid] at hdoob
  exact hdoob

end SdeIntegralHelpers

end Papers.arxiv_2504_12650
