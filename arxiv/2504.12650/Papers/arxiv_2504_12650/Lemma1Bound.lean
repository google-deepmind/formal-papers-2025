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

public import Papers.arxiv_2504_12650.ErrorComponents

import Papers.arxiv_2504_12650.SdeExtension

/-!
# Lemma 1: Uniform $L^2$ Error Between S-TaSP and Euler–Itô Grid Process

This module proves Lemma 1 (`main_new.tex`, `lines 254–260`, `Appendix B`, `lines 490–532`) of
Xi Wang and Victor Solo, *Tangent Space Parametrization for Stochastic Differential Equations
on SO(n)* (`arXiv:2504.12650v1`), showing that for any $\epsilon \in (0, 1)$,
$$\mathbb{E}\left[\sup_{0 \le t \le T} \|\hat{R}(t) - R_\delta(t)\|_F^2\right]
  \le C_{\mathrm{lem1}}\, \delta^{1 - \epsilon}.$$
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

private lemma measurable_matrix_mul {n : ℕ} :
    Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 * p.2) :=
  measurable_matrix_of_entries fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun l _ ↦
      ((measurable_matrix_entry i l).comp measurable_fst).mul
        ((measurable_matrix_entry l j).comp measurable_snd)

private lemma measurable_finset_sum_matrix {n : ℕ} {ι α : Type*} {mα : MeasurableSpace α}
    (s : Finset ι) {f : ι → α → Matrix (Fin n) (Fin n) ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact measurable_matrix_add.comp ((hf i (Finset.mem_insert_self i s)).prodMk
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

private lemma continuous_finset_sum_matrix {n : ℕ} {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → Matrix (Fin n) (Fin n) ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma measurable_frobenius_norm_sq {n : ℕ} {α : Type*} {mα : MeasurableSpace α}
    {f : α → Matrix (Fin n) (Fin n) ℝ} (hf : Measurable f) :
    Measurable (fun a ↦ ‖f a‖ ^ 2) := by
  have heq : (fun a ↦ ‖f a‖ ^ 2) = fun a ↦ ∑ p : Fin n, ∑ q : Fin n, (f a p q) ^ 2 :=
    funext fun a ↦ frobenius_norm_sq_eq_sum_entries (f a)
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun p _ ↦
    Finset.measurable_sum Finset.univ fun q _ ↦
      ((measurable_matrix_entry p q).comp hf).pow_const 2

/-- On the closed grid interval `[mδ, (m+1)δ]` (`m < M`), `eulerItoGridProcess` agrees with the
continuous `m`-th interpolation formula (including at the right endpoint `(m+1)δ`). -/
private lemma eulerItoGridProcess_eq_step_of_mem_Icc {n d : ℕ} {Ω : Type*}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) {T : ℝ} (hT : 0 < T) {M m : ℕ} (hm : m < M)
    (W : Fin d → ℝ≥0 → Ω → ℝ) {s : ℝ}
    (hs_lo : (m : ℝ) * taspStepSize T M ≤ s)
    (hs_hi : s ≤ ((m + 1 : ℕ) : ℝ) * taspStepSize T M) (ω : Ω) :
    eulerItoGridProcess BoI B R₀ T M W s ω =
      let δ := taspStepSize T M
      let Rhat := fun k ↦ (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
      (R₀ : Matrix (Fin n) (Fin n) ℝ) +
        (∑ k ∈ Finset.range m, δ • (Rhat k * BoI (Rhat k))) +
        (∑ k ∈ Finset.range m, Rhat k * ∑ j : Fin d,
          (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) • B j (Rhat k)) +
        (s - (m : ℝ) * δ) • (Rhat m * BoI (Rhat m)) +
        Rhat m * ∑ j : Fin d,
          (W j (Real.toNNReal s) ω - W j (taspGridTime T M m) ω) • B j (Rhat m) := by
  rcases eq_or_lt_of_le hs_hi with hs_eq | hs_lt
  · have hidx : taspGridIndex T M s = m + 1 := by
      rw [hs_eq]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with hM_eq | hm1_lt
      · rw [← Nat.succ_eq_add_one, hM_eq, mul_taspStepSize_self T (by omega),
          taspGridIndex_self hT M]
      · have hδ : 0 < taspStepSize T M := taspStepSize_pos hT (by omega)
        have hlt : ((m + 1 : ℕ) : ℝ) * taspStepSize T M <
            ((m + 1 + 1 : ℕ) : ℝ) * taspStepSize T M := by
          push_cast
          nlinarith
        exact taspGridIndex_eq_of_mem_Ico hT hm1_lt le_rfl hlt
    rw [eulerItoGridProcess_def, hidx]
    dsimp only
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have htime : Real.toNNReal s = taspGridTime T M (m + 1) := by
      rw [hs_eq]
      rfl
    have hsub1 : s - ((m + 1 : ℕ) : ℝ) * taspStepSize T M = 0 := by linarith
    have hsub2 : s - (m : ℝ) * taspStepSize T M = taspStepSize T M := by
      rw [hs_eq, Nat.cast_add, Nat.cast_one]
      ring
    rw [htime, hsub1, hsub2]
    simp only [sub_self, zero_smul, Finset.sum_const_zero, mul_zero, add_zero]
    abel
  · have hidx : taspGridIndex T M s = m := taspGridIndex_eq_of_mem_Ico hT hm hs_lo hs_lt
    rw [eulerItoGridProcess_def, hidx]

/-- At any fixed time `t : ℝ`, `ω ↦ eulerItoGridProcess BoI B R₀ T M W t ω` is measurable. -/
private lemma measurable_eulerItoGridProcess_at {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hmeas : ∀ j : Fin d, ∀ u : ℝ≥0, StronglyMeasurable (W j u))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hBoI_meas : Measurable BoI) (hB_meas : ∀ j : Fin d, Measurable (B j))
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : ℝ) (M : ℕ)
    (hRk_meas : ∀ k, Measurable (fun ω ↦
      (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ))) (t : ℝ) :
    Measurable (fun ω ↦ eulerItoGridProcess BoI B R₀ T M W t ω) := by
  simp_rw [eulerItoGridProcess_def]
  let m := taspGridIndex T M t
  let δ := taspStepSize T M
  have hdrift_k : ∀ k, Measurable (fun ω ↦
      δ • ((taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
        BoI (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ))) := fun k ↦
    measurable_matrix_smul.comp (measurable_const.prodMk
      (measurable_matrix_mul.comp ((hRk_meas k).prodMk (hBoI_meas.comp (hRk_meas k)))))
  have hdiff_k : ∀ (u v : ℝ≥0) (k : ℕ), Measurable (fun ω ↦
      (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
        ∑ j : Fin d, (W j u ω - W j v ω) •
          B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) := by
    intro u v k
    refine measurable_matrix_mul.comp ((hRk_meas k).prodMk ?_)
    refine measurable_finset_sum_matrix (Finset.univ : Finset (Fin d)) fun j _ ↦ ?_
    exact measurable_matrix_smul.comp
      ((((hmeas j u).measurable).sub ((hmeas j v).measurable)).prodMk
        ((hB_meas j).comp (hRk_meas k)))
  have hs1 : Measurable (fun ω ↦ ∑ k ∈ Finset.range m,
      δ • ((taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
        BoI (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ))) :=
    measurable_finset_sum_matrix (Finset.range m) fun k _ ↦ hdrift_k k
  have hs2 : Measurable (fun ω ↦ ∑ k ∈ Finset.range m,
      (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) *
        ∑ j : Fin d, (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) •
          B j (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) :=
    measurable_finset_sum_matrix (Finset.range m) fun k _ ↦
      hdiff_k (taspGridTime T M (k + 1)) (taspGridTime T M k) k
  have ht3 : Measurable (fun ω ↦
      (t - (m : ℝ) * δ) • ((taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ) *
        BoI (taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ))) :=
    measurable_matrix_smul.comp (measurable_const.prodMk
      (measurable_matrix_mul.comp ((hRk_meas m).prodMk (hBoI_meas.comp (hRk_meas m)))))
  have ht4 : Measurable (fun ω ↦
      (taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ) *
        ∑ j : Fin d, (W j (Real.toNNReal t) ω - W j (taspGridTime T M m) ω) •
          B j (taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ)) :=
    hdiff_k (Real.toNNReal t) (taspGridTime T M m) m
  exact measurable_matrix_add.comp ((measurable_matrix_add.comp ((measurable_matrix_add.comp
    ((measurable_matrix_add.comp (measurable_const.prodMk hs1)).prodMk hs2)).prodMk ht3)).prodMk
    ht4)

/-- Measurability of the pathwise supremum `ω ↦ sSup_{t ∈ [0, T]} ‖R̂(t) - R_δ(t)‖_F^2`. -/
private theorem measurable_sSup_taspTraj_sub_eulerIto {n d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hmeas : ∀ j : Fin d, ∀ u : ℝ≥0, StronglyMeasurable (W j u))
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hBoI_meas : Measurable BoI) (hB_meas : ∀ j : Fin d, Measurable (B j))
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 1 ≤ M)
    (hRk_meas : ∀ k, Measurable (fun ω ↦
      (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)))
    (hbdd_all : ∀ ω, BddAbove ((fun t ↦
      ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
        eulerItoGridProcess BoI B R₀ T M W t ω‖ ^ 2) '' Set.Icc 0 T)) :
    Measurable (fun ω ↦ sSup ((fun t ↦
      ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
        eulerItoGridProcess BoI B R₀ T M W t ω‖ ^ 2) '' Set.Icc 0 T)) := by
  let δ := taspStepSize T M
  have hδ_pos : 0 < δ := taspStepSize_pos hT hM
  let E_step (m : ℕ) (s : ℝ) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
    let Rhat := fun k ↦ (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)
    (R₀ : Matrix (Fin n) (Fin n) ℝ) +
      (∑ k ∈ Finset.range m, δ • (Rhat k * BoI (Rhat k))) +
      (∑ k ∈ Finset.range m, Rhat k * ∑ j : Fin d,
        (W j (taspGridTime T M (k + 1)) ω - W j (taspGridTime T M k) ω) • B j (Rhat k)) +
      (s - (m : ℝ) * δ) • (Rhat m * BoI (Rhat m)) +
      Rhat m * ∑ j : Fin d,
        (W j (Real.toNNReal s) ω - W j (taspGridTime T M m) ω) • B j (Rhat m)
  have hE_step_cont : ∀ m ω, Continuous (fun s ↦ E_step m s ω) := by
    intro m ω
    dsimp only [E_step]
    refine (continuous_const.add
      ((continuous_id.sub continuous_const).smul continuous_const)).add ?_
    refine continuous_const.mul (continuous_finset_sum_matrix Finset.univ fun j _ ↦ ?_)
    exact (((hcont j ω).comp continuous_real_toNNReal).sub continuous_const).smul continuous_const
  let f_grid (m : ℕ) (ω : Ω) : ℝ :=
    sSup ((fun s ↦
      ‖(taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ) - E_step m s ω‖ ^ 2) ''
      Set.Icc ((m : ℝ) * δ) (((m + 1 : ℕ) : ℝ) * δ))
  let g_T (ω : Ω) : ℝ :=
    ‖(taspTraj BoI B R₀ T M W T ω : Matrix (Fin n) (Fin n) ℝ) -
      eulerItoGridProcess BoI B R₀ T M W T ω‖ ^ 2
  have hsup_eq_max : ∀ ω, sSup ((fun t ↦
      ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
        eulerItoGridProcess BoI B R₀ T M W t ω‖ ^ 2) '' Set.Icc 0 T) =
      max ((Finset.range M).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun m ↦ f_grid m ω))
        (g_T ω) := by
    intro ω
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, 0, ⟨le_rfl, hT.le⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
      · subst ht_eq
        exact le_max_right _ _
      · have hm_lt : taspGridIndex T M t < M := by
          have hmem := taspGridIndex_mem_Icc hT hM ht.1 ht.2
          refine lt_of_le_of_ne hmem.1 fun heq ↦ ?_
          have hle : T ≤ t := by
            have h1 := hmem.2.1
            rw [heq, mul_taspStepSize_self T hM] at h1
            exact h1
          exact not_le_of_gt ht_lt hle
        let m := taspGridIndex T M t
        have ht_lo : (m : ℝ) * δ ≤ t := (taspGridIndex_mem_Icc hT hM ht.1 ht.2).2.1
        have ht_hi : t ≤ ((m + 1 : ℕ) : ℝ) * δ := (taspGridIndex_mem_Icc hT hM ht.1 ht.2).2.2
        have hbdd_m : BddAbove ((fun s ↦
            ‖(taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ) - E_step m s ω‖ ^ 2) ''
            Set.Icc ((m : ℝ) * δ) (((m + 1 : ℕ) : ℝ) * δ)) :=
          (isCompact_Icc.image ((continuous_const.sub (hE_step_cont m ω)).norm.pow 2)).bddAbove
        have hval_eq : ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            eulerItoGridProcess BoI B R₀ T M W t ω‖ ^ 2 =
            ‖(taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ) - E_step m t ω‖ ^ 2 := by
          have htr : taspTraj BoI B R₀ T M W t ω = taspIterate BoI B R₀ T M W m ω :=
            taspTraj_def BoI B R₀ T M W t ω
          rw [htr, eulerItoGridProcess_eq_step_of_mem_Icc BoI B R₀ hT hm_lt W ht_lo ht_hi ω]
        have hle_fg : ‖(taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ) -
            E_step m t ω‖ ^ 2 ≤ f_grid m ω :=
          le_csSup hbdd_m ⟨t, ⟨ht_lo, ht_hi⟩, rfl⟩
        exact (hval_eq ▸ hle_fg).trans
          ((Finset.le_sup' (f := fun k ↦ f_grid k ω) (Finset.mem_range.mpr hm_lt)).trans
            (le_max_left _ _))
    · refine max_le ?_ (le_csSup (hbdd_all ω) ⟨T, ⟨hT.le, le_rfl⟩, rfl⟩)
      refine Finset.sup'_le _ _ fun m hm ↦ ?_
      have hm_lt : m < M := Finset.mem_range.mp hm
      have hne_m : (Set.Icc ((m : ℝ) * δ) (((m + 1 : ℕ) : ℝ) * δ)).Nonempty :=
        ⟨(m : ℝ) * δ, le_rfl, by push_cast; linarith⟩
      refine csSup_le (hne_m.image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      dsimp only
      have hs_0 : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg m) hδ_pos.le).trans hs.1
      have hs_T : s ≤ T := by
        have hm1 : ((m + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hm_lt)
        calc
          s ≤ ((m + 1 : ℕ) : ℝ) * δ := hs.2
          _ ≤ (M : ℝ) * δ := mul_le_mul_of_nonneg_right hm1 hδ_pos.le
          _ = T := mul_taspStepSize_self T hM
      by_cases hs_end : s = ((m + 1 : ℕ) : ℝ) * δ
      · have hcont_fn : Continuous (fun u ↦
            ‖(taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ) - E_step m u ω‖ ^ 2) :=
          (continuous_const.sub (hE_step_cont m ω)).norm.pow 2
        refine le_of_forall_pos_lt_add fun η hη ↦ ?_
        obtain ⟨r, hr, hclose⟩ := Metric.continuousAt_iff.mp hcont_fn.continuousAt η hη
        let d_step := min (δ / 2) (r / 2)
        have hd_pos : 0 < d_step := lt_min (half_pos hδ_pos) (half_pos hr)
        let u := s - d_step
        have hu_dist : dist u s < r := by
          rw [Real.dist_eq, show u - s = -d_step by ring, abs_neg, abs_of_pos hd_pos]
          exact (min_le_right _ _).trans_lt (half_lt_self hr)
        have hu_lo : (m : ℝ) * δ ≤ u := by
          have hstep : ((m + 1 : ℕ) : ℝ) * δ = (m : ℝ) * δ + δ := by push_cast; ring
          have hd_le : d_step ≤ δ / 2 := min_le_left _ _
          linarith
        have hu_lt : u < ((m + 1 : ℕ) : ℝ) * δ := by linarith
        have hu_0 : 0 ≤ u := (mul_nonneg (Nat.cast_nonneg m) hδ_pos.le).trans hu_lo
        have hu_T : u ≤ T := hu_lt.le.trans (hs_end ▸ hs_T)
        have hval_u : ‖(taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ) -
            E_step m u ω‖ ^ 2 =
            ‖(taspTraj BoI B R₀ T M W u ω : Matrix (Fin n) (Fin n) ℝ) -
              eulerItoGridProcess BoI B R₀ T M W u ω‖ ^ 2 := by
          rw [taspTraj_eq_of_mem_Ico BoI B R₀ hT hm_lt W hu_lo hu_lt ω,
            eulerItoGridProcess_eq_step_of_mem_Icc BoI B R₀ hT hm_lt W hu_lo hu_lt.le ω]
        have hsup_u : ‖(taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ) -
            E_step m u ω‖ ^ 2 ≤
            sSup ((fun t ↦
              ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
                eulerItoGridProcess BoI B R₀ T M W t ω‖ ^ 2) '' Set.Icc 0 T) := by
          rw [hval_u]
          exact le_csSup (hbdd_all ω) ⟨u, ⟨hu_0, hu_T⟩, rfl⟩
        have habs := abs_lt.mp (hclose (Metric.mem_ball.mp hu_dist))
        linarith
      · have hs_lt : s < ((m + 1 : ℕ) : ℝ) * δ := lt_of_le_of_ne hs.2 hs_end
        have hval_s : ‖(taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ) -
            E_step m s ω‖ ^ 2 =
            ‖(taspTraj BoI B R₀ T M W s ω : Matrix (Fin n) (Fin n) ℝ) -
              eulerItoGridProcess BoI B R₀ T M W s ω‖ ^ 2 := by
          rw [taspTraj_eq_of_mem_Ico BoI B R₀ hT hm_lt W hs.1 hs_lt ω,
            eulerItoGridProcess_eq_step_of_mem_Icc BoI B R₀ hT hm_lt W hs.1 hs.2 ω]
        rw [hval_s]
        exact le_csSup (hbdd_all ω) ⟨s, ⟨hs_0, hs_T⟩, rfl⟩
  have hf_meas : ∀ m < M, Measurable (f_grid m) := by
    intro m hm_lt
    let q_pt (k : ℕ) : ℝ :=
      (m : ℝ) * δ + ((min (k.unpair.1) (max 1 k.unpair.2) : ℕ) : ℝ) /
        ((max 1 k.unpair.2 : ℕ) : ℝ) * δ
    have hq_mem : ∀ k, q_pt k ∈ Set.Icc ((m : ℝ) * δ) (((m + 1 : ℕ) : ℝ) * δ) := by
      intro k
      dsimp only [q_pt]
      have hden : (0 : ℝ) < ((max 1 k.unpair.2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnum_le : ((min (k.unpair.1) (max 1 k.unpair.2) : ℕ) : ℝ) ≤
          ((max 1 k.unpair.2 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.min_le_right _ _)
      have hfrac_nn : 0 ≤ ((min (k.unpair.1) (max 1 k.unpair.2) : ℕ) : ℝ) /
          ((max 1 k.unpair.2 : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) hden.le
      have hfrac_le : ((min (k.unpair.1) (max 1 k.unpair.2) : ℕ) : ℝ) /
          ((max 1 k.unpair.2 : ℕ) : ℝ) ≤ 1 := (div_le_one hden).mpr hnum_le
      refine ⟨by nlinarith, ?_⟩
      have hstep : ((m + 1 : ℕ) : ℝ) * δ = (m : ℝ) * δ + δ := by push_cast; ring
      nlinarith
    have hfg_iSup : ∀ ω, f_grid m ω = ⨆ k : ℕ,
        ‖(taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ) -
          E_step m (q_pt k) ω‖ ^ 2 := by
      intro ω
      have hcont_m : Continuous (fun s ↦
          ‖(taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ) - E_step m s ω‖ ^ 2) :=
        (continuous_const.sub (hE_step_cont m ω)).norm.pow 2
      have hbdd_m : BddAbove ((fun s ↦
          ‖(taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ) - E_step m s ω‖ ^ 2) ''
          Set.Icc ((m : ℝ) * δ) (((m + 1 : ℕ) : ℝ) * δ)) :=
        (isCompact_Icc.image hcont_m).bddAbove
      have hbdd_q : BddAbove (Set.range fun k : ℕ ↦
          ‖(taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ) -
            E_step m (q_pt k) ω‖ ^ 2) := by
        refine ⟨f_grid m ω, ?_⟩
        rintro _ ⟨k, rfl⟩
        exact le_csSup hbdd_m ⟨q_pt k, hq_mem k, rfl⟩
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨_, (m : ℝ) * δ, ⟨le_rfl, by push_cast; linarith⟩, rfl⟩ ?_
        rintro _ ⟨s, hs, rfl⟩
        refine le_of_forall_pos_lt_add fun η hη ↦ ?_
        obtain ⟨r, hr, hclose⟩ := Metric.continuousAt_iff.mp hcont_m.continuousAt η hη
        obtain ⟨N, hN⟩ := exists_nat_gt (δ / r)
        let N' := max 1 N
        have hN'_pos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr (by omega)
        let a := Nat.floor ((s - (m : ℝ) * δ) / δ * (N' : ℝ))
        let k := Nat.pair a N'
        have hnonneg : 0 ≤ (s - (m : ℝ) * δ) / δ * (N' : ℝ) := by
          have := hs.1
          positivity
        have ha_le_N' : a ≤ N' := by
          refine Nat.floor_le_of_le ?_
          have hstep : ((m + 1 : ℕ) : ℝ) * δ = (m : ℝ) * δ + δ := by push_cast; ring
          have hfrac : (s - (m : ℝ) * δ) / δ ≤ 1 := (div_le_one hδ_pos).mpr (by linarith [hs.2])
          nlinarith
        have hq_eq : q_pt k = (m : ℝ) * δ + (a : ℝ) / (N' : ℝ) * δ := by
          have hmax1 : max 1 N' = N' := max_eq_right (le_max_left 1 N)
          simp only [q_pt, k, Nat.unpair_pair, hmax1, Nat.min_eq_left ha_le_N']
        have hdist : dist (q_pt k) s < r := by
          rw [Real.dist_eq, hq_eq]
          have hfl_lo : (a : ℝ) ≤ (s - (m : ℝ) * δ) / δ * (N' : ℝ) := Nat.floor_le hnonneg
          have hfl_hi : (s - (m : ℝ) * δ) / δ * (N' : ℝ) < (a : ℝ) + 1 := Nat.lt_floor_add_one _
          have hlo : (m : ℝ) * δ + (a : ℝ) / (N' : ℝ) * δ ≤ s := by
            have h1 : (a : ℝ) / (N' : ℝ) ≤ (s - (m : ℝ) * δ) / δ :=
              (div_le_iff₀ hN'_pos).mpr hfl_lo
            have h2 : (a : ℝ) / (N' : ℝ) * δ ≤ s - (m : ℝ) * δ :=
              (le_div_iff₀ hδ_pos).mp h1
            linarith
          have hhi : s < (m : ℝ) * δ + (a : ℝ) / (N' : ℝ) * δ + δ / (N' : ℝ) := by
            have h1 : (s - (m : ℝ) * δ) / δ < ((a : ℝ) + 1) / (N' : ℝ) :=
              (lt_div_iff₀ hN'_pos).mpr hfl_hi
            have h2 : s - (m : ℝ) * δ < (((a : ℝ) + 1) / (N' : ℝ)) * δ :=
              (div_lt_iff₀ hδ_pos).mp h1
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
        have hval := abs_lt.mp (hclose (Metric.mem_ball.mp hdist))
        have hle_sup := le_ciSup hbdd_q k
        linarith
      · refine ciSup_le fun k ↦ le_csSup hbdd_m ⟨q_pt k, hq_mem k, rfl⟩
    have heq_fun : f_grid m = fun ω ↦ ⨆ k : ℕ,
        ‖(taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ) -
          E_step m (q_pt k) ω‖ ^ 2 := funext hfg_iSup
    rw [heq_fun]
    refine Measurable.iSup fun k ↦ ?_
    have hE_q : Measurable (fun ω ↦ E_step m (q_pt k) ω) := by
      have heq_step : (fun ω ↦ E_step m (q_pt k) ω) =
          fun ω ↦ eulerItoGridProcess BoI B R₀ T M W (q_pt k) ω :=
        funext fun ω ↦ (eulerItoGridProcess_eq_step_of_mem_Icc BoI B R₀ hT hm_lt W
          (hq_mem k).1 (hq_mem k).2 ω).symm
      rw [heq_step]
      exact measurable_eulerItoGridProcess_at hmeas hBoI_meas hB_meas R₀ T M hRk_meas (q_pt k)
    exact measurable_frobenius_norm_sq (measurable_matrix_sub.comp ((hRk_meas m).prodMk hE_q))
  have hg_T_meas : Measurable g_T := by
    have hg_eq : g_T = fun ω ↦
        ‖(taspIterate BoI B R₀ T M W (taspGridIndex T M T) ω :
            Matrix (Fin n) (Fin n) ℝ) -
          eulerItoGridProcess BoI B R₀ T M W T ω‖ ^ 2 := by
      funext ω
      dsimp only [g_T]
      rw [taspTraj_def]
    rw [hg_eq]
    exact measurable_frobenius_norm_sq (measurable_matrix_sub.comp
      ((hRk_meas (taspGridIndex T M T)).prodMk
        (measurable_eulerItoGridProcess_at hmeas hBoI_meas hB_meas R₀ T M hRk_meas T)))
  have hfun_eq : (fun ω ↦ sSup ((fun t ↦
      ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
        eulerItoGridProcess BoI B R₀ T M W t ω‖ ^ 2) '' Set.Icc 0 T)) =
      fun ω ↦ max ((Finset.range M).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ f_grid ω)
        (g_T ω) := by
    ext ω
    rw [hsup_eq_max]
    congr 1
    exact (Finset.sup'_apply (f := f_grid) _ ω).symm
  rw [hfun_eq]
  exact (Finset.measurable_sup' (s := Finset.range M)
    ⟨0, Finset.mem_range.mpr (by omega)⟩ fun m hm ↦
      hf_meas m (Finset.mem_range.mp hm)).sup hg_T_meas

/-- **Lemma 1** (`main_new.tex`, `lines 254–260`; proof in `Appendix B`, `lines 490–532`):
under the Frobenius boundedness assumption (`Assumption 2`), for every $\epsilon \in (0, 1)$,
there exists an explicit constant $C_{\mathrm{lem1}} \ge 0$ independent of $M \ge 1$ such that
the S-TaSP trajectory $\hat{R}(t)$ and the Euler–Itô grid process $R_\delta(t)$ satisfy
$$\mathbb{E}\left[\sup_{0 \le t \le T} \|\hat{R}(t) - R_\delta(t)\|_F^2\right]
  \le C_{\mathrm{lem1}}\, \delta^{1 - \epsilon}.$$ -/
private theorem lemma1_tasp_sub_eulerIto_bound_measurable {n d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hBoI_meas : Measurable BoI) (hB_meas : ∀ j : Fin d, Measurable (B j))
    (hSkew : IsSkewTangentCoeff BoI B)
    {C : ℝ} (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C_lem1 : ℝ, 0 ≤ C_lem1 ∧ ∀ {M : ℕ}, 1 ≤ M →
      Integrable (fun ω ↦ sSup ((fun t ↦
        ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          eulerItoGridProcess BoI B R₀ T M W t ω‖ ^ 2) '' Set.Icc 0 T)) P ∧
      ∫ ω, sSup ((fun t ↦
        ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          eulerItoGridProcess BoI B R₀ T M W t ω‖ ^ 2) '' Set.Icc 0 T) ∂P ≤
        C_lem1 * (taspStepSize T M) ^ (1 - ε) := by
  have hmeas : ∀ j : Fin d, ∀ u : ℝ≥0, StronglyMeasurable (W j u) :=
    fun j u ↦ ((hW.2.2.1 j u).mono (ℱ.le u) le_rfl).stronglyMeasurable
  have hC_nn : 0 ≤ C := hC.1
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := integral_brownianMaxGridIncSq_le
    (fun j ↦ (hW.coord_isFilteredPreBrownianReal j).toIsPreBrownianReal) hmeas hcont hT hε0 hε1
  let Ce : ℝ := C + (1 / 2 : ℝ) * (d : ℝ) * C ^ 2
  have hCe_nn : 0 ≤ Ce := by positivity
  let Ka : ℝ := 18 * (n : ℝ) ^ 2 * (d : ℝ) ^ 2 * C ^ 4 * T
  let Kb1 : ℝ := 4 * (n : ℝ) ^ 2 * (d : ℝ) ^ 4 * C ^ 4 * T
  let Kb2 : ℝ := 8 * (n : ℝ) ^ 2 * (d : ℝ) ^ 2 * (Ce * C) ^ 2 * T
  let Kb3 : ℝ := (1 / 4 : ℝ) * T ^ 2 * Ce ^ 4
  let Kc : ℝ := (2 * Real.sqrt n + 3 / 2) ^ 2 * ((d : ℝ) + 1) ^ 8 *
    T ^ 2 * (Ce ^ 8 * T ^ 4 + 384 * (d : ℝ) * C ^ 8)
  let Kd : ℝ := C ^ 2
  let Ke_pt : ℝ := (d : ℝ) * C ^ 2
  let Ke : ℝ := Ke_pt * C₁
  let C_lem1 : ℝ :=
    5 * ((Ka + 3 * Kb1) * T ^ ε + (3 * Kb2 + 3 * Kb3 + Kc + Kd) * T ^ (1 + ε) + Ke)
  refine ⟨C_lem1, by positivity, fun {M} hM ↦ ?_⟩
  let δ := taspStepSize T M
  have hδ_pos : 0 < δ := taspStepSize_pos hT hM
  have hδ_le_T : δ ≤ T := taspStepSize_le_self hT.le hM
  let 𝒢 := taspGridFiltration ℱ T M hT.le
  have hRk_meas : ∀ k, Measurable (fun ω ↦
      (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) := fun k ↦
    (measurable_taspIterate_grid hW hBoI_meas hB_meas R₀ hT.le M k).mono (𝒢.le k) le_rfl
  have hA_bound := integral_taspErrorQuadDiagSup_le hW hmeas hBoI_meas hB_meas hC R₀ hT hM
  have hB_bound := integral_taspErrorCrossHigherSup_le hW hBoI_meas hB_meas hC R₀ hT hM
  have hC_bound := integral_taspErrorCorrectionSup_le hW hBoI_meas hB_meas hSkew hC R₀ hT hM
  obtain ⟨hE_int, hE_bound⟩ := hC₁ hM
  let RHS (ω : Ω) : ℝ :=
    5 * (taspErrorQuadDiagSup BoI B R₀ T M W ω +
      taspErrorCrossHigherSup BoI B R₀ T M W ω +
      taspErrorCorrectionSup BoI B R₀ T M W ω +
      Kd * δ ^ 2 + Ke_pt * brownianMaxGridIncSq W T M ω)
  have hRHS_int : Integrable RHS P :=
    ((((hA_bound.1.add hB_bound.1).add hC_bound.1).add (integrable_const _)).add
      (hE_int.const_mul Ke_pt)).const_mul 5
  have hpt_val : ∀ ω, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
        eulerItoGridProcess BoI B R₀ T M W t ω‖ ^ 2 ≤ RHS ω := by
    intro ω t ht
    let m := taspGridIndex T M t
    have hm_ic : m ∈ Finset.Iic M := Finset.mem_Iic.mpr (taspGridIndex_mem_Icc hT hM ht.1 ht.2).1
    have ht_lo : (m : ℝ) * δ ≤ t := (taspGridIndex_mem_Icc hT hM ht.1 ht.2).2.1
    have ht_hi : t ≤ ((m + 1 : ℕ) : ℝ) * δ := (taspGridIndex_mem_Icc hT hM ht.1 ht.2).2.2
    have hdt_rem : 0 ≤ t - (m : ℝ) * δ ∧ t - (m : ℝ) * δ ≤ δ := by
      refine ⟨sub_nonneg.mpr ht_lo, ?_⟩
      have hstep : ((m + 1 : ℕ) : ℝ) * δ = (m : ℝ) * δ + δ := by
        push_cast
        ring
      linarith
    have hfive := frobenius_norm_sq_taspTraj_sub_eulerItoGrid_le BoI B R₀ T M W t ω
    dsimp only at hfive
    have hA_t : ‖∑ k ∈ Finset.range m, errorQuadDiag BoI B R₀ T M W k ω‖ ^ 2 ≤
        taspErrorQuadDiagSup BoI B R₀ T M W ω := by
      rw [taspErrorQuadDiagSup_def]
      exact Finset.le_sup'
        (f := fun k ↦ ‖∑ r ∈ Finset.range k, errorQuadDiag BoI B R₀ T M W r ω‖ ^ 2) hm_ic
    have hB_t : ‖∑ k ∈ Finset.range m, errorCrossAndHigher BoI B R₀ T M W k ω‖ ^ 2 ≤
        taspErrorCrossHigherSup BoI B R₀ T M W ω := by
      rw [taspErrorCrossHigherSup_def]
      exact Finset.le_sup'
        (f := fun k ↦ ‖∑ r ∈ Finset.range k, errorCrossAndHigher BoI B R₀ T M W r ω‖ ^ 2) hm_ic
    have hC_t : ‖∑ k ∈ Finset.range m, errorCorrectionRem BoI B R₀ T M W k ω‖ ^ 2 ≤
        taspErrorCorrectionSup BoI B R₀ T M W ω := by
      rw [taspErrorCorrectionSup_def]
      exact Finset.le_sup'
        (f := fun k ↦ ‖∑ r ∈ Finset.range k, errorCorrectionRem BoI B R₀ T M W r ω‖ ^ 2) hm_ic
    have hD_t : ‖-((t - (m : ℝ) * δ) •
        ((taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ) *
          BoI (taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ)))‖ ^ 2 ≤
        Kd * δ ^ 2 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hdt_rem.1,
        frobenius_norm_so_mul (taspIterate BoI B R₀ T M W m ω)]
      have hBoI_n := hC.2.1 (taspIterate BoI B R₀ T M W m ω)
      have hmul : (t - (m : ℝ) * δ) *
          ‖BoI (taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ)‖ ≤ δ * C :=
        mul_le_mul hdt_rem.2 hBoI_n (norm_nonneg _) hδ_pos.le
      calc
        ((t - (m : ℝ) * δ) *
            ‖BoI (taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ)‖) ^ 2
          ≤ (δ * C) ^ 2 := pow_le_pow_left₀ (by positivity) hmul 2
        _ = Kd * δ ^ 2 := by
            dsimp only [Kd]
            ring
    have hE_t : ‖-((taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ) *
        ∑ j : Fin d, (W j (Real.toNNReal t) ω - W j (taspGridTime T M m) ω) •
          B j (taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ))‖ ^ 2 ≤
        Ke_pt * brownianMaxGridIncSq W T M ω := by
      rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
      · have hm_eq : m = M := by
          dsimp only [m]
          rw [ht_eq, taspGridIndex_self hT M]
        have htime_eq : Real.toNNReal t = taspGridTime T M m := by
          rw [ht_eq, hm_eq]
          ext
          rw [Real.coe_toNNReal T hT.le, coe_taspGridTime hT.le, mul_taspStepSize_self T hM]
        simp only [htime_eq, sub_self, zero_smul, Finset.sum_const_zero, mul_zero, neg_zero,
          norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        have hKe_nn : 0 ≤ Ke_pt := by positivity
        exact mul_nonneg hKe_nn (brownianMaxGridIncSq_nonneg W T M ω)
      · have hm_lt : m < M := by
          refine lt_of_le_of_ne (Finset.mem_Iic.mp hm_ic) fun heq ↦ ?_
          have h1 := ht_lo
          rw [heq, mul_taspStepSize_self T hM] at h1
          exact not_le_of_gt ht_lt h1
        rw [norm_neg, frobenius_norm_so_mul (taspIterate BoI B R₀ T M W m ω)]
        have htri : ‖∑ j : Fin d, (W j (Real.toNNReal t) ω - W j (taspGridTime T M m) ω) •
            B j (taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ)‖ ≤
            ∑ j : Fin d, |W j (Real.toNNReal t) ω - W j (taspGridTime T M m) ω| * C := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hC.2.2 j (taspIterate BoI B R₀ T M W m ω)) (abs_nonneg _)
        have hcs : (∑ j : Fin d, |W j (Real.toNNReal t) ω - W j (taspGridTime T M m) ω| * C) ^ 2 ≤
            (d : ℝ) * C ^ 2 * ∑ j : Fin d,
              (W j (Real.toNNReal t) ω - W j (taspGridTime T M m) ω) ^ 2 := by
          calc
            (∑ j : Fin d, |W j (Real.toNNReal t) ω - W j (taspGridTime T M m) ω| * C) ^ 2
              ≤ (Fintype.card (Fin d) : ℝ) * ∑ j : Fin d,
                  (|W j (Real.toNNReal t) ω - W j (taspGridTime T M m) ω| * C) ^ 2 :=
                sq_sum_le_card_mul_sum_sq _
            _ = (d : ℝ) * C ^ 2 * ∑ j : Fin d,
                  (W j (Real.toNNReal t) ω - W j (taspGridTime T M m) ω) ^ 2 := by
                simp only [Fintype.card_fin, mul_pow, sq_abs, ← Finset.sum_mul]
                ring
        have hmax := sum_sq_sub_le_brownianMaxGridIncSq hcont hT hm_lt ht_lo ht_hi ω
        calc
          ‖∑ j : Fin d, (W j (Real.toNNReal t) ω - W j (taspGridTime T M m) ω) •
              B j (taspIterate BoI B R₀ T M W m ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2
            ≤ (∑ j : Fin d, |W j (Real.toNNReal t) ω - W j (taspGridTime T M m) ω| * C) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ ≤ (d : ℝ) * C ^ 2 * ∑ j : Fin d,
                (W j (Real.toNNReal t) ω - W j (taspGridTime T M m) ω) ^ 2 := hcs
          _ ≤ Ke_pt * brownianMaxGridIncSq W T M ω :=
              mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ Ke_pt)
    dsimp only [RHS]
    exact hfive.trans (by linarith)
  have hbdd_all : ∀ ω, BddAbove ((fun t ↦
      ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
        eulerItoGridProcess BoI B R₀ T M W t ω‖ ^ 2) '' Set.Icc 0 T) := fun ω ↦
    ⟨RHS ω, by rintro _ ⟨t, ht, rfl⟩; exact hpt_val ω t ht⟩
  have hpt_sup : ∀ ω,
      sSup ((fun t ↦
        ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          eulerItoGridProcess BoI B R₀ T M W t ω‖ ^ 2) '' Set.Icc 0 T) ≤ RHS ω := fun ω ↦
    csSup_le ⟨_, 0, ⟨le_rfl, hT.le⟩, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hpt_val ω t ht)
  have hsup_nonneg : ∀ ω, 0 ≤ sSup ((fun t ↦
      ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
        eulerItoGridProcess BoI B R₀ T M W t ω‖ ^ 2) '' Set.Icc 0 T) := fun ω ↦
    (sq_nonneg _).trans (le_csSup (hbdd_all ω) ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩)
  have hsup_meas : AEStronglyMeasurable (fun ω ↦ sSup ((fun t ↦
      ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
        eulerItoGridProcess BoI B R₀ T M W t ω‖ ^ 2) '' Set.Icc 0 T)) P :=
    (measurable_sSup_taspTraj_sub_eulerIto hmeas hcont hBoI_meas hB_meas
      R₀ hT hM hRk_meas hbdd_all).aestronglyMeasurable
  have hsup_int : Integrable (fun ω ↦ sSup ((fun t ↦
      ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
        eulerItoGridProcess BoI B R₀ T M W t ω‖ ^ 2) '' Set.Icc 0 T)) P :=
    hRHS_int.mono' hsup_meas (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hsup_nonneg ω)]
      exact hpt_sup ω)
  refine ⟨hsup_int, (integral_mono hsup_int hRHS_int hpt_sup).trans ?_⟩
  dsimp only [RHS]
  have h12 : Integrable (fun ω ↦
      taspErrorQuadDiagSup BoI B R₀ T M W ω + taspErrorCrossHigherSup BoI B R₀ T M W ω) P :=
    hA_bound.1.add hB_bound.1
  have h123 : Integrable (fun ω ↦
      taspErrorQuadDiagSup BoI B R₀ T M W ω + taspErrorCrossHigherSup BoI B R₀ T M W ω +
        taspErrorCorrectionSup BoI B R₀ T M W ω) P :=
    h12.add hC_bound.1
  have h1234 : Integrable (fun ω ↦
      taspErrorQuadDiagSup BoI B R₀ T M W ω + taspErrorCrossHigherSup BoI B R₀ T M W ω +
        taspErrorCorrectionSup BoI B R₀ T M W ω + Kd * δ ^ 2) P :=
    h123.add (integrable_const _)
  rw [integral_const_mul,
    integral_add h1234 (hE_int.const_mul Ke_pt),
    integral_add h123 (integrable_const _),
    integral_add h12 hC_bound.1,
    integral_add hA_bound.1 hB_bound.1,
    integral_const, integral_const_mul]
  simp only [smul_eq_mul, probReal_univ, one_mul]
  have hδ_pow1 : δ ≤ T ^ ε * δ ^ (1 - ε) := by
    have h1 : (δ / T) ^ (1 : ℝ) ≤ (δ / T) ^ (1 - ε) :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hδ_pos hT) (div_le_one_of_le₀ hδ_le_T hT.le)
        (by linarith)
    rw [Real.rpow_one, Real.div_rpow hδ_pos.le hT.le] at h1
    have h2 : δ ≤ (δ ^ (1 - ε) / T ^ (1 - ε)) * T := (div_le_iff₀ hT).mp h1
    have hT_split : T / T ^ (1 - ε) = T ^ ε := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hT _).ne', ← Real.rpow_add hT, add_sub_cancel,
        Real.rpow_one]
    have h2' : (δ ^ (1 - ε) / T ^ (1 - ε)) * T = (T / T ^ (1 - ε)) * δ ^ (1 - ε) := by ring
    calc
      δ ≤ (T / T ^ (1 - ε)) * δ ^ (1 - ε) := by linarith [h2']
      _ = T ^ ε * δ ^ (1 - ε) := by rw [hT_split]
  have hδ_pow2 : δ ^ 2 ≤ T ^ (1 + ε) * δ ^ (1 - ε) := by
    have hT_split : T ^ (1 + ε) = T * T ^ ε := (Real.rpow_add hT 1 ε).trans (by simp)
    calc
      δ ^ 2 = δ * δ := sq δ
      _ ≤ T * (T ^ ε * δ ^ (1 - ε)) := mul_le_mul hδ_le_T hδ_pow1 hδ_pos.le hT.le
      _ = T ^ (1 + ε) * δ ^ (1 - ε) := by rw [hT_split]; ring
  have hA2 : ∫ ω, taspErrorQuadDiagSup BoI B R₀ T M W ω ∂P ≤ Ka * δ := hA_bound.2
  have hB2 : ∫ ω, taspErrorCrossHigherSup BoI B R₀ T M W ω ∂P ≤
      3 * (Kb1 * δ + Kb2 * δ ^ 2 + Kb3 * δ ^ 2) := hB_bound.2
  have hC2 : ∫ ω, taspErrorCorrectionSup BoI B R₀ T M W ω ∂P ≤ Kc * δ ^ 2 := hC_bound.2
  have hE_mul : Ke_pt * ∫ ω, brownianMaxGridIncSq W T M ω ∂P ≤ Ke * δ ^ (1 - ε) := by
    have hmul := mul_le_mul_of_nonneg_left hE_bound (by positivity : 0 ≤ Ke_pt)
    dsimp only [Ke]
    linarith
  have hsum5 : ∫ ω, taspErrorQuadDiagSup BoI B R₀ T M W ω ∂P +
      ∫ ω, taspErrorCrossHigherSup BoI B R₀ T M W ω ∂P +
      ∫ ω, taspErrorCorrectionSup BoI B R₀ T M W ω ∂P + Kd * δ ^ 2 +
      Ke_pt * ∫ ω, brownianMaxGridIncSq W T M ω ∂P ≤
      (Ka + 3 * Kb1) * δ + (3 * Kb2 + 3 * Kb3 + Kc + Kd) * δ ^ 2 + Ke * δ ^ (1 - ε) := by
    linarith [hA2, hB2, hC2, hE_mul]
  have h1_term : (Ka + 3 * Kb1) * δ ≤ (Ka + 3 * Kb1) * (T ^ ε * δ ^ (1 - ε)) :=
    mul_le_mul_of_nonneg_left hδ_pow1 (by positivity : 0 ≤ Ka + 3 * Kb1)
  have h2_term : (3 * Kb2 + 3 * Kb3 + Kc + Kd) * δ ^ 2 ≤
      (3 * Kb2 + 3 * Kb3 + Kc + Kd) * (T ^ (1 + ε) * δ ^ (1 - ε)) :=
    mul_le_mul_of_nonneg_left hδ_pow2 (by positivity : 0 ≤ 3 * Kb2 + 3 * Kb3 + Kc + Kd)
  have hfinal : 5 * ((Ka + 3 * Kb1) * δ + (3 * Kb2 + 3 * Kb3 + Kc + Kd) * δ ^ 2 +
      Ke * δ ^ (1 - ε)) ≤ C_lem1 * δ ^ (1 - ε) := by
    calc
      5 * ((Ka + 3 * Kb1) * δ + (3 * Kb2 + 3 * Kb3 + Kc + Kd) * δ ^ 2 + Ke * δ ^ (1 - ε))
        ≤ 5 * ((Ka + 3 * Kb1) * (T ^ ε * δ ^ (1 - ε)) +
            (3 * Kb2 + 3 * Kb3 + Kc + Kd) * (T ^ (1 + ε) * δ ^ (1 - ε)) +
            Ke * δ ^ (1 - ε)) := by
          gcongr
      _ = C_lem1 * δ ^ (1 - ε) := by
          dsimp only [C_lem1]
          ring
  exact (mul_le_mul_of_nonneg_left hsum5 (by norm_num)).trans hfinal

/-- **Lemma 1** (`main_new.tex`, `lines 254–260`; proof in `Appendix B`, `lines 490–532`):
under `Assumptions 1 and 2` (`IsFrobeniusLipschitzCoeff` and `IsFrobeniusBoundedCoeff`), for
every $\epsilon \in (0, 1)$, there exists an explicit constant $C_{\mathrm{lem1}} \ge 0$
independent of $M \ge 1$ such that the S-TaSP trajectory $\hat{R}(t)$ and the Euler–Itô grid
process $R_\delta(t)$ satisfy
$$\mathbb{E}\left[\sup_{0 \le t \le T} \|\hat{R}(t) - R_\delta(t)\|_F^2\right]
  \le C_{\mathrm{lem1}}\, \delta^{1 - \epsilon}.$$ -/
theorem lemma1_tasp_sub_eulerIto_bound {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    ∃ C_lem1 : ℝ, 0 ≤ C_lem1 ∧ ∀ {M : ℕ}, 1 ≤ M →
      Integrable (fun ω ↦ sSup ((fun t ↦
        ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          eulerItoGridProcess BoI B R₀ T M W t ω‖ ^ 2) '' Set.Icc 0 T)) P ∧
      ∫ ω, sSup ((fun t ↦
        ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          eulerItoGridProcess BoI B R₀ T M W t ω‖ ^ 2) '' Set.Icc 0 T) ∂P ≤
        C_lem1 * (taspStepSize T M) ^ (1 - ε) := by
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
  have hC' : IsFrobeniusBoundedCoeff BoI' B' C :=
    isFrobeniusBoundedCoeff_of_eq_on_SO hBoI_eq hB_eq hC
  obtain ⟨C_lem1, hC_lem1_nn, hbound⟩ := lemma1_tasp_sub_eulerIto_bound_measurable
    hW hcont hBoI'_meas hB'_meas hSkew' hC' R₀ hT hε0 hε1
  refine ⟨C_lem1, hC_lem1_nn, fun {M} hM ↦ ?_⟩
  have hM_bound := hbound hM
  have htraj : ∀ t ω, taspTraj BoI' B' R₀ T M W t ω = taspTraj BoI B R₀ T M W t ω :=
    taspTraj_eq_of_eq_on_SO hBoI_eq hB_eq R₀ T M W
  have heuler : ∀ t ω, eulerItoGridProcess BoI' B' R₀ T M W t ω =
      eulerItoGridProcess BoI B R₀ T M W t ω :=
    eulerItoGridProcess_eq_of_eq_on_SO hBoI_eq hB_eq R₀ T M W
  simp_rw [htraj, heuler] at hM_bound
  exact hM_bound

end Papers.arxiv_2504_12650
