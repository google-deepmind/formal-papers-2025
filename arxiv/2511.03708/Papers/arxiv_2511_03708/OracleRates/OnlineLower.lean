module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Jiang, Cong Ma, "The Adaptivity
   Barrier in Batched Nonparametric Bandits: Sharp Characterization of the Price of Unknown
   Margin", arXiv:2511.03708, https://arxiv.org/abs/2511.03708. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03708.OracleRates.TwoPointTop

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Shared Micro-Ball Regret Helpers and Online Oracle Minimax Lower Bound

Formalizes the sign-flip averaging helper `sum_sign_avg_sigma`, the micro-ball regret decomposition
`hardBandit_regret_ge_microBalls`, and the universal `M`-independent online lower bound
`oracleRegret_online_lower_bound` (`c_on * T^{1 - γ(α)} ≤ oracleRegret`).

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):
- Section 2.2
- Appendix A.4
-/

public section

open Function MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2511_03708

/-! ### Sign-flip averaging and micro-ball regret decomposition -/

section OnlineOracleLower

private theorem sum_sign_avg_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (F : (ι → Bool) → ℝ) :
    2 * ∑ σ : ι → Bool, F σ =
      ∑ σ : ι → Bool, (F (Function.update σ i false) + F (Function.update σ i true)) := by
  let flip : (ι → Bool) → (ι → Bool) := fun σ ↦ Function.update σ i (!σ i)
  have hflip_invol : ∀ σ, flip (flip σ) = σ := fun σ ↦ by
    ext j; by_cases hj : j = i <;> simp [flip, hj]
  have hbij : ∑ σ ∈ Finset.univ.filter (fun σ : ι → Bool ↦ σ i = true), F σ =
      ∑ σ ∈ Finset.univ.filter (fun σ : ι → Bool ↦ σ i = false), F (flip σ) := by
    refine Finset.sum_bij (fun σ _ ↦ flip σ)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [(Finset.mem_filter.mp hσ).2, flip]⟩)
      (fun σ₁ _ σ₂ _ h ↦ by simpa [hflip_invol] using congrArg flip h)
      (fun τ hτ ↦ ⟨flip τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [(Finset.mem_filter.mp hτ).2, flip]⟩, hflip_invol τ⟩)
      (fun σ _ ↦ by simp [hflip_invol])
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : ι → Bool ↦ σ i = false) F
  have hnot : (Finset.univ.filter fun σ : ι → Bool ↦ ¬ σ i = false) =
      Finset.univ.filter (fun σ : ι → Bool ↦ σ i = true) := by
    ext σ; simp
  rw [hnot, hbij] at hsplit
  have hsum_up (b : Bool) :
      ∑ σ : ι → Bool, F (Function.update σ i b) =
        2 * ∑ σ ∈ Finset.univ.filter (fun σ : ι → Bool ↦ σ i = false),
          F (Function.update σ i b) := by
    have hs := Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : ι → Bool ↦ σ i = false)
      (fun σ ↦ F (Function.update σ i b))
    rw [hnot] at hs
    have hbij2 : ∑ σ ∈ Finset.univ.filter (fun σ : ι → Bool ↦ σ i = true),
          F (Function.update σ i b) =
        ∑ σ ∈ Finset.univ.filter (fun σ : ι → Bool ↦ σ i = false),
          F (Function.update σ i b) := by
      refine Finset.sum_bij (fun σ _ ↦ flip σ)
        (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [(Finset.mem_filter.mp hσ).2, flip]⟩)
        (fun σ₁ _ σ₂ _ h ↦ by simpa [hflip_invol] using congrArg flip h)
        (fun τ hτ ↦ ⟨flip τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [(Finset.mem_filter.mp hτ).2, flip]⟩, hflip_invol τ⟩)
        (fun σ _ ↦ by
          congr 1; ext j; by_cases hj : j = i <;> simp [flip, hj])
    rw [hbij2, ← two_mul] at hs; exact hs.symm
  have hfa : ∑ σ ∈ Finset.univ.filter (fun σ : ι → Bool ↦ σ i = false), F σ =
      ∑ σ ∈ Finset.univ.filter (fun σ : ι → Bool ↦ σ i = false), F (Function.update σ i false) :=
    Finset.sum_congr rfl fun σ hσ ↦ by
      congr 1; ext j; by_cases hj : j = i <;> simp [hj, (Finset.mem_filter.mp hσ).2]
  have htr : ∑ σ ∈ Finset.univ.filter (fun σ : ι → Bool ↦ σ i = false), F (flip σ) =
      ∑ σ ∈ Finset.univ.filter (fun σ : ι → Bool ↦ σ i = false), F (Function.update σ i true) :=
    Finset.sum_congr rfl fun σ hσ ↦ by
      congr 1; ext j; by_cases hj : j = i <;> simp [flip, hj, (Finset.mem_filter.mp hσ).2]
  rw [Finset.sum_add_distrib, hsum_up false, hsum_up true, ← hfa, ← htr]
  linarith

/-- Rademacher sign-pair averaging across all stripe configurations `σ`. -/
theorem sum_sign_avg_sigma {M : ℕ} (N : Fin M → ℕ)
    (m : Fin M) (j : Fin (N m)) (F : (∀ k : Fin M, Fin (N k) → Bool) → ℝ) :
    2 * ∑ σ : ∀ k : Fin M, Fin (N k) → Bool, F σ =
      ∑ σ : ∀ k : Fin M, Fin (N k) → Bool,
        (F (Function.update σ m (Function.update (σ m) j false)) +
         F (Function.update σ m (Function.update (σ m) j true))) := by
  let e : (∀ k : Fin M, Fin (N k) → Bool) ≃ ((Σ k : Fin M, Fin (N k)) → Bool) :=
    ⟨fun σ p ↦ σ p.1 p.2, fun τ k j ↦ τ ⟨k, j⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have he_upd (σ : ∀ k, Fin (N k) → Bool) (b : Bool) :
      e (Function.update σ m (Function.update (σ m) j b)) =
        Function.update (e σ) ⟨m, j⟩ b := by
    ext ⟨k, j'⟩
    by_cases hk : k = m
    · subst hk; by_cases hj' : j' = j <;> simp [e, hj']
    · simp [e, hk, show (⟨k, j'⟩ : Σ k, Fin (N k)) ≠ ⟨m, j⟩ from
        fun h ↦ hk (congrArg Sigma.fst h)]
  have h1 := sum_sign_avg_eq ⟨m, j⟩ (fun τ ↦ F (e.symm τ))
  rw [← Fintype.sum_equiv e (fun σ ↦ F σ) (fun τ ↦ F (e.symm τ)) (fun σ ↦ by simp)] at h1
  rw [← Fintype.sum_equiv e
    (fun σ ↦ F (Function.update σ m (Function.update (σ m) j false)) +
      F (Function.update σ m (Function.update (σ m) j true)))
    (fun τ ↦ F (e.symm (Function.update τ ⟨m, j⟩ false)) +
      F (e.symm (Function.update τ ⟨m, j⟩ true)))
    (fun σ ↦ by simp [← he_upd])] at h1
  exact h1

/-- Lower bound on `expectedRegret` by summed micro-ball error probabilities. -/
theorem hardBandit_regret_ge_microBalls {d M_lay M T : ℕ} (S_lay : StripeLayout d M_lay)
    {β L_lip : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip)
    (S : ∀ m : Fin M_lay, Finset (Fin (S_lay.numCells m)))
    (σ : ∀ m : Fin M_lay, Fin (S_lay.numCells m) → Bool) (i : Fin M_lay)
    (pol : BatchedPolicy d M T) (m : Fin M_lay) (hm : m ≤ i) (TSet : Finset (Fin T))
    (E : Fin T → Fin (S_lay.numCells m) → Set (PolicySeed T × SampleSpace d T))
    (hE_meas : ∀ t ∈ TSet, ∀ j ∈ S m, MeasurableSet (E t j))
    (hE_sub : ∀ t ∈ TSet, ∀ j ∈ S m, E t j ⊆
      {p : PolicySeed T × SampleSpace d T | (p.2 t).1 ∈ S_lay.microBall m j ∧
        ((runPolicy pol p.1 p.2).2 t).2.1 ≠ σ m j}) :
    let μ := (seedMeasure T).prod (Measure.pi fun _ : Fin T ↦
      roundLaw (S_lay.hardBandit hβ0 hL S σ i))
    S_lay.stripeDelta β L_lip m * ∑ t ∈ TSet, ∑ j ∈ S m, μ.real (E t j) ≤
      expectedRegret (S_lay.hardBandit hβ0 hL S σ i) pol := by
  intro μ
  let P := S_lay.hardBandit hβ0 hL S σ i
  let δm := S_lay.stripeDelta β L_lip m
  have hδm_pos : 0 < δm := S_lay.stripeDelta_pos β hL m
  have hint_t : ∀ t : Fin T, Integrable
      (fun p : PolicySeed T × SampleSpace d T ↦
        optReward P (p.2 t).1 - meanReward P ((runPolicy pol p.1 p.2).2 t).2.1 (p.2 t).1) μ := by
    intro t
    refine Integrable.of_mem_Icc 0 1 ?_
      (Filter.Eventually.of_forall fun p ↦ optReward_sub_meanReward_mem_Icc P _ _)
    have hx : Measurable fun p : PolicySeed T × SampleSpace d T ↦ (p.2 t).1 :=
      measurable_fst.comp ((measurable_pi_apply t).comp measurable_snd)
    have ha : Measurable fun p : PolicySeed T × SampleSpace d T ↦
        ((runPolicy pol p.1 p.2).2 t).2.1 :=
      measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply t).comp
        (measurable_snd.comp (measurable_runPolicy pol))))
    have hm_eq : (fun p : PolicySeed T × SampleSpace d T ↦
          optReward P (p.2 t).1 - meanReward P ((runPolicy pol p.1 p.2).2 t).2.1 (p.2 t).1) =
        fun p ↦ optReward P (p.2 t).1 -
          (if ((runPolicy pol p.1 p.2).2 t).2.1 = true then
            meanReward P true (p.2 t).1 else meanReward P false (p.2 t).1) := by
      ext p; cases ((runPolicy pol p.1 p.2).2 t).2.1 <;> simp
    rw [hm_eq]
    exact ((measurable_optReward P |>.comp hx).sub (Measurable.ite
      (measurableSet_eq_fun ha (measurable_const : Measurable fun _ ↦ true))
      ((measurable_meanReward P true).comp hx)
      ((measurable_meanReward P false).comp hx))).aemeasurable
  have hreg_sum : expectedRegret P pol = ∑ t : Fin T, ∫ p,
      (optReward P (p.2 t).1 - meanReward P ((runPolicy pol p.1 p.2).2 t).2.1 (p.2 t).1) ∂μ := by
    rw [expectedRegret_def, ← integral_finsetSum _ fun t _ ↦ hint_t t]
  have hsub_sum : ∑ t ∈ TSet, ∫ p,
      (optReward P (p.2 t).1 - meanReward P ((runPolicy pol p.1 p.2).2 t).2.1 (p.2 t).1) ∂μ ≤
      expectedRegret P pol := by
    rw [hreg_sum]
    exact Finset.sum_le_univ_sum_of_nonneg fun t ↦
      integral_nonneg fun p ↦ (optReward_sub_meanReward_mem_Icc P _ _).1
  have hpt : ∀ t ∈ TSet, δm * ∑ j ∈ S m, μ.real (E t j) ≤ ∫ p,
      (optReward P (p.2 t).1 - meanReward P ((runPolicy pol p.1 p.2).2 t).2.1 (p.2 t).1) ∂μ := by
    intro t ht
    let g : PolicySeed T × SampleSpace d T → ℝ := fun p ↦
      ∑ j ∈ S m, (E t j).indicator (fun _ ↦ δm) p
    have hg_int : Integrable g μ :=
      integrable_finsetSum _ fun j hj ↦ (integrable_const δm).indicator (hE_meas t ht j hj)
    have hg_eval : ∫ p, g p ∂μ = δm * ∑ j ∈ S m, μ.real (E t j) := by
      rw [integral_finsetSum _ fun j hj ↦ (integrable_const δm).indicator (hE_meas t ht j hj),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [integral_indicator_const δm (hE_meas t ht j hj), smul_eq_mul, mul_comm]
    rw [← hg_eval]
    refine integral_mono hg_int (hint_t t) fun p ↦ ?_
    by_cases hex : ∃ j ∈ S m, p ∈ E t j
    · rcases hex with ⟨j₀, hj₀, hp0⟩
      have hdisj : ∀ j ∈ S m, j ≠ j₀ → p ∉ E t j := fun j hj hne hp ↦
        Set.disjoint_left.mp (S_lay.disjoint_microBall (fun h ↦ hne (by cases h; rfl)))
          (hE_sub t ht j hj hp).1 (hE_sub t ht j₀ hj₀ hp0).1
      have hg_eq : g p = δm := by
        dsimp [g]
        rw [Finset.sum_eq_single j₀ (fun j hj hne ↦ Set.indicator_of_notMem (hdisj j hj hne) _)
          (fun h ↦ absurd hj₀ h), Set.indicator_of_mem hp0]
      rw [hg_eq]
      rcases hE_sub t ht j₀ hj₀ hp0 with ⟨hxB, hne⟩
      have hpos := S_lay.hardPosReward_on_microBall hβ0 L_lip S σ i hxB
      simp only [hm, hj₀, and_self, ↓reduceIte] at hpos
      have ht_rew : meanReward P true (p.2 t).1 =
          1 / 2 + (if σ m j₀ then (1 : ℝ) else -1) * δm := by
        simpa [P, StripeLayout.meanReward_hardBandit_true] using hpos
      have hf_rew : meanReward P false (p.2 t).1 = 1 / 2 :=
        S_lay.meanReward_hardBandit_false hβ0 hL S σ i _
      rw [optReward_def, ht_rew, hf_rew]
      cases hσ : σ m j₀ <;> cases ha : ((runPolicy pol p.1 p.2).2 t).2.1
      · simp [hσ, ha] at hne
      · simp only [hσ, Bool.false_eq_true, ↓reduceIte] at ht_rew ⊢
        rw [ht_rew, max_eq_right (by linarith : (1 / 2 : ℝ) + (-1 : ℝ) * δm ≤ 1 / 2)]
        linarith
      · simp only [hσ, ↓reduceIte] at ht_rew ⊢
        rw [hf_rew, max_eq_left (by linarith : (1 / 2 : ℝ) ≤ 1 / 2 + (1 : ℝ) * δm)]
        linarith
      · simp [hσ, ha] at hne
    · push Not at hex
      have hg0 : g p = 0 := Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (hex j hj) _
      rw [hg0]
      exact (optReward_sub_meanReward_mem_Icc P _ _).1
  calc δm * ∑ t ∈ TSet, ∑ j ∈ S m, μ.real (E t j)
      = ∑ t ∈ TSet, δm * ∑ j ∈ S m, μ.real (E t j) := Finset.mul_sum _ _ _
    _ ≤ ∑ t ∈ TSet, ∫ p, (optReward P (p.2 t).1 -
          meanReward P ((runPolicy pol p.1 p.2).2 t).2.1 (p.2 t).1) ∂μ :=
        Finset.sum_le_sum hpt
    _ ≤ expectedRegret P pol := hsub_sum

private def joinRoundSample {d T : ℕ} (t : Fin T)
    (ωp : Fin t.val → (Fin d → ℝ) × ℝ × ℝ) (x : Fin d → ℝ) : SampleSpace d T :=
  fun s ↦ if hs : s.val < t.val then ωp ⟨s.val, hs⟩ else if s = t then (x, 0, 0) else (0, 0, 0)

private theorem measurable_joinRoundSample {d T : ℕ} (t : Fin T) :
    Measurable (fun q : (Fin t.val → (Fin d → ℝ) × ℝ × ℝ) × (Fin d → ℝ) ↦
      joinRoundSample t q.1 q.2) := Measurable.of_eval fun s ↦ by
  by_cases hs : s.val < t.val
  · simp only [joinRoundSample, hs, ↓reduceDIte]
    exact (measurable_pi_apply _).comp measurable_fst
  · by_cases hst : s = t
    · subst hst
      simp only [joinRoundSample, lt_irrefl, ↓reduceDIte, ↓reduceIte]
      exact measurable_snd.prodMk measurable_const
    · simp only [joinRoundSample, hs, ↓reduceDIte, hst, ↓reduceIte]
      exact measurable_const

private def splitRoundSample {d T : ℕ} (t : Fin T) (ω : SampleSpace d T) :
    (Fin t.val → (Fin d → ℝ) × ℝ × ℝ) × (Fin d → ℝ) :=
  (fun s ↦ ω ⟨s.val, lt_trans s.isLt t.isLt⟩, (ω t).1)

private theorem measurable_splitRoundSample {d T : ℕ} (t : Fin T) :
    Measurable (splitRoundSample (d := d) t) :=
  (Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
    (measurable_fst.comp (measurable_pi_apply t))

private theorem map_fullMeasure_splitRound {d T : ℕ} (P : ContextualBandit d) (t : Fin T) :
    ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)).map
        (fun p : PolicySeed T × SampleSpace d T ↦
          ((p.1, (splitRoundSample t p.2).1), (splitRoundSample t p.2).2)) =
      (prefixSampleLaw P T t.val).prod P.covariateLaw := by
  let p : Fin T → Prop := fun s ↦ s.val < t.val
  let R := (Fin d → ℝ) × ℝ × ℝ
  let e₁ : {s : Fin T // p s} ≃ Fin t.val := ⟨fun s ↦ ⟨s.1.val, s.2⟩,
    fun i ↦ ⟨⟨i.val, lt_trans i.isLt t.isLt⟩, i.isLt⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₂ : {s : Fin T // ¬ p s} ≃ Fin (T - t.val) := ⟨fun s ↦ ⟨s.1.val - t.val, by omega⟩,
    fun s ↦ ⟨⟨t.val + s.val, by omega⟩, by dsimp [p]; omega⟩,
    fun s ↦ Subtype.ext (Fin.ext (Nat.add_sub_cancel' (Nat.not_lt.mp s.2))),
    fun s ↦ Fin.ext (Nat.add_sub_cancel_left t.val s.val)⟩
  let e := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin T ↦ R) p).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin t.val ↦ R) e₁).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (T - t.val) ↦ R) e₂))
  have hfull : (Measure.pi fun _ : Fin T ↦ roundLaw P).map e =
      (Measure.pi fun _ : Fin t.val ↦ roundLaw P).prod
        (Measure.pi fun _ : Fin (T - t.val) ↦ roundLaw P) :=
    (((measurePreserving_piCongrLeft (fun _ : Fin t.val ↦ roundLaw P) e₁).prod
      (measurePreserving_piCongrLeft (fun _ : Fin (T - t.val) ↦ roundLaw P) e₂)).comp
        (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin T ↦ roundLaw P) p)).map_eq
  let s₀ : Fin (T - t.val) := ⟨0, Nat.sub_pos_of_lt t.isLt⟩
  have hfst : (roundLaw P).map Prod.fst = P.covariateLaw := by
    rw [roundLaw_def]; exact Measure.fst_compProd P.covariateLaw P.rewardKernel
  have hm2 : Measurable (fun ω₂ : Fin (T - t.val) → R ↦ (ω₂ s₀).1) :=
    measurable_fst.comp (measurable_pi_apply s₀)
  have hmap2 : (Measure.pi fun _ : Fin (T - t.val) ↦ roundLaw P).map
      (fun ω₂ : Fin (T - t.val) → R ↦ (ω₂ s₀).1) = P.covariateLaw := by
    change (Measure.pi fun _ : Fin (T - t.val) ↦ roundLaw P).map (Prod.fst ∘ Function.eval s₀) = _
    rw [← Measure.map_map measurable_fst (measurable_pi_apply s₀),
      (measurePreserving_eval (fun _ : Fin (T - t.val) ↦ roundLaw P) s₀).map_eq, hfst]
  have hseq : splitRoundSample (d := d) t = Prod.map id (fun ω₂ ↦ (ω₂ s₀).1) ∘ e :=
    funext fun ω ↦ Prod.ext
      (funext fun s ↦ by
        change ω ⟨↑s, _⟩ = (Equiv.piCongrLeft (fun _ ↦ R) e₁) (fun x ↦ ω x.1) s
        rw [Equiv.piCongrLeft_apply_eq_cast]; rfl)
      (by
        change (ω t).1 = ((Equiv.piCongrLeft (fun _ ↦ R) e₂) (fun x ↦ ω x.1) s₀).1
        rw [Equiv.piCongrLeft_apply_eq_cast]; simp [e₂, s₀])
  have hsplit : (Measure.pi fun _ : Fin T ↦ roundLaw P).map (splitRoundSample (d := d) t) =
      (Measure.pi fun _ : Fin t.val ↦ roundLaw P).prod P.covariateLaw := by
    rw [hseq, ← Measure.map_map (measurable_id.prodMap hm2) e.measurable, hfull,
      ← Measure.map_prod_map _ _ measurable_id hm2, Measure.map_id, hmap2]
  change ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)).map
      (MeasurableEquiv.prodAssoc.symm ∘ Prod.map id (splitRoundSample (d := d) t)) = _
  rw [← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (measurable_id.prodMap (measurable_splitRoundSample t)),
    ← Measure.map_prod_map _ _ measurable_id (measurable_splitRoundSample t), Measure.map_id,
    hsplit, prefixSampleLaw_def]
  exact ((measurePreserving_prodAssoc (seedMeasure T)
    (Measure.pi fun _ : Fin t.val ↦ roundLaw P) P.covariateLaw).symm
      MeasurableEquiv.prodAssoc).map_eq

private theorem round_leCam_microBall_lower_bound {d M_lay M T : ℕ} (hM : 1 ≤ M) (hMT : M ≤ T)
    (S_lay : StripeLayout d M_lay) {β L_lip : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip)
    (S : ∀ m : Fin M_lay, Finset (Fin (S_lay.numCells m)))
    (σ : ∀ m : Fin M_lay, Fin (S_lay.numCells m) → Bool) (i k : Fin M_lay)
    (pol : BatchedPolicy d M T) (j : Fin (S_lay.numCells k)) (t : Fin T) :
    let PMinus := S_lay.hardBandit hβ0 hL S (Function.update σ k (Function.update (σ k) j false)) i
    let PPlus := S_lay.hardBandit hβ0 hL S (Function.update σ k (Function.update (σ k) j true)) i
    let μMinus : Measure (PolicySeed T × SampleSpace d T) :=
      (seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw PMinus)
    let μPlus : Measure (PolicySeed T × SampleSpace d T) :=
      (seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw PPlus)
    S_lay.cellWidth k ^ d * (1 - √((t.val : ℝ) * S_lay.cellWidth k ^ (2 * β + d))) ≤
      μPlus.real {p | (p.2 t).1 ∈ S_lay.microBall k j ∧ ((runPolicy pol p.1 p.2).2 t).2.1 ≠ true} +
      μMinus.real {p | (p.2 t).1 ∈ S_lay.microBall k j ∧
        ((runPolicy pol p.1 p.2).2 t).2.1 ≠ false} := by
  intro PMinus PPlus μMinus μPlus
  let Pfx := Fin t.val → (Fin d → ℝ) × ℝ × ℝ
  let ψ : PolicySeed T × SampleSpace d T → (PolicySeed T × Pfx) × (Fin d → ℝ) :=
    fun p ↦ ((p.1, (splitRoundSample t p.2).1), (splitRoundSample t p.2).2)
  have hψ_meas : Measurable ψ :=
    (measurable_fst.prodMk ((measurable_splitRoundSample t).fst.comp measurable_snd)).prodMk
      ((measurable_splitRoundSample t).snd.comp measurable_snd)
  let armR : (PolicySeed T × Pfx) × (Fin d → ℝ) → Bool := fun r ↦
    ((runPolicy pol r.1.1 (joinRoundSample t r.1.2 r.2)).2 t).2.1
  have harmR_meas : Measurable armR :=
    measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply t).comp (measurable_snd.comp
      ((measurable_runPolicy pol).comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_joinRoundSample t).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))))))
  have harm_agree (p : PolicySeed T × SampleSpace d T) :
      armR (ψ p) = ((runPolicy pol p.1 p.2).2 t).2.1 := by
    let ω₁ := p.2
    let ω₂ := joinRoundSample t (splitRoundSample t ω₁).1 (splitRoundSample t ω₁).2
    have hpref : ∀ s : Fin T, s.val < t.val → ω₂ s = ω₁ s := fun s hs ↦ by
      simp [ω₂, joinRoundSample, splitRoundSample, hs]
    have hcov_t : (ω₂ t).1 = (ω₁ t).1 := by
      simp [ω₂, joinRoundSample, splitRoundSample]
    let B : Finset (Fin M) := Finset.univ.filter fun b : Fin M ↦
      t.val < (runPolicy pol p.1 ω₁).1 b.succ
    have hB_ne : B.Nonempty := ⟨⟨M - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [show (⟨M - 1, by omega⟩ : Fin M).succ = Fin.last M from Fin.ext (by simp; omega),
        runPolicy_grid_last hM]
      exact t.isLt⟩⟩
    let b := B.min' hB_ne
    have hb_succ : t.val < (runPolicy pol p.1 ω₁).1 b.succ :=
      (Finset.mem_filter.mp (Finset.min'_mem B hB_ne)).2
    have hb_cast : (runPolicy pol p.1 ω₁).1 b.castSucc ≤ t.val := by
      rcases Nat.eq_zero_or_pos b.val with hb0 | hb_pos
      · rw [show b.castSucc = 0 from Fin.ext (by simp [hb0]), runPolicy_grid_zero]
        exact Nat.zero_le _
      · let bp : Fin M := ⟨b.val - 1, by omega⟩
        by_contra hlt; push Not at hlt
        have hmem : bp ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rwa [show bp.succ = b.castSucc from Fin.ext (by simp [bp]; omega)]⟩
        have hle := Finset.min'_le B bp hmem
        change b.val ≤ b.val - 1 at hle; omega
    have hpref_eq := runPolicy_prefix_eq hMT pol t.val p.1 (fun s hs ↦ (hpref s hs).symm)
    have hb2_cast : (runPolicy pol p.1 ω₂).1 b.castSucc = (runPolicy pol p.1 ω₁).1 b.castSucc :=
      ((hpref_eq.1 b.castSucc).2 hb_cast).symm
    have hb2_succ : (runPolicy pol p.1 ω₂).1 b.succ = (runPolicy pol p.1 ω₁).1 b.succ :=
      (hpref_eq.2.1 b hb_cast).symm
    have hmask : maskObs ((runPolicy pol p.1 ω₂).1 b.castSucc) (runPolicy pol p.1 ω₂).2 =
        maskObs ((runPolicy pol p.1 ω₁).1 b.castSucc) (runPolicy pol p.1 ω₁).2 :=
      (maskObs_runPolicy_eq_of_prefix hMT pol t.val p.1 (fun s hs ↦ (hpref s hs).symm) b
        hb_cast).symm
    have hctx : maskCtx t (fun s ↦ (ω₂ s).1) = maskCtx t (fun s ↦ (ω₁ s).1) := funext fun s ↦ by
      rw [maskCtx_apply, maskCtx_apply]
      by_cases hs : s ≤ t
      · rcases eq_or_lt_of_le hs with rfl | hlt
        · simp [hcov_t]
        · simp [hs, hpref s hlt]
      · simp [hs]
    change ((runPolicy pol p.1 ω₂).2 t).2.1 = ((runPolicy pol p.1 ω₁).2 t).2.1
    rw [runPolicy_arm_eq hMT pol p.1 ω₂ b (hb2_cast ▸ hb_cast) (hb2_succ ▸ hb_succ),
      runPolicy_arm_eq hMT pol p.1 ω₁ b hb_cast hb_succ, hctx, hmask]
  let E_X : Set (Fin d → ℝ) := S_lay.microBall k j
  have hEX_meas : MeasurableSet E_X := S_lay.measurableSet_microBall k j
  let C : Bool → (Fin d → ℝ) → Set (PolicySeed T × Pfx) := fun b x ↦ {q | armR (q, x) ≠ b}
  have hC_meas (b : Bool) (x : Fin d → ℝ) : MeasurableSet (C b x) :=
    (measurableSet_eq_fun (harmR_meas.comp (measurable_prodMk_right (y := x)))
      (measurable_const : Measurable fun _ ↦ b)).compl
  let μ' := prefixSampleLaw PMinus T t.val
  let ν' := prefixSampleLaw PPlus T t.val
  have hmap (P : ContextualBandit d) (hP : P.covariateLaw = S_lay.hardCovariateLaw) :
      ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)).map ψ =
        (prefixSampleLaw P T t.val).prod S_lay.hardCovariateLaw := by
    have := map_fullMeasure_splitRound P t; rwa [hP] at this
  have hdecomp (P : ContextualBandit d) (hP : P.covariateLaw = S_lay.hardCovariateLaw) (b : Bool) :
      let μ := (seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)
      let f := fun x ↦ E_X.indicator (fun x ↦ (prefixSampleLaw P T t.val).real (C b x)) x
      μ.real {p | (p.2 t).1 ∈ E_X ∧ ((runPolicy pol p.1 p.2).2 t).2.1 ≠ b} =
        ∫ x, f x ∂S_lay.hardCovariateLaw ∧ Integrable f S_lay.hardCovariateLaw := by
    intro μ f
    let B := (Prod.snd ⁻¹' E_X) ∩ {r | armR r ≠ b}
    have hB : MeasurableSet B := (hEX_meas.preimage measurable_snd).inter
      (measurableSet_eq_fun harmR_meas (measurable_const : Measurable fun _ ↦ b)).compl
    have hpre : {p : PolicySeed T × SampleSpace d T |
        (p.2 t).1 ∈ E_X ∧ ((runPolicy pol p.1 p.2).2 t).2.1 ≠ b} = ψ ⁻¹' B := Set.ext fun p ↦ by
      change (p.2 t).1 ∈ E_X ∧ ((runPolicy pol p.1 p.2).2 t).2.1 ≠ b ↔
        (p.2 t).1 ∈ E_X ∧ armR (ψ p) ≠ b
      rw [harm_agree p]
    have hint : Integrable (B.indicator (fun _ ↦ (1 : ℝ)))
        ((prefixSampleLaw P T t.val).prod S_lay.hardCovariateLaw) :=
      (integrable_const (1 : ℝ)).indicator hB
    have hsect (x : Fin d → ℝ) :
        ∫ q, B.indicator (fun _ ↦ (1 : ℝ)) (q, x) ∂prefixSampleLaw P T t.val = f x := by
      change ∫ q, ((fun q ↦ (q, x)) ⁻¹' B).indicator 1 q ∂prefixSampleLaw P T t.val = f x
      rw [integral_indicator_one (hB.preimage measurable_prodMk_right)]
      dsimp only [f]; by_cases hx : x ∈ E_X
      · rw [Set.indicator_of_mem hx]; congr 1
        exact Set.ext fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
      · rw [Set.indicator_of_notMem hx,
          show (fun q ↦ (q, x)) ⁻¹' B = ∅ from Set.ext fun _ ↦ ⟨fun h ↦ hx h.1, False.elim⟩,
          measureReal_empty]
    refine ⟨?_, hint.integral_prod_right.congr (Filter.Eventually.of_forall hsect)⟩
    rw [hpre, measureReal_def, ← Measure.map_apply hψ_meas hB, hmap P hP, ← measureReal_def,
      ← integral_indicator_one hB]
    change ∫ z, B.indicator (fun _ ↦ (1 : ℝ)) z ∂
      ((prefixSampleLaw P T t.val).prod S_lay.hardCovariateLaw) = _
    rw [integral_prod_symm _ hint]
    exact integral_congr_ae (Filter.Eventually.of_forall hsect)
  rcases hdecomp PPlus (S_lay.hardBandit_covariateLaw hβ0 hL S _ i) true with ⟨hP1, hf1⟩
  rcases hdecomp PMinus (S_lay.hardBandit_covariateLaw hβ0 hL S _ i) false with ⟨hP2, hf2⟩
  have hpt (x : Fin d → ℝ) : 1 - probTvDist μ' ν' ≤ ν'.real (C true x) + μ'.real (C false x) := by
    have hunion : C true x ∪ C false x = Set.univ := Set.ext fun q ↦ by
      simp only [Set.mem_union, C, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      cases armR (q, x) <;> simp
    have hdisj : Disjoint (C true x) (C false x) := Set.disjoint_left.2 fun q h1 h2 ↦ by
      cases h : armR (q, x) <;> simp [C, h] at h1 h2
    have hsum (m : Measure _) [IsProbabilityMeasure m] :
        m.real (C true x) + m.real (C false x) = 1 := by
      rw [← measureReal_union hdisj (hC_meas false x), hunion, measureReal_def, measure_univ,
        ENNReal.toReal_one]
    linarith [abs_le.1 (abs_measureReal_sub_le_probTvDist μ' ν' (hC_meas true x)), hsum μ']
  let c : ℝ := 1 - probTvDist μ' ν'
  have htv := probTvDist_prefixSampleLaw_hardBandit_le S_lay hβ0 hL S σ i k j T t.val
  have hc_le : 1 - √((t.val : ℝ) * S_lay.cellWidth k ^ (2 * β + d)) ≤ c := by dsimp [c]; linarith
  have hle_int : S_lay.cellWidth k ^ d * c ≤
      ∫ x, E_X.indicator (fun x ↦ ν'.real (C true x)) x ∂S_lay.hardCovariateLaw +
        ∫ x, E_X.indicator (fun x ↦ μ'.real (C false x)) x ∂S_lay.hardCovariateLaw := by
    rw [← integral_add hf1 hf2]
    calc S_lay.cellWidth k ^ d * c
        = S_lay.hardCovariateLaw.real E_X * c := by
          rw [S_lay.hardCovariateLaw_real_microBall k j]
      _ = ∫ x, E_X.indicator (fun _ ↦ c) x ∂S_lay.hardCovariateLaw := by
          rw [integral_indicator_const c hEX_meas, smul_eq_mul]
      _ ≤ _ := integral_mono ((integrable_const c).indicator hEX_meas) (hf1.add hf2) fun x ↦ by
          dsimp only [Pi.add_apply]; by_cases hx : x ∈ E_X
          · simp only [Set.indicator_of_mem hx]; exact hpt x
          · simp [Set.indicator_of_notMem hx]
  rw [hP1, hP2]
  exact (mul_le_mul_of_nonneg_left hc_le (pow_nonneg (S_lay.cellWidth_pos k).le d)).trans hle_int

/-- Membership of `batchGamma d β α` in `[gMin d β, gMax d β]` for finite `α ≤ d / β`. -/
theorem batchGamma_mem_Icc {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β) (_hβ1 : β ≤ 1)
    {α : ℝ≥0∞} (hα : α ≠ ⊤) (hα_le : α.toReal ≤ (d : ℝ) / β) :
    batchGamma d β α ∈ Set.Icc (gMin d β) (gMax d β) := by
  have hmem : batchGamma d β α ∈ gammaInterval d β := by
    refine batchGamma_mem_gammaInterval hd hβ0 ?_
    lift α to ℝ≥0 using hα with a
    rw [ENNReal.coe_toReal] at hα_le
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hα_le
  rwa [gammaInterval_def] at hmem

/-- **Universal `M`-independent online lower bound**: for ALL `1 ≤ d`, `1 ≤ M ≤ T`, and ALL
finite `α ≤ d / β`, `c_on * T^{1 - γ(α)} ≤ oracleRegret`. -/
theorem oracleRegret_online_lower_bound {d M T : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) (hMT : M ≤ T)
    {β L cLow cHigh δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hδ₀_gap : δ₀ < bumpConst β L * (2 : ℝ) ^ (-β))
    (hD₀ : (3 : ℝ) * bumpConst β L ^ (-(d : ℝ) / β) ≤ D₀)
    {α : ℝ≥0∞} (hα_top : α ≠ ⊤) (hα_le : α.toReal ≤ (d : ℝ) / β) :
    ((1 / 8 : ℝ) * bumpConst β L * (16 : ℝ) ^ (-(2 * β + (d : ℝ)))) *
        (T : ℝ) ^ (1 - batchGamma d β α) ≤
      oracleRegret d M T β L cLow cHigh δ₀ D₀ α := by
  have hT : 1 ≤ T := le_trans hM hMT
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  let γ := batchGamma d β α
  have hγ_mem := batchGamma_mem_Icc hd hβ0 hβ1 hα_top hα_le
  have hγ_pos : 0 < γ := lt_of_lt_of_le (gMin_pos hd hβ0) hγ_mem.1
  have hγ_lt1 : γ < 1 := lt_of_le_of_lt hγ_mem.2 (gMax_lt_one hd hβ0)
  let z₁ : ℕ := Nat.ceil ((4 * (T : ℝ)) ^ (1 / (2 * β + (d : ℝ))))
  have hz₁_ge1 : 1 ≤ z₁ := Nat.ceil_pos.mpr (by positivity)
  let z : Fin 2 → ℕ := fun m ↦ if m.val = 0 then 1 else z₁
  have hz : ∀ m, 1 ≤ z m := fun m ↦ by dsimp [z]; split_ifs <;> [exact le_rfl; exact hz₁_ge1]
  let S_lay := splitStripeSpec d 2 hd (by norm_num) z hz
  have hw1_eq : S_lay.cellWidth 1 = ((2 * z₁ : ℕ) : ℝ)⁻¹ := by
    rw [StripeLayout.cellWidth_def, splitStripeSpec_invWidth, splitStripeSpec_subdiv]
    simp [z]
  have hw1_pos : 0 < S_lay.cellWidth 1 := S_lay.cellWidth_pos 1
  have hZ1_eq : (S_lay.numCells 1 : ℝ) = (1 / 2 : ℝ) * (S_lay.cellWidth 1)⁻¹ ^ d := by
    rw [StripeLayout.numCells_eq, splitStripeSpec_invWidth, splitStripeSpec_subdiv]
    simp only [Fin.val_one, one_ne_zero, ↓reduceIte, z, hw1_eq, inv_inv, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 by rfl, Nat.mul_one]
    calc (z₁ : ℝ) * (2 * (z₁ : ℝ)) ^ (d - 1)
        = (1 / 2 : ℝ) * ((2 * (z₁ : ℝ)) * (2 * (z₁ : ℝ)) ^ (d - 1)) := by ring
      _ = (1 / 2 : ℝ) * (2 * (z₁ : ℝ)) ^ d := by
          rw [← pow_succ' _ (d - 1), Nat.sub_add_cancel hd]
  let s₁ : ℕ := Nat.ceil ((2 : ℝ)⁻¹ * (S_lay.cellWidth 1)⁻¹ ^ ((d : ℝ) - α.toReal * β))
  have hs1_le_Z1 : s₁ ≤ S_lay.numCells 1 := by
    refine Nat.ceil_le.mpr ?_
    rw [hZ1_eq]
    have hwinv_ge1 : 1 ≤ (S_lay.cellWidth 1)⁻¹ :=
      one_le_inv₀ hw1_pos |>.mpr (S_lay.cellWidth_le_one 1)
    have hexp_le : (d : ℝ) - α.toReal * β ≤ (d : ℝ) := by
      have : 0 ≤ α.toReal * β := mul_nonneg ENNReal.toReal_nonneg hβ0.le
      linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le hwinv_ge1 hexp_le
    rw [Real.rpow_natCast] at hpow
    linarith
  obtain ⟨S₁, _, hS1_card⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (S_lay.numCells 1))))
    (by simpa using hs1_le_Z1)
  let S : ∀ m : Fin 2, Finset (Fin (S_lay.numCells m)) := fun m ↦ if h : m = 1 then h ▸ S₁ else ∅
  have hS1_eq : S 1 = S₁ := by simp [S]
  have hS_card : ∀ m : Fin 2, 1 ≤ m.val →
      ((S m).card : ℝ) ≤ (2 : ℝ)⁻¹ * (S_lay.cellWidth m)⁻¹ ^ ((d : ℝ) - α.toReal * β) + 1 := by
    intro m hm
    have hm1 : m = 1 := Fin.ext (by omega)
    subst hm1
    rw [hS1_eq, hS1_card]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hP_mem : ∀ σ : ∀ m : Fin 2, Fin (S_lay.numCells m) → Bool,
      S_lay.hardBandit hβ0 hL S σ 1 ∈ envClass d β L cLow cHigh δ₀ D₀ α := fun σ ↦
    hardBandit_mem_envClass_oracle hd (by norm_num) z hz hβ0 hβ1 hL hcLow_pos hcLow hcHigh hδ₀
      hδ₀_gap hD₀ hα_top hα_le (fun m₁ m₂ hm1 hlt ↦ by omega) S hS_card σ
  rw [oracleRegret_def]
  refine le_csInf ⟨_, ⟨constFalsePolicy d M T, rfl⟩⟩ ?_
  rintro y ⟨pol, rfl⟩
  let N_card : ℕ := Fintype.card (∀ m : Fin 2, Fin (S_lay.numCells m) → Bool)
  have hN_pos : (0 : ℝ) < N_card := Nat.cast_pos.mpr Fintype.card_pos
  let supR := sSup ((fun P ↦ expectedRegret P pol) '' envClass d β L cLow cHigh δ₀ D₀ α)
  have hbdd := sSup_expectedRegret_bddAbove β L cLow cHigh δ₀ D₀ α pol
  have hsum_sup : ∑ σ : ∀ m : Fin 2, Fin (S_lay.numCells m) → Bool,
      expectedRegret (S_lay.hardBandit hβ0 hL S σ 1) pol ≤ (N_card : ℝ) * supR := by
    calc _ ≤ ∑ _σ : ∀ m : Fin 2, Fin (S_lay.numCells m) → Bool, supR :=
          Finset.sum_le_sum fun σ _ ↦ le_csSup hbdd ⟨_, hP_mem σ, rfl⟩
      _ = (N_card : ℝ) * supR := by simp [N_card]
  have hTV_bnd : ∀ t : Fin T, √((t.val : ℝ) * S_lay.cellWidth 1 ^ (2 * β + d)) ≤ 1 / 2 := fun t ↦ by
    have hz1_ge : (4 * (T : ℝ)) ^ (1 / (2 * β + (d : ℝ))) ≤ (z₁ : ℝ) := Nat.le_ceil _
    have hpow : 4 * (T : ℝ) ≤ (z₁ : ℝ) ^ (2 * β + (d : ℝ)) := by
      have h1 := Real.rpow_le_rpow (by positivity) hz1_ge (by positivity : 0 ≤ 2 * β + (d : ℝ))
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one] at h1
    have hw_ub : S_lay.cellWidth 1 ^ (2 * β + (d : ℝ)) ≤ 1 / (4 * (T : ℝ)) := by
      rw [hw1_eq, Real.inv_rpow (by positivity), inv_eq_one_div, Nat.cast_mul, Nat.cast_ofNat]
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      calc 4 * (T : ℝ) ≤ (z₁ : ℝ) ^ (2 * β + (d : ℝ)) := hpow
        _ ≤ (2 * (z₁ : ℝ)) ^ (2 * β + (d : ℝ)) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have ht_le : (t.val : ℝ) ≤ T := by exact_mod_cast t.isLt.le
    have hmul : (t.val : ℝ) * S_lay.cellWidth 1 ^ (2 * β + d) ≤ 1 / 4 := by
      calc (t.val : ℝ) * S_lay.cellWidth 1 ^ (2 * β + (d : ℝ))
          ≤ (T : ℝ) * (1 / (4 * (T : ℝ))) := mul_le_mul ht_le hw_ub (by positivity) hT_pos.le
        _ = 1 / 4 := by field_simp [hT_pos.ne']
    exact (Real.sqrt_le_sqrt hmul).trans_eq (by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)])
  have hsum_reg : (N_card : ℝ) *
      (S_lay.stripeDelta β L 1 * ((T : ℝ) * ((S 1).card : ℝ) * (1 / 4 : ℝ) *
        S_lay.cellWidth 1 ^ d)) ≤
      ∑ σ : ∀ m : Fin 2, Fin (S_lay.numCells m) → Bool,
        expectedRegret (S_lay.hardBandit hβ0 hL S σ 1) pol := by
    let regTerm : (∀ m : Fin 2, Fin (S_lay.numCells m) → Bool) →
        Fin T → Fin (S_lay.numCells 1) → ℝ :=
      fun σ t j ↦
        ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦
          roundLaw (S_lay.hardBandit hβ0 hL S σ 1))).real
          {p | (p.2 t).1 ∈ S_lay.microBall 1 j ∧ ((runPolicy pol p.1 p.2).2 t).2.1 ≠ σ 1 j}
    have hreg_σ : ∀ σ, S_lay.stripeDelta β L 1 * ∑ t : Fin T, ∑ j ∈ S 1, regTerm σ t j ≤
        expectedRegret (S_lay.hardBandit hβ0 hL S σ 1) pol := fun σ ↦
      hardBandit_regret_ge_microBalls S_lay hβ0 hL S σ 1 pol 1 le_rfl Finset.univ
        (fun t j ↦ {p | (p.2 t).1 ∈ S_lay.microBall 1 j ∧
          ((runPolicy pol p.1 p.2).2 t).2.1 ≠ σ 1 j})
        (fun t _ j _ ↦ by
          have hx : Measurable fun p : PolicySeed T × SampleSpace d T ↦ (p.2 t).1 :=
            measurable_fst.comp ((measurable_pi_apply t).comp measurable_snd)
          have ha : Measurable fun p : PolicySeed T × SampleSpace d T ↦
              ((runPolicy pol p.1 p.2).2 t).2.1 :=
            measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply t).comp
              (measurable_snd.comp (measurable_runPolicy pol))))
          exact (hx (S_lay.measurableSet_microBall 1 j)).inter
            (measurableSet_eq_fun ha measurable_const).compl)
        (fun _ _ _ _ ↦ Subset.rfl)
    have hpair_avg : ∀ t : Fin T, ∀ j ∈ S 1,
        (N_card : ℝ) * ((1 / 4 : ℝ) * S_lay.cellWidth 1 ^ d) ≤
          ∑ σ : ∀ m : Fin 2, Fin (S_lay.numCells m) → Bool, regTerm σ t j := fun t j _ ↦ by
      have havg := sum_sign_avg_sigma S_lay.numCells 1 j (fun σ ↦ regTerm σ t j)
      have hpt : ∀ σ : ∀ m : Fin 2, Fin (S_lay.numCells m) → Bool,
          (1 / 2 : ℝ) * S_lay.cellWidth 1 ^ d ≤
            regTerm (Function.update σ 1 (Function.update (σ 1) j false)) t j +
            regTerm (Function.update σ 1 (Function.update (σ 1) j true)) t j := fun σ ↦ by
        have hlc := round_leCam_microBall_lower_bound hM hMT S_lay hβ0 hL S σ 1 1 pol j t
        dsimp only at hlc
        have ht_bnd := hTV_bnd t
        have h1 : (1 / 2 : ℝ) * S_lay.cellWidth 1 ^ d ≤
            S_lay.cellWidth 1 ^ d * (1 - √((t.val : ℝ) * S_lay.cellWidth 1 ^ (2 * β + d))) := by
          rw [mul_comm (1 / 2 : ℝ)]
          exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hw1_pos.le d)
        have hf_eq : regTerm (Function.update σ 1 (Function.update (σ 1) j false)) t j =
            ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw
              (S_lay.hardBandit hβ0 hL S (Function.update σ 1 (Function.update (σ 1) j false))
                1))).real
              {p | (p.2 t).1 ∈ S_lay.microBall 1 j ∧
                ((runPolicy pol p.1 p.2).2 t).2.1 ≠ false} := by
          dsimp only [regTerm]; simp
        have ht_eq : regTerm (Function.update σ 1 (Function.update (σ 1) j true)) t j =
            ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw
              (S_lay.hardBandit hβ0 hL S (Function.update σ 1 (Function.update (σ 1) j true))
                1))).real
              {p | (p.2 t).1 ∈ S_lay.microBall 1 j ∧
                ((runPolicy pol p.1 p.2).2 t).2.1 ≠ true} := by
          dsimp only [regTerm]; simp
        rw [hf_eq, ht_eq]
        linarith
      have hsum_pt : (N_card : ℝ) * ((1 / 2 : ℝ) * S_lay.cellWidth 1 ^ d) ≤
          ∑ σ : ∀ m : Fin 2, Fin (S_lay.numCells m) → Bool,
            (regTerm (Function.update σ 1 (Function.update (σ 1) j false)) t j +
             regTerm (Function.update σ 1 (Function.update (σ 1) j true)) t j) := by
        calc (N_card : ℝ) * ((1 / 2 : ℝ) * S_lay.cellWidth 1 ^ d)
            = ∑ _σ : ∀ m : Fin 2, Fin (S_lay.numCells m) → Bool,
                ((1 / 2 : ℝ) * S_lay.cellWidth 1 ^ d) := by simp [N_card]
          _ ≤ _ := Finset.sum_le_sum fun σ _ ↦ hpt σ
      linarith
    calc (N_card : ℝ) * (S_lay.stripeDelta β L 1 *
            ((T : ℝ) * ((S 1).card : ℝ) * (1 / 4 : ℝ) * S_lay.cellWidth 1 ^ d))
        = S_lay.stripeDelta β L 1 * ∑ _t : Fin T, ∑ _j ∈ S 1,
            ((N_card : ℝ) * ((1 / 4 : ℝ) * S_lay.cellWidth 1 ^ d)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ S_lay.stripeDelta β L 1 * ∑ t : Fin T, ∑ j ∈ S 1,
            ∑ σ : ∀ m : Fin 2, Fin (S_lay.numCells m) → Bool, regTerm σ t j :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦
              Finset.sum_le_sum fun j hj ↦ hpair_avg t j hj) (S_lay.stripeDelta_pos β hL 1).le
      _ = S_lay.stripeDelta β L 1 *
            ∑ σ : ∀ m : Fin 2, Fin (S_lay.numCells m) → Bool,
              ∑ t : Fin T, ∑ j ∈ S 1, regTerm σ t j := by
            congr 1
            trans ∑ t : Fin T, ∑ σ : ∀ m : Fin 2, Fin (S_lay.numCells m) → Bool,
                ∑ j ∈ S 1, regTerm σ t j
            · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            · exact Finset.sum_comm
      _ = ∑ σ : ∀ m : Fin 2, Fin (S_lay.numCells m) → Bool,
            S_lay.stripeDelta β L 1 * ∑ t : Fin T, ∑ j ∈ S 1, regTerm σ t j := by
            rw [Finset.mul_sum]
      _ ≤ ∑ σ : ∀ m : Fin 2, Fin (S_lay.numCells m) → Bool,
            expectedRegret (S_lay.hardBandit hβ0 hL S σ 1) pol :=
            Finset.sum_le_sum fun σ _ ↦ hreg_σ σ
  have hsup_ge : S_lay.stripeDelta β L 1 *
      ((T : ℝ) * ((S 1).card : ℝ) * (1 / 4 : ℝ) * S_lay.cellWidth 1 ^ d) ≤ supR :=
    le_of_mul_le_mul_left (hsum_reg.trans hsum_sup) hN_pos
  have hD_pos : 0 < 2 * β + (d : ℝ) := by positivity
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hD_ge1 : 1 ≤ 2 * β + (d : ℝ) := by linarith
  have hw1_lb : (16 : ℝ)⁻¹ * (T : ℝ) ^ (-(1 / (2 * β + (d : ℝ)))) ≤ S_lay.cellWidth 1 := by
    have hbase_ge1 : 1 ≤ (4 * (T : ℝ)) ^ (1 / (2 * β + (d : ℝ))) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hz1_ub : (z₁ : ℝ) ≤ 2 * (4 * (T : ℝ)) ^ (1 / (2 * β + (d : ℝ))) := by
      have := Nat.ceil_lt_add_one (a := (4 * (T : ℝ)) ^ (1 / (2 * β + (d : ℝ)))) (by positivity)
      dsimp [z₁]; linarith
    have h4_le : (4 : ℝ) ^ (1 / (2 * β + (d : ℝ))) ≤ 4 := by
      calc (4 : ℝ) ^ (1 / (2 * β + (d : ℝ)))
          ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
            ((div_le_one hD_pos).mpr hD_ge1)
        _ = 4 := Real.rpow_one 4
    have h2z_ub : (2 * (z₁ : ℝ)) ≤ 16 * (T : ℝ) ^ (1 / (2 * β + (d : ℝ))) := by
      calc 2 * (z₁ : ℝ)
          ≤ 4 * (4 * (T : ℝ)) ^ (1 / (2 * β + (d : ℝ))) := by linarith
        _ = 4 * ((4 : ℝ) ^ (1 / (2 * β + (d : ℝ))) * (T : ℝ) ^ (1 / (2 * β + (d : ℝ)))) := by
            rw [Real.mul_rpow (by norm_num) hT_pos.le]
        _ ≤ 4 * (4 * (T : ℝ) ^ (1 / (2 * β + (d : ℝ)))) := by gcongr
        _ = 16 * (T : ℝ) ^ (1 / (2 * β + (d : ℝ))) := by ring
    rw [hw1_eq, Nat.cast_mul, Nat.cast_ofNat, Real.rpow_neg hT_pos.le, ← mul_inv]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)
  have hS1_lb : (2 : ℝ)⁻¹ * (S_lay.cellWidth 1)⁻¹ ^ ((d : ℝ) - α.toReal * β) ≤
      ((S 1).card : ℝ) := by
    rw [hS1_eq, hS1_card]; exact Nat.le_ceil _
  have hw_exp : S_lay.cellWidth 1 ^ β * (S_lay.cellWidth 1)⁻¹ ^ ((d : ℝ) - α.toReal * β) *
      S_lay.cellWidth 1 ^ d = S_lay.cellWidth 1 ^ (γ * (2 * β + (d : ℝ))) := by
    rw [Real.inv_rpow hw1_pos.le, ← Real.rpow_neg hw1_pos.le, ← Real.rpow_natCast _ d,
      ← Real.rpow_add hw1_pos, ← Real.rpow_add hw1_pos]
    congr 1
    dsimp [γ]; rw [batchGamma_def]; field_simp [hD_pos.ne']; ring
  have hw_pow_lb : (16 : ℝ) ^ (-(2 * β + (d : ℝ))) * (T : ℝ) ^ (-γ) ≤
      S_lay.cellWidth 1 ^ (γ * (2 * β + (d : ℝ))) := by
    have hexp_pos : 0 ≤ γ * (2 * β + (d : ℝ)) := by positivity
    have hpow := Real.rpow_le_rpow (by positivity) hw1_lb hexp_pos
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hT_pos.le _),
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
      ← Real.rpow_mul hT_pos.le] at hpow
    have hrew : -(1 / (2 * β + (d : ℝ))) * (γ * (2 * β + (d : ℝ))) = -γ := by
      field_simp [hD_pos.ne']
    have h16_le : (16 : ℝ) ^ (-(2 * β + (d : ℝ))) ≤
        (16 : ℝ) ^ (-(γ * (2 * β + (d : ℝ)))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : γ * (2 * β + (d : ℝ)) ≤ 1 * (2 * β + (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hγ_lt1.le hD_pos.le
        linarith)
    rw [hrew] at hpow
    exact (mul_le_mul_of_nonneg_right h16_le (Real.rpow_nonneg hT_pos.le _)).trans hpow
  have hT_comb : (T : ℝ) * (T : ℝ) ^ (-γ) = (T : ℝ) ^ (1 - γ) := by
    rw [← Real.rpow_one_add' hT_pos.le (by linarith [hγ_lt1]), sub_eq_add_neg]
  have hfin : ((1 / 8 : ℝ) * bumpConst β L * (16 : ℝ) ^ (-(2 * β + (d : ℝ)))) *
      (T : ℝ) ^ (1 - γ) ≤ supR := by
    calc ((1 / 8 : ℝ) * bumpConst β L * (16 : ℝ) ^ (-(2 * β + (d : ℝ)))) * (T : ℝ) ^ (1 - γ)
        = bumpConst β L * ((T : ℝ) * (2 : ℝ)⁻¹ * (1 / 4 : ℝ) *
            ((16 : ℝ) ^ (-(2 * β + (d : ℝ))) * (T : ℝ) ^ (-γ))) := by
            rw [← hT_comb]; ring
      _ ≤ bumpConst β L * ((T : ℝ) * (2 : ℝ)⁻¹ * (1 / 4 : ℝ) *
            S_lay.cellWidth 1 ^ (γ * (2 * β + (d : ℝ)))) := by
            gcongr; exact (bumpConst_pos β hL).le
      _ = (bumpConst β L * S_lay.cellWidth 1 ^ β) *
            ((T : ℝ) * ((2 : ℝ)⁻¹ * (S_lay.cellWidth 1)⁻¹ ^ ((d : ℝ) - α.toReal * β)) *
              (1 / 4 : ℝ) * S_lay.cellWidth 1 ^ d) := by
            rw [← hw_exp]; ring
      _ ≤ S_lay.stripeDelta β L 1 *
            ((T : ℝ) * ((S 1).card : ℝ) * (1 / 4 : ℝ) * S_lay.cellWidth 1 ^ d) := by
            rw [S_lay.stripeDelta_def]
            gcongr
            exact mul_nonneg (bumpConst_pos β hL).le (Real.rpow_nonneg hw1_pos.le _)
      _ ≤ supR := hsup_ge
  exact hfin


end OnlineOracleLower

end Papers.arxiv_2511_03708
