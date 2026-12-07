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

public import Papers.arxiv_2511_03708.Algorithm.RegretUpperBound
public import Papers.arxiv_2511_03708.LowerBound.PrefixTV
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Moments.SubGaussian

/-!
# Universal Lower Bound and Supercritical (`α = ∞`) Oracle Minimax Rate

Formalizes:
1. Shared oracle regret `sSup`/`csInf` wrappers (`oracleRegret_le_sSup`,
   `oracleRegret_le_of_policy`, `sSup_expectedRegret_bddAbove`) and universal two-point
   constant-instance lower bounds `one_half_le_oracleRegret` (`1 / 2 ≤ R_T*(α)`) and
   `one_le_regretInflation` (`1 ≤ RI`).
2. Infinite-margin (`α = ∞`) round-robin elimination lemma `lemma_se_mab`
   and oracle minimax rate `proposition_oracle_rate_top` (`1 / 2 ≤ R_T*(∞) ≤ c₂ log T`).

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):
- Section 2.2
- Appendix A.1
-/

public section

open Function MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2511_03708

/-! ### Shared policy/averaging helpers and universal two-point lower bound -/

section UniversalTwoPoint

/-- Baseline constant-arm policy pulling arm `false` with unit initial batches. -/
def constFalsePolicy (d M T : ℕ) : BatchedPolicy d M T where
  nextEnd b _ _ := b.val + 1
  chooseArm _ _ _ _ := false
  measurable_nextEnd _ := measurable_const
  measurable_chooseArm _ := measurable_const

/-- `constFalsePolicy` has a fixed batch grid. -/
theorem constFalsePolicy_isFixedGrid (d M T : ℕ) :
    (constFalsePolicy d M T).IsFixedGrid := by
  rw [BatchedPolicy.isFixedGrid_iff]
  intro _ _ _ _ _
  rfl

private noncomputable def constDetBandit {d : ℕ} (hd : 1 ≤ d) (r1 r2 : ℝ)
    (hr1 : r1 ∈ Set.Icc (0 : ℝ) 1) (hr2 : r2 ∈ Set.Icc (0 : ℝ) 1) : ContextualBandit d where
  covariateLaw := (equalStripeSpec d 1 hd le_rfl (fun _ ↦ 1) (fun _ ↦ le_rfl)).hardCovariateLaw
  rewardKernel := Kernel.const (Fin d → ℝ) (Measure.dirac (r1, r2))
  isProbabilityMeasure_covariateLaw := inferInstance
  support_covariateLaw :=
    (equalStripeSpec d 1 hd le_rfl (fun _ ↦ 1) (fun _ ↦ le_rfl)).hardCovariateLaw_compl_unitCube
  isMarkovKernel_rewardKernel := inferInstance
  support_rewardKernel _ := by
    rw [Kernel.const_apply, Measure.dirac_apply' _ (measurableSet_Icc.prod measurableSet_Icc).compl]
    have hmem : (r1, r2) ∉ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ := fun h ↦ h ⟨hr1, hr2⟩
    rw [Set.indicator_of_notMem hmem]

private theorem meanReward_constDetBandit {d : ℕ} (hd : 1 ≤ d) {r1 r2 : ℝ}
    (hr1 : r1 ∈ Set.Icc (0 : ℝ) 1) (hr2 : r2 ∈ Set.Icc (0 : ℝ) 1) (k : Bool) (x : Fin d → ℝ) :
    meanReward (constDetBandit hd r1 r2 hr1 hr2) k x = if k then r1 else r2 := by
  rw [meanReward_def]
  change ∫ y : ℝ × ℝ, (if k then y.1 else y.2) ∂(Measure.dirac (r1, r2)) = _
  rw [integral_dirac]

private theorem constDetBandit_mem_envClass {d : ℕ} (hd : 1 ≤ d) {β L cLow cHigh δ₀ D₀ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hD₀ : 0 < D₀) (α : ℝ≥0∞) {r1 r2 : ℝ}
    (hr1 : r1 ∈ Set.Icc (0 : ℝ) 1) (hr2 : r2 ∈ Set.Icc (0 : ℝ) 1) (hgap : |r1 - r2| = 1) :
    constDetBandit hd r1 r2 hr1 hr2 ∈ envClass d β L cLow cHigh δ₀ D₀ α := by
  rw [mem_envClass_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact hasBoundedDensity_equalStripeSpec hd le_rfl (fun _ ↦ 1) (fun _ ↦ le_rfl)
      hcLow_pos hcLow hcHigh
  · rw [isHolderSmooth_def]
    refine ⟨hβ0, hβ1, hL, fun k x _ x' _ ↦ ?_⟩
    rw [meanReward_constDetBandit hd hr1 hr2 k x, meanReward_constDetBandit hd hr1 hr2 k x',
      sub_self, abs_zero]
    exact mul_nonneg hL.le (Real.rpow_nonneg (norm_nonneg _) _)
  · rw [hasMargin_def]
    refine ⟨hδ₀, hD₀, fun δ hδ ↦ ?_⟩
    have hemp : {x : Fin d → ℝ |
        0 < |meanReward (constDetBandit hd r1 r2 hr1 hr2) true x -
            meanReward (constDetBandit hd r1 r2 hr1 hr2) false x| ∧
          |meanReward (constDetBandit hd r1 r2 hr1 hr2) true x -
            meanReward (constDetBandit hd r1 r2 hr1 hr2) false x| ≤ δ} = ∅ := by
      ext x
      simp only [meanReward_constDetBandit, ↓reduceIte, Bool.false_eq_true, hgap, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro _
      exact lt_of_le_of_lt hδ.2 hδ₀.2
    rw [hemp, measureReal_empty]
    cases α with
    | top => rw [marginBound_top]
    | coe a => rw [marginBound_coe]; exact mul_nonneg hD₀.le (Real.rpow_nonneg hδ.1 _)

/-- Worst-case policy regret over `envClass` is bounded above by `T`. -/
theorem sSup_expectedRegret_bddAbove {d M T : ℕ} (β L cLow cHigh δ₀ D₀ : ℝ) (α : ℝ≥0∞)
    (pol : BatchedPolicy d M T) :
    BddAbove ((fun P ↦ expectedRegret P pol) '' envClass d β L cLow cHigh δ₀ D₀ α) :=
  ⟨(T : ℝ), by rintro y ⟨P, _, rfl⟩; exact (expectedRegret_mem_Icc P pol).2⟩

/-- Worst-case policy regret over `envClass` is at most `T`. -/
theorem sSup_expectedRegret_le_T {d M T : ℕ} (β L cLow cHigh δ₀ D₀ : ℝ) (α : ℝ≥0∞)
    (pol : BatchedPolicy d M T) :
    sSup ((fun P ↦ expectedRegret P pol) '' envClass d β L cLow cHigh δ₀ D₀ α) ≤ T := by
  by_cases hne : ((fun P ↦ expectedRegret P pol) '' envClass d β L cLow cHigh δ₀ D₀ α).Nonempty
  · exact csSup_le hne (by rintro y ⟨P, _, rfl⟩; exact (expectedRegret_mem_Icc P pol).2)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact Nat.cast_nonneg T

/-- `oracleRegret` is bounded above by the worst-case regret of any `M`-batch policy `pol`. -/
theorem oracleRegret_le_sSup {d M T : ℕ} (β L cLow cHigh δ₀ D₀ : ℝ) (α : ℝ≥0∞)
    (pol : BatchedPolicy d M T) :
    oracleRegret d M T β L cLow cHigh δ₀ D₀ α ≤
      sSup ((fun P ↦ expectedRegret P pol) '' envClass d β L cLow cHigh δ₀ D₀ α) := by
  rw [oracleRegret_def]
  refine csInf_le ⟨0, ?_⟩ ⟨pol, rfl⟩
  rintro y ⟨q, rfl⟩
  by_cases hne : ((fun P ↦ expectedRegret P q) '' envClass d β L cLow cHigh δ₀ D₀ α).Nonempty
  · rcases hne with ⟨z, P, _, rfl⟩
    exact (expectedRegret_mem_Icc P q).1.trans
      (le_csSup (sSup_expectedRegret_bddAbove β L cLow cHigh δ₀ D₀ α q) ⟨P, ‹_›, rfl⟩)
  · dsimp only
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- `oracleRegret` is at most `T`. -/
theorem oracleRegret_le_T {d M T : ℕ} (β L cLow cHigh δ₀ D₀ : ℝ) (α : ℝ≥0∞) :
    oracleRegret d M T β L cLow cHigh δ₀ D₀ α ≤ T :=
  (oracleRegret_le_sSup β L cLow cHigh δ₀ D₀ α (constFalsePolicy d M T)).trans
    (sSup_expectedRegret_le_T β L cLow cHigh δ₀ D₀ α (constFalsePolicy d M T))

/-- Witnessing `expectedRegret P pol ≤ B` for all `P ∈ envClass` bounds `oracleRegret` by `B`. -/
theorem oracleRegret_le_of_policy {d M T : ℕ} {β L cLow cHigh δ₀ D₀ : ℝ} {α : ℝ≥0∞}
    (pol : BatchedPolicy d M T) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ P ∈ envClass d β L cLow cHigh δ₀ D₀ α, expectedRegret P pol ≤ B) :
    oracleRegret d M T β L cLow cHigh δ₀ D₀ α ≤ B := by
  refine (oracleRegret_le_sSup β L cLow cHigh δ₀ D₀ α pol).trans ?_
  by_cases hne : ((fun P ↦ expectedRegret P pol) '' envClass d β L cLow cHigh δ₀ D₀ α).Nonempty
  · exact csSup_le hne (by rintro y ⟨P, hP, rfl⟩; exact hB P hP)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact hB0

/-- **Universal two-point constant-instance lower bound**: `1 / 2 ≤ oracleRegret` for ALL
`1 ≤ d`, `1 ≤ M ≤ T`, and ALL `α : ℝ≥0∞` (including `⊤`) under standard parameter assumptions. -/
theorem one_half_le_oracleRegret {d M T : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) (hMT : M ≤ T)
    {β L cLow cHigh δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hD₀ : 0 < D₀) (α : ℝ≥0∞) :
    1 / 2 ≤ oracleRegret d M T β L cLow cHigh δ₀ D₀ α := by
  have hT : 1 ≤ T := le_trans hM hMT
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let PPlus := constDetBandit hd 1 0 h11 h01
  let PMinus := constDetBandit hd 0 1 h01 h11
  have hPPlus : PPlus ∈ envClass d β L cLow cHigh δ₀ D₀ α :=
    constDetBandit_mem_envClass hd hβ0 hβ1 hL hcLow_pos hcLow hcHigh hδ₀ hD₀ α h11 h01
      (by norm_num)
  have hPMinus : PMinus ∈ envClass d β L cLow cHigh δ₀ D₀ α :=
    constDetBandit_mem_envClass hd hβ0 hβ1 hL hcLow_pos hcLow hcHigh hδ₀ hD₀ α h01 h11
      (by norm_num)
  let t₀ : Fin T := ⟨0, hT⟩
  let S_lay := equalStripeSpec d 1 hd le_rfl (fun _ ↦ 1) (fun _ ↦ le_rfl)
  let ρ : Measure (PolicySeed T × (Fin d → ℝ)) := (seedMeasure T).prod S_lay.hardCovariateLaw
  have : IsProbabilityMeasure ρ := inferInstance
  rw [oracleRegret_def]
  refine le_csInf ⟨_, ⟨constFalsePolicy d M T, rfl⟩⟩ ?_
  rintro y ⟨pol, rfl⟩
  let arm₀ : PolicySeed T × (Fin d → ℝ) → Bool := fun q ↦
    pol.chooseArm t₀ q.1 (fun ℓ ↦ if ℓ = t₀ then q.2 else 0) (fun _ ↦ (0, false, 0))
  have harm₀_meas : Measurable arm₀ := by
    have hX : Measurable fun q : PolicySeed T × (Fin d → ℝ) ↦ fun ℓ : Fin T ↦
        if ℓ = t₀ then q.2 else 0 :=
      Measurable.of_eval fun ℓ ↦ by
        by_cases h : ℓ = t₀
        · simp only [ite_eq_left_iff.mpr fun h' ↦ absurd h h']; exact measurable_snd
        · simp only [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]; exact measurable_const
    exact (pol.measurable_chooseArm t₀).comp (measurable_fst.prodMk (hX.prodMk measurable_const))
  have harm_eq (p : PolicySeed T × SampleSpace d T) :
      ((runPolicy pol p.1 p.2).2 t₀).2.1 = arm₀ (p.1, (p.2 t₀).1) := by
    have hlt : (runPolicy pol p.1 p.2).1 (⟨0, hM⟩ : Fin M).castSucc ≤ t₀.val ∧
        t₀.val < (runPolicy pol p.1 p.2).1 (⟨0, hM⟩ : Fin M).succ := by
      have hz := runPolicy_grid_zero pol p.1 p.2
      have hsm := runPolicy_grid_strictMono hMT pol p.1 p.2
      have h0s : (⟨0, hM⟩ : Fin M).castSucc < (⟨0, hM⟩ : Fin M).succ := Fin.mk_lt_mk.mpr zero_lt_one
      have h0 : (⟨0, hM⟩ : Fin M).castSucc = 0 := rfl
      have hlt0 := hsm h0s
      rw [h0, hz] at hlt0 ⊢
      exact ⟨Nat.zero_le _, hlt0⟩
    rw [runPolicy_arm_eq hMT pol p.1 p.2 ⟨0, hM⟩ hlt.1 hlt.2]
    have hmask0 : maskObs ((runPolicy pol p.1 p.2).1 (⟨0, hM⟩ : Fin M).castSucc)
        (runPolicy pol p.1 p.2).2 = fun _ ↦ (0, false, 0) := by
      have h0 : (⟨0, hM⟩ : Fin M).castSucc = 0 := rfl
      rw [h0, runPolicy_grid_zero]; ext ℓ <;> simp [maskObs_apply]
    have hctx0 : maskCtx t₀ (fun s ↦ (p.2 s).1) = fun ℓ ↦ if ℓ = t₀ then (p.2 t₀).1 else 0 := by
      ext ℓ c; rw [maskCtx_apply]
      by_cases hℓ : ℓ = t₀
      · subst hℓ; simp
      · have hnot : ¬ ℓ ≤ t₀ := fun h ↦ hℓ (Fin.ext (Nat.le_zero.mp (Fin.le_def.mp h)))
        simp [hℓ, hnot]
    rw [hmask0, hctx0]
  let φ : PolicySeed T × SampleSpace d T → PolicySeed T × (Fin d → ℝ) := fun p ↦ (p.1, (p.2 t₀).1)
  have hφ_meas : Measurable φ := measurable_fst.prodMk (measurable_fst.comp
    ((measurable_pi_apply t₀).comp measurable_snd))
  have hmap (P : ContextualBandit d) (hcov : P.covariateLaw = S_lay.hardCovariateLaw) :
      ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)).map φ = ρ := by
    have h1 : (Measure.pi fun _ : Fin T ↦ roundLaw P).map (fun ω : SampleSpace d T ↦ (ω t₀).1) =
        S_lay.hardCovariateLaw := by
      change (Measure.pi fun _ : Fin T ↦ roundLaw P).map (Prod.fst ∘ Function.eval t₀) = _
      rw [← Measure.map_map measurable_fst (measurable_pi_apply t₀),
        (measurePreserving_eval (fun _ : Fin T ↦ roundLaw P) t₀).map_eq,
        roundLaw_def]
      exact (Measure.fst_compProd P.covariateLaw P.rewardKernel).trans hcov
    have hm1 : Measurable (fun ω : SampleSpace d T ↦ (ω t₀).1) :=
      measurable_fst.comp (measurable_pi_apply t₀)
    have hφ_eq : φ = Prod.map id (fun ω : SampleSpace d T ↦ (ω t₀).1) := rfl
    rw [hφ_eq, ← Measure.map_prod_map _ _ measurable_id hm1, Measure.map_id, h1]
  have hreg_ge (P : ContextualBandit d) (hcov : P.covariateLaw = S_lay.hardCovariateLaw)
      (g : Bool → ℝ) (hg_meas : Measurable g) (hg_bdd : ∀ b, g b ∈ Set.Icc (0 : ℝ) 1)
      (hg_eq : ∀ x a, g a = optReward P x - meanReward P a x) :
      ∫ q, g (arm₀ q) ∂ρ ≤ expectedRegret P pol := by
    let μ := (seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)
    have hint1 : Integrable (fun p : PolicySeed T × SampleSpace d T ↦ g (arm₀ (φ p))) μ :=
      Integrable.of_mem_Icc 0 1 (hg_meas.comp (harm₀_meas.comp hφ_meas)).aemeasurable
        (Filter.Eventually.of_forall fun p ↦ hg_bdd _)
    have hint2 : Integrable (fun p : PolicySeed T × SampleSpace d T ↦ ∑ t : Fin T,
        (optReward P (p.2 t).1 - meanReward P ((runPolicy pol p.1 p.2).2 t).2.1 (p.2 t).1)) μ := by
      refine integrable_finsetSum _ fun t _ ↦ Integrable.of_mem_Icc 0 1 ?_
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
        (measurableSet_eq_fun ha measurable_const) ((measurable_meanReward P true).comp hx)
        ((measurable_meanReward P false).comp hx))).aemeasurable
    have hmap_int : ∫ q, g (arm₀ q) ∂ρ = ∫ p, g (arm₀ (φ p)) ∂μ := by
      have hm := integral_map (μ := μ) hφ_meas.aemeasurable
        (hg_meas.comp harm₀_meas).aestronglyMeasurable
      rw [hmap P hcov] at hm
      exact hm
    rw [hmap_int, expectedRegret_def]
    refine integral_mono hint1 hint2 fun p ↦ ?_
    have hterm := Finset.single_le_sum (f := fun t : Fin T ↦
        optReward P (p.2 t).1 - meanReward P ((runPolicy pol p.1 p.2).2 t).2.1 (p.2 t).1)
      (fun t _ ↦ (optReward_sub_meanReward_mem_Icc P _ _).1) (Finset.mem_univ t₀)
    have hpt : g (arm₀ (φ p)) = optReward P (p.2 t₀).1 -
        meanReward P ((runPolicy pol p.1 p.2).2 t₀).2.1 (p.2 t₀).1 := by
      dsimp only [φ]; rw [← harm_eq p, hg_eq]
    linarith
  have h1 := hreg_ge PPlus rfl (fun b ↦ if b then 0 else 1) (measurable_of_countable _)
    (fun b ↦ by cases b <;> norm_num) (fun x a ↦ by
      rw [optReward_def, meanReward_constDetBandit hd h11 h01 true x,
        meanReward_constDetBandit hd h11 h01 false x, meanReward_constDetBandit hd h11 h01 a x]
      cases a <;> norm_num)
  have h2 := hreg_ge PMinus rfl (fun b ↦ if b then 1 else 0) (measurable_of_countable _)
    (fun b ↦ by cases b <;> norm_num) (fun x a ↦ by
      rw [optReward_def, meanReward_constDetBandit hd h01 h11 true x,
        meanReward_constDetBandit hd h01 h11 false x, meanReward_constDetBandit hd h01 h11 a x]
      cases a <;> norm_num)
  have hsum : ∫ q, ((if arm₀ q then (0 : ℝ) else 1) + (if arm₀ q then 1 else 0)) ∂ρ = 1 := by
    have heq : (fun q ↦ (if arm₀ q then (0 : ℝ) else 1) + (if arm₀ q then 1 else 0)) =
        fun _ ↦ (1 : ℝ) := funext fun q ↦ by cases arm₀ q <;> norm_num
    rw [heq, integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_mul]
  have hintA : Integrable (fun q ↦ if arm₀ q then (0 : ℝ) else 1) ρ :=
    Integrable.of_mem_Icc 0 1
      ((measurable_of_countable (fun b : Bool ↦ if b then (0 : ℝ) else 1)).comp
        harm₀_meas).aemeasurable
      (Filter.Eventually.of_forall fun q ↦ by cases arm₀ q <;> norm_num)
  have hintB : Integrable (fun q ↦ if arm₀ q then (1 : ℝ) else 0) ρ :=
    Integrable.of_mem_Icc 0 1
      ((measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
        harm₀_meas).aemeasurable
      (Filter.Eventually.of_forall fun q ↦ by cases arm₀ q <;> norm_num)
  rw [integral_add hintA hintB] at hsum
  have hbnd := sSup_expectedRegret_bddAbove β L cLow cHigh δ₀ D₀ α pol
  have hs1 : expectedRegret PPlus pol ≤
      sSup ((fun P ↦ expectedRegret P pol) '' envClass d β L cLow cHigh δ₀ D₀ α) :=
    le_csSup hbnd ⟨PPlus, hPPlus, rfl⟩
  have hs2 : expectedRegret PMinus pol ≤
      sSup ((fun P ↦ expectedRegret P pol) '' envClass d β L cLow cHigh δ₀ D₀ α) :=
    le_csSup hbnd ⟨PMinus, hPMinus, rfl⟩
  linarith

/-- **Universal regret inflation lower bound**: `1 ≤ regretInflation` for any nonempty knowledge
set `K` and any `M`-batch policy (`1 ≤ d`, `1 ≤ M ≤ T`). -/
theorem one_le_regretInflation {d M T : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) (hMT : M ≤ T)
    {β L cLow cHigh δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hD₀ : 0 < D₀) {K : Set ℝ≥0∞} (hK : K.Nonempty)
    (pol : BatchedPolicy d M T) :
    1 ≤ regretInflation d M T β L cLow cHigh δ₀ D₀ K pol := by
  rcases hK with ⟨α₀, hα₀⟩
  have hor_ge (α : ℝ≥0∞) : 1 / 2 ≤ oracleRegret d M T β L cLow cHigh δ₀ D₀ α :=
    one_half_le_oracleRegret hd hM hMT hβ0 hβ1 hL hcLow_pos hcLow hcHigh hδ₀ hD₀ α
  have hor_pos : 0 < oracleRegret d M T β L cLow cHigh δ₀ D₀ α₀ :=
    lt_of_lt_of_le (by norm_num) (hor_ge α₀)
  have h1 : 1 ≤ sSup ((fun P ↦ expectedRegret P pol) '' envClass d β L cLow cHigh δ₀ D₀ α₀) /
      oracleRegret d M T β L cLow cHigh δ₀ D₀ α₀ :=
    (one_le_div hor_pos).mpr (oracleRegret_le_sSup β L cLow cHigh δ₀ D₀ α₀ pol)
  have hbdd : BddAbove ((fun α ↦
      sSup ((fun P ↦ expectedRegret P pol) '' envClass d β L cLow cHigh δ₀ D₀ α) /
        oracleRegret d M T β L cLow cHigh δ₀ D₀ α) '' K) := by
    refine ⟨2 * (T : ℝ), ?_⟩
    rintro y ⟨α, _, rfl⟩
    have hsup := sSup_expectedRegret_le_T β L cLow cHigh δ₀ D₀ α pol
    have hor := hor_ge α
    have hdiv := div_le_div₀ (by positivity) hsup (by norm_num : (0 : ℝ) < 1 / 2) hor
    linarith
  rw [regretInflation_def]
  exact h1.trans (le_csSup hbdd ⟨α₀, hα₀, rfl⟩)

end UniversalTwoPoint

/-! ### Supercritical (`α = ∞`) SE-MAB lemma and oracle rate -/

section SupercriticalOracle

/-- Upper bound `log (4 T^3) ≤ 5 log T` for `2 ≤ T`. -/
theorem log_four_mul_cube_le_five_mul_log {T : ℕ} (hT : 2 ≤ T) :
    Real.log (4 * (T : ℝ) ^ 3) ≤ 5 * Real.log T := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have h2_le : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hlog2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) h2_le
  rw [Real.log_mul (by norm_num) (pow_pos hT_pos 3).ne', Real.log_pow,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  linarith

/-- Lower bound `1 ≤ log (4 T^3)` for `1 ≤ T`. -/
theorem one_le_log_four_mul_cube_of_one_le {T : ℕ} (hT : 1 ≤ T) :
    1 ≤ Real.log (4 * (T : ℝ) ^ 3) := by
  have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
  rw [Real.exp_neg] at h1
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [← inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
    linarith
  have he1 : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = (1 / 2 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT3 : (1 : ℝ) ≤ (T : ℝ) ^ 3 := one_le_pow₀ hT1
  simpa using Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ 4 * (T : ℝ) ^ 3)

/-- **SE-MAB elimination lemma** (`Lemma 8`, `main.tex:2020–2025`, Appendix A.1): under round-robin
pulling of two `[0, 1]`-valued arms with gap `Δ = μ₁ - μ₂ > 0` for
`t₁ = ⌈(8 / Δ^2) log(4 T / δ)⌉` pulls each (`2 t₁` total rounds), the suboptimal arm is eliminated
with probability at least `1 - δ`. -/
theorem lemma_se_mab {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {Δ : ℝ} (hΔ : 0 < Δ) (hgap : (∫ y, y.1 ∂ν) - (∫ y, y.2 ∂ν) = Δ) :
    let t₁ := Nat.ceil (8 / Δ ^ 2 * Real.log (4 * (T : ℝ) / δ))
    let rad := √(Real.log (4 * (T : ℝ) / δ) / (2 * (t₁ : ℝ)))
    let emp₁ : (Fin (2 * t₁) → ℝ × ℝ) → ℝ := fun ω ↦
      (∑ j : Fin t₁, (ω ⟨2 * j.val, by omega⟩).1) / (t₁ : ℝ)
    let emp₂ : (Fin (2 * t₁) → ℝ × ℝ) → ℝ := fun ω ↦
      (∑ j : Fin t₁, (ω ⟨2 * j.val + 1, by omega⟩).2) / (t₁ : ℝ)
    1 - δ ≤ (Measure.pi fun _ : Fin (2 * t₁) ↦ ν).real
      {ω | emp₂ ω + rad < emp₁ ω - rad} := by
  intro t₁ rad emp₁ emp₂
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h4Td : 4 ≤ 4 * (T : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]; nlinarith
  have hlog_pos : 0 < Real.log (4 * (T : ℝ) / δ) := Real.log_pos (by linarith)
  have ht1_ge : 8 / Δ ^ 2 * Real.log (4 * (T : ℝ) / δ) ≤ (t₁ : ℝ) := Nat.le_ceil _
  have ht1_pos : 0 < t₁ := Nat.ceil_pos.mpr (by positivity)
  have ht1_rp : (0 : ℝ) < t₁ := Nat.cast_pos.mpr ht1_pos
  have hrad_pos : 0 < rad := Real.sqrt_pos.mpr (by positivity)
  have hrad_le : rad ≤ Δ / 4 := by
    have h1 : Real.log (4 * (T : ℝ) / δ) / (2 * (t₁ : ℝ)) ≤ (Δ / 4) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left ht1_ge (sq_nonneg Δ)
      have hid : Δ ^ 2 * (8 / Δ ^ 2 * Real.log (4 * (T : ℝ) / δ)) =
          8 * Real.log (4 * (T : ℝ) / δ) := by field_simp [hΔ.ne']
      linarith
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by linarith))
  let μ := Measure.pi fun _ : Fin (2 * t₁) ↦ ν
  have : IsProbabilityMeasure μ := inferInstance
  let μ₁ := ∫ y, y.1 ∂ν
  let μ₂ := ∫ y, y.2 ∂ν
  have hae : ∀ᵐ y ∂ν, y.1 ∈ Set.Icc (0 : ℝ) 1 ∧ y.2 ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [ae_iff.mpr hsupp] with y hy
    exact Set.mem_prod.mp hy
  have hoeff (k : Bool) :
      μ.real {ω | rad ≤ |(if k then emp₁ ω else emp₂ ω) - (if k then μ₁ else μ₂)|} ≤
        δ / (2 * (T : ℝ)) := by
    let idx : Fin t₁ → Fin (2 * t₁) := fun j ↦
      if k then ⟨2 * j.val, by omega⟩ else ⟨2 * j.val + 1, by omega⟩
    have hidx_inj : Function.Injective idx := by
      intro j₁ j₂ h
      have hv := congrArg Fin.val h
      cases k <;> simp only [idx, ↓reduceIte, Bool.false_eq_true] at hv <;> exact Fin.ext (by omega)
    let S : Finset (Fin (2 * t₁)) := Finset.univ.image idx
    have hS_card : S.card = t₁ := by
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
    let g : ℝ × ℝ → ℝ := fun y ↦ if k then y.1 else y.2
    let m : ℝ := if k then μ₁ else μ₂
    have hg_meas : Measurable g := by cases k <;> dsimp [g] <;> fun_prop
    have hm_eq : ∫ y, g y ∂ν = m := by cases k <;> rfl
    let Z : Fin (2 * t₁) → (Fin (2 * t₁) → ℝ × ℝ) → ℝ := fun s ω ↦ g (ω s) - m
    have hindep : iIndepFun Z μ :=
      iIndepFun_pi fun _ ↦ (hg_meas.sub measurable_const).aemeasurable
    have hsubG : ∀ s ∈ S, HasSubgaussianMGF (Z s) ((1 / 2 : ℝ≥0) ^ 2) μ := fun s _ ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin (2 * t₁) ↦ ν) s
      have hint_Z : ∫ ω, Z s ω ∂μ = 0 := by
        have hm := integral_map (μ := μ) (measurable_pi_apply s).aemeasurable
          (hg_meas.sub (measurable_const : Measurable fun _ : ℝ × ℝ ↦ m)).aestronglyMeasurable
        rw [hmp.map_eq] at hm
        change ∫ y, (g y - m) ∂ν = ∫ ω, (g (ω s) - m) ∂μ at hm
        change ∫ ω, (g (ω s) - m) ∂μ = 0
        rw [← hm, integral_sub (Integrable.of_mem_Icc 0 1 hg_meas.aemeasurable
            (hae.mono fun y hy ↦ by cases k <;> simp [g, hy.1, hy.2]))
          (integrable_const m), integral_const, smul_eq_mul, measureReal_def, measure_univ,
          ENNReal.toReal_one, one_mul, hm_eq, sub_self]
      have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (a := -m) (b := 1 - m)
        ((hg_meas.sub measurable_const).comp (measurable_pi_apply s)).aemeasurable
        (by
          filter_upwards [hmp.quasiMeasurePreserving.ae hae] with ω hω
          have hmem : g (ω s) ∈ Set.Icc (0 : ℝ) 1 := by cases k <;> simp [g, hω.1, hω.2]
          exact ⟨by dsimp [Z]; linarith [hmem.1], by dsimp [Z]; linarith [hmem.2]⟩)
        hint_Z
      rwa [show (‖(1 - m) - (-m)‖₊ / 2) ^ 2 = (1 / 2 : ℝ≥0) ^ 2 by
        rw [show (1 - m) - (-m) = (1 : ℝ) from by ring, nnNorm_one]] at hsg
    let ε : ℝ := (t₁ : ℝ) * rad
    have hexp_eq : -ε ^ 2 / (2 * ↑(∑ _s ∈ S, (1 / 2 : ℝ≥0) ^ 2)) =
        -Real.log (4 * (T : ℝ) / δ) := by
      have hsum_c : (↑(∑ _s ∈ S, (1 / 2 : ℝ≥0) ^ 2) : ℝ) = (t₁ : ℝ) / 4 := by
        simp [hS_card]; ring
      have hsq : rad ^ 2 = Real.log (4 * (T : ℝ) / δ) / (2 * (t₁ : ℝ)) :=
        Real.sq_sqrt (by positivity)
      rw [hsum_c]; dsimp [ε]; rw [mul_pow, hsq]; field_simp [ht1_rp.ne']; ring
    have hupp := (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsubG
      (mul_nonneg ht1_rp.le hrad_pos.le)).trans_eq (congrArg Real.exp hexp_eq)
    have hlow := (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (iIndepFun_pi fun _ ↦ (hg_meas.sub measurable_const).neg.aemeasurable)
      (fun s hs ↦ (hsubG s hs).neg) (mul_nonneg ht1_rp.le hrad_pos.le)).trans_eq
      (congrArg Real.exp hexp_eq)
    change μ.real {ω | ε ≤ ∑ s ∈ S, -Z s ω} ≤ Real.exp (-Real.log (4 * (T : ℝ) / δ)) at hlow
    have hsum_eq : ∀ ω : Fin (2 * t₁) → ℝ × ℝ, ∑ s ∈ S, g (ω s) =
        ∑ j : Fin t₁, (if k then (ω ⟨2 * j.val, by omega⟩).1
          else (ω ⟨2 * j.val + 1, by omega⟩).2) := fun ω ↦ by
      rw [Finset.sum_image (fun a _ b _ h ↦ hidx_inj h)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      cases k <;> simp [g, idx]
    have hdiff : ∀ ω, (if k then emp₁ ω else emp₂ ω) - m = (∑ s ∈ S, Z s ω) / (t₁ : ℝ) := fun ω ↦ by
      have he1 : (if k then emp₁ ω else emp₂ ω) = (∑ s ∈ S, g (ω s)) / (t₁ : ℝ) := by
        rw [hsum_eq]; cases k <;> simp [emp₁, emp₂]
      rw [he1]
      simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, hS_card, nsmul_eq_mul]
      field_simp [ht1_rp.ne']
    have hsub : {ω | rad ≤ |(if k then emp₁ ω else emp₂ ω) - m|} ⊆
        {ω | ε ≤ ∑ s ∈ S, Z s ω} ∪ {ω | ε ≤ ∑ s ∈ S, (-Z s ω)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      rw [hdiff, abs_div, abs_of_pos ht1_rp, le_div_iff₀ ht1_rp] at hω
      rcases le_abs.mp hω with h1 | h1
      · exact Or.inl (by dsimp [ε]; linarith)
      · refine Or.inr ?_
        change ε ≤ ∑ s ∈ S, -Z s ω
        rw [Finset.sum_neg_distrib]
        dsimp [ε]
        linarith
    have hexp_log : Real.exp (-Real.log (4 * (T : ℝ) / δ)) = δ / (4 * (T : ℝ)) := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    calc μ.real {ω | rad ≤ |(if k then emp₁ ω else emp₂ ω) - m|}
        ≤ μ.real ({ω | ε ≤ ∑ s ∈ S, Z s ω} ∪ {ω | ε ≤ ∑ s ∈ S, (-Z s ω)}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ μ.real {ω | ε ≤ ∑ s ∈ S, Z s ω} + μ.real {ω | ε ≤ ∑ s ∈ S, (-Z s ω)} :=
          measureReal_union_le _ _
      _ ≤ 2 * Real.exp (-Real.log (4 * (T : ℝ) / δ)) := by linarith
      _ = δ / (2 * (T : ℝ)) := by rw [hexp_log]; ring
  let bad₁ : Set (Fin (2 * t₁) → ℝ × ℝ) := {ω | rad ≤ |emp₁ ω - μ₁|}
  let bad₂ : Set (Fin (2 * t₁) → ℝ × ℝ) := {ω | rad ≤ |emp₂ ω - μ₂|}
  have hm₁ : Measurable emp₁ :=
    (Finset.measurable_sum _ fun j _ ↦ measurable_fst.comp (measurable_pi_apply _)).div_const _
  have hm₂ : Measurable emp₂ :=
    (Finset.measurable_sum _ fun j _ ↦ measurable_snd.comp (measurable_pi_apply _)).div_const _
  have hbm₁ : MeasurableSet bad₁ := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (hm₁.sub measurable_const))
  have hbm₂ : MeasurableSet bad₂ := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (hm₂.sub measurable_const))
  have hsub_good : (bad₁ ∪ bad₂)ᶜ ⊆ {ω | emp₂ ω + rad < emp₁ ω - rad} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_union, not_or, bad₁, bad₂, Set.mem_ofPred_eq,
      not_le] at hω
    have h1 := (abs_lt.1 hω.1).1
    have h2 := (abs_lt.1 hω.2).2
    have hgap' : μ₁ - μ₂ = Δ := hgap
    change emp₂ ω + rad < emp₁ ω - rad
    linarith
  have hcompl : μ.real (bad₁ ∪ bad₂) ≤ δ := by
    calc μ.real (bad₁ ∪ bad₂) ≤ μ.real bad₁ + μ.real bad₂ := measureReal_union_le _ _
      _ ≤ δ / (2 * (T : ℝ)) + δ / (2 * (T : ℝ)) := add_le_add (hoeff true) (hoeff false)
      _ = δ / (T : ℝ) := by ring
      _ ≤ δ := div_le_self hδ0.le hT1
  have hcomp_eq : 1 - μ.real (bad₁ ∪ bad₂) = μ.real (bad₁ ∪ bad₂)ᶜ := by
    rw [measureReal_compl (hbm₁.union hbm₂), measureReal_def]
    simp
  exact (by linarith : 1 - δ ≤ 1 - μ.real (bad₁ ∪ bad₂)).trans
    (hcomp_eq ▸ measureReal_mono hsub_good (measure_ne_top _ _))

/-- **Infinite-margin (`α = ∞`) fixed-grid oracle policy upper bound**:
exhibits a fixed-grid `M`-batch `RoBIN` policy `pol` achieving `c₂ * log T` for all
`2 ≤ M ≤ T`, `2 ≤ T`, with `c₂ > 0` independent of `M` and `T`. -/
theorem proposition_oracle_rate_top_policy {d : ℕ} (_hd : 1 ≤ d) {β L cLow cHigh δ₀ D₀ : ℝ}
    (hβ0 : 0 < β) (_hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (_hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (_hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (_hD₀ : 0 < D₀) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ M T : ℕ, 2 ≤ M → M ≤ T → 2 ≤ T →
        ∃ pol : BatchedPolicy d M T, pol.IsFixedGrid ∧
          ∀ P ∈ envClass d β L cLow cHigh δ₀ D₀ ⊤,
            expectedRegret P pol ≤ c₂ * Real.log T := by
  let g₀ : ℕ := max 2 (Nat.ceil ((roBINBufferConst β L d / δ₀) ^ (1 / β)))
  let g : ℕ → ℕ := fun l ↦ if l = 0 then g₀ else 1
  have hg : ∀ l, 1 ≤ g l := fun l ↦ by
    dsimp [g]; split_ifs
    · exact le_trans (by norm_num) (le_max_left _ _)
    · exact le_rfl
  have hg₀_ge2 : 2 ≤ g₀ := le_max_left _ _
  have hbuf_pos : 0 < roBINBufferConst β L d := roBINBufferConst_pos hL.le d
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Ctop : ℝ := 240 * ((3 : ℝ) ^ d / cLow) * (g₀ : ℝ) ^ (2 * β + (d : ℝ)) + 2 / Real.log 2
  refine ⟨Ctop, by positivity, fun M T hM hMT hT2 ↦ ?_⟩
  have hT1 : 1 ≤ T := by omega
  let t₁ : ℕ := Nat.ceil (24 * Real.log (4 * (T : ℝ) ^ 3) * ((3 : ℝ) ^ d / cLow) *
    (binWidth g 1) ^ (-(2 * β + (d : ℝ))))
  have hw1 : binWidth g 1 = (g₀ : ℝ)⁻¹ := by
    rw [binWidth_def, gridSideCount_succ, gridSideCount_zero, one_mul]
    simp [g]
  have ht1_le : 2 * (t₁ : ℝ) ≤ Ctop * Real.log T := by
    have hlog5 : Real.log (4 * (T : ℝ) ^ 3) ≤ 5 * Real.log T :=
      log_four_mul_cube_le_five_mul_log hT2
    have hpow_eq : (binWidth g 1) ^ (-(2 * β + (d : ℝ))) = (g₀ : ℝ) ^ (2 * β + (d : ℝ)) := by
      rw [hw1, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
    have hlogT_ge : Real.log 2 ≤ Real.log T :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hT2)
    have hbw1_nn : 0 ≤ (binWidth g 1) ^ (-(2 * β + (d : ℝ))) :=
      Real.rpow_nonneg (binWidth_nonneg g 1) _
    have hlog_nn : 0 ≤ Real.log (4 * (T : ℝ) ^ 3) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ T := by exact_mod_cast hT1
      have : (1 : ℝ) ≤ (T : ℝ) ^ 3 := one_le_pow₀ this
      linarith)
    have hceil : (t₁ : ℝ) ≤ 24 * Real.log (4 * (T : ℝ) ^ 3) * ((3 : ℝ) ^ d / cLow) *
        (binWidth g 1) ^ (-(2 * β + (d : ℝ))) + 1 :=
      Nat.ceil_lt_add_one (by positivity) |>.le
    have h1_le : 1 ≤ Real.log T / Real.log 2 := (one_le_div hlog2_pos).mpr hlogT_ge
    calc 2 * (t₁ : ℝ)
        ≤ 2 * (24 * (5 * Real.log T) * ((3 : ℝ) ^ d / cLow) * (g₀ : ℝ) ^ (2 * β + (d : ℝ)) +
            Real.log T / Real.log 2) := by
          have h1 : 24 * Real.log (4 * (T : ℝ) ^ 3) * ((3 : ℝ) ^ d / cLow) *
              (binWidth g 1) ^ (-(2 * β + (d : ℝ))) ≤
              24 * (5 * Real.log T) * ((3 : ℝ) ^ d / cLow) * (g₀ : ℝ) ^ (2 * β + (d : ℝ)) := by
            rw [← hpow_eq]; gcongr
          linarith
      _ = Ctop * Real.log T := by dsimp [Ctop]; ring
  by_cases ht1_lt : t₁ < T
  · have ht1_pos : 1 ≤ t₁ := by
      refine Nat.ceil_pos.mpr ?_
      have hlog1 : 0 < Real.log (4 * (T : ℝ) ^ 3) :=
        Real.log_pos (by have : (1 : ℝ) ≤ T := by exact_mod_cast hT1
                         have : (1 : ℝ) ≤ (T : ℝ) ^ 3 := one_le_pow₀ this; linarith)
      have hw1_pos := binWidth_pos hg 1
      positivity
    let tGrid₁ : ℕ → ℕ := fun k ↦ if k = 0 then 0 else if k = 1 then t₁ else T
    have hv₁ : IsValidBatchGrid 2 T tGrid₁ := by
      rw [isValidBatchGrid_def]
      refine ⟨rfl, rfl, fun b hb ↦ ?_⟩
      by_cases hb0 : b = 0
      · subst hb0; simp only [tGrid₁, ↓reduceIte]; exact ht1_pos
      · have hb1 : b = 1 := by omega
        subst hb1; simp [tGrid₁, ht1_lt]
    obtain ⟨tGrid₂, hv₂, hsub⟩ := exists_validBatchGrid_refinement (by norm_num) hM hMT hv₁
    let pol₂ := roBINPolicy β L d 2 T g hg tGrid₁ (roBINMinCount β T g)
    let pol := refinePolicy (M₂ := M) pol₂ tGrid₁ tGrid₂
    refine ⟨pol, isFixedGrid_refinePolicy pol₂ tGrid₁ tGrid₂, fun P hP ↦ ?_⟩
    have href : expectedRegret P pol = expectedRegret P pol₂ :=
      expectedRegret_refinePolicy P pol₂
        (roBINPolicy_nextEnd β L d 2 T g hg tGrid₁ (roBINMinCount β T g)) hv₁ hv₂ hsub
    have hreg := lem_basedb_regret_top hT1 (by norm_num) hP hg
      (fun l hl ↦ by rw [show l = 0 by omega]; simp only [g, ↓reduceIte]; exact hg₀_ge2)
      hv₁ (fun r _ ↦ two_le_roBINMinCount β T g r)
      (fun b _ ↦ roBINMinCount_rate_le hT1 hg b)
      (fun b hb ↦ by
        have hb1 : b = 1 := by simp only [Finset.mem_Icc] at hb; omega
        subst hb1
        have ht10 : tGrid₁ 1 - tGrid₁ 0 = t₁ := by simp [tGrid₁]
        rw [ht10]
        have hmax := max_roBINMinCount_le hβ0 hT1 hg 1
        have hpow : (binWidth g 1) ^ (-(2 * β)) * (binWidth g 1) ^ (-(d : ℝ)) =
            (binWidth g 1) ^ (-(2 * β + (d : ℝ))) := by
          rw [← Real.rpow_add (binWidth_pos hg 1)]; congr 1; ring
        have hle : 2 * max (roBINMinCount β T g 1 : ℝ) (12 * Real.log (4 * (T : ℝ) ^ 3)) *
            ((3 : ℝ) ^ d / cLow) * (binWidth g 1) ^ (-(d : ℝ)) ≤
            24 * Real.log (4 * (T : ℝ) ^ 3) * ((3 : ℝ) ^ d / cLow) *
              (binWidth g 1) ^ (-(2 * β + (d : ℝ))) := by
          have hbw_nn : 0 ≤ (binWidth g 1) ^ (-(d : ℝ)) :=
            Real.rpow_nonneg (binWidth_nonneg g 1) _
          calc _ ≤ 2 * (12 * Real.log (4 * (T : ℝ) ^ 3) * (binWidth g 1) ^ (-(2 * β))) *
                ((3 : ℝ) ^ d / cLow) * (binWidth g 1) ^ (-(d : ℝ)) := by gcongr
            _ = 24 * Real.log (4 * (T : ℝ) ^ 3) * ((3 : ℝ) ^ d / cLow) *
                ((binWidth g 1) ^ (-(2 * β)) * (binWidth g 1) ^ (-(d : ℝ))) := by ring
            _ = _ := by rw [hpow]
        exact hle.trans (Nat.le_ceil _))
      (fun i hi ↦ by
        have hi2 : i = 2 := by simp only [Finset.mem_Icc] at hi; omega
        subst hi2
        rw [show (2 - 1 : ℕ) = 1 by rfl, hw1, Real.inv_rpow (by positivity),
          ← Real.rpow_neg (by positivity)]
        have hg0_pos : (0 : ℝ) < g₀ := Nat.cast_pos.mpr (by omega)
        have hdiv_nn : 0 ≤ roBINBufferConst β L d / δ₀ := div_nonneg hbuf_pos.le hδ₀.1.le
        have hge : (roBINBufferConst β L d / δ₀) ^ (1 / β) ≤ (g₀ : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
        have hpow_ge : roBINBufferConst β L d / δ₀ ≤ (g₀ : ℝ) ^ β := by
          have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hdiv_nn _) hge hβ0.le
          rwa [← Real.rpow_mul hdiv_nn, one_div_mul_cancel hβ0.ne', Real.rpow_one] at h1
        rw [Real.rpow_neg hg0_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hg0_pos β)]
        have hmul := (div_le_iff₀ hδ₀.1).mp hpow_ge
        linarith)
    have ht1_eq : (tGrid₁ 1 : ℝ) = (t₁ : ℝ) := by simp [tGrid₁]
    rw [ht1_eq] at hreg
    linarith
  · push Not at ht1_lt
    refine ⟨constFalsePolicy d M T, constFalsePolicy_isFixedGrid d M T, fun P _ ↦ ?_⟩
    have hT_le : (T : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast ht1_lt
    linarith [(expectedRegret_mem_Icc P (constFalsePolicy d M T)).2]

/-- **Infinite-margin (`α = ∞`) oracle minimax regret rate** (`Proposition 2`, `main.tex:424–430`
for `α = ∞`): `c₁ ≤ R_T*(∞) ≤ c₂ log T` for all `2 ≤ M ≤ T`, with `c₁, c₂ > 0` independent of
`M` and `T`. -/
theorem proposition_oracle_rate_top {d : ℕ} (hd : 1 ≤ d) {β L cLow cHigh δ₀ D₀ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hD₀ : 0 < D₀) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ M T : ℕ, 2 ≤ M → M ≤ T → 2 ≤ T →
        c₁ ≤ oracleRegret d M T β L cLow cHigh δ₀ D₀ ⊤ ∧
        oracleRegret d M T β L cLow cHigh δ₀ D₀ ⊤ ≤ c₂ * Real.log T := by
  obtain ⟨c₂, hc₂, hpol⟩ := proposition_oracle_rate_top_policy hd hβ0 hβ1 hL hcLow_pos hcLow
    hcHigh hδ₀ hD₀
  refine ⟨1 / 2, c₂, by norm_num, hc₂, fun M T hM hMT hT2 ↦ ?_⟩
  obtain ⟨pol, _, hreg⟩ := hpol M T hM hMT hT2
  have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
  exact ⟨one_half_le_oracleRegret hd (by omega) hMT hβ0 hβ1 hL hcLow_pos hcLow hcHigh hδ₀ hD₀ ⊤,
    oracleRegret_le_of_policy pol (mul_nonneg hc₂.le hlog_nn) hreg⟩

end SupercriticalOracle

end Papers.arxiv_2511_03708
