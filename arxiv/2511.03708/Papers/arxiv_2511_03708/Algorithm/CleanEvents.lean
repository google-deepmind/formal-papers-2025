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

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Papers.arxiv_2511_03708.Algorithm.BaSEDB

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Clean Events and Binomial Visit-Count Concentration

Formalizes shared policy-trajectory measure/measurability helpers, expected bin visit counts
`mStar`, the single-bin multiplicative Chernoff bound (`binVisitCount_chernoff_le`), the
repaired `BaSEDB` visit-concentration lemma (`lemma_clean_event_1`), and the unconditional
`RoBIN` visit-concentration and dense-neighbor fallback bounds (`roBIN_clean_visits_prob`,
`minCount_le_binVisitCount_bestNeighbor_of_roBINCleanVisitEvent`), corresponding to
`Appendix D.1` of `arXiv:2511.03708v2`.

## Main declarations

- `Papers.arxiv_2511_03708.prod_measureReal_le_of_forall`,
  `Papers.arxiv_2511_03708.measurable_paperBatchArms`,
  `Papers.arxiv_2511_03708.measurable_roBINArms`
- `Papers.arxiv_2511_03708.mStar`, `Papers.arxiv_2511_03708.binVisitCount_chernoff_le`
- `Papers.arxiv_2511_03708.cleanVisitEvent`, `Papers.arxiv_2511_03708.lemma_clean_event_1`
- `Papers.arxiv_2511_03708.roBINCleanVisitEvent`,
  `Papers.arxiv_2511_03708.roBIN_clean_visits_prob`,
  `Papers.arxiv_2511_03708.minCount_le_binVisitCount_bestNeighbor_of_roBINCleanVisitEvent`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):

- Appendix D.1: high-probability visit-count concentration.

## Formalization Notes

- In `Lemma 18` (`main.tex:3313`), `HasBoundedDensity` only constrains balls
  centered on `supp(P_X)`, so boundary-grazing bins can have `0 < m_{C,i}^\star < 2 / 3`.
  Requiring `12 * log(2 T^2) ≤ m^\star` repairs `lemma_clean_event_1`, while
  `roBIN_clean_visits_prob` holds unconditionally via `3^d`-neighbor fallback.
-/

public section

open Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2511_03708

/-! ### Measure-theoretic, telescoping, and measurability helpers -/

section MeasureHelpers

/-- Product-measure probability bound over `seedMeasure T × roundLaw^T` from a uniform fiber
bound over `PolicySeed T`. -/
theorem prod_measureReal_le_of_forall {d T : ℕ} {P : ContextualBandit d}
    {S : Set (PolicySeed T × SampleSpace d T)} (hS : MeasurableSet S) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ seed : PolicySeed T,
      (Measure.pi fun _ : Fin T ↦ roundLaw P).real {ω | (seed, ω) ∈ S} ≤ B) :
    ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)).real S ≤ B := by
  let μs := seedMeasure T; let μω := Measure.pi fun _ : Fin T ↦ roundLaw P
  have hle : (μs.prod μω) S ≤ ENNReal.ofReal B := by
    rw [Measure.prod_apply hS]
    calc ∫⁻ seed, μω (Prod.mk seed ⁻¹' S) ∂μs
        ≤ ∫⁻ _, ENNReal.ofReal B ∂μs := lintegral_mono fun seed ↦
          (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hB).mpr (hbound seed)
      _ = ENNReal.ofReal B := by simp
  rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hB hle

/-- First-coordinate marginal of `roundLaw P` equals `P.covariateLaw`. -/
theorem roundLaw_fst_preimage {d : ℕ} (P : ContextualBandit d) {C : Set (Fin d → ℝ)}
    (hC : MeasurableSet C) : (roundLaw P) (Prod.fst ⁻¹' C) = P.covariateLaw C := by
  rw [roundLaw_def P, ← Measure.fst_apply hC, Measure.fst_compProd]

/-- Real first-coordinate marginal of `roundLaw P` equals `P.covariateLaw.real`. -/
theorem roundLaw_fst_preimage_real {d : ℕ} (P : ContextualBandit d)
    {C : Set (Fin d → ℝ)} (hC : MeasurableSet C) :
    (roundLaw P).real (Prod.fst ⁻¹' C) = P.covariateLaw.real C := by
  rw [measureReal_def, measureReal_def, roundLaw_fst_preimage P hC]

/-- Probabilities of all level-`i` bins sum to `1`. -/
theorem sum_binCell_measureReal_eq_one {d : ℕ} (P : ContextualBandit d) (g : ℕ → ℕ)
    (hg : ∀ l, 1 ≤ g l) (i : ℕ) :
    ∑ v : BinCoord d g i, P.covariateLaw.real (binCell d g i v) = 1 := by
  have hdisj : (↑(Finset.univ : Finset (BinCoord d g i)) : Set (BinCoord d g i)).PairwiseDisjoint
      (binCell d g i) := fun _ _ _ _ hne ↦ pairwise_disjoint_binCell d g i hne
  have hun : (⋃ v ∈ (Finset.univ : Finset (BinCoord d g i)), binCell d g i v) = unitCube d := by
    simpa using iUnion_binCell_eq_unitCube hg d i
  rw [← measureReal_biUnion_finset hdisj fun v _ ↦ measurableSet_binCell d g i v, hun,
    measureReal_def]
  have hsum := measure_add_measure_compl (s := unitCube d) (measurableSet_unitCube d)
    (μ := P.covariateLaw)
  rw [P.support_covariateLaw, add_zero, measure_univ] at hsum; simp [hsum]

/-- Cardinality of batch `[tGrid (i - 1), tGrid i)` inside `Fin T`. -/
theorem card_batch_filter_eq {M T : ℕ} {tGrid : ℕ → ℕ}
    (hv : IsValidBatchGrid M T tGrid) {i : ℕ} (_hi1 : 1 ≤ i) (hiM : i ≤ M) :
    ((Finset.univ : Finset (Fin T)).filter
      fun t ↦ tGrid (i - 1) ≤ t.val ∧ t.val < tGrid i).card = tGrid i - tGrid (i - 1) := by
  have hiT : tGrid i ≤ T := by
    have h := hv.add_sub_le hiM le_rfl
    rw [(isValidBatchGrid_def M T tGrid).mp hv |>.2.1] at h; omega
  let s := (Finset.univ : Finset (Fin T)).filter fun t ↦ tGrid (i - 1) ≤ t.val ∧ t.val < tGrid i
  have himg : s.image Fin.val = Finset.Ico (tGrid (i - 1)) (tGrid i) := by
    ext n; simp only [s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ico]
    exact ⟨by rintro ⟨t, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨n, lt_of_lt_of_le h2 hiT⟩, ⟨h1, h2⟩, rfl⟩⟩
  rw [← Finset.card_image_of_injective s Fin.val_injective, himg, Nat.card_Ico]

/-- Telescoping sum of batch lengths equals `tGrid n`. -/
theorem sum_Icc_sub_eq_of_isValidBatchGrid {M T : ℕ} {tGrid : ℕ → ℕ}
    (hv : IsValidBatchGrid M T tGrid) {n : ℕ} (hn : n ≤ M) :
    ∑ i ∈ Finset.Icc 1 n, (tGrid i - tGrid (i - 1)) = tGrid n := by
  rcases (isValidBatchGrid_def M T tGrid).mp hv with ⟨ht0, _, hstep⟩
  induction n with
  | zero => simp [ht0]
  | succ k ih =>
    have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), ih (by omega)]
    have := (hstep k (by omega)).le; simp only [Nat.add_sub_cancel]; omega

/-- Elementary lower bound `1 ≤ 12 * log 2`. -/
theorem one_le_twelve_mul_log_two : (1 : ℝ) ≤ 12 * Real.log 2 := by
  have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h1
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [← inv_le_inv₀ (by norm_num) (Real.exp_pos _)]; linarith
  linarith [Real.log_le_log (Real.exp_pos _) hexp, Real.log_exp (1 / 2 : ℝ)]

/-- Measurability of `decide ∘ p` from measurability of `{x | p x}`. -/
theorem measurable_decide {α : Type*} [MeasurableSpace α] {p : α → Prop}
    [DecidablePred p] (hp : MeasurableSet {x | p x}) : Measurable fun x ↦ decide (p x) := by
  refine measurable_to_countable' fun b ↦ ?_
  cases b
  · rw [show (fun x ↦ decide (p x)) ⁻¹' {false} = {x | p x}ᶜ by ext x; simp]
    exact hp.compl
  · rw [show (fun x ↦ decide (p x)) ⁻¹' {true} = {x | p x} by ext x; simp]
    exact hp

/-- Measurability of single-bin successive elimination `seEliminate`. -/
theorem measurable_seEliminate {α : Type*} [MeasurableSpace α]
    {arms : α → Finset Bool} (harms : Measurable arms)
    {emp : Bool → α → ℝ} (hemp : ∀ k, Measurable (emp k)) {th : α → ℝ} (hth : Measurable th) :
    Measurable fun x ↦ seEliminate (arms x) (fun k ↦ emp k x) (th x) := by
  have hy := (hemp true).max (hemp false)
  have hdec (k : Bool) := measurable_decide (measurableSet_le (hy.sub (hemp k)) hth)
  let comb : Finset Bool × Bool × Bool → Finset Bool := fun d ↦
    if d.1.card ≤ 1 then d.1 else d.1.filter fun k ↦ if k then d.2.1 else d.2.2
  have heq : (fun x ↦ seEliminate (arms x) (fun k ↦ emp k x) (th x)) = fun x ↦ comb
      (arms x, decide (max (emp true x) (emp false x) - emp true x ≤ th x),
        decide (max (emp true x) (emp false x) - emp false x ≤ th x)) := by
    ext x a; dsimp only [comb]; rw [seEliminate_def]; split_ifs <;> [rfl; cases a <;> simp]
  rw [heq]
  exact (measurable_of_countable comb).comp (harms.prodMk ((hdec true).prodMk (hdec false)))

/-- Measurability of `paperPreBatchArms` and `paperPostBatchArms` across tree depths `m + 1`. -/
theorem measurable_paperBatchArms (d T : ℕ) (g tGrid : ℕ → ℕ) (m : ℕ) :
    (∀ v : BinCoord d g (m + 1), Measurable (paperPreBatchArms d T g tGrid (m + 1) v)) ∧
    (∀ v : BinCoord d g (m + 1), Measurable (paperPostBatchArms d T g tGrid (m + 1) v)) := by
  have hpost : ∀ j, 1 ≤ j → (∀ v, Measurable (paperPreBatchArms d T g tGrid j v)) →
      ∀ v, Measurable (paperPostBatchArms d T g tGrid j v) := fun j hj hpre v ↦ by
    have hC := measurableSet_binCell d g j v
    rw [show paperPostBatchArms d T g tGrid j v = _ from
      funext (paperPostBatchArms_eq_seEliminate d T g tGrid hj v)]
    exact measurable_seEliminate (hpre v) (fun k ↦ measurable_binEmpMean hC _ _ k)
      ((measurable_of_countable fun τ ↦ paperUncertaintyLevel d τ T (binWidth g j)).comp
        (measurable_binVisitCount hC _ _))
  induction m with
  | zero =>
    have hpre : ∀ v, Measurable (paperPreBatchArms d T g tGrid 1 v) := fun v ↦ by
      rw [show paperPreBatchArms d T g tGrid 1 v = _ from
        funext (paperPreBatchArms_one d T g tGrid v)]; exact measurable_const
    exact ⟨hpre, hpost 1 le_rfl hpre⟩
  | succ m ih =>
    have hpre : ∀ v, Measurable (paperPreBatchArms d T g tGrid (m + 2) v) := fun v ↦ by
      rw [show paperPreBatchArms d T g tGrid (m + 2) v = _ from
        funext (paperPreBatchArms_succ d T g tGrid m v)]; exact ih.2 _
    exact ⟨hpre, hpost (m + 2) (by omega) hpre⟩

/-- Measurability of countably-indexed evaluations `fun x ↦ f (idx x) x`. -/
theorem measurable_eval_indexed {ι Ω α : Type*} [Countable ι] [MeasurableSpace Ω]
    [MeasurableSpace α] (idx : Ω → ι) (hidx : ∀ w, MeasurableSet {x | idx x = w})
    (f : ι → Ω → α) (hf : ∀ w, Measurable (f w)) : Measurable fun x ↦ f (idx x) x := fun s hs ↦ by
  rw [show (fun x ↦ f (idx x) x) ⁻¹' s = ⋃ w : ι, {x | idx x = w} ∩ f w ⁻¹' s by ext x; simp]
  exact MeasurableSet.iUnion fun w ↦ (hidx w).inter (hf w hs)

/-- Measurability of `roBINPreArms`, `roBINOwnPost`, and `roBINPostArms` at depth `m + 1`. -/
theorem measurable_roBINArms (β L : ℝ) (d T : ℕ) (g tGrid minCount : ℕ → ℕ) (m : ℕ) :
    (∀ u : BinCoord d g (m + 1), Measurable (roBINPreArms β L d T g tGrid minCount (m + 1) u)) ∧
    (∀ u : BinCoord d g (m + 1), Measurable (roBINOwnPost β L d T g tGrid minCount (m + 1) u)) ∧
    (∀ u : BinCoord d g (m + 1),
      Measurable (roBINPostArms β L d T g tGrid minCount (m + 1) u)) := by
  have hown : ∀ j, 1 ≤ j → (∀ w, Measurable (roBINPreArms β L d T g tGrid minCount j w)) →
      ∀ w, Measurable (roBINOwnPost β L d T g tGrid minCount j w) := fun j hj hpre w ↦ by
    have hC := measurableSet_binCell d g j w
    rw [show roBINOwnPost β L d T g tGrid minCount j w = _ from
      funext (roBINOwnPost_eq β L d T g tGrid minCount hj w)]
    exact Measurable.ite (((measurable_of_countable Finset.card).comp (hpre w))
        (measurableSet_Iic (a := (1 : ℕ)))) (hpre w)
      (Measurable.ite (measurableSet_le measurable_const
          (measurable_binVisitCount (T := T) hC _ _))
        (measurable_seEliminate (hpre w) (fun k ↦ measurable_binEmpMean hC _ _ k)
          ((measurable_of_countable fun τ ↦ smoothUncertainty β L d T τ (binWidth g j)).comp
            ((measurable_binArmCount hC _ _ true).min (measurable_binArmCount hC _ _ false))))
        (hpre w))
  have hpost : ∀ j, 1 ≤ j → (∀ w, Measurable (roBINPreArms β L d T g tGrid minCount j w)) →
      (∀ w, Measurable (roBINOwnPost β L d T g tGrid minCount j w)) →
      ∀ u, Measurable (roBINPostArms β L d T g tGrid minCount j u) := fun j hj hpre ho u ↦ by
    let uStar : ObsVec d T → BinCoord d g j := fun obs ↦ bestNeighbor u fun u' ↦
      binVisitCount (binCell d g j u') (tGrid (j - 1)) (tGrid j) obs
    have huStar : ∀ w, MeasurableSet {obs | uStar obs = w} := fun w ↦
      measurableSet_eq_fun ((measurable_of_countable (bestNeighbor u)).comp (Measurable.of_eval
        fun u' ↦ measurable_binVisitCount (measurableSet_binCell d g j u') _ _)) measurable_const
    rw [show roBINPostArms β L d T g tGrid minCount j u = _ from
      funext (roBINPostArms_eq β L d T g tGrid minCount hj u)]
    exact Measurable.ite (((measurable_of_countable Finset.card).comp (hpre u))
        (measurableSet_Iic (a := (1 : ℕ)))) (hpre u)
      (Measurable.ite (measurableSet_le measurable_const
          (measurable_binVisitCount (T := T) (measurableSet_binCell d g j u) _ _)) (ho u)
        (Measurable.ite (measurableSet_le measurable_const (measurable_eval_indexed uStar huStar
          (fun w obs ↦ binVisitCount (binCell d g j w) (tGrid (j - 1)) (tGrid j) obs)
          fun w ↦ measurable_binVisitCount (measurableSet_binCell d g j w) _ _))
          (measurable_eval_indexed uStar huStar _ ho) (hpre u)))
  induction m with
  | zero =>
    have hpre : ∀ u, Measurable (roBINPreArms β L d T g tGrid minCount 1 u) := fun u ↦ by
      rw [show roBINPreArms β L d T g tGrid minCount 1 u = _ from
        funext (roBINPreArms_one β L d T g tGrid minCount u)]; exact measurable_const
    have ho := hown 1 le_rfl hpre; exact ⟨hpre, ho, hpost 1 le_rfl hpre ho⟩
  | succ m ih =>
    have hpre : ∀ u, Measurable (roBINPreArms β L d T g tGrid minCount (m + 2) u) := fun u ↦ by
      rw [show roBINPreArms β L d T g tGrid minCount (m + 2) u = _ from
        funext (roBINPreArms_succ β L d T g tGrid minCount m u)]; exact ih.2.2 _
    have ho := hown (m + 2) (by omega) hpre
    exact ⟨hpre, ho, hpost (m + 2) (by omega) hpre ho⟩

/-- Single-round coordinate event probability under `Measure.pi (fun _ ↦ roundLaw P)`. -/
theorem eval_roundLaw_fst_measureReal {d T : ℕ} (P : ContextualBandit d)
    {C : Set (Fin d → ℝ)} (hC : MeasurableSet C) (t : Fin T) :
    (Measure.pi fun _ : Fin T ↦ roundLaw P).real {ω : SampleSpace d T | (ω t).1 ∈ C} =
      P.covariateLaw.real C := by
  have hmp := (measurePreserving_eval (fun _ : Fin T ↦ roundLaw P) t).measure_preimage
    (s := Prod.fst ⁻¹' C) (measurable_fst hC).nullMeasurableSet
  rw [measureReal_def, show {ω : SampleSpace d T | (ω t).1 ∈ C} = eval t ⁻¹' (Prod.fst ⁻¹' C)
    from rfl, hmp, ← measureReal_def, roundLaw_fst_preimage_real P hC]

end MeasureHelpers

/-! ### Binomial visit-count concentration (`lemma_clean_event_1` and `RoBIN` visits) -/

section VisitConcentration

/-- Expected visit count `m_{C, i}^\star = (t_i - t_{i-1}) P_X(C)` in batch `i`. -/
noncomputable def mStar {d : ℕ} (P : ContextualBandit d) (tGrid : ℕ → ℕ) (i : ℕ)
    (C : Set (Fin d → ℝ)) : ℝ :=
  ((tGrid i - tGrid (i - 1) : ℕ) : ℝ) * P.covariateLaw.real C

/-- Definitional formula for `mStar`. -/
theorem mStar_def {d : ℕ} (P : ContextualBandit d) (tGrid : ℕ → ℕ) (i : ℕ)
    (C : Set (Fin d → ℝ)) :
    mStar P tGrid i C = ((tGrid i - tGrid (i - 1) : ℕ) : ℝ) * P.covariateLaw.real C := by rfl

/-- Expected bin visit count `mStar` is nonnegative. -/
theorem mStar_nonneg {d : ℕ} (P : ContextualBandit d) (tGrid : ℕ → ℕ) (i : ℕ)
    (C : Set (Fin d → ℝ)) : 0 ≤ mStar P tGrid i C := by
  rw [mStar_def P]; exact mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg

/-- Under `paperBaSEDBPolicy`, observed covariates equal true covariates at every round. -/
theorem paperBaSEDBPolicy_obs_fst {d M T : ℕ} {g : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l)
    {tGrid : ℕ → ℕ} (hv : IsValidBatchGrid M T tGrid) (seed : PolicySeed T)
    (ω : SampleSpace d T) (t : Fin T) :
    ((runPolicy (paperBaSEDBPolicy d M T g hg tGrid) seed ω).2 t).1 = (ω t).1 := by
  rcases hv.mem_batchIndex t with ⟨hb, ht1, ht2⟩
  rw [runPolicy_paperBaSEDBPolicy_eq hg hv seed ω hb ht1 ht2]

/-- Under `roBINPolicy`, observed covariates equal true covariates at every round. -/
theorem roBINPolicy_obs_fst {β L : ℝ} {d M T : ℕ} {g : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l)
    {tGrid : ℕ → ℕ} (hv : IsValidBatchGrid M T tGrid) (minCount : ℕ → ℕ)
    (seed : PolicySeed T) (ω : SampleSpace d T) (t : Fin T) :
    ((runPolicy (roBINPolicy β L d M T g hg tGrid minCount) seed ω).2 t).1 = (ω t).1 := by
  rcases hv.mem_batchIndex t with ⟨hb, ht1, ht2⟩
  rw [runPolicy_roBINPolicy_eq hg hv minCount seed ω hb ht1 ht2]

/-- **Single-bin multiplicative Chernoff bound** (`δ = 1 / 2`): for any measurable `C`, batch
`1 ≤ i ≤ M`, and policy preserving covariates, the probability that `m_{C,i}` falls outside
`[(1/2) mStar, (3/2) mStar]` is at most `2 * exp (-mStar / 12)`. -/
theorem binVisitCount_chernoff_le {d M T : ℕ} (P : ContextualBandit d)
    (pol : BatchedPolicy d M T) {tGrid : ℕ → ℕ} (hv : IsValidBatchGrid M T tGrid)
    (hfst : ∀ seed ω t, ((runPolicy pol seed ω).2 t).1 = (ω t).1)
    {C : Set (Fin d → ℝ)} (hC : MeasurableSet C) {i : ℕ} (hi1 : 1 ≤ i) (hiM : i ≤ M) :
    ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)).real
      {p : PolicySeed T × SampleSpace d T |
        (binVisitCount C (tGrid (i - 1)) (tGrid i) (runPolicy pol p.1 p.2).2 : ℝ) <
          (1 / 2 : ℝ) * mStar P tGrid i C ∨
        (3 / 2 : ℝ) * mStar P tGrid i C <
          (binVisitCount C (tGrid (i - 1)) (tGrid i) (runPolicy pol p.1 p.2).2 : ℝ)} ≤
      2 * Real.exp (-mStar P tGrid i C / 12) := by
  have hm_run : Measurable fun p : PolicySeed T × SampleSpace d T ↦
      (binVisitCount C (tGrid (i - 1)) (tGrid i) (runPolicy pol p.1 p.2).2 : ℝ) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      ((measurable_binVisitCount hC (tGrid (i - 1)) (tGrid i)).comp
        (measurable_snd.comp (measurable_runPolicy pol)))
  refine prod_measureReal_le_of_forall
    ((measurableSet_lt hm_run measurable_const).union (measurableSet_lt measurable_const hm_run))
    (by positivity) fun seed ↦ ?_
  let ν := Measure.pi fun _ : Fin T ↦ roundLaw P
  let s : Finset (Fin T) := Finset.univ.filter fun t ↦ tGrid (i - 1) ≤ t.val ∧ t.val < tGrid i
  let X : Fin T → SampleSpace d T → ℝ := fun t ω ↦ C.indicator (fun _ ↦ (1 : ℝ)) (ω t).1
  have hX_m : ∀ t : Fin T, Measurable (X t) := fun t ↦
    (measurable_const.indicator hC).comp (measurable_fst.comp (measurable_pi_apply t))
  have hindep : iIndepFun X ν := (iIndepFun_pi fun _ ↦ aemeasurable_id).comp
    (fun _ (q : (Fin d → ℝ) × ℝ × ℝ) ↦ C.indicator (fun _ ↦ (1 : ℝ)) q.1)
    (fun _ ↦ (measurable_const.indicator hC).comp measurable_fst)
  have h01 : ∀ t ∈ s, ∀ᵐ ω ∂ν, X t ω ∈ Set.Icc (0 : ℝ) 1 := fun t _ ↦
    Filter.Eventually.of_forall fun ω ↦ by by_cases hx : (ω t).1 ∈ C <;> simp [X, hx]
  have hint_t : ∀ t : Fin T, ∫ ω, X t ω ∂ν = P.covariateLaw.real C := fun t ↦ by
    have heq : X t = (eval t ⁻¹' (Prod.fst ⁻¹' C)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases h : (ω t).1 ∈ C <;> simp [X, h]
    have hmp := (measurePreserving_eval (fun _ : Fin T ↦ roundLaw P) t).measure_preimage
      (s := Prod.fst ⁻¹' C) (measurable_fst hC).nullMeasurableSet
    rw [heq, integral_indicator ((measurable_pi_apply t) (measurable_fst hC)), setIntegral_const,
      smul_eq_mul, mul_one, measureReal_def, hmp, ← measureReal_def,
      roundLaw_fst_preimage_real P hC]
  have hsum_int : ∑ t ∈ s, ν[X t] = mStar P tGrid i C := by
    simp_rw [hint_t, Finset.sum_const, nsmul_eq_mul, s, card_batch_filter_eq hv hi1 hiM]; rfl
  have hsum_eq : ∀ ω : SampleSpace d T,
      ((binVisitCount C (tGrid (i - 1)) (tGrid i) (runPolicy pol seed ω).2 : ℕ) : ℝ) =
        ∑ t ∈ s, X t ω := fun ω ↦ by
    rw [binVisitCount_def, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [hfst seed ω t]
    by_cases ht : tGrid (i - 1) ≤ t.val ∧ t.val < tGrid i
    · by_cases hxt : (ω t).1 ∈ C <;> simp [X, ht, hxt]
    · simp [ht]
  simp_rw [Set.mem_union, Set.mem_ofPred_eq, hsum_eq]
  have hm_nn := mStar_nonneg P tGrid i C
  have hlow := (measureReal_mono (show {ω | ∑ t ∈ s, X t ω < (1 / 2 : ℝ) * mStar P tGrid i C} ⊆
      {ω | ∑ t ∈ s, X t ω ≤ (1 - 1 / 2 : ℝ) * ∑ t ∈ s, ν[X t]} from fun _ h ↦ by
        rw [Set.mem_ofPred_eq] at h ⊢; rw [hsum_int]; linarith) (measure_ne_top _ _)).trans
    (hindep.measureReal_sum_le_one_sub_mul_le_exp (fun t _ ↦ (hX_m t).aemeasurable) h01
      (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hupp := (measureReal_mono (show {ω | (3 / 2 : ℝ) * mStar P tGrid i C < ∑ t ∈ s, X t ω} ⊆
      {ω | (1 + 1 / 2 : ℝ) * ∑ t ∈ s, ν[X t] ≤ ∑ t ∈ s, X t ω} from fun _ h ↦ by
        rw [Set.mem_ofPred_eq] at h ⊢; rw [hsum_int]; linarith) (measure_ne_top _ _)).trans
    (hindep.measureReal_sum_ge_one_add_mul_le_exp_div_three (fun t _ ↦ (hX_m t).aemeasurable)
      h01 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1))
  rw [hsum_int] at hlow hupp
  change ν.real ({ω | ∑ t ∈ s, X t ω < (1 / 2 : ℝ) * mStar P tGrid i C} ∪
    {ω | (3 / 2 : ℝ) * mStar P tGrid i C < ∑ t ∈ s, X t ω}) ≤
    2 * Real.exp (-mStar P tGrid i C / 12)
  exact (measureReal_union_le _ _).trans (by
    linarith [hlow.trans (Real.exp_le_exp.mpr (by linarith :
        -mStar P tGrid i C * (1 / 2) ^ 2 / 2 ≤ -mStar P tGrid i C / 12)),
      hupp.trans (Real.exp_le_exp.mpr (by linarith :
        -mStar P tGrid i C * (1 / 2) ^ 2 / 3 ≤ -mStar P tGrid i C / 12))])

private lemma binVisitCount_null_eq_zero {d M T : ℕ} (P : ContextualBandit d)
    (pol : BatchedPolicy d M T) (tGrid : ℕ → ℕ)
    (hfst : ∀ seed ω t, ((runPolicy pol seed ω).2 t).1 = (ω t).1)
    {C : Set (Fin d → ℝ)} (hC : MeasurableSet C) (hC0 : P.covariateLaw.real C = 0) (i : ℕ) :
    ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)).real
      {p : PolicySeed T × SampleSpace d T |
        binVisitCount C (tGrid (i - 1)) (tGrid i) (runPolicy pol p.1 p.2).2 ≠ 0} = 0 := by
  have hsub : {p : PolicySeed T × SampleSpace d T |
      binVisitCount C (tGrid (i - 1)) (tGrid i) (runPolicy pol p.1 p.2).2 ≠ 0} ⊆
      Set.univ ×ˢ (⋃ t : Fin T, {ω : SampleSpace d T | (ω t).1 ∈ C}) := by
    intro ⟨seed, ω⟩ hω; refine ⟨Set.mem_univ _, ?_⟩; by_contra hn
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hn; apply hω
    rw [binVisitCount_def]
    exact Finset.sum_eq_zero fun t _ ↦ by rw [hfst seed ω t]; simp [hn t]
  have hnull : ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P))
      (Set.univ ×ˢ (⋃ t : Fin T, {ω : SampleSpace d T | (ω t).1 ∈ C})) = 0 := by
    rw [Measure.prod_prod, measure_univ, one_mul]
    exact measure_iUnion_null fun t ↦ (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      (by rw [eval_roundLaw_fst_measureReal P hC t, hC0])
  rw [measureReal_def, measure_mono_null hsub hnull]; simp

/-- Clean visit-count event `E`:
`(1 / 2) m_{C, i}^\star ≤ m_{C, i} ≤ (3 / 2) m_{C, i}^\star` for all `1 ≤ i ≤ M` and all bins
`v : BinCoord d g i`. -/
def cleanVisitEvent {d T : ℕ} (P : ContextualBandit d) (M : ℕ) (g tGrid : ℕ → ℕ)
    (obs : ObsVec d T) : Prop :=
  ∀ i ∈ Finset.Icc 1 M, ∀ v : BinCoord d g i,
    (1 / 2 : ℝ) * mStar P tGrid i (binCell d g i v) ≤
        (binVisitCount (binCell d g i v) (tGrid (i - 1)) (tGrid i) obs : ℝ) ∧
      (binVisitCount (binCell d g i v) (tGrid (i - 1)) (tGrid i) obs : ℝ) ≤
        (3 / 2 : ℝ) * mStar P tGrid i (binCell d g i v)

/-- Definitional characterization of `cleanVisitEvent`. -/
theorem cleanVisitEvent_def {d T : ℕ} (P : ContextualBandit d) (M : ℕ) (g tGrid : ℕ → ℕ)
    (obs : ObsVec d T) :
    cleanVisitEvent P M g tGrid obs ↔
      ∀ i ∈ Finset.Icc 1 M, ∀ v : BinCoord d g i,
        (1 / 2 : ℝ) * mStar P tGrid i (binCell d g i v) ≤
            (binVisitCount (binCell d g i v) (tGrid (i - 1)) (tGrid i) obs : ℝ) ∧
          (binVisitCount (binCell d g i v) (tGrid (i - 1)) (tGrid i) obs : ℝ) ≤
            (3 / 2 : ℝ) * mStar P tGrid i (binCell d g i v) := by rfl

/-- Measurability of `cleanVisitEvent`. -/
theorem measurableSet_cleanVisitEvent {d T : ℕ} (P : ContextualBandit d) (M : ℕ)
    (g tGrid : ℕ → ℕ) :
    MeasurableSet {obs : ObsVec d T | cleanVisitEvent P M g tGrid obs} := by
  simp_rw [cleanVisitEvent_def P, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun v ↦ ?_
  have hm := (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
    (measurable_binVisitCount (T := T) (measurableSet_binCell d g i v) (tGrid (i - 1)) (tGrid i))
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

private lemma clean_visits_prob_core {d M T : ℕ} (P : ContextualBandit d)
    (pol : BatchedPolicy d M T) {g tGrid : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l)
    (hv : IsValidBatchGrid M T tGrid)
    (hfst : ∀ seed ω t, ((runPolicy pol seed ω).2 t).1 = (ω t).1)
    (I_idx : Finset ℕ) (hI : ∀ i ∈ I_idx, 1 ≤ i ∧ i ≤ M)
    (condPred : (i : ℕ) → BinCoord d g i → Prop) (err B : ℝ) (herr : 0 ≤ err)
    (hcond_one : ∀ i ∈ I_idx, ∀ u, condPred i u → 1 ≤ mStar P tGrid i (binCell d g i u))
    (hfail : ∀ i ∈ I_idx, ∀ u, condPred i u →
      2 * Real.exp (-mStar P tGrid i (binCell d g i u) / 12) ≤ err)
    (hB : (∑ i ∈ I_idx, ((tGrid i - tGrid (i - 1) : ℕ) : ℝ)) * err ≤ B)
    (E : ObsVec d T → Prop) (hE_meas : MeasurableSet {obs : ObsVec d T | E obs})
    (hE_imp : ∀ obs : ObsVec d T,
      (∀ i ∈ I_idx, ∀ u : BinCoord d g i,
        (P.covariateLaw.real (binCell d g i u) = 0 →
          binVisitCount (binCell d g i u) (tGrid (i - 1)) (tGrid i) obs = 0) ∧
        (condPred i u →
          (1 / 2 : ℝ) * mStar P tGrid i (binCell d g i u) ≤
              (binVisitCount (binCell d g i u) (tGrid (i - 1)) (tGrid i) obs : ℝ) ∧
            (binVisitCount (binCell d g i u) (tGrid (i - 1)) (tGrid i) obs : ℝ) ≤
              (3 / 2 : ℝ) * mStar P tGrid i (binCell d g i u))) → E obs) :
    1 - B ≤ ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)).real
      {p : PolicySeed T × SampleSpace d T | E (runPolicy pol p.1 p.2).2} := by
  classical
  let μ := (seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)
  have hEm : MeasurableSet {p : PolicySeed T × SampleSpace d T | E (runPolicy pol p.1 p.2).2} :=
    (measurable_snd.comp (measurable_runPolicy pol)) hE_meas
  let bad (i : ℕ) (u : BinCoord d g i) : Set (PolicySeed T × SampleSpace d T) :=
    {p | condPred i u ∧
      ((binVisitCount (binCell d g i u) (tGrid (i - 1)) (tGrid i)
            (runPolicy pol p.1 p.2).2 : ℝ) < (1 / 2 : ℝ) * mStar P tGrid i (binCell d g i u) ∨
        (3 / 2 : ℝ) * mStar P tGrid i (binCell d g i u) <
          (binVisitCount (binCell d g i u) (tGrid (i - 1)) (tGrid i)
            (runPolicy pol p.1 p.2).2 : ℝ))}
  let nullBad (i : ℕ) (u : BinCoord d g i) : Set (PolicySeed T × SampleSpace d T) :=
    if P.covariateLaw.real (binCell d g i u) = 0 then
      {p | binVisitCount (binCell d g i u) (tGrid (i - 1)) (tGrid i)
        (runPolicy pol p.1 p.2).2 ≠ 0} else ∅
  have hsub : {p : PolicySeed T × SampleSpace d T | ¬ E (runPolicy pol p.1 p.2).2} ⊆
      (⋃ i ∈ I_idx, ⋃ u : BinCoord d g i, bad i u) ∪
        (⋃ i ∈ I_idx, ⋃ u : BinCoord d g i, nullBad i u) := by
    intro p hp; rw [Set.mem_ofPred_eq] at hp; by_contra hn; apply hp; apply hE_imp
    intro i hi u; refine ⟨fun h0 ↦ ?_, fun hc ↦ ?_⟩ <;> by_contra hb
    · exact hn (Or.inr (Set.mem_biUnion hi (Set.mem_iUnion.mpr ⟨u, by simpa [nullBad, h0]⟩)))
    · rcases lt_or_ge ((binVisitCount (binCell d g i u) (tGrid (i - 1)) (tGrid i)
          (runPolicy pol p.1 p.2).2 : ℝ)) ((1 / 2 : ℝ) * mStar P tGrid i (binCell d g i u))
        with h1 | h1
      · exact hn (Or.inl (Set.mem_biUnion hi (Set.mem_iUnion.mpr ⟨u, hc, Or.inl h1⟩)))
      · exact hn (Or.inl (Set.mem_biUnion hi (Set.mem_iUnion.mpr
          ⟨u, hc, Or.inr (not_le.mp fun h2 ↦ hb ⟨h1, h2⟩)⟩)))
  have hsum_i : ∀ i ∈ I_idx,
      ∑ u : BinCoord d g i, μ.real (bad i u) ≤ ((tGrid i - tGrid (i - 1) : ℕ) : ℝ) * err := by
    intro i hi; rcases hI i hi with ⟨hi1, hiM⟩
    let S_i := (Finset.univ : Finset (BinCoord d g i)).filter (condPred i)
    have hbin : ∀ u, μ.real (bad i u) ≤ if condPred i u then err else 0 := fun u ↦ by
      by_cases hc : condPred i u
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
        exact ((measureReal_mono (fun _ hp ↦ (Set.mem_ofPred_eq.mp hp).2)
            (measure_ne_top _ _)).trans
          (binVisitCount_chernoff_le P pol hv hfst (measurableSet_binCell d g i u) hi1 hiM)).trans
          (hfail i hi u hc)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc,
          show bad i u = ∅ from by ext p; simp [bad, hc], measureReal_empty]
    have hcard : (S_i.card : ℝ) ≤ ((tGrid i - tGrid (i - 1) : ℕ) : ℝ) := calc
      (S_i.card : ℝ) = ∑ _u ∈ S_i, (1 : ℝ) := by simp
      _ ≤ ∑ u ∈ S_i, mStar P tGrid i (binCell d g i u) :=
          Finset.sum_le_sum fun u hu ↦ hcond_one i hi u (Finset.mem_filter.mp hu).2
      _ ≤ ∑ u : BinCoord d g i, mStar P tGrid i (binCell d g i u) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun u _ _ ↦ mStar_nonneg P tGrid i (binCell d g i u)
      _ = ((tGrid i - tGrid (i - 1) : ℕ) : ℝ) := by
          simp_rw [mStar_def, ← Finset.mul_sum]
          rw [sum_binCell_measureReal_eq_one P g hg i, mul_one]
    calc ∑ u : BinCoord d g i, μ.real (bad i u)
        ≤ ∑ u : BinCoord d g i, (if condPred i u then err else 0) :=
          Finset.sum_le_sum fun u _ ↦ hbin u
      _ = (S_i.card : ℝ) * err := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((tGrid i - tGrid (i - 1) : ℕ) : ℝ) * err := by gcongr
  have hbad_le : μ.real (⋃ i ∈ I_idx, ⋃ u : BinCoord d g i, bad i u) ≤ B :=
    (measureReal_biUnion_finset_le _ _).trans (((Finset.sum_le_sum fun i _ ↦
      measureReal_iUnion_fintype_le (bad i)).trans (Finset.sum_le_sum hsum_i)).trans
        (by rw [← Finset.sum_mul]; exact hB))
  have hnull_le : μ.real (⋃ i ∈ I_idx, ⋃ u : BinCoord d g i, nullBad i u) ≤ 0 := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
      measureReal_iUnion_fintype_le (nullBad i)).trans (Finset.sum_nonpos fun i _ ↦
        Finset.sum_nonpos fun u _ ↦ ?_))
    by_cases h0 : P.covariateLaw.real (binCell d g i u) = 0
    · simp only [nullBad, h0, ↓reduceIte]
      exact (binVisitCount_null_eq_zero P pol tGrid hfst (measurableSet_binCell d g i u) h0 i).le
    · simp [nullBad, h0]
  have hcompl : μ.real {p : PolicySeed T × SampleSpace d T | E (runPolicy pol p.1 p.2).2}ᶜ ≤ B :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (by linarith))
  rw [measureReal_compl hEm, measureReal_def, measure_univ, ENNReal.toReal_one] at hcompl
  linarith

/-- **Repaired Lemma 18** (`main.tex:3313–3321`):
assuming every positive-mass bin `C ∈ B_i` (`1 ≤ i ≤ M`) has expected visit count
`m_{C, i}^\star ≥ 12 log(2 T^2)`, the clean visit event `E` holds with probability at least
`1 - 1 / T`. -/
theorem lemma_clean_event_1 {d M T : ℕ} (hT : 1 ≤ T) (P : ContextualBandit d)
    (pol : BatchedPolicy d M T) {g tGrid : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l)
    (hv : IsValidBatchGrid M T tGrid)
    (hfst : ∀ seed ω t, ((runPolicy pol seed ω).2 t).1 = (ω t).1)
    (hm_pos : ∀ i ∈ Finset.Icc 1 M, ∀ v : BinCoord d g i,
      0 < P.covariateLaw.real (binCell d g i v) →
      12 * Real.log (2 * (T : ℝ) ^ 2) ≤ mStar P tGrid i (binCell d g i v)) :
    1 - 1 / (T : ℝ) ≤
      ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)).real
        {p : PolicySeed T × SampleSpace d T |
          cleanVisitEvent P M g tGrid (runPolicy pol p.1 p.2).2} := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hlog_ge1 : (1 : ℝ) ≤ 12 * Real.log (2 * (T : ℝ) ^ 2) :=
    one_le_twelve_mul_log_two.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log zero_lt_two (by nlinarith [show (1 : ℝ) ≤ T from by exact_mod_cast hT]))
      (by norm_num))
  have htele : ∑ i ∈ Finset.Icc 1 M, ((tGrid i - tGrid (i - 1) : ℕ) : ℝ) = (T : ℝ) := by
    have hnat := sum_Icc_sub_eq_of_isValidBatchGrid hv le_rfl
    rw [(isValidBatchGrid_def M T tGrid).mp hv |>.2.1] at hnat; exact_mod_cast hnat
  refine clean_visits_prob_core P pol hg hv hfst (Finset.Icc 1 M) (fun _ hi ↦ Finset.mem_Icc.mp hi)
    (fun i u ↦ 0 < P.covariateLaw.real (binCell d g i u)) (1 / (T : ℝ) ^ 2) (1 / (T : ℝ))
    (by positivity) (fun i hi u hp ↦ hlog_ge1.trans (hm_pos i hi u hp))
    (fun i hi u hp ↦ by
      have h1 : Real.exp (-mStar P tGrid i (binCell d g i u) / 12) ≤
          Real.exp (-Real.log (2 * (T : ℝ) ^ 2)) :=
        Real.exp_le_exp.mpr (by linarith [hm_pos i hi u hp])
      rw [Real.exp_neg, Real.exp_log (by positivity)] at h1
      linarith [show 2 * (2 * (T : ℝ) ^ 2)⁻¹ = 1 / (T : ℝ) ^ 2 by field_simp])
    (by rw [htele]; field_simp [hT_pos.ne']; rfl)
    (cleanVisitEvent P M g tGrid) (measurableSet_cleanVisitEvent P M g tGrid) fun obs h i hi v ↦ ?_
  by_cases h0 : P.covariateLaw.real (binCell d g i v) = 0
  · rw [(h i hi v).1 h0, mStar_def, h0, mul_zero]; norm_num
  · exact (h i hi v).2 (lt_of_le_of_ne measureReal_nonneg (Ne.symm h0))

/-- Unconditional `RoBIN` clean-visit event across batches `1 ≤ i ≤ M - 1`: null bins receive
`0` visits, and heavy bins (`12 * log(4 T^3) ≤ m_{C, i}^\star`) concentrate in `[1/2, 3/2]`. -/
def roBINCleanVisitEvent {d T : ℕ} (P : ContextualBandit d) (M : ℕ) (g tGrid : ℕ → ℕ)
    (obs : ObsVec d T) : Prop :=
  ∀ i ∈ Finset.Icc 1 (M - 1), ∀ u : BinCoord d g i,
    (P.covariateLaw.real (binCell d g i u) = 0 →
      binVisitCount (binCell d g i u) (tGrid (i - 1)) (tGrid i) obs = 0) ∧
    (12 * Real.log (4 * (T : ℝ) ^ 3) ≤ mStar P tGrid i (binCell d g i u) →
      (1 / 2 : ℝ) * mStar P tGrid i (binCell d g i u) ≤
          (binVisitCount (binCell d g i u) (tGrid (i - 1)) (tGrid i) obs : ℝ) ∧
        (binVisitCount (binCell d g i u) (tGrid (i - 1)) (tGrid i) obs : ℝ) ≤
          (3 / 2 : ℝ) * mStar P tGrid i (binCell d g i u))

/-- Definitional characterization of `roBINCleanVisitEvent`. -/
theorem roBINCleanVisitEvent_def {d T : ℕ} (P : ContextualBandit d) (M : ℕ) (g tGrid : ℕ → ℕ)
    (obs : ObsVec d T) :
    roBINCleanVisitEvent P M g tGrid obs ↔
      ∀ i ∈ Finset.Icc 1 (M - 1), ∀ u : BinCoord d g i,
        (P.covariateLaw.real (binCell d g i u) = 0 →
          binVisitCount (binCell d g i u) (tGrid (i - 1)) (tGrid i) obs = 0) ∧
        (12 * Real.log (4 * (T : ℝ) ^ 3) ≤ mStar P tGrid i (binCell d g i u) →
          (1 / 2 : ℝ) * mStar P tGrid i (binCell d g i u) ≤
              (binVisitCount (binCell d g i u) (tGrid (i - 1)) (tGrid i) obs : ℝ) ∧
            (binVisitCount (binCell d g i u) (tGrid (i - 1)) (tGrid i) obs : ℝ) ≤
              (3 / 2 : ℝ) * mStar P tGrid i (binCell d g i u)) := by rfl

/-- Measurability of `roBINCleanVisitEvent`. -/
theorem measurableSet_roBINCleanVisitEvent {d T : ℕ} (P : ContextualBandit d) (M : ℕ)
    (g tGrid : ℕ → ℕ) :
    MeasurableSet {obs : ObsVec d T | roBINCleanVisitEvent P M g tGrid obs} := by
  simp_rw [roBINCleanVisitEvent_def P, Set.ofPred_forall, Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun u ↦ MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun _ ↦ measurableSet_eq_fun (measurable_binVisitCount (T := T)
      (measurableSet_binCell d g i u) (tGrid (i - 1)) (tGrid i)) measurable_const
  · refine MeasurableSet.iInter fun _ ↦ ?_
    have hm := (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_binVisitCount
      (T := T) (measurableSet_binCell d g i u) (tGrid (i - 1)) (tGrid i))
    exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

/-- **Unconditional `RoBIN` clean-visit probability bound**: on *any* `P : ContextualBandit d`
(without any cell-mass lower bound), `roBINCleanVisitEvent` holds with probability at least
`1 - 1 / (2 T^2)`. -/
theorem roBIN_clean_visits_prob {d M T : ℕ} (hT : 1 ≤ T) (P : ContextualBandit d)
    (pol : BatchedPolicy d M T) {g tGrid : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l)
    (hv : IsValidBatchGrid M T tGrid)
    (hfst : ∀ seed ω t, ((runPolicy pol seed ω).2 t).1 = (ω t).1) :
    1 - 1 / (2 * (T : ℝ) ^ 2) ≤
      ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)).real
        {p : PolicySeed T × SampleSpace d T |
          roBINCleanVisitEvent P M g tGrid (runPolicy pol p.1 p.2).2} := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hlog_ge1 : (1 : ℝ) ≤ 12 * Real.log (4 * (T : ℝ) ^ 3) :=
    one_le_twelve_mul_log_two.trans (mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two
      (by linarith [one_le_pow₀ (n := 3) (by exact_mod_cast hT : (1 : ℝ) ≤ T)])) (by norm_num))
  have hsum_T : ∑ i ∈ Finset.Icc 1 (M - 1), ((tGrid i - tGrid (i - 1) : ℕ) : ℝ) ≤ (T : ℝ) := by
    have hnat : ∑ i ∈ Finset.Icc 1 (M - 1), (tGrid i - tGrid (i - 1)) ≤ T := by
      rw [sum_Icc_sub_eq_of_isValidBatchGrid hv (Nat.sub_le M 1)]
      have hleM := hv.add_sub_le (Nat.sub_le M 1) le_rfl
      rw [(isValidBatchGrid_def M T tGrid).mp hv |>.2.1] at hleM; omega
    exact_mod_cast hnat
  refine clean_visits_prob_core P pol hg hv hfst (Finset.Icc 1 (M - 1))
    (fun _ hi ↦ ⟨(Finset.mem_Icc.mp hi).1, by have := (Finset.mem_Icc.mp hi).2; omega⟩)
    (fun i u ↦ 12 * Real.log (4 * (T : ℝ) ^ 3) ≤ mStar P tGrid i (binCell d g i u))
    (1 / (2 * (T : ℝ) ^ 3)) (1 / (2 * (T : ℝ) ^ 2)) (by positivity)
    (fun _ _ _ hm ↦ hlog_ge1.trans hm)
    (fun i _ u hm ↦ by
      have h1 : Real.exp (-mStar P tGrid i (binCell d g i u) / 12) ≤
          Real.exp (-Real.log (4 * (T : ℝ) ^ 3)) := Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg, Real.exp_log (by positivity)] at h1
      have h2 : 2 * (4 * (T : ℝ) ^ 3)⁻¹ = 1 / (2 * (T : ℝ) ^ 3) := by ring
      linarith)
    ?_ (roBINCleanVisitEvent P M g tGrid) (measurableSet_roBINCleanVisitEvent P M g tGrid)
    fun _ h ↦ h
  calc (∑ i ∈ Finset.Icc 1 (M - 1), ((tGrid i - tGrid (i - 1) : ℕ) : ℝ)) *
        (1 / (2 * (T : ℝ) ^ 3)) ≤ (T : ℝ) * (1 / (2 * (T : ℝ) ^ 3)) := by gcongr
    _ = 1 / (2 * (T : ℝ) ^ 2) := by field_simp [hT_pos.ne']

/-- On `roBINCleanVisitEvent`, if batch `i` has length at least
`2 * max (minCount i) (12 * log(4 T^3)) * (3^d / cLow) * w_i^{-d}`, then for every
positive-mass cell `v`, `bestNeighbor v` collects at least `minCount i` samples. -/
theorem minCount_le_binVisitCount_bestNeighbor_of_roBINCleanVisitEvent
    {d M T : ℕ} {P : ContextualBandit d} {cLow cHigh : ℝ}
    (hbdd : HasBoundedDensity P.covariateLaw cLow cHigh) {g tGrid minCount : ℕ → ℕ}
    (hg : ∀ l, 1 ≤ g l) {obs : ObsVec d T} (hclean : roBINCleanVisitEvent P M g tGrid obs)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 (M - 1)) {v : BinCoord d g i}
    (hpos : 0 < P.covariateLaw.real (binCell d g i v))
    (hlen : 2 * max (minCount i : ℝ) (12 * Real.log (4 * (T : ℝ) ^ 3)) *
        ((3 : ℝ) ^ d / cLow) * (binWidth g i) ^ (-(d : ℝ)) ≤
      ((tGrid i - tGrid (i - 1) : ℕ) : ℝ)) :
    minCount i ≤
      binVisitCount
        (binCell d g i (bestNeighbor v fun u' ↦
          binVisitCount (binCell d g i u') (tGrid (i - 1)) (tGrid i) obs))
        (tGrid (i - 1)) (tGrid i) obs := by
  have hcLow : 0 < cLow := (hasBoundedDensity_def _ _ _).mp hbdd |>.1
  obtain ⟨u, huv, hu_mass⟩ :=
    exists_areNeighborBins_measureReal_ge hbdd P.support_covariateLaw hg hpos
  have hw_pos : 0 < binWidth g i := binWidth_pos hg i
  have hpow_mul : (binWidth g i) ^ (-(d : ℝ)) * (binWidth g i) ^ d = 1 := by
    rw [← Real.rpow_natCast (binWidth g i) d, ← Real.rpow_add hw_pos, neg_add_cancel,
      Real.rpow_zero]
  let R := max (minCount i : ℝ) (12 * Real.log (4 * (T : ℝ) ^ 3))
  have hm_ge : 2 * R ≤ mStar P tGrid i (binCell d g i u) := by
    rw [mStar_def]
    have h1 := mul_le_mul hlen hu_mass (by positivity) (Nat.cast_nonneg _)
    have h2 : 2 * R * ((3 : ℝ) ^ d / cLow) * (binWidth g i) ^ (-(d : ℝ)) *
        ((cLow / (3 : ℝ) ^ d) * (binWidth g i) ^ d) = 2 * R := by
      have hc : ((3 : ℝ) ^ d / cLow) * (cLow / (3 : ℝ) ^ d) = 1 := by field_simp
      calc _ = 2 * R * (((3 : ℝ) ^ d / cLow) * (cLow / (3 : ℝ) ^ d)) *
            ((binWidth g i) ^ (-(d : ℝ)) * (binWidth g i) ^ d) := by ring
        _ = 2 * R := by rw [hc, hpow_mul]; ring
    linarith
  have hm_heavy : 12 * Real.log (4 * (T : ℝ) ^ 3) ≤ mStar P tGrid i (binCell d g i u) := by
    linarith [le_max_right (minCount i : ℝ) (12 * Real.log (4 * (T : ℝ) ^ 3)),
      le_trans (Nat.cast_nonneg (minCount i))
        (le_max_left (minCount i : ℝ) (12 * Real.log (4 * (T : ℝ) ^ 3)))]
  have hvisit_u := ((hclean i hi u).2 hm_heavy).1
  have hmin_le_u : minCount i ≤ binVisitCount (binCell d g i u) (tGrid (i - 1)) (tGrid i) obs := by
    have hreal : (minCount i : ℝ) ≤
        (binVisitCount (binCell d g i u) (tGrid (i - 1)) (tGrid i) obs : ℝ) := by
      have := le_max_left (minCount i : ℝ) (12 * Real.log (4 * (T : ℝ) ^ 3)); linarith
    exact_mod_cast hreal
  exact hmin_le_u.trans ((bestNeighbor_spec v fun u' ↦
    binVisitCount (binCell d g i u') (tGrid (i - 1)) (tGrid i) obs).2 u huv)

end VisitConcentration

end Papers.arxiv_2511_03708
