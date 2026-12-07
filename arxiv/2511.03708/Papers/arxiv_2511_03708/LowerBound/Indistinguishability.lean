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

public import PaperLib.MeasureTheory.Group.TranslationOverlap
public import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
public import Papers.arxiv_2511_03708.CoinModel.ChiSqTV
public import Papers.arxiv_2511_03708.LowerBound.PrefixTV
public import Papers.arxiv_2511_03708.Variational.Precondition
public import Papers.arxiv_2511_03708.LowerBound.Schedule

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Mixture Indistinguishability, Bad-Batch Level Existence, and Single-Coordinate TV Bound

Constructs the hierarchical Bernoulli bandit mixtures `mixFullLaw`, `mixPrefixSampleLaw`, and
`mixObsPrefixLaw`, couples consecutive mixtures `Q_i` and `Q_{i+1}` to the coin model via
`stepRound`, proves consecutive indistinguishability, and
establishes existence of a bad-batch level `iStar`.

## Main declarations

- `Papers.arxiv_2511_03708.stripePrior`, `Papers.arxiv_2511_03708.mixFullLaw`,
  `Papers.arxiv_2511_03708.mixPrefixSampleLaw`, `Papers.arxiv_2511_03708.mixObsPrefixLaw`
- `Papers.arxiv_2511_03708.lemma_consecutive_family_tv`,
  `Papers.arxiv_2511_03708.lemma_consecutive_family_obs_tv`,
  `Papers.arxiv_2511_03708.lemma_exist_i`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):
- Section 5.3 Step 4 and Section 5.3: `lemma_consecutive_family_tv`,
  `lemma_consecutive_family_obs_tv`, `lemma_exist_i`.

## Formalization Notes

- None beyond the explicit large-horizon condition `LowerHorizonCond d M T β` making asymptotic
  `T` thresholds non-asymptotic.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2511_03708

/-! ### Mixture laws `Q_i` and coin-model coupling -/

section MixturesAndCoupling

/-- Active-set and Rademacher-sign configuration across all `M` stripes. -/
abbrev StripeParam {d M : ℕ} (S_lay : StripeLayout d M) : Type :=
  (∀ m : Fin M, Finset (Fin (S_lay.numCells m))) ×
    (∀ m : Fin M, Fin (S_lay.numCells m) → Bool)

/-- Prior distribution on `StripeParam S_lay` with prescribed per-stripe subset sizes `s m`. -/
noncomputable def stripePrior {d M : ℕ} (S_lay : StripeLayout d M) (s : Fin M → ℕ) :
    Measure (StripeParam S_lay) :=
  (Measure.pi fun m : Fin M ↦
      ProbabilityTheory.uniformPowersetCardMeasure (S_lay.numCells m) (s m)).prod
    (Measure.pi fun m : Fin M ↦
      Measure.pi fun _ : Fin (S_lay.numCells m) ↦
        bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)

theorem stripePrior_def {d M : ℕ} (S_lay : StripeLayout d M) (s : Fin M → ℕ) :
    stripePrior S_lay s =
      (Measure.pi fun m : Fin M ↦
          ProbabilityTheory.uniformPowersetCardMeasure (S_lay.numCells m) (s m)).prod
        (Measure.pi fun m : Fin M ↦
          Measure.pi fun _ : Fin (S_lay.numCells m) ↦
            bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) := by rfl

theorem isProbabilityMeasure_stripePrior {d M : ℕ} (S_lay : StripeLayout d M) (s : Fin M → ℕ)
    (hs : ∀ m, s m ≤ S_lay.numCells m) :
    IsProbabilityMeasure (stripePrior S_lay s) := by
  have : ∀ m, IsProbabilityMeasure
      (ProbabilityTheory.uniformPowersetCardMeasure (S_lay.numCells m) (s m)) :=
    fun m ↦ ProbabilityTheory.isProbabilityMeasure_uniformPowersetCardMeasure (hs m)
  rw [stripePrior_def]
  infer_instance

/-- Full-horizon mixture law `Q_i` on `PolicySeed T × SampleSpace d T`. -/
noncomputable def mixFullLaw {d M : ℕ} (S_lay : StripeLayout d M) {β L_lip : ℝ} (hβ0 : 0 < β)
    (hL : 0 < L_lip) (s : Fin M → ℕ) (i : Fin M) (T : ℕ) :
    Measure (PolicySeed T × SampleSpace d T) :=
  (stripePrior S_lay s).bind fun p ↦
    (seedMeasure T).prod
      (Measure.pi fun _ : Fin T ↦ roundLaw (S_lay.hardBandit hβ0 hL p.1 p.2 i))

theorem mixFullLaw_def {d M : ℕ} (S_lay : StripeLayout d M) {β L_lip : ℝ} (hβ0 : 0 < β)
    (hL : 0 < L_lip) (s : Fin M → ℕ) (i : Fin M) (T : ℕ) :
    mixFullLaw S_lay hβ0 hL s i T =
      (stripePrior S_lay s).bind fun p ↦
        (seedMeasure T).prod
          (Measure.pi fun _ : Fin T ↦ roundLaw (S_lay.hardBandit hβ0 hL p.1 p.2 i)) := by rfl

theorem isProbabilityMeasure_mixFullLaw {d M : ℕ} (S_lay : StripeLayout d M) {β L_lip : ℝ}
    (hβ0 : 0 < β) (hL : 0 < L_lip) (s : Fin M → ℕ) (hs : ∀ m, s m ≤ S_lay.numCells m)
    (i : Fin M) (T : ℕ) :
    IsProbabilityMeasure (mixFullLaw S_lay hβ0 hL s i T) := by
  have := isProbabilityMeasure_stripePrior S_lay s hs
  rw [mixFullLaw_def]
  refine MeasureTheory.isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable ?_
  filter_upwards with _
  infer_instance

/-- Prefix full-observation mixture law `Q_i^{\otimes n}` over the first `n` rounds. -/
noncomputable def mixPrefixSampleLaw {d M : ℕ} (S_lay : StripeLayout d M) {β L_lip : ℝ}
    (hβ0 : 0 < β) (hL : 0 < L_lip) (s : Fin M → ℕ) (i : Fin M) (T n : ℕ) :
    Measure (PolicySeed T × (Fin n → (Fin d → ℝ) × ℝ × ℝ)) :=
  (stripePrior S_lay s).bind fun p ↦ prefixSampleLaw (S_lay.hardBandit hβ0 hL p.1 p.2 i) T n

theorem mixPrefixSampleLaw_def {d M : ℕ} (S_lay : StripeLayout d M) {β L_lip : ℝ} (hβ0 : 0 < β)
    (hL : 0 < L_lip) (s : Fin M → ℕ) (i : Fin M) (T n : ℕ) :
    mixPrefixSampleLaw S_lay hβ0 hL s i T n =
      (stripePrior S_lay s).bind fun p ↦
        prefixSampleLaw (S_lay.hardBandit hβ0 hL p.1 p.2 i) T n := by rfl

theorem isProbabilityMeasure_mixPrefixSampleLaw {d M : ℕ} (S_lay : StripeLayout d M)
    {β L_lip : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip) (s : Fin M → ℕ)
    (hs : ∀ m, s m ≤ S_lay.numCells m) (i : Fin M) (T n : ℕ) :
    IsProbabilityMeasure (mixPrefixSampleLaw S_lay hβ0 hL s i T n) := by
  have := isProbabilityMeasure_stripePrior S_lay s hs
  rw [mixPrefixSampleLaw_def]
  refine MeasureTheory.isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable ?_
  filter_upwards with p
  exact isProbabilityMeasure_prefixSampleLaw (S_lay.hardBandit hβ0 hL p.1 p.2 i) T n

/-- Observed-prefix mixture law `Q_i^n` induced by `pol` up to round `n`. -/
noncomputable def mixObsPrefixLaw {d M : ℕ} (S_lay : StripeLayout d M) {β L_lip : ℝ}
    (hβ0 : 0 < β) (hL : 0 < L_lip) (s : Fin M → ℕ) (i : Fin M) {T : ℕ}
    (pol : BatchedPolicy d M T) (n : ℕ) : Measure (ObsVec d T) :=
  (mixFullLaw S_lay hβ0 hL s i T).map fun p ↦ maskObs n (runPolicy pol p.1 p.2).2

theorem mixObsPrefixLaw_def {d M : ℕ} (S_lay : StripeLayout d M) {β L_lip : ℝ} (hβ0 : 0 < β)
    (hL : 0 < L_lip) (s : Fin M → ℕ) (i : Fin M) {T : ℕ} (pol : BatchedPolicy d M T) (n : ℕ) :
    mixObsPrefixLaw S_lay hβ0 hL s i pol n =
      (mixFullLaw S_lay hβ0 hL s i T).map fun p ↦ maskObs n (runPolicy pol p.1 p.2).2 := by rfl

theorem isProbabilityMeasure_mixObsPrefixLaw {d M : ℕ} (S_lay : StripeLayout d M) {β L_lip : ℝ}
    (hβ0 : 0 < β) (hL : 0 < L_lip) (s : Fin M → ℕ) (hs : ∀ m, s m ≤ S_lay.numCells m)
    (i : Fin M) {T : ℕ} (pol : BatchedPolicy d M T) (n : ℕ) :
    IsProbabilityMeasure (mixObsPrefixLaw S_lay hβ0 hL s i pol n) := by
  have := isProbabilityMeasure_mixFullLaw S_lay hβ0 hL s hs i T
  rw [mixObsPrefixLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_maskObs n).comp (measurable_snd.comp (measurable_runPolicy pol))).aemeasurable).mpr
    inferInstance

private lemma pi_map_fin_castLE {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {n m : ℕ} (hn : n ≤ m) :
    (Measure.pi fun _ : Fin m ↦ μ).map (fun ω (t : Fin n) ↦ ω (Fin.castLE hn t)) =
      Measure.pi fun _ : Fin n ↦ μ := by
  classical
  have hm : Measurable (fun (ω : Fin m → α) (t : Fin n) ↦ ω (Fin.castLE hn t)) :=
    Measurable.of_eval fun t ↦ measurable_pi_apply (Fin.castLE hn t)
  refine (Measure.pi_eq fun E hE ↦ ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hE)]
  let E' : Fin m → Set α := fun j ↦ if hj : j.val < n then E ⟨j.val, hj⟩ else Set.univ
  have hE' : ∀ j : Fin m, MeasurableSet (E' j) := fun j ↦ by
    dsimp [E']; split_ifs
    · exact hE _
    · exact MeasurableSet.univ
  have hpre : (fun (ω : Fin m → α) (t : Fin n) ↦ ω (Fin.castLE hn t)) ⁻¹' Set.pi Set.univ E =
      Set.pi Set.univ E' := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, E']
    constructor
    · intro h j; split_ifs with hj
      · exact h ⟨j.val, hj⟩
      · trivial
    · intro h t
      have ht := h (Fin.castLE hn t)
      simpa [t.isLt] using ht
  rw [hpre, Measure.pi_pi]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin m))
    (fun j ↦ j.val < n)]
  have h2 : (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.val < n), μ (E' j)) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hnot : ¬ j.val < n := (Finset.mem_filter.mp hj).2
    simp [E', hnot]
  rw [h2, mul_one]
  refine Finset.prod_bij (fun (j : Fin m) hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
    (fun t _ ↦ ⟨Fin.castLE hn t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, rfl⟩)
    fun j hj ↦ ?_
  have hj_lt : j.val < n := (Finset.mem_filter.mp hj).2
  simp [E', hj_lt]

private lemma mixFullLaw_map_truncPrefix {d M T : ℕ} (S_lay : StripeLayout d M) {β L_lip : ℝ}
    (hβ0 : 0 < β) (hL : 0 < L_lip) (s : Fin M → ℕ) (i : Fin M) {n : ℕ} (hn : n ≤ T) :
    (mixFullLaw S_lay hβ0 hL s i T).map (fun p ↦ (p.1, truncPrefix n p.2)) =
      mixPrefixSampleLaw S_lay hβ0 hL s i T n := by
  have hmap : Measurable (fun p : PolicySeed T × SampleSpace d T ↦ (p.1, truncPrefix n p.2)) :=
    measurable_fst.prodMk ((measurable_truncPrefix n).comp measurable_snd)
  rw [mixFullLaw_def, mixPrefixSampleLaw_def,
    Measure.map_bind (measurable_of_countable _).aemeasurable hmap.aemeasurable]
  congr 1; funext p
  change ((seedMeasure T).prod _).map (Prod.map id (truncPrefix n)) = _
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_truncPrefix n), Measure.map_id]
  have htrunc : truncPrefix (d := d) (T := T) n =
      fun ω (t : Fin n) ↦ ω (Fin.castLE hn t) := by
    funext ω t; rw [truncPrefix_def]; simp [lt_of_lt_of_le t.isLt hn]; rfl
  rw [htrunc, pi_map_fin_castLE _ hn, prefixSampleLaw_def]

theorem mixObsPrefixLaw_eq_map_mixPrefixSampleLaw {d M T : ℕ} (hMT : M ≤ T)
    (S_lay : StripeLayout d M) {β L_lip : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip)
    (s : Fin M → ℕ) (i : Fin M) (pol : BatchedPolicy d M T) {n : ℕ} (hn : n ≤ T) :
    mixObsPrefixLaw S_lay hβ0 hL s i pol n =
      (mixPrefixSampleLaw S_lay hβ0 hL s i T n).map
        fun q ↦ maskObs n (runPolicy pol q.1 (extendPrefix n q.2)).2 := by
  have hm1 : Measurable fun p : PolicySeed T × SampleSpace d T ↦ (p.1, truncPrefix n p.2) :=
    measurable_fst.prodMk ((measurable_truncPrefix n).comp measurable_snd)
  have hm2 : Measurable fun q : PolicySeed T × (Fin n → (Fin d → ℝ) × ℝ × ℝ) ↦
      maskObs n (runPolicy pol q.1 (extendPrefix n q.2)).2 :=
    (measurable_maskObs n).comp (measurable_snd.comp ((measurable_runPolicy pol).comp
      (measurable_fst.prodMk ((measurable_extendPrefix n).comp measurable_snd))))
  have hcomp : (fun p : PolicySeed T × SampleSpace d T ↦ maskObs n (runPolicy pol p.1 p.2).2) =
      (fun q ↦ maskObs n (runPolicy pol q.1 (extendPrefix n q.2)).2) ∘
        fun p ↦ (p.1, truncPrefix n p.2) := by
    funext p; funext ℓ
    change maskObs n (runPolicy pol p.1 p.2).2 ℓ =
      maskObs n (runPolicy pol p.1 (extendPrefix n (truncPrefix n p.2))).2 ℓ
    change (if ℓ.val < n then (runPolicy pol p.1 p.2).2 ℓ else (0, false, 0)) =
      if ℓ.val < n then
        (runPolicy pol p.1 (extendPrefix n (truncPrefix n p.2))).2 ℓ else (0, false, 0)
    split_ifs with hℓ
    · exact (runPolicy_prefix_eq hMT pol n p.1
        fun t ht ↦ (extendPrefix_truncPrefix_apply_lt n p.2 ht).symm).2.2 ℓ hℓ
    · rfl
  rw [mixObsPrefixLaw_def, hcomp, ← Measure.map_map hm2 hm1,
    mixFullLaw_map_truncPrefix S_lay hβ0 hL s i hn]

theorem mixFullLaw_real_badBatchEvent_eq {d M T : ℕ} (hMT : M ≤ T) (S_lay : StripeLayout d M)
    {β L_lip : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip) (s : Fin M → ℕ)
    (hs : ∀ m, s m ≤ S_lay.numCells m) (pol : BatchedPolicy d M T) {cut : ℕ → ℕ}
    (hcut_mono : Monotone cut) (hcutM : cut M = T) (i k : Fin M) :
    (mixFullLaw S_lay hβ0 hL s i T).real
        {p | badBatchEvent cut k (runPolicy pol p.1 p.2).1} =
      (mixPrefixSampleLaw S_lay hβ0 hL s i T (cut k.val)).real
        {q | badBatchEvent cut k (runPolicy pol q.1 (extendPrefix (cut k.val) q.2)).1} := by
  have := isProbabilityMeasure_mixFullLaw S_lay hβ0 hL s hs i T
  let n := cut k.val
  have hnT : n ≤ T := (hcut_mono k.isLt.le).trans hcutM.le
  let g : PolicySeed T × SampleSpace d T →
      PolicySeed T × (Fin n → (Fin d → ℝ) × ℝ × ℝ) := fun p ↦ (p.1, truncPrefix n p.2)
  have hg : Measurable g :=
    measurable_fst.prodMk ((measurable_truncPrefix n).comp measurable_snd)
  let A₀ : Set (PolicySeed T × (Fin n → (Fin d → ℝ) × ℝ × ℝ)) :=
    {q | badBatchEvent cut k (runPolicy pol q.1 (extendPrefix n q.2)).1}
  have hA₀ : MeasurableSet A₀ := (measurableSet_badBatchEvent_grid cut k).preimage
    (measurable_fst.comp ((measurable_runPolicy pol).comp
      (measurable_fst.prodMk ((measurable_extendPrefix n).comp measurable_snd))))
  have hpre : {p : PolicySeed T × SampleSpace d T |
      badBatchEvent cut k (runPolicy pol p.1 p.2).1} = g ⁻¹' A₀ := by
    ext p
    exact badBatchEvent_prefix_iff hMT pol hcut_mono k p.1
      fun t ht ↦ (extendPrefix_truncPrefix_apply_lt n p.2 ht).symm
  rw [hpre, measureReal_def, ← Measure.map_apply hg hA₀,
    mixFullLaw_map_truncPrefix S_lay hβ0 hL s i hnT, ← measureReal_def]

theorem probTvDist_mixPrefixSampleLaw_mono {d M : ℕ} (S_lay : StripeLayout d M) {β L_lip : ℝ}
    (hβ0 : 0 < β) (hL : 0 < L_lip) (s : Fin M → ℕ) (i j : Fin M) (T : ℕ) {n n' : ℕ}
    (hn : n ≤ n') :
    probTvDist (mixPrefixSampleLaw S_lay hβ0 hL s i T n)
        (mixPrefixSampleLaw S_lay hβ0 hL s j T n) ≤
      probTvDist (mixPrefixSampleLaw S_lay hβ0 hL s i T n')
        (mixPrefixSampleLaw S_lay hβ0 hL s j T n') := by
  let proj : PolicySeed T × (Fin n' → (Fin d → ℝ) × ℝ × ℝ) →
      PolicySeed T × (Fin n → (Fin d → ℝ) × ℝ × ℝ) :=
    fun q ↦ (q.1, fun t : Fin n ↦ q.2 (Fin.castLE hn t))
  have hproj : Measurable proj := measurable_fst.prodMk
    (Measurable.of_eval fun t ↦ (measurable_pi_apply (Fin.castLE hn t)).comp measurable_snd)
  have hmap (k : Fin M) :
      (mixPrefixSampleLaw S_lay hβ0 hL s k T n').map proj =
        mixPrefixSampleLaw S_lay hβ0 hL s k T n := by
    rw [mixPrefixSampleLaw_def, mixPrefixSampleLaw_def,
      Measure.map_bind (measurable_of_countable _).aemeasurable hproj.aemeasurable]
    congr 1; funext p
    rw [prefixSampleLaw_def, prefixSampleLaw_def]
    change ((seedMeasure T).prod _).map
      (Prod.map (id : PolicySeed T → PolicySeed T)
        (fun (ω : Fin n' → (Fin d → ℝ) × ℝ × ℝ) (t : Fin n) ↦ ω (Fin.castLE hn t))) = _
    rw [← Measure.map_prod_map _ _ measurable_id
        (Measurable.of_eval fun t ↦ measurable_pi_apply (Fin.castLE hn t)),
      Measure.map_id, pi_map_fin_castLE _ hn]
  rw [← hmap i, ← hmap j]
  exact probTvDist_map_le hproj _ _

private lemma hardCovariateLaw_stripeBall {d M : ℕ} (S_lay : StripeLayout d M) (m : Fin M) :
    S_lay.hardCovariateLaw (⋃ j : Fin (S_lay.numCells m), S_lay.microBall m j) =
      ENNReal.ofReal ((S_lay.invWidth m : ℝ))⁻¹ := by
  have hdisj : Pairwise (Function.onFun Disjoint fun j : Fin (S_lay.numCells m) ↦
      S_lay.microBall m j) :=
    fun j₁ j₂ hne ↦ S_lay.disjoint_microBall fun h ↦ hne (by cases h; rfl)
  rw [measure_iUnion hdisj (fun j ↦ S_lay.measurableSet_microBall m j), tsum_fintype]
  simp_rw [S_lay.hardCovariateLaw_microBall]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    S_lay.numCells_mul_cellWidth_pow m]

private lemma invWidth_inv_lt_one {d M : ℕ} (S_lay : StripeLayout d M) (i m : Fin M)
    (hne : i ≠ m) : ((S_lay.invWidth m : ℝ))⁻¹ < 1 := by
  have hi_pos : (0 : ℝ) < ((S_lay.invWidth i : ℝ))⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (S_lay.invWidth_pos i))
  have hsum : ((S_lay.invWidth i : ℝ))⁻¹ + ((S_lay.invWidth m : ℝ))⁻¹ ≤
      ∑ k : Fin M, ((S_lay.invWidth k : ℝ))⁻¹ :=
    Finset.add_le_sum (s := Finset.univ) (f := fun k : Fin M ↦ ((S_lay.invWidth k : ℝ))⁻¹)
      (fun _ _ ↦ by positivity) (Finset.mem_univ i) (Finset.mem_univ m) hne
  linarith [S_lay.sum_invWidth]

private lemma hardPosReward_update_empty {d M : ℕ} (S_lay : StripeLayout d M) (β L_lip : ℝ)
    (S : ∀ k : Fin M, Finset (Fin (S_lay.numCells k)))
    (σ : ∀ k : Fin M, Fin (S_lay.numCells k) → Bool) (i : Fin M) (hi : i.val + 1 < M)
    (x : Fin d → ℝ) :
    S_lay.hardPosReward β L_lip (Function.update S ⟨i.val + 1, hi⟩ ∅) σ ⟨i.val + 1, hi⟩ x =
      S_lay.hardPosReward β L_lip S σ i x := by
  let m : Fin M := ⟨i.val + 1, hi⟩
  rw [StripeLayout.hardPosReward_def, StripeLayout.hardPosReward_def]
  congr 1
  have hnot : m ∉ Finset.univ.filter (fun k : Fin M ↦ k ≤ i) := by
    rw [Finset.mem_filter]; intro ⟨_, hki⟩
    have := Fin.le_def.mp hki; dsimp [m] at this; omega
  have hfilt : Finset.univ.filter (fun k : Fin M ↦ k ≤ m) =
      insert m (Finset.univ.filter (fun k : Fin M ↦ k ≤ i)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hkm
      by_cases heq : k = m
      · exact Or.inl heq
      · refine Or.inr (Fin.le_def.mpr ?_)
        have hklt : k.val ≠ m.val := fun h ↦ heq (Fin.ext h)
        have := Fin.le_def.mp hkm; dsimp [m] at this hklt; omega
    · rintro (rfl | hki)
      · exact le_rfl
      · exact Fin.le_def.mpr (by have := Fin.le_def.mp hki; dsimp [m]; omega)
  rw [hfilt, Finset.sum_insert hnot, Function.update_self, Finset.sum_empty, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hne : k ≠ m := fun heq ↦ hnot (heq ▸ hk)
  rw [Function.update_of_ne hne]

private lemma hardPosReward_update_mem_microBall_ne {d M : ℕ} (S_lay : StripeLayout d M)
    {β L_lip : ℝ} (hβ0 : 0 < β) (S : ∀ k : Fin M, Finset (Fin (S_lay.numCells k)))
    (σ : ∀ k : Fin M, Fin (S_lay.numCells k) → Bool) (i : Fin M) (hi : i.val + 1 < M)
    (S_m : Finset (Fin (S_lay.numCells ⟨i.val + 1, hi⟩)))
    (σ_m : Fin (S_lay.numCells ⟨i.val + 1, hi⟩) → Bool)
    {k : Fin M} (hk : k ≠ ⟨i.val + 1, hi⟩) (j : Fin (S_lay.numCells k)) {x : Fin d → ℝ}
    (hx : x ∈ S_lay.microBall k j) :
    S_lay.hardPosReward β L_lip (Function.update S ⟨i.val + 1, hi⟩ S_m)
        (Function.update σ ⟨i.val + 1, hi⟩ σ_m) ⟨i.val + 1, hi⟩ x =
      S_lay.hardPosReward β L_lip S σ i x := by
  let m : Fin M := ⟨i.val + 1, hi⟩
  rw [S_lay.hardPosReward_on_microBall hβ0 L_lip _ _ m hx,
    S_lay.hardPosReward_on_microBall hβ0 L_lip S σ i hx]
  have hne_val : k.val ≠ i.val + 1 := fun h ↦ hk (Fin.ext h)
  have hle : k ≤ m ↔ k ≤ i := by
    simp only [m, Fin.le_def]; omega
  simp only [hle, Function.update_of_ne hk]

private lemma hardPosReward_update_mem_microBall_eq {d M : ℕ} (S_lay : StripeLayout d M)
    {β L_lip : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip)
    (S : ∀ k : Fin M, Finset (Fin (S_lay.numCells k)))
    (σ : ∀ k : Fin M, Fin (S_lay.numCells k) → Bool) (m : Fin M)
    (S_m : Finset (Fin (S_lay.numCells m))) (σ_m : Fin (S_lay.numCells m) → Bool)
    (j : Fin (S_lay.numCells m)) {x : Fin d → ℝ} (hx : x ∈ S_lay.microBall m j) :
    let δ := S_lay.stripeDelta β L_lip m
    have hδ0 : 0 ≤ δ := (S_lay.stripeDelta_pos β hL m).le
    have hδ1 : δ < 1 / 2 :=
      lt_of_le_of_lt (S_lay.stripeDelta_le_quarter hβ0.le L_lip m) (by norm_num)
    S_lay.hardPosReward β L_lip (Function.update S m S_m) (Function.update σ m σ_m) m x =
      (coinBias S_m σ_m hδ0 hδ1 j : ℝ) := by
  intro δ hδ0 hδ1
  rw [S_lay.hardPosReward_on_microBall hβ0 L_lip _ _ m hx, coinBias_def,
    Function.update_self, Function.update_self]
  simp only [le_refl, true_and]
  split_ifs <;> simp <;> ring

private noncomputable def inBallCov {d M : ℕ} (S_lay : StripeLayout d M) (m : Fin M)
    (j : Fin (S_lay.numCells m)) : Measure (Fin d → ℝ) :=
  (ENNReal.ofReal (S_lay.cellWidth m ^ d))⁻¹ •
    S_lay.hardCovariateLaw.restrict (S_lay.microBall m j)

private lemma isProbabilityMeasure_inBallCov {d M : ℕ} (S_lay : StripeLayout d M) (m : Fin M)
    (j : Fin (S_lay.numCells m)) : IsProbabilityMeasure (inBallCov S_lay m j) := by
  refine ⟨?_⟩
  rw [inBallCov, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, S_lay.hardCovariateLaw_microBall m j]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (pow_pos (S_lay.cellWidth_pos m) d)).ne' ENNReal.ofReal_ne_top

private noncomputable def inBallReward (b : Bool) : Measure (ℝ × ℝ) :=
  (Measure.dirac (if b then (1 : ℝ) else 0)).prod
    (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩)

private lemma isProbabilityMeasure_inBallReward (b : Bool) :
    IsProbabilityMeasure (inBallReward b) := by
  rw [inBallReward]; infer_instance

private noncomputable def outBallRound {d M : ℕ} (S_lay : StripeLayout d M) {β L_lip : ℝ}
    (hβ0 : 0 < β) (hL : 0 < L_lip) (p : StripeParam S_lay) (i m : Fin M) :
    Measure ((Fin d → ℝ) × ℝ × ℝ) :=
  (ENNReal.ofReal (1 - ((S_lay.invWidth m : ℝ))⁻¹))⁻¹ •
    (roundLaw (S_lay.hardBandit hβ0 hL p.1 p.2 i)).restrict
      ((⋃ j : Fin (S_lay.numCells m), S_lay.microBall m j)ᶜ ×ˢ Set.univ)

private lemma isProbabilityMeasure_outBallRound {d M : ℕ} (S_lay : StripeLayout d M)
    {β L_lip : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip) (p : StripeParam S_lay) (i m : Fin M)
    (hne : i ≠ m) : IsProbabilityMeasure (outBallRound S_lay hβ0 hL p i m) := by
  refine ⟨?_⟩
  let B_m := ⋃ j : Fin (S_lay.numCells m), S_lay.microBall m j
  have hBm : MeasurableSet B_m := MeasurableSet.iUnion fun j ↦ S_lay.measurableSet_microBall m j
  have hp_lt : ((S_lay.invWidth m : ℝ))⁻¹ < 1 := invWidth_inv_lt_one S_lay i m hne
  have hp_nn : 0 ≤ ((S_lay.invWidth m : ℝ))⁻¹ := by positivity
  have hBc_mass : S_lay.hardCovariateLaw B_mᶜ =
      ENNReal.ofReal (1 - ((S_lay.invWidth m : ℝ))⁻¹) := by
    rw [prob_compl_eq_one_sub hBm, hardCovariateLaw_stripeBall S_lay m,
      ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hp_nn]
  have hround_mass : roundLaw (S_lay.hardBandit hβ0 hL p.1 p.2 i) (B_mᶜ ×ˢ Set.univ) =
      ENNReal.ofReal (1 - ((S_lay.invWidth m : ℝ))⁻¹) := by
    rw [roundLaw_def, Measure.compProd_apply_prod hBm.compl MeasurableSet.univ]
    have hconst : ∫⁻ _x in B_mᶜ,
        (S_lay.hardBandit hβ0 hL p.1 p.2 i).rewardKernel _x Set.univ ∂S_lay.hardCovariateLaw =
        ∫⁻ _x in B_mᶜ, (1 : ℝ≥0∞) ∂S_lay.hardCovariateLaw :=
      setLIntegral_congr_fun hBm.compl fun _x _ ↦ measure_univ
    rw [StripeLayout.hardBandit_covariateLaw, hconst, setLIntegral_one, hBc_mass]
  rw [outBallRound, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter]
  change (ENNReal.ofReal (1 - ((S_lay.invWidth m : ℝ))⁻¹))⁻¹ *
    roundLaw (S_lay.hardBandit hβ0 hL p.1 p.2 i) (B_mᶜ ×ˢ Set.univ) = 1
  rw [hround_mass]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp_lt)).ne'
    ENNReal.ofReal_ne_top

private noncomputable def stepRound {d M : ℕ} (S_lay : StripeLayout d M) {β L_lip : ℝ}
    (hβ0 : 0 < β) (hL : 0 < L_lip) (p : StripeParam S_lay) (i m : Fin M)
    (jb : Fin (S_lay.numCells m) × Bool) : Measure ((Fin d → ℝ) × ℝ × ℝ) :=
  ENNReal.ofReal ((S_lay.invWidth m : ℝ))⁻¹ •
      ((inBallCov S_lay m jb.1).prod (inBallReward jb.2)) +
    ENNReal.ofReal (1 - ((S_lay.invWidth m : ℝ))⁻¹) • outBallRound S_lay hβ0 hL p i m

private lemma isProbabilityMeasure_stepRound {d M : ℕ} (S_lay : StripeLayout d M) {β L_lip : ℝ}
    (hβ0 : 0 < β) (hL : 0 < L_lip) (p : StripeParam S_lay) (i m : Fin M) (hne : i ≠ m)
    (jb : Fin (S_lay.numCells m) × Bool) :
    IsProbabilityMeasure (stepRound S_lay hβ0 hL p i m jb) := by
  have := isProbabilityMeasure_inBallCov S_lay m jb.1
  have := isProbabilityMeasure_inBallReward jb.2
  have := isProbabilityMeasure_outBallRound S_lay hβ0 hL p i m hne
  have hp_lt : ((S_lay.invWidth m : ℝ))⁻¹ < 1 := invWidth_inv_lt_one S_lay i m hne
  have hp_nn : 0 ≤ ((S_lay.invWidth m : ℝ))⁻¹ := by positivity
  refine ⟨?_⟩
  rw [stepRound, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, mul_one]
  rw [← ENNReal.ofReal_add hp_nn (sub_nonneg.mpr hp_lt.le), add_sub_cancel, ENNReal.ofReal_one]

private lemma bernoulli_bind_inBallReward (q : unitInterval) :
    (bernoulliMeasure true false q).bind inBallReward =
      (bernoulliMeasure (1 : ℝ) 0 q).prod
        (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩) := by
  classical
  let berHalf : Measure ℝ := bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩
  have hmap : (bernoulliMeasure true false q).map (fun b : Bool ↦ if b then (1 : ℝ) else 0) =
      bernoulliMeasure (1 : ℝ) 0 q := by
    rw [map_bernoulliMeasure true false _ q]; rfl
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [← hmap, Measure.map_apply (measurable_of_countable _) hs,
    Measure.bind_apply (hs.prod ht) (measurable_of_countable _).aemeasurable, lintegral_fintype]
  have hLHS : ∑ b : Bool, inBallReward b (s ×ˢ t) * bernoulliMeasure true false q {b} =
      (∑ b : Bool,
          (if (if b then (1 : ℝ) else 0) ∈ s then bernoulliMeasure true false q {b} else 0)) *
        berHalf t := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [inBallReward, Measure.prod_prod, Measure.dirac_apply' _ hs, Set.indicator_apply]
    by_cases h1 : (if b then (1 : ℝ) else 0) ∈ s
    · simp only [h1, ↓reduceIte, Pi.one_apply, one_mul, berHalf]; rw [mul_comm]
    · simp [h1]
  have hRHS : bernoulliMeasure true false q ((fun b : Bool ↦ if b then (1 : ℝ) else 0) ⁻¹' s) *
      berHalf t =
      (∑ b : Bool,
          (if (if b then (1 : ℝ) else 0) ∈ s then bernoulliMeasure true false q {b} else 0)) *
        berHalf t := by
    congr 1
    let g : Bool → ℝ := fun b ↦ if b then 1 else 0
    let A : Set Bool := g ⁻¹' s
    rw [← lintegral_indicator_one (MeasurableSet.of_discrete (s := A)), lintegral_fintype]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change A.indicator 1 b * bernoulliMeasure true false q {b} =
      if g b ∈ s then bernoulliMeasure true false q {b} else 0
    by_cases hb : g b ∈ s
    · have hmem : b ∈ A := hb
      rw [Set.indicator_of_mem hmem, Pi.one_apply, one_mul, ite_eq_left_iff.mpr fun h ↦ absurd hb h]
    · have hnot : b ∉ A := hb
      rw [Set.indicator_of_notMem hnot, zero_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hb]
  exact hLHS.trans hRHS.symm

lemma stripeDelta_bounds {d M : ℕ} (S_lay : StripeLayout d M) {β L_lip : ℝ}
    (hβ0 : 0 < β) (hL : 0 < L_lip) (m : Fin M) :
    0 ≤ S_lay.stripeDelta β L_lip m ∧ S_lay.stripeDelta β L_lip m < 1 / 2 :=
  ⟨(S_lay.stripeDelta_pos β hL m).le,
   lt_of_le_of_lt (S_lay.stripeDelta_le_quarter hβ0.le L_lip m) (by norm_num)⟩

private lemma coinParamRound_bind_stepRound {d M : ℕ} (S_lay : StripeLayout d M) {β L_lip : ℝ}
    (hβ0 : 0 < β) (hL : 0 < L_lip) (p : StripeParam S_lay) (i : Fin M) (hi : i.val + 1 < M)
    (S_m : Finset (Fin (S_lay.numCells ⟨i.val + 1, hi⟩)))
    (σ_m : Fin (S_lay.numCells ⟨i.val + 1, hi⟩) → Bool) :
    let m : Fin M := ⟨i.val + 1, hi⟩
    let δ := S_lay.stripeDelta β L_lip m
    have hδ0 : 0 ≤ δ := (stripeDelta_bounds S_lay hβ0 hL m).1
    have hδ1 : δ < 1 / 2 := (stripeDelta_bounds S_lay hβ0 hL m).2
    (coinParamRound (S_lay.numCells m) S_m σ_m δ hδ0 hδ1).bind
        (stepRound S_lay hβ0 hL p i m) =
      roundLaw
        (S_lay.hardBandit hβ0 hL (Function.update p.1 m S_m) (Function.update p.2 m σ_m) m) := by
  intro m δ hδ0 hδ1
  let z := S_lay.numCells m
  let B_m := ⋃ j : Fin z, S_lay.microBall m j
  have hBm : MeasurableSet B_m := MeasurableSet.iUnion fun j ↦ S_lay.measurableSet_microBall m j
  have hne : i ≠ m := Fin.ne_of_val_ne (by dsimp [m]; omega)
  have hp_lt : ((S_lay.invWidth m : ℝ))⁻¹ < 1 := invWidth_inv_lt_one S_lay i m hne
  have hz_pos : 1 ≤ z := S_lay.numCells_pos m
  have : IsProbabilityMeasure (coinParamRound z S_m σ_m δ hδ0 hδ1) :=
    isProbabilityMeasure_coinParamRound hz_pos S_m σ_m hδ0 hδ1
  have hcpr_sing (j : Fin z) (b : Bool) :
      coinParamRound z S_m σ_m δ hδ0 hδ1 {(j, b)} =
        (z : ℝ≥0∞)⁻¹ * bernoulliMeasure true false (coinBias S_m σ_m hδ0 hδ1 j) {b} := by
    rw [coinParamRound_def, Measure.bind_apply (measurableSet_singleton (j, b))
      (measurable_of_countable _).aemeasurable, lintegral_fintype]
    have hsing : ∀ j' : Fin z,
        ((bernoulliMeasure true false (coinBias S_m σ_m hδ0 hδ1 j')).map (Prod.mk j'))
            {(j, b)} * (uniformOn (Set.univ : Set (Fin z))) {j'} =
          if j' = j then (z : ℝ≥0∞)⁻¹ *
            bernoulliMeasure true false (coinBias S_m σ_m hδ0 hδ1 j) {b} else 0 := by
      intro j'
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton (j, b))]
      by_cases hjj' : j' = j
      · subst hjj'
        have hpre : Prod.mk j' ⁻¹' {(j', b)} = ({b} : Set Bool) := by ext b'; simp
        rw [hpre, uniformOn_univ]
        simp [mul_comm]
      · have hpre : Prod.mk j' ⁻¹' {(j, b)} = ∅ := by ext b'; simp [hjj']
        rw [hpre, measure_empty, zero_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hjj']
    simp only [hsing, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.bind_apply hE (measurable_of_countable _).aemeasurable, lintegral_fintype,
    Fintype.sum_prod_type]
  have hsum_split : (∑ j : Fin z, ∑ b : Bool,
        stepRound S_lay hβ0 hL p i m (j, b) E * coinParamRound z S_m σ_m δ hδ0 hδ1 {(j, b)}) =
      (∑ j : Fin z, (z : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((S_lay.invWidth m : ℝ))⁻¹ *
        ∑ b : Bool, bernoulliMeasure true false (coinBias S_m σ_m hδ0 hδ1 j) {b} *
          ((inBallCov S_lay m j).prod (inBallReward b)) E) +
      ENNReal.ofReal (1 - ((S_lay.invWidth m : ℝ))⁻¹) * outBallRound S_lay hβ0 hL p i m E := by
    have h1 : ∀ j : Fin z, ∑ b : Bool, stepRound S_lay hβ0 hL p i m (j, b) E *
          coinParamRound z S_m σ_m δ hδ0 hδ1 {(j, b)} =
        ((z : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((S_lay.invWidth m : ℝ))⁻¹ *
          ∑ b : Bool, bernoulliMeasure true false (coinBias S_m σ_m hδ0 hδ1 j) {b} *
            ((inBallCov S_lay m j).prod (inBallReward b)) E) +
        ((z : ℝ≥0∞)⁻¹ * (∑ b : Bool, bernoulliMeasure true false (coinBias S_m σ_m hδ0 hδ1 j) {b}) *
          (ENNReal.ofReal (1 - ((S_lay.invWidth m : ℝ))⁻¹) *
            outBallRound S_lay hβ0 hL p i m E)) := by
      intro j
      simp_rw [stepRound, add_apply, smul_apply, smul_eq_mul, hcpr_sing j, add_mul]
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun b _ ↦ ?_ <;> ring
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    have hber : ∀ j : Fin z,
        ∑ b : Bool, bernoulliMeasure true false (coinBias S_m σ_m hδ0 hδ1 j) {b} = 1 := by
      intro j; rw [Fintype.sum_bool]
      calc bernoulliMeasure true false (coinBias S_m σ_m hδ0 hδ1 j) {true} +
            bernoulliMeasure true false (coinBias S_m σ_m hδ0 hδ1 j) {false}
          = bernoulliMeasure true false (coinBias S_m σ_m hδ0 hδ1 j) ({true} ∪ {false}) := by
              rw [measure_union (by simp) (measurableSet_singleton _)]
        _ = bernoulliMeasure true false (coinBias S_m σ_m hδ0 hδ1 j) Set.univ := by
              rw [show ({true} ∪ {false} : Set Bool) = Set.univ by ext b; cases b <;> simp]
        _ = 1 := measure_univ
    simp_rw [hber, mul_one, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hz_ne : (z : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [ENNReal.mul_inv_cancel hz_ne (ENNReal.natCast_ne_top z), one_mul]
  rw [hsum_split]
  let P_m := S_lay.hardBandit hβ0 hL (Function.update p.1 m S_m) (Function.update p.2 m σ_m) m
  let P_i := S_lay.hardBandit hβ0 hL p.1 p.2 i
  have hpart1 : (∑ j : Fin z, (z : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((S_lay.invWidth m : ℝ))⁻¹ *
        ∑ b : Bool, bernoulliMeasure true false (coinBias S_m σ_m hδ0 hδ1 j) {b} *
          ((inBallCov S_lay m j).prod (inBallReward b)) E) =
      ∫⁻ x in B_m, P_m.rewardKernel x (Prod.mk x ⁻¹' E) ∂S_lay.hardCovariateLaw := by
    have hw_coeff : (z : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((S_lay.invWidth m : ℝ))⁻¹ =
        ENNReal.ofReal (S_lay.cellWidth m ^ d) := by
      have hcw_pos : 0 < S_lay.cellWidth m ^ d := pow_pos (S_lay.cellWidth_pos m) d
      have hmul := S_lay.numCells_mul_cellWidth_pow m
      change (z : ℝ) * S_lay.cellWidth m ^ d = ((S_lay.invWidth m : ℝ))⁻¹ at hmul
      rw [← hmul, ENNReal.ofReal_mul (Nat.cast_nonneg z), ENNReal.ofReal_natCast, ← mul_assoc,
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top z),
        one_mul]
    have hdisj : Pairwise (Function.onFun Disjoint fun j : Fin z ↦ S_lay.microBall m j) :=
      fun j₁ j₂ hne' ↦ S_lay.disjoint_microBall fun h ↦ hne' (by cases h; rfl)
    rw [lintegral_iUnion (fun j ↦ S_lay.measurableSet_microBall m j) hdisj, tsum_fintype]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have := isProbabilityMeasure_inBallCov S_lay m j
    have hterm_b (b : Bool) :
        ((inBallCov S_lay m j).prod (inBallReward b)) E =
          (ENNReal.ofReal (S_lay.cellWidth m ^ d))⁻¹ *
            ∫⁻ x in S_lay.microBall m j, (inBallReward b) (Prod.mk x ⁻¹' E)
              ∂S_lay.hardCovariateLaw := by
      have : IsProbabilityMeasure (inBallReward b) := isProbabilityMeasure_inBallReward b
      rw [Measure.prod_apply hE, inBallCov, lintegral_smul_measure, smul_eq_mul]
    simp only [hterm_b, hw_coeff]
    have hfactor : ∑ b : Bool, bernoulliMeasure true false (coinBias S_m σ_m hδ0 hδ1 j) {b} *
          ((ENNReal.ofReal (S_lay.cellWidth m ^ d))⁻¹ *
            ∫⁻ x in S_lay.microBall m j, (inBallReward b) (Prod.mk x ⁻¹' E)
              ∂S_lay.hardCovariateLaw) =
        (ENNReal.ofReal (S_lay.cellWidth m ^ d))⁻¹ *
          ∑ b : Bool, bernoulliMeasure true false (coinBias S_m σ_m hδ0 hδ1 j) {b} *
            ∫⁻ x in S_lay.microBall m j, (inBallReward b) (Prod.mk x ⁻¹' E)
              ∂S_lay.hardCovariateLaw := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hfactor, ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (pow_pos (S_lay.cellWidth_pos m) d)).ne'
        ENNReal.ofReal_ne_top, one_mul]
    have hprob_rew : ∀ b : Bool, IsProbabilityMeasure (inBallReward b) :=
      isProbabilityMeasure_inBallReward
    have hsum_int :
        (∑ b : Bool, bernoulliMeasure true false (coinBias S_m σ_m hδ0 hδ1 j) {b} *
          ∫⁻ x in S_lay.microBall m j, (inBallReward b) (Prod.mk x ⁻¹' E)
            ∂S_lay.hardCovariateLaw) =
        ∫⁻ x in S_lay.microBall m j,
          (∑ b : Bool, bernoulliMeasure true false (coinBias S_m σ_m hδ0 hδ1 j) {b} *
            (inBallReward b) (Prod.mk x ⁻¹' E)) ∂S_lay.hardCovariateLaw := by
      have hm_b (b : Bool) : Measurable fun x : Fin d → ℝ ↦
          bernoulliMeasure true false (coinBias S_m σ_m hδ0 hδ1 j) {b} *
            (inBallReward b) (Prod.mk x ⁻¹' E) :=
        measurable_const.mul (measurable_measure_prodMk_left hE)
      simp_rw [← lintegral_const_mul _ (measurable_measure_prodMk_left hE)]
      exact (lintegral_finsetSum Finset.univ fun b _ ↦ hm_b b).symm
    rw [hsum_int]
    refine setLIntegral_congr_fun (S_lay.measurableSet_microBall m j) fun x hx ↦ ?_
    have hbind_app :
        (∑ b : Bool, bernoulliMeasure true false (coinBias S_m σ_m hδ0 hδ1 j) {b} *
          (inBallReward b) (Prod.mk x ⁻¹' E)) =
          ((bernoulliMeasure true false (coinBias S_m σ_m hδ0 hδ1 j)).bind inBallReward)
            (Prod.mk x ⁻¹' E) := by
      rw [Measure.bind_apply (hE.preimage measurable_prodMk_left)
        (measurable_of_countable _).aemeasurable, lintegral_fintype]
      refine Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
    rw [hbind_app, bernoulli_bind_inBallReward]
    symm
    have hrk : P_m.rewardKernel x =
        (bernoulliMeasure (1 : ℝ) 0 ⟨S_lay.hardPosReward β L_lip (Function.update p.1 m S_m)
            (Function.update p.2 m σ_m) m x,
          S_lay.hardPosReward_mem_Icc hβ0 hL _ _ m x⟩).prod
          (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩) := by
      dsimp [P_m]; rw [StripeLayout.hardBandit_rewardKernel, StripeLayout.hardRewardKernel_apply]
    rw [hrk]
    refine congrArg (fun q ↦ ((bernoulliMeasure (1 : ℝ) 0 q).prod
      (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩)) (Prod.mk x ⁻¹' E)) ?_
    exact Subtype.ext (hardPosReward_update_mem_microBall_eq S_lay hβ0 hL p.1 p.2 m S_m σ_m j hx)
  have hpart2 : ENNReal.ofReal (1 - ((S_lay.invWidth m : ℝ))⁻¹) *
        outBallRound S_lay hβ0 hL p i m E =
      ∫⁻ x in B_mᶜ, P_m.rewardKernel x (Prod.mk x ⁻¹' E) ∂S_lay.hardCovariateLaw := by
    rw [outBallRound, smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp_lt)).ne' ENNReal.ofReal_ne_top,
      one_mul, Measure.restrict_apply hE, roundLaw_def,
      Measure.compProd_apply (hE.inter (hBm.compl.prod MeasurableSet.univ))]
    have hrew : (fun x : Fin d → ℝ ↦
        P_i.rewardKernel x (Prod.mk x ⁻¹' (E ∩ (B_mᶜ ×ˢ Set.univ)))) =
        B_mᶜ.indicator fun x ↦ P_i.rewardKernel x (Prod.mk x ⁻¹' E) := by
      ext1 x
      by_cases hx : x ∈ B_mᶜ
      · rw [Set.indicator_of_mem hx]
        congr 1; ext y; simp [hx]
      · rw [Set.indicator_of_notMem hx]
        have hpre : Prod.mk x ⁻¹' (E ∩ (B_mᶜ ×ˢ Set.univ)) = ∅ := by
          ext y; simp [hx]
        rw [hpre, measure_empty]
    rw [hrew, lintegral_indicator hBm.compl,
      show P_i.covariateLaw = S_lay.hardCovariateLaw from
        S_lay.hardBandit_covariateLaw hβ0 hL p.1 p.2 i]
    refine setLIntegral_congr_fun_ae hBm.compl ?_
    have hsupp : ∀ᵐ x ∂S_lay.hardCovariateLaw, x ∈ S_lay.supportUnion := by
      rw [ae_iff, StripeLayout.hardCovariateLaw_def]
      change ((2 : ℝ≥0∞) ^ d • volume.restrict S_lay.supportUnion) S_lay.supportUnionᶜ = 0
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply S_lay.measurableSet_supportUnion.compl]
      simp
    filter_upwards [hsupp] with x hxU hxBc
    rw [StripeLayout.supportUnion_def, Set.mem_iUnion] at hxU
    rcases hxU with ⟨k, hxU⟩
    rw [Set.mem_iUnion] at hxU
    rcases hxU with ⟨j, hxB⟩
    have hkm : k ≠ m := fun heq ↦ by
      subst heq
      exact hxBc (Set.mem_iUnion.mpr ⟨j, hxB⟩)
    have hrk_i : P_i.rewardKernel x =
        (bernoulliMeasure (1 : ℝ) 0 ⟨S_lay.hardPosReward β L_lip p.1 p.2 i x,
          S_lay.hardPosReward_mem_Icc hβ0 hL p.1 p.2 i x⟩).prod
          (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩) := by
      dsimp [P_i]; rw [StripeLayout.hardBandit_rewardKernel, StripeLayout.hardRewardKernel_apply]
    have hrk_m : P_m.rewardKernel x =
        (bernoulliMeasure (1 : ℝ) 0 ⟨S_lay.hardPosReward β L_lip (Function.update p.1 m S_m)
            (Function.update p.2 m σ_m) m x,
          S_lay.hardPosReward_mem_Icc hβ0 hL _ _ m x⟩).prod
          (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩) := by
      dsimp [P_m]; rw [StripeLayout.hardBandit_rewardKernel, StripeLayout.hardRewardKernel_apply]
    congr 1
    rw [hrk_i, hrk_m]
    congr 2
    ext1
    exact (hardPosReward_update_mem_microBall_ne S_lay hβ0 p.1 p.2 i hi S_m σ_m hkm j hxB).symm
  rw [hpart1, hpart2, lintegral_add_compl _ hBm, roundLaw_def, Measure.compProd_apply hE,
    StripeLayout.hardBandit_covariateLaw]

private lemma coinParamLaw_bind_multiStepKernel {d M : ℕ} (S_lay : StripeLayout d M) {β L_lip : ℝ}
    (hβ0 : 0 < β) (hL : 0 < L_lip) (p : StripeParam S_lay) (i : Fin M) (hi : i.val + 1 < M)
    (S_m : Finset (Fin (S_lay.numCells ⟨i.val + 1, hi⟩)))
    (σ_m : Fin (S_lay.numCells ⟨i.val + 1, hi⟩) → Bool) (n : ℕ) :
    let m : Fin M := ⟨i.val + 1, hi⟩
    let δ := S_lay.stripeDelta β L_lip m
    have hδ0 : 0 ≤ δ := (stripeDelta_bounds S_lay hβ0 hL m).1
    have hδ1 : δ < 1 / 2 := (stripeDelta_bounds S_lay hβ0 hL m).2
    (coinParamLaw (S_lay.numCells m) n S_m σ_m δ hδ0 hδ1).bind
        (fun ω ↦ Measure.pi fun t ↦ stepRound S_lay hβ0 hL p i m (ω t)) =
      Measure.pi fun _ : Fin n ↦
        roundLaw (S_lay.hardBandit hβ0 hL
          (Function.update p.1 m S_m) (Function.update p.2 m σ_m) m) := by
  intro m δ hδ0 hδ1
  let z := S_lay.numCells m
  have hz_pos : 1 ≤ z := S_lay.numCells_pos m
  have hne : i ≠ m := Fin.ne_of_val_ne (by dsimp [m]; omega)
  have : ∀ jb, IsProbabilityMeasure (stepRound S_lay hβ0 hL p i m jb) :=
    isProbabilityMeasure_stepRound S_lay hβ0 hL p i m hne
  have : IsProbabilityMeasure (coinParamRound z S_m σ_m δ hδ0 hδ1) :=
    isProbabilityMeasure_coinParamRound hz_pos S_m σ_m hδ0 hδ1
  refine (Measure.pi_eq fun E hE ↦ ?_).symm
  rw [Measure.bind_apply (MeasurableSet.univ_pi hE) (measurable_of_countable _).aemeasurable,
    lintegral_fintype]
  calc ∑ ω : Fin n → Fin z × Bool,
        (Measure.pi fun t : Fin n ↦ stepRound S_lay hβ0 hL p i m (ω t)) (Set.pi Set.univ E) *
          coinParamLaw z n S_m σ_m δ hδ0 hδ1 {ω}
      = ∑ ω : Fin n → Fin z × Bool,
          ∏ t : Fin n,
            stepRound S_lay hβ0 hL p i m (ω t) (E t) *
              coinParamRound z S_m σ_m δ hδ0 hδ1 {ω t} := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [coinParamLaw_def, Measure.pi_pi, Measure.pi_singleton, ← Finset.prod_mul_distrib]
    _ = ∏ _t : Fin n, ∑ jb : Fin z × Bool,
          stepRound S_lay hβ0 hL p i m jb (E _t) * coinParamRound z S_m σ_m δ hδ0 hδ1 {jb} :=
        (Fintype.prod_sum fun (t : Fin n) (jb : Fin z × Bool) ↦
          stepRound S_lay hβ0 hL p i m jb (E t) * coinParamRound z S_m σ_m δ hδ0 hδ1 {jb}).symm
    _ = ∏ t : Fin n,
          roundLaw (S_lay.hardBandit hβ0 hL (Function.update p.1 m S_m)
            (Function.update p.2 m σ_m) m) (E t) := by
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        rw [← coinParamRound_bind_stepRound S_lay hβ0 hL p i hi S_m σ_m,
          Measure.bind_apply (hE t) (measurable_of_countable _).aemeasurable, lintegral_fintype]

private lemma coinNullLaw_eq_coinParamLaw_empty {z : ℕ} (_hz : 1 ≤ z) (n : ℕ)
    (σ : Fin z → Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    coinParamLaw z n ∅ σ δ hδ0 hδ1 = coinNullLaw z n := by
  rw [coinParamLaw_def, coinNullLaw_def]
  congr 1; funext _
  refine Measure.ext_of_singleton fun jb ↦ ?_
  rcases jb with ⟨j, b⟩
  rw [coinParamRound_def, Measure.bind_apply (measurableSet_singleton (j, b))
    (measurable_of_countable _).aemeasurable, lintegral_fintype]
  have hterm (j' : Fin z) :
      ((bernoulliMeasure true false (coinBias ∅ σ hδ0 hδ1 j')).map (Prod.mk j')) {(j, b)} *
          (uniformOn (Set.univ : Set (Fin z))) {j'} =
        if j' = j then (z : ℝ≥0∞)⁻¹ *
          bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ {b} else 0 := by
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton (j, b))]
    by_cases hjj' : j' = j
    · subst hjj'
      have hbias : coinBias ∅ σ hδ0 hδ1 j' = ⟨1 / 2, by norm_num, by norm_num⟩ := by
        ext1; exact coinBias_of_notMem σ hδ0 hδ1 (Finset.notMem_empty j')
      have hpre : Prod.mk j' ⁻¹' {(j', b)} = ({b} : Set Bool) := by ext b'; simp
      rw [hpre, hbias, uniformOn_univ]
      simp [mul_comm]
    · have hpre : Prod.mk j' ⁻¹' {(j, b)} = ∅ := by ext b'; simp [hjj']
      rw [hpre, measure_empty, zero_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hjj']
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformOn_univ]
  simp

private lemma stripePrior_map_update {d M : ℕ} (S_lay : StripeLayout d M) (s : Fin M → ℕ)
    (hs : ∀ k, s k ≤ S_lay.numCells k) (m : Fin M) :
    let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let μ_S := ProbabilityTheory.uniformPowersetCardMeasure (S_lay.numCells m) (s m)
    let μ_σ := Measure.pi fun _ : Fin (S_lay.numCells m) ↦
      bernoulliMeasure true false pHalf
    ((stripePrior S_lay s).prod (μ_S.prod μ_σ)).map
        (fun r : StripeParam S_lay × (Finset (Fin (S_lay.numCells m)) ×
            (Fin (S_lay.numCells m) → Bool)) ↦
          (Function.update r.1.1 m r.2.1, Function.update r.1.2 m r.2.2)) =
      stripePrior S_lay s := by
  intro pHalf μ_S μ_σ
  let P_S := Measure.pi fun k : Fin M ↦
    ProbabilityTheory.uniformPowersetCardMeasure (S_lay.numCells k) (s k)
  let P_σ := Measure.pi fun k : Fin M ↦ Measure.pi fun _ : Fin (S_lay.numCells k) ↦
    bernoulliMeasure true false pHalf
  have hPS_prob : ∀ k, IsProbabilityMeasure
      (ProbabilityTheory.uniformPowersetCardMeasure (S_lay.numCells k) (s k)) :=
    fun k ↦ ProbabilityTheory.isProbabilityMeasure_uniformPowersetCardMeasure (hs k)
  refine Measure.ext_of_singleton fun q ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton q)]
  let A_S : Set (∀ k : Fin M, Finset (Fin (S_lay.numCells k))) :=
    Set.pi Set.univ fun k ↦ if k = m then Set.univ else {q.1 k}
  let A_σ : Set (∀ k : Fin M, Fin (S_lay.numCells k) → Bool) :=
    Set.pi Set.univ fun k ↦ if k = m then Set.univ else {q.2 k}
  have hpre : (fun r : StripeParam S_lay × (Finset (Fin (S_lay.numCells m)) ×
        (Fin (S_lay.numCells m) → Bool)) ↦
      (Function.update r.1.1 m r.2.1, Function.update r.1.2 m r.2.2)) ⁻¹' {q} =
      (A_S ×ˢ A_σ) ×ˢ ({q.1 m} ×ˢ {q.2 m}) := by
    ext ⟨⟨S, σ⟩, ⟨S_m, σ_m⟩⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, A_S, A_σ, Set.mem_pi,
      Set.mem_univ, forall_const, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun k ↦ ?_, fun k ↦ ?_⟩, ?_, ?_⟩
      · split_ifs with hk
        · trivial
        · simpa [Function.update_of_ne hk] using congrFun h1 k
      · split_ifs with hk
        · trivial
        · simpa [Function.update_of_ne hk] using congrFun h2 k
      · simpa using congrFun h1 m
      · simpa using congrFun h2 m
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩
      · by_cases hk : k = m
        · subst hk; simpa using h3
        · have hk' := h1 k; simp only [hk, ↓reduceIte, Set.mem_singleton_iff] at hk'
          rwa [Function.update_of_ne hk]
      · by_cases hk : k = m
        · subst hk; simpa using h4
        · have hk' := h2 k; simp only [hk, ↓reduceIte, Set.mem_singleton_iff] at hk'
          rwa [Function.update_of_ne hk]
  rw [hpre, stripePrior_def]
  change (P_S.prod P_σ).prod (μ_S.prod μ_σ) ((A_S ×ˢ A_σ) ×ˢ ({q.1 m} ×ˢ {q.2 m})) =
    (P_S.prod P_σ) {q}
  rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    ← Set.singleton_prod_singleton, Measure.prod_prod]
  have hS_eq : P_S A_S * μ_S {q.1 m} = P_S {q.1} := by
    dsimp [P_S, A_S]
    rw [Measure.pi_pi, Measure.pi_singleton,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
    simp only [↓reduceIte, measure_univ, one_mul]
    rw [mul_comm (μ_S {q.1 m})]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hne : k ≠ m := (Finset.mem_erase.mp hk).1
    simp [hne]
  have hσ_eq : P_σ A_σ * μ_σ {q.2 m} = P_σ {q.2} := by
    dsimp [P_σ, A_σ]
    rw [Measure.pi_pi]
    conv_rhs => rw [Measure.pi_singleton]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
    have hprod_rhs : (∏ i : Fin M, (Measure.pi fun _ ↦ bernoulliMeasure true false pHalf)
          {q.2 i}) =
        (Measure.pi fun _ ↦ bernoulliMeasure true false pHalf) {q.2 m} *
          ∏ i ∈ Finset.univ.erase m,
            (Measure.pi fun _ ↦ bernoulliMeasure true false pHalf) {q.2 i} :=
      (Finset.mul_prod_erase Finset.univ
        (fun i ↦ (Measure.pi fun _ ↦ bernoulliMeasure true false pHalf) {q.2 i})
        (Finset.mem_univ m)).symm
    have h_univ : (Measure.pi fun _ : Fin (S_lay.numCells m) ↦ bernoulliMeasure true false pHalf)
        (if m = m then Set.univ else {q.2 m}) = 1 := by simp
    have h_mu : μ_σ {q.2 m} =
        (Measure.pi fun _ : Fin (S_lay.numCells m) ↦ bernoulliMeasure true false pHalf)
          {q.2 m} := by rfl
    rw [h_univ, one_mul, hprod_rhs]
    have hcomm : (∏ x ∈ Finset.univ.erase m, (Measure.pi fun _ ↦ bernoulliMeasure true false pHalf)
          (if x = m then Set.univ else {q.2 x})) * μ_σ {q.2 m} =
        (Measure.pi fun _ ↦ bernoulliMeasure true false pHalf) {q.2 m} *
          ∏ x ∈ Finset.univ.erase m, (Measure.pi fun _ ↦ bernoulliMeasure true false pHalf)
            (if x = m then Set.univ else {q.2 x}) := by
      rw [h_mu, mul_comm]
    rw [hcomm]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hne : k ≠ m := (Finset.mem_erase.mp hk).1
    simp [hne]
  calc P_S A_S * P_σ A_σ * (μ_S {q.1 m} * μ_σ {q.2 m})
      = (P_S A_S * μ_S {q.1 m}) * (P_σ A_σ * μ_σ {q.2 m}) := by ring
    _ = P_S {q.1} * P_σ {q.2} := by rw [hS_eq, hσ_eq]

theorem probTvDist_mixPrefixSampleLaw_succ_le_coin {d M : ℕ} (S_lay : StripeLayout d M)
    {β L_lip : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip) (s : Fin M → ℕ)
    (hs : ∀ k, s k ≤ S_lay.numCells k) (i : Fin M) (hi : i.val + 1 < M) (T n : ℕ) :
    let m : Fin M := ⟨i.val + 1, hi⟩
    let δ := S_lay.stripeDelta β L_lip m
    have hδ0 : 0 ≤ δ := (stripeDelta_bounds S_lay hβ0 hL m).1
    have hδ1 : δ < 1 / 2 := (stripeDelta_bounds S_lay hβ0 hL m).2
    probTvDist (mixPrefixSampleLaw S_lay hβ0 hL s i T n)
        (mixPrefixSampleLaw S_lay hβ0 hL s m T n) ≤
      probTvDist (coinNullLaw (S_lay.numCells m) n)
        (coinAltLaw (S_lay.numCells m) (s m) n δ hδ0 hδ1) := by
  intro m δ hδ0 hδ1
  let z := S_lay.numCells m
  have hz_pos : 1 ≤ z := S_lay.numCells_pos m
  have hne : i ≠ m := Fin.ne_of_val_ne (by dsimp [m]; omega)
  have hprior_prob := isProbabilityMeasure_stripePrior S_lay s hs
  have hnull_prob := isProbabilityMeasure_coinNullLaw hz_pos n
  have halt_prob := isProbabilityMeasure_coinAltLaw hz_pos (hs m) n hδ0 hδ1
  have hstep_prob : ∀ p jb, IsProbabilityMeasure (stepRound S_lay hβ0 hL p i m jb) :=
    fun p jb ↦ isProbabilityMeasure_stepRound S_lay hβ0 hL p i m hne jb
  let X := StripeParam S_lay × (PolicySeed T × (Fin n → Fin z × Bool))
  let Y := PolicySeed T × (Fin n → (Fin d → ℝ) × ℝ × ℝ)
  let κ₁ : Kernel X (PolicySeed T) :=
    Kernel.deterministic (fun x : X ↦ x.2.1) measurable_snd.fst
  let κ_raw : Kernel (StripeParam S_lay × (Fin n → Fin z × Bool))
      (Fin n → (Fin d → ℝ) × ℝ × ℝ) :=
    ⟨fun q ↦ Measure.pi fun t ↦ stepRound S_lay hβ0 hL q.1 i m (q.2 t),
      measurable_of_countable _⟩
  have hκ_raw : IsMarkovKernel κ_raw := ⟨fun q ↦ by dsimp [κ_raw]; infer_instance⟩
  let κ₂ : Kernel X (Fin n → (Fin d → ℝ) × ℝ × ℝ) :=
    κ_raw.comap (fun x : X ↦ (x.1, x.2.2)) (measurable_fst.prodMk measurable_snd.snd)
  let κ : Kernel X Y := κ₁ ×ₖ κ₂
  have hκ : IsMarkovKernel κ := inferInstance
  have hκ_app (p : StripeParam S_lay) (seed : PolicySeed T) (ω : Fin n → Fin z × Bool) :
      κ (p, (seed, ω)) =
        (Measure.dirac seed).prod (Measure.pi fun t ↦ stepRound S_lay hβ0 hL p i m (ω t)) := by
    dsimp [κ]
    rw [Kernel.prod_apply]
    rfl
  have hbind_prod (p : StripeParam S_lay) (η : Measure (Fin n → Fin z × Bool))
      [IsProbabilityMeasure η] :
      ((seedMeasure T).prod η).bind (⇑κ ∘ Prod.mk p) =
        (seedMeasure T).prod
          (η.bind fun ω ↦ Measure.pi fun t ↦ stepRound S_lay hβ0 hL p i m (ω t)) := by
    have : IsProbabilityMeasure
        (η.bind fun ω ↦ Measure.pi fun t ↦ stepRound S_lay hβ0 hL p i m (ω t)) :=
      MeasureTheory.isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ inferInstance)
    refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
    rw [Measure.bind_apply (hA.prod hB) (κ.measurable.comp measurable_prodMk_left).aemeasurable,
      MeasureTheory.lintegral_prod (fun sw ↦ (⇑κ ∘ Prod.mk p) sw (A ×ˢ B))
        ((Kernel.measurable_coe κ (hA.prod hB)).comp measurable_prodMk_left).aemeasurable]
    have hpt (seed : PolicySeed T) :
        (∫⁻ ω, (⇑κ ∘ Prod.mk p) (seed, ω) (A ×ˢ B) ∂η) =
          A.indicator (1 : PolicySeed T → ℝ≥0∞) seed *
            (η.bind fun ω ↦ Measure.pi fun t ↦ stepRound S_lay hβ0 hL p i m (ω t)) B := by
      have hsub : ∀ ω : Fin n → Fin z × Bool,
          (⇑κ ∘ Prod.mk p) (seed, ω) (A ×ˢ B) =
            A.indicator (1 : PolicySeed T → ℝ≥0∞) seed *
              (Measure.pi fun t ↦ stepRound S_lay hβ0 hL p i m (ω t)) B := fun ω ↦ by
        rw [Function.comp_apply, hκ_app, Measure.prod_prod, Measure.dirac_apply' _ hA]
      simp_rw [hsub]
      rw [lintegral_const_mul _ (measurable_of_countable _),
        Measure.bind_apply hB (measurable_of_countable _).aemeasurable]
    simp_rw [hpt]
    exact (lintegral_mul_const _ (Measurable.indicator measurable_const hA)).trans
      (congrArg (· * _) (lintegral_indicator_one hA))
  have hbind_top (η : Measure (Fin n → Fin z × Bool)) [IsProbabilityMeasure η] :
      ((stripePrior S_lay s).prod ((seedMeasure T).prod η)).bind κ =
        (stripePrior S_lay s).bind fun p ↦
          (seedMeasure T).prod
            (η.bind fun ω ↦ Measure.pi fun t ↦ stepRound S_lay hβ0 hL p i m (ω t)) := by
    refine Measure.ext fun E hE ↦ ?_
    rw [Measure.bind_apply hE κ.measurable.aemeasurable,
      Measure.bind_apply hE (measurable_of_countable _).aemeasurable,
      MeasureTheory.lintegral_prod _ (Kernel.measurable_coe κ hE).aemeasurable]
    refine lintegral_congr fun p ↦ ?_
    change ∫⁻ sw, (⇑κ ∘ Prod.mk p) sw E ∂((seedMeasure T).prod η) = _
    rw [← Measure.bind_apply hE (κ.measurable.comp measurable_prodMk_left).aemeasurable,
      hbind_prod p η]
  have hnull_eq :
      ((stripePrior S_lay s).prod ((seedMeasure T).prod (coinNullLaw z n))).bind κ =
        mixPrefixSampleLaw S_lay hβ0 hL s i T n := by
    rw [hbind_top, mixPrefixSampleLaw_def]
    congr 1; funext p
    rw [← coinNullLaw_eq_coinParamLaw_empty hz_pos n (p.2 m) hδ0 hδ1,
      coinParamLaw_bind_multiStepKernel S_lay hβ0 hL p i hi ∅ (p.2 m) n, prefixSampleLaw_def]
    congr 1; congr 1; funext _
    refine Measure.ext fun E hE ↦ ?_
    rw [roundLaw_def, roundLaw_def, Measure.compProd_apply hE, Measure.compProd_apply hE,
      StripeLayout.hardBandit_covariateLaw, StripeLayout.hardBandit_covariateLaw]
    refine lintegral_congr fun x ↦ ?_
    have hrk₁ : (S_lay.hardBandit hβ0 hL (Function.update p.1 m ∅)
          (Function.update p.2 m (p.2 m)) m).rewardKernel x =
        (S_lay.hardBandit hβ0 hL p.1 p.2 i).rewardKernel x := by
      have h1 : (S_lay.hardBandit hβ0 hL (Function.update p.1 m ∅)
            (Function.update p.2 m (p.2 m)) m).rewardKernel x =
          (bernoulliMeasure (1 : ℝ) 0 ⟨S_lay.hardPosReward β L_lip (Function.update p.1 m ∅)
              (Function.update p.2 m (p.2 m)) m x,
            S_lay.hardPosReward_mem_Icc hβ0 hL _ _ m x⟩).prod
            (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩) := by
        rw [StripeLayout.hardBandit_rewardKernel, StripeLayout.hardRewardKernel_apply]
      have h2 : (S_lay.hardBandit hβ0 hL p.1 p.2 i).rewardKernel x =
          (bernoulliMeasure (1 : ℝ) 0 ⟨S_lay.hardPosReward β L_lip p.1 p.2 i x,
            S_lay.hardPosReward_mem_Icc hβ0 hL p.1 p.2 i x⟩).prod
            (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩) := by
        rw [StripeLayout.hardBandit_rewardKernel, StripeLayout.hardRewardKernel_apply]
      rw [h1, h2]
      refine congrArg (fun q ↦ (bernoulliMeasure (1 : ℝ) 0 q).prod
        (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩)) ?_
      exact Subtype.ext (by
        simpa [Function.update_idem] using hardPosReward_update_empty S_lay β L_lip p.1 p.2 i hi x)
    rw [hrk₁]
  have halt_eq :
      ((stripePrior S_lay s).prod ((seedMeasure T).prod (coinAltLaw z (s m) n δ hδ0 hδ1))).bind κ =
        mixPrefixSampleLaw S_lay hβ0 hL s m T n := by
    let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let μ_S := ProbabilityTheory.uniformPowersetCardMeasure z (s m)
    let μ_σ := Measure.pi fun _ : Fin z ↦ bernoulliMeasure true false pHalf
    have : IsProbabilityMeasure μ_S :=
      ProbabilityTheory.isProbabilityMeasure_uniformPowersetCardMeasure (hs m)
    have hpush := stripePrior_map_update S_lay s hs m
    rw [hbind_top]
    refine Measure.ext fun E hE ↦ ?_
    rw [Measure.bind_apply hE (measurable_of_countable _).aemeasurable,
      mixPrefixSampleLaw_def, Measure.bind_apply hE (measurable_of_countable _).aemeasurable]
    have hinner (p : StripeParam S_lay) :
        ((seedMeasure T).prod ((coinAltLaw z (s m) n δ hδ0 hδ1).bind
          fun ω ↦ Measure.pi fun t ↦ stepRound S_lay hβ0 hL p i m (ω t))) E =
          ∫⁻ u : Finset (Fin z) × (Fin z → Bool),
            prefixSampleLaw (S_lay.hardBandit hβ0 hL (Function.update p.1 m u.1)
              (Function.update p.2 m u.2) m) T n E ∂(μ_S.prod μ_σ) := by
      have hbind_coin : (coinAltLaw z (s m) n δ hδ0 hδ1).bind
            (fun ω ↦ Measure.pi fun t ↦ stepRound S_lay hβ0 hL p i m (ω t)) =
          (μ_S.prod μ_σ).bind fun u ↦
            Measure.pi fun _ : Fin n ↦
              roundLaw (S_lay.hardBandit hβ0 hL (Function.update p.1 m u.1)
                (Function.update p.2 m u.2) m) := by
        rw [coinAltLaw_def, Measure.bind_bind (measurable_of_countable _).aemeasurable
          (measurable_of_countable _).aemeasurable]
        refine Measure.ext fun B hB ↦ ?_
        rw [Measure.bind_apply hB (measurable_of_countable _).aemeasurable,
          Measure.bind_apply hB (measurable_of_countable _).aemeasurable,
          MeasureTheory.lintegral_prod _ (measurable_of_countable _).aemeasurable]
        refine lintegral_congr fun S_m ↦ ?_
        rw [Measure.bind_bind (measurable_of_countable _).aemeasurable
          (measurable_of_countable _).aemeasurable,
          Measure.bind_apply hB (measurable_of_countable _).aemeasurable]
        refine lintegral_congr fun σ_m ↦ ?_
        rw [coinParamLaw_bind_multiStepKernel S_lay hβ0 hL p i hi S_m σ_m n]
      rw [hbind_coin]
      let f_u : Finset (Fin z) × (Fin z → Bool) → Measure (Fin n → (Fin d → ℝ) × ℝ × ℝ) :=
        fun u ↦ Measure.pi fun _ : Fin n ↦
          roundLaw (S_lay.hardBandit hβ0 hL (Function.update p.1 m u.1)
            (Function.update p.2 m u.2) m)
      have hfin_u : IsProbabilityMeasure ((μ_S.prod μ_σ).bind f_u) :=
        MeasureTheory.isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
          (Filter.Eventually.of_forall fun _ ↦ inferInstance)
      have hprod_bind : (seedMeasure T).prod ((μ_S.prod μ_σ).bind f_u) =
          (μ_S.prod μ_σ).bind fun u ↦ (seedMeasure T).prod (f_u u) := by
        refine Measure.prod_eq fun A B hA hB ↦ ?_
        rw [Measure.bind_apply (hA.prod hB) (measurable_of_countable _).aemeasurable,
          Measure.bind_apply hB (measurable_of_countable _).aemeasurable]
        simp_rw [Measure.prod_prod]
        rw [lintegral_const_mul _ (measurable_of_countable _)]
      rw [hprod_bind, Measure.bind_apply hE (measurable_of_countable _).aemeasurable]
      simp_rw [prefixSampleLaw_def]
      rfl
    simp_rw [hinner]
    let φ : StripeParam S_lay × (Finset (Fin z) × (Fin z → Bool)) → StripeParam S_lay :=
      fun r ↦ (Function.update r.1.1 m r.2.1, Function.update r.1.2 m r.2.2)
    have hl : (∫⁻ a : StripeParam S_lay,
        ∫⁻ u : Finset (Fin z) × (Fin z → Bool),
          prefixSampleLaw (S_lay.hardBandit hβ0 hL (Function.update a.1 m u.1)
            (Function.update a.2 m u.2) m) T n E ∂(μ_S.prod μ_σ) ∂stripePrior S_lay s) =
        ∫⁻ r : StripeParam S_lay × (Finset (Fin z) × (Fin z → Bool)),
          prefixSampleLaw (S_lay.hardBandit hβ0 hL (φ r).1 (φ r).2 m) T n E
            ∂((stripePrior S_lay s).prod (μ_S.prod μ_σ)) := by
      exact (MeasureTheory.lintegral_prod
        (fun r : StripeParam S_lay × (Finset (Fin z) × (Fin z → Bool)) ↦
          prefixSampleLaw (S_lay.hardBandit hβ0 hL (φ r).1 (φ r).2 m) T n E)
        (measurable_of_countable _).aemeasurable).symm
    have hmap_lhs : (∫⁻ r : StripeParam S_lay × (Finset (Fin z) × (Fin z → Bool)),
        prefixSampleLaw (S_lay.hardBandit hβ0 hL (φ r).1 (φ r).2 m) T n E
          ∂((stripePrior S_lay s).prod (μ_S.prod μ_σ))) =
        ∫⁻ a : StripeParam S_lay,
          prefixSampleLaw (S_lay.hardBandit hβ0 hL a.1 a.2 m) T n E ∂stripePrior S_lay s := by
      have hlm := lintegral_map (μ := (stripePrior S_lay s).prod (μ_S.prod μ_σ))
        (f := fun a : StripeParam S_lay ↦
          prefixSampleLaw (S_lay.hardBandit hβ0 hL a.1 a.2 m) T n E)
        (g := φ) (measurable_of_countable _) (measurable_of_countable _)
      have heq := congrArg
        (fun η : Measure (StripeParam S_lay) ↦
          ∫⁻ a, prefixSampleLaw (S_lay.hardBandit hβ0 hL a.1 a.2 m) T n E ∂η) hpush
      exact hlm.symm.trans heq
    exact hl.trans hmap_lhs
  calc probTvDist (mixPrefixSampleLaw S_lay hβ0 hL s i T n)
        (mixPrefixSampleLaw S_lay hβ0 hL s m T n)
      = probTvDist
          (((stripePrior S_lay s).prod ((seedMeasure T).prod (coinNullLaw z n))).bind κ)
          (((stripePrior S_lay s).prod
            ((seedMeasure T).prod (coinAltLaw z (s m) n δ hδ0 hδ1))).bind κ) := by
          rw [hnull_eq, halt_eq]
    _ ≤ probTvDist ((stripePrior S_lay s).prod ((seedMeasure T).prod (coinNullLaw z n)))
          ((stripePrior S_lay s).prod ((seedMeasure T).prod (coinAltLaw z (s m) n δ hδ0 hδ1))) :=
        probTvDist_bind_le κ _ _
    _ ≤ probTvDist ((seedMeasure T).prod (coinNullLaw z n))
          ((seedMeasure T).prod (coinAltLaw z (s m) n δ hδ0 hδ1)) :=
        probTvDist_prod_left_le (stripePrior S_lay s) _ _
    _ ≤ probTvDist (coinNullLaw z n) (coinAltLaw z (s m) n δ hδ0 hδ1) :=
        probTvDist_prod_left_le (seedMeasure T) _ _

end MixturesAndCoupling

/-! ### Main indistinguishability and bad-batch existence theorems -/

section MainIndistinguishability

/-- **Consecutive mixture indistinguishability on full prefix samples**. -/
theorem lemma_consecutive_family_tv {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β L_lip : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L_lip) (hHor : LowerHorizonCond d M T β)
    (i : Fin M) (hi : i.val + 1 < M) :
    let S_lay := lowerStripeLayout d M T hd hM β
    let s := lowerSubsetCard d M T β S_lay
    let n := lowerCut d M T β i.val
    probTvDist (mixPrefixSampleLaw S_lay hβ0 hL s i T n)
        (mixPrefixSampleLaw S_lay hβ0 hL s ⟨i.val + 1, hi⟩ T n) ≤
      (1 / (2 * (M : ℝ) ^ 2)) *
        (T : ℝ) ^ (uExt M (optGridStd d M β) i.val -
          uExt M (optGridStd d M β) (i.val + 1) *
            (optGammaSeq d M β ⟨i.val + 1, hi⟩ + 1 / 2)) := by
  intro S_lay s n
  let m : Fin M := ⟨i.val + 1, hi⟩
  have h1 := probTvDist_mixPrefixSampleLaw_succ_le_coin S_lay hβ0 hL s
    (lowerSubsetCard_le_numCells d M T β S_lay) i hi T n
  have h2 := probTvDist_coinNullLaw_coinAltLaw_le (S_lay.numCells_pos m)
    (lowerSubsetCard_le_numCells d M T β S_lay m) n
    (S_lay.stripeDelta_pos β hL m).le
    (lt_of_le_of_lt (S_lay.stripeDelta_le_quarter hβ0.le L_lip m) (by norm_num))
    (lowerCoinSmall_le_one hd hM hβ0 hL hHor i hi)
    (lowerCoinQuad_le hd hM hβ0 hβ1 hL hHor i hi)
  have h3 := lowerCoinTV_le hd hM hβ0 hL hHor i hi
  exact h1.trans (h2.trans h3)

/-- **Consecutive mixture indistinguishability on observed policy prefixes**. -/
theorem lemma_consecutive_family_obs_tv {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β L_lip : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L_lip) (hHor : LowerHorizonCond d M T β)
    (pol : BatchedPolicy d M T) (i : Fin M) (hi : i.val + 1 < M) :
    let S_lay := lowerStripeLayout d M T hd hM β
    let s := lowerSubsetCard d M T β S_lay
    let n := lowerCut d M T β i.val
    probTvDist (mixObsPrefixLaw S_lay hβ0 hL s i pol n)
        (mixObsPrefixLaw S_lay hβ0 hL s ⟨i.val + 1, hi⟩ pol n) ≤
      (1 / (2 * (M : ℝ) ^ 2)) *
        (T : ℝ) ^ (uExt M (optGridStd d M β) i.val -
          uExt M (optGridStd d M β) (i.val + 1) *
            (optGammaSeq d M β ⟨i.val + 1, hi⟩ + 1 / 2)) := by
  intro S_lay s n
  have hMT : M ≤ T := M_le_T_of_lowerHorizonCond hd hM hβ0 hHor
  have hnT : n ≤ T := lowerCut_le_T hd hM hβ0 hHor i.val
  have hm : Measurable fun q : PolicySeed T × (Fin n → (Fin d → ℝ) × ℝ × ℝ) ↦
      maskObs n (runPolicy pol q.1 (extendPrefix n q.2)).2 :=
    (measurable_maskObs n).comp (measurable_snd.comp ((measurable_runPolicy pol).comp
      (measurable_fst.prodMk ((measurable_extendPrefix n).comp measurable_snd))))
  rw [mixObsPrefixLaw_eq_map_mixPrefixSampleLaw hMT S_lay hβ0 hL s i pol hnT,
    mixObsPrefixLaw_eq_map_mixPrefixSampleLaw hMT S_lay hβ0 hL s ⟨i.val + 1, hi⟩ pol hnT]
  exact (probTvDist_map_le hm _ _).trans (lemma_consecutive_family_tv hd hM hβ0 hβ1 hL hHor i hi)

/-- **Existence of a bad-batch level `iStar`**: for every policy `pol`,
there exists `iStar : Fin M` with `(mixFullLaw ... iStar T).real (A_{iStar}) ≥ 1 / (2 * M)`. -/
theorem lemma_exist_i {d M T : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β L_lip : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hL : 0 < L_lip) (hHor : LowerHorizonCond d M T β)
    (pol : BatchedPolicy d M T) :
    let S_lay := lowerStripeLayout d M T hd hM β
    let s := lowerSubsetCard d M T β S_lay
    ∃ iStar : Fin M,
      1 / (2 * (M : ℝ)) ≤
        (mixFullLaw S_lay hβ0 hL s iStar T).real
          {p | badBatchEvent (lowerCut d M T β) iStar (runPolicy pol p.1 p.2).1} := by
  intro S_lay s
  let cut := lowerCut d M T β
  let hs := lowerSubsetCard_le_numCells d M T β S_lay
  have hMT : M ≤ T := M_le_T_of_lowerHorizonCond hd hM hβ0 hHor
  have h4 := four_mul_sq_le_of_lowerHorizonCond hd hM hβ0 hHor
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hT1 : (1 : ℝ) ≤ T := by nlinarith
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hmono : Monotone cut := monotone_lowerCut hd hM hβ0 hHor
  have hcutM : cut M = T := lowerCut_M (by omega) β
  let last : Fin M := ⟨M - 1, by omega⟩
  have hprob_pfx : ∀ k n, IsProbabilityMeasure (mixPrefixSampleLaw S_lay hβ0 hL s k T n) :=
    fun k n ↦ isProbabilityMeasure_mixPrefixSampleLaw S_lay hβ0 hL s hs k T n
  have hstep_bd (j : Fin M) (hj : j.val + 1 < M) (n : ℕ) (hn : n ≤ cut j.val) :
      probTvDist (mixPrefixSampleLaw S_lay hβ0 hL s j T n)
          (mixPrefixSampleLaw S_lay hβ0 hL s ⟨j.val + 1, hj⟩ T n) ≤
        1 / (2 * (M : ℝ) ^ 2) := by
    have hm := probTvDist_mixPrefixSampleLaw_mono S_lay hβ0 hL s j ⟨j.val + 1, hj⟩ T hn
    have htv := lemma_consecutive_family_tv hd hM hβ0 hβ1 hL hHor j hj
    have hexp_le : uExt M (optGridStd d M β) j.val -
        uExt M (optGridStd d M β) (j.val + 1) *
          (optGammaSeq d M β ⟨j.val + 1, hj⟩ + 1 / 2) ≤ 0 := by
      rcases j with ⟨jval, hjlt⟩
      change jval + 1 < M at hj
      change uExt M (optGridStd d M β) jval -
        uExt M (optGridStd d M β) (jval + 1) *
          (optGammaSeq d M β ⟨jval + 1, hj⟩ + 1 / 2) ≤ 0
      rcases Nat.eq_zero_or_pos jval with rfl | hj1
      · rw [uExt_zero, zero_sub, neg_nonpos]
        have hu_nn : 0 ≤ uExt M (optGridStd d M β) 1 := by
          simpa [uExt_zero] using uExt_mono_le hd hM hβ0 (Nat.zero_le 1) (by omega)
        have hγ_mem := optGammaSeq_mem_gammaInterval hd (by omega) hβ0 ⟨1, hj⟩
        have hγ_pos := (gammaInterval_subset_Ioo hd hβ0 hγ_mem).1
        exact mul_nonneg hu_nn (by linarith)
      · have hM3 : 3 ≤ M := by omega
        have hpre := lemma_precondition hd hM3 hβ0 hβ1 (i := jval + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hpre
        linarith
    have hT_le : (T : ℝ) ^ (uExt M (optGridStd d M β) j.val -
        uExt M (optGridStd d M β) (j.val + 1) *
          (optGammaSeq d M β ⟨j.val + 1, hj⟩ + 1 / 2)) ≤ 1 := by
      calc (T : ℝ) ^ _ ≤ (T : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 hexp_le
        _ = 1 := Real.rpow_zero _
    calc probTvDist (mixPrefixSampleLaw S_lay hβ0 hL s j T n)
          (mixPrefixSampleLaw S_lay hβ0 hL s ⟨j.val + 1, hj⟩ T n)
        ≤ probTvDist (mixPrefixSampleLaw S_lay hβ0 hL s j T (cut j.val))
            (mixPrefixSampleLaw S_lay hβ0 hL s ⟨j.val + 1, hj⟩ T (cut j.val)) := hm
      _ ≤ (1 / (2 * (M : ℝ) ^ 2)) * 1 :=
            htv.trans (mul_le_mul_of_nonneg_left hT_le (by positivity))
      _ = 1 / (2 * (M : ℝ) ^ 2) := mul_one _
  have htelesc (r : ℕ) : ∀ (k m : Fin M), k.val + r = m.val →
      probTvDist (mixPrefixSampleLaw S_lay hβ0 hL s k T (cut k.val))
          (mixPrefixSampleLaw S_lay hβ0 hL s m T (cut k.val)) ≤
        (r : ℝ) / (2 * (M : ℝ) ^ 2) := by
    induction r with
    | zero =>
      intro k m hkm
      have heq : k = m := Fin.ext (by omega)
      subst heq; simp
    | succ r ih =>
      intro k m hkm
      let k' : Fin M := ⟨k.val + r, by omega⟩
      have hk' : k'.val + 1 < M := by dsimp [k']; omega
      have hkm' : (⟨k'.val + 1, hk'⟩ : Fin M) = m := Fin.ext (by dsimp [k']; omega)
      have h1 := ih k k' rfl
      have h2 := hstep_bd k' hk' (cut k.val) (hmono (by dsimp [k']; omega))
      rw [hkm'] at h2
      have := hprob_pfx k' (cut k.val)
      have htri := probTvDist_triangle
        (mixPrefixSampleLaw S_lay hβ0 hL s k T (cut k.val))
        (mixPrefixSampleLaw S_lay hβ0 hL s k' T (cut k.val))
        (mixPrefixSampleLaw S_lay hβ0 hL s m T (cut k.val))
      calc probTvDist (mixPrefixSampleLaw S_lay hβ0 hL s k T (cut k.val))
            (mixPrefixSampleLaw S_lay hβ0 hL s m T (cut k.val))
          ≤ (r : ℝ) / (2 * (M : ℝ) ^ 2) + 1 / (2 * (M : ℝ) ^ 2) := htri.trans (add_le_add h1 h2)
        _ = ((r + 1 : ℕ) : ℝ) / (2 * (M : ℝ) ^ 2) := by push_cast; ring
  have hdiff (k : Fin M) :
      (mixFullLaw S_lay hβ0 hL s last T).real {p | badBatchEvent cut k (runPolicy pol p.1 p.2).1} ≤
        (mixFullLaw S_lay hβ0 hL s k T).real {p | badBatchEvent cut k (runPolicy pol p.1 p.2).1} +
          1 / (2 * (M : ℝ)) := by
    rw [mixFullLaw_real_badBatchEvent_eq hMT S_lay hβ0 hL s hs pol hmono hcutM last k,
      mixFullLaw_real_badBatchEvent_eq hMT S_lay hβ0 hL s hs pol hmono hcutM k k]
    let n := cut k.val
    let A₀ : Set (PolicySeed T × (Fin n → (Fin d → ℝ) × ℝ × ℝ)) :=
      {q | badBatchEvent cut k (runPolicy pol q.1 (extendPrefix n q.2)).1}
    have hA₀ : MeasurableSet A₀ := (measurableSet_badBatchEvent_grid cut k).preimage
      (measurable_fst.comp ((measurable_runPolicy pol).comp
        (measurable_fst.prodMk ((measurable_extendPrefix n).comp measurable_snd))))
    have := hprob_pfx k n
    have := hprob_pfx last n
    have habs := abs_measureReal_sub_le_probTvDist
      (mixPrefixSampleLaw S_lay hβ0 hL s last T n)
      (mixPrefixSampleLaw S_lay hβ0 hL s k T n) hA₀
    rw [probTvDist_comm] at habs
    have htv_le : probTvDist (mixPrefixSampleLaw S_lay hβ0 hL s k T n)
        (mixPrefixSampleLaw S_lay hβ0 hL s last T n) ≤ 1 / (2 * (M : ℝ)) := by
      have htel := htelesc (M - 1 - k.val) k last (by dsimp [last]; omega)
      have hle_M : ((M - 1 - k.val : ℕ) : ℝ) / (2 * (M : ℝ) ^ 2) ≤ 1 / (2 * (M : ℝ)) := by
        have hnat : ((M - 1 - k.val : ℕ) : ℝ) ≤ M := by
          exact_mod_cast (by omega : M - 1 - k.val ≤ M)
        calc ((M - 1 - k.val : ℕ) : ℝ) / (2 * (M : ℝ) ^ 2)
            ≤ (M : ℝ) / (2 * (M : ℝ) ^ 2) := div_le_div_of_nonneg_right hnat (by positivity)
          _ = 1 / (2 * (M : ℝ)) := by field_simp [hM_pos.ne']
      exact htel.trans hle_M
    linarith [(abs_le.mp habs).2]
  by_contra hnone
  push Not at hnone
  have hsum_last : ∑ k : Fin M, (mixFullLaw S_lay hβ0 hL s last T).real
      {p | badBatchEvent cut k (runPolicy pol p.1 p.2).1} = 1 := by
    have := isProbabilityMeasure_mixFullLaw S_lay hβ0 hL s hs last T
    exact sum_measureReal_badBatchEvent_eq_one (by omega) pol hcutM.le _
  have hlt_each : ∀ k : Fin M,
      (mixFullLaw S_lay hβ0 hL s last T).real {p | badBatchEvent cut k (runPolicy pol p.1 p.2).1} <
        1 / (M : ℝ) := by
    intro k
    have hk := hnone k
    have hd_k := hdiff k
    have hhalf : 1 / (2 * (M : ℝ)) + 1 / (2 * (M : ℝ)) = 1 / (M : ℝ) := by
      field_simp [hM_pos.ne']; ring
    linarith
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  have hsum_lt : ∑ k : Fin M, (mixFullLaw S_lay hβ0 hL s last T).real
      {p | badBatchEvent cut k (runPolicy pol p.1 p.2).1} <
      ∑ _k : Fin M, (1 / (M : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hlt_each k
  have hsum_rhs : ∑ _k : Fin M, (1 / (M : ℝ)) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hM_pos.ne'
  linarith

end MainIndistinguishability

end Papers.arxiv_2511_03708
