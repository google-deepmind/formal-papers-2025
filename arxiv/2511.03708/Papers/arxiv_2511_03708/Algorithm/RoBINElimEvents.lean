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

public import Papers.arxiv_2511_03708.Algorithm.CylinderHoeffding

/-!
# `RoBIN` Clean Hoeffding Concentration and Elimination Guarantees

Formalizes the unconditional `RoBIN` Hoeffding concentration event (`roBINCleanHoeffdingEvent`,
`roBIN_clean_hoeffding_prob`), the combined clean event (`roBINCleanEvent`,
`roBIN_clean_event_prob`), clean elimination gap bounds (`roBIN_clean_elim`), and optimality of
singleton surviving arms (`optReward_eq_of_roBINPostArms_singleton`).

## Main declarations

- `Papers.arxiv_2511_03708.roBINCleanHoeffdingEvent`,
  `Papers.arxiv_2511_03708.roBIN_clean_hoeffding_prob`
- `Papers.arxiv_2511_03708.roBINCleanEvent`, `Papers.arxiv_2511_03708.roBIN_clean_event_prob`
- `Papers.arxiv_2511_03708.roBIN_clean_elim`,
  `Papers.arxiv_2511_03708.optReward_eq_of_roBINPostArms_singleton`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):

- Section 4.1 & Appendix D.1: unconditional smooth neighbor-regularized elimination (`RoBIN`)
  avoiding the unguarded boundary-mass and Hölder-oscillation pitfalls of literal `BaSEDB`.
-/

public section

open Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2511_03708

/-! ### `RoBIN` Hoeffding concentration and elimination guarantees -/

section RoBINElimination

/-- Clean Hoeffding concentration event across batches `1 ≤ i ≤ M - 1` for `roBINPolicy`. -/
def roBINCleanHoeffdingEvent (β L : ℝ) {d T : ℕ} (P : ContextualBandit d) (M : ℕ)
    (g tGrid minCount : ℕ → ℕ) (obs : ObsVec d T) : Prop :=
  ∀ i ∈ Finset.Icc 1 (M - 1), ∀ u : BinCoord d g i, ∀ k : Bool,
    roBINPreArms β L d T g tGrid minCount i u obs = {true, false} →
    1 ≤ binArmCount (binCell d g i u) (tGrid (i - 1)) (tGrid i) k obs →
    |binEmpMean (binCell d g i u) (tGrid (i - 1)) (tGrid i) k obs -
        binCondMean P (binCell d g i u) k| <
      2 * √(Real.log (4 * (T : ℝ) ^ 3) /
        (binArmCount (binCell d g i u) (tGrid (i - 1)) (tGrid i) k obs : ℝ))

/-- Definitional characterization of `roBINCleanHoeffdingEvent`. -/
theorem roBINCleanHoeffdingEvent_def (β L : ℝ) {d T : ℕ} (P : ContextualBandit d) (M : ℕ)
    (g tGrid minCount : ℕ → ℕ) (obs : ObsVec d T) :
    roBINCleanHoeffdingEvent β L P M g tGrid minCount obs ↔
      ∀ i ∈ Finset.Icc 1 (M - 1), ∀ u : BinCoord d g i, ∀ k : Bool,
        roBINPreArms β L d T g tGrid minCount i u obs = {true, false} →
        1 ≤ binArmCount (binCell d g i u) (tGrid (i - 1)) (tGrid i) k obs →
        |binEmpMean (binCell d g i u) (tGrid (i - 1)) (tGrid i) k obs -
            binCondMean P (binCell d g i u) k| <
          2 * √(Real.log (4 * (T : ℝ) ^ 3) /
            (binArmCount (binCell d g i u) (tGrid (i - 1)) (tGrid i) k obs : ℝ)) := by rfl

/-- Measurability of `roBINCleanHoeffdingEvent`. -/
theorem measurableSet_roBINCleanHoeffdingEvent (β L : ℝ) {d T : ℕ} (P : ContextualBandit d)
    (M : ℕ) (g tGrid minCount : ℕ → ℕ) :
    MeasurableSet {obs : ObsVec d T | roBINCleanHoeffdingEvent β L P M g tGrid minCount obs} := by
  simp_rw [roBINCleanHoeffdingEvent_def, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun hi ↦
    MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun k ↦ ?_
  rcases i with _ | m
  · simp at hi
  · simp only [Nat.add_sub_cancel]
    have hC := measurableSet_binCell d g (m + 1) u
    have hpre := measurableSet_eq_fun ((measurable_roBINArms β L d T g tGrid minCount m).1 u)
      (measurable_const : Measurable fun _ : ObsVec d T ↦ ({true, false} : Finset Bool))
    have hcnt := measurable_binArmCount (T := T) hC (tGrid m) (tGrid (m + 1)) k
    have hemp := measurable_binEmpMean (T := T) hC (tGrid m) (tGrid (m + 1)) k
    have hrad : Measurable fun obs : ObsVec d T ↦
        2 * √(Real.log (4 * (T : ℝ) ^ 3) / (binArmCount (binCell d g (m + 1) u)
          (tGrid m) (tGrid (m + 1)) k obs : ℝ)) :=
      (measurable_of_countable fun n : ℕ ↦ 2 * √(Real.log (4 * (T : ℝ) ^ 3) / (n : ℝ))).comp
        hcnt
    have hmem := hpre.compl.union
      ((measurableSet_le (measurable_const : Measurable fun _ : ObsVec d T ↦ (1 : ℕ)) hcnt).compl
        |>.union
          (measurableSet_lt (continuous_abs.measurable.comp (hemp.sub
            (measurable_const (a := binCondMean P (binCell d g (m + 1) u) k)))) hrad))
    convert hmem using 1; ext obs; simp [imp_iff_not_or]

/-- **`RoBIN` clean Hoeffding concentration bound**: `roBINCleanHoeffdingEvent` holds with
probability at least `1 - 1 / (2 T^2)` on every `P : ContextualBandit d`. -/
theorem roBIN_clean_hoeffding_prob (β L : ℝ) {d M T : ℕ} (hT : 1 ≤ T) (P : ContextualBandit d)
    {g tGrid : ℕ → ℕ} (minCount : ℕ → ℕ) (hg : ∀ l, 1 ≤ g l)
    (hv : IsValidBatchGrid M T tGrid) :
    1 - 1 / (2 * (T : ℝ) ^ 2) ≤
      ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)).real
        {p : PolicySeed T × SampleSpace d T |
          roBINCleanHoeffdingEvent β L P M g tGrid minCount
            (runPolicy (roBINPolicy β L d M T g hg tGrid minCount) p.1 p.2).2} := by
  classical
  let pol := roBINPolicy β L d M T g hg tGrid minCount
  let μ := (seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)
  have hfst := roBINPolicy_obs_fst (β := β) (L := L) (d := d) hg hv minCount
  have hlog_nn : 0 ≤ Real.log (4 * (T : ℝ) ^ 3) :=
    Real.log_nonneg (by linarith [one_le_pow₀ (n := 3) (by exact_mod_cast hT : (1 : ℝ) ≤ T)])
  let bad (i : ℕ) (u : BinCoord d g i) (k : Bool) : Set (PolicySeed T × SampleSpace d T) :=
    {p | roBINPreArms β L d T g tGrid minCount i u (runPolicy pol p.1 p.2).2 = {true, false} ∧
      1 ≤ binArmCount (binCell d g i u) (tGrid (i - 1)) (tGrid i) k (runPolicy pol p.1 p.2).2 ∧
      2 * √(Real.log (4 * (T : ℝ) ^ 3) / (binArmCount (binCell d g i u)
        (tGrid (i - 1)) (tGrid i) k (runPolicy pol p.1 p.2).2 : ℝ)) ≤
        |binEmpMean (binCell d g i u) (tGrid (i - 1)) (tGrid i) k (runPolicy pol p.1 p.2).2 -
          binCondMean P (binCell d g i u) k|}
  have hbad_meas : ∀ i ∈ Finset.Icc 1 (M - 1), ∀ u k, MeasurableSet (bad i u k) :=
    fun i hi u k ↦ by
      rcases i with _ | m
      · simp at hi
      · have hrun := measurable_snd.comp (measurable_runPolicy pol)
        have hC := measurableSet_binCell d g (m + 1) u
        have hpre := (measurable_roBINArms β L d T g tGrid minCount m).1 u
        have hcnt := (measurable_binArmCount (T := T) hC (tGrid m) (tGrid (m + 1)) k).comp hrun
        have hemp := (measurable_binEmpMean (T := T) hC (tGrid m) (tGrid (m + 1)) k).comp hrun
        have hrad : Measurable fun p : PolicySeed T × SampleSpace d T ↦
            2 * √(Real.log (4 * (T : ℝ) ^ 3) / (binArmCount (binCell d g (m + 1) u) (tGrid m)
              (tGrid (m + 1)) k (runPolicy pol p.1 p.2).2 : ℝ)) :=
          (measurable_of_countable fun n : ℕ ↦
            2 * √(Real.log (4 * (T : ℝ) ^ 3) / (n : ℝ))).comp hcnt
        dsimp only [bad]
        exact (measurableSet_eq_fun (hpre.comp hrun) measurable_const).inter
          ((measurableSet_le measurable_const hcnt).inter (measurableSet_le hrad
            (continuous_abs.measurable.comp
              (hemp.sub (measurable_const (a := binCondMean P (binCell d g (m + 1) u) k))))))
  have hbad_le : ∀ i ∈ Finset.Icc 1 (M - 1), ∀ u k,
      μ.real (bad i u k) ≤ mStar P tGrid i (binCell d g i u) / (8 * (T : ℝ) ^ 6) := by
    intro i hi u k
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hiM : i ≤ M := by have := (Finset.mem_Icc.mp hi).2; omega
    refine (prod_measureReal_le_of_forall (hbad_meas i hi u k)
      (mul_nonneg (mStar_nonneg P tGrid i _) (by positivity : (0 : ℝ) ≤ 1 / (8 * (T : ℝ) ^ 6)))
      fun seed ↦ ?_).trans_eq (by ring)
    let S : Set (SampleSpace d T) := {ω | (seed, ω) ∈ bad i u k}
    let VSet := (batchFinset (tGrid (i - 1)) (tGrid i) T).powerset.filter
      fun V ↦ 1 ≤ (armPullIdx V k).card
    let rad : Finset (Fin T) → ℝ := fun V ↦
      2 * √(Real.log (4 * (T : ℝ) ^ 3) / ((armPullIdx V k).card : ℝ))
    have hrr : ∀ ω ∈ S, ∀ t : Fin T, tGrid (i - 1) ≤ t.val → t.val < tGrid i →
        (ω t).1 ∈ binCell d g i u → (runPolicy pol seed ω).2 t =
          roundRobinStep (binCell d g i u) (tGrid (i - 1)) ω t := fun ω hω ↦
      roBINPolicy_roundRobin_of_preArms_eq_pair hg hv minCount hi1 hiM u seed ω hω.1
    refine roundRobin_empMean_dev_mStar_le P pol hv hfst hi1 hiM u k seed S VSet
      (Finset.filter_subset _ _) (fun _ hV ↦ (Finset.mem_filter.mp hV).2)
      rad (fun _ _ ↦ by positivity) (B := 1 / (8 * (T : ℝ) ^ 6)) (by positivity)
      (fun V hVV ↦ ?_) hrr fun V hVP ω ⟨hωS, hωC⟩ ↦ ?_
    · have hk1 : (1 : ℝ) ≤ ((armPullIdx V k).card : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hVV).2
      have hcard0 : ((armPullIdx V k).card : ℝ) ≠ 0 := by linarith
      have hsq : (rad V) ^ 2 =
          4 * (Real.log (4 * (T : ℝ) ^ 3) / ((armPullIdx V k).card : ℝ)) := by
        dsimp [rad]; rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
      have hexp : -2 * ((armPullIdx V k).card : ℝ) * (rad V) ^ 2 ≤
          -Real.log ((4 * (T : ℝ) ^ 3) ^ 2) := by
        rw [hsq, show -2 * ((armPullIdx V k).card : ℝ) *
            (4 * (Real.log (4 * (T : ℝ) ^ 3) / ((armPullIdx V k).card : ℝ))) =
            -8 * Real.log (4 * (T : ℝ) ^ 3) by field_simp [hcard0]; ring,
          Real.log_pow]; push_cast; linarith
      have h1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) zero_le_two
      rw [Real.exp_neg, Real.exp_log (by positivity)] at h1; exact h1.trans_eq (by ring)
    · have hcnt := (roundRobin_binEmpMean_eq_of_mem_cylSet (tGrid (i - 1)) (tGrid i)
        (binCell d g i u) (runPolicy pol seed ω).2 ω V (Finset.mem_powerset.mp hVP) hωC
        (hrr ω hωS) (hfst seed ω)).2 k |>.1
      exact ⟨Finset.mem_filter.mpr ⟨hVP, hcnt ▸ hωS.2.1⟩, by simpa [rad, hcnt] using hωS.2.2⟩
  have hsub : {p : PolicySeed T × SampleSpace d T |
      roBINCleanHoeffdingEvent β L P M g tGrid minCount (runPolicy pol p.1 p.2).2}ᶜ ⊆
      ⋃ i ∈ Finset.Icc 1 (M - 1), ⋃ u : BinCoord d g i, ⋃ k : Bool, bad i u k := by
    intro p hp; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, roBINCleanHoeffdingEvent_def,
      not_forall, not_lt] at hp
    rcases hp with ⟨i, hi, u, k, hpre, hcnt, hdev⟩
    exact Set.mem_biUnion hi (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨k, hpre, hcnt, hdev⟩⟩)
  have hEm : MeasurableSet {p : PolicySeed T × SampleSpace d T |
      roBINCleanHoeffdingEvent β L P M g tGrid minCount (runPolicy pol p.1 p.2).2} :=
    (measurable_snd.comp (measurable_runPolicy pol))
      (measurableSet_roBINCleanHoeffdingEvent β L P M g tGrid minCount)
  have hsum_T : ∑ i ∈ Finset.Icc 1 (M - 1), (tGrid i - tGrid (i - 1)) ≤ T := by
    rw [sum_Icc_sub_eq_of_isValidBatchGrid hv (Nat.sub_le M 1)]
    have hle := hv.add_sub_le (Nat.sub_le M 1) le_rfl
    rw [(isValidBatchGrid_def M T tGrid).mp hv |>.2.1] at hle; omega
  have hcompl : μ.real {p : PolicySeed T × SampleSpace d T |
      roBINCleanHoeffdingEvent β L P M g tGrid minCount (runPolicy pol p.1 p.2).2}ᶜ ≤
      1 / (2 * (T : ℝ) ^ 2) := by
    calc μ.real {p | roBINCleanHoeffdingEvent β L P M g tGrid minCount
            (runPolicy pol p.1 p.2).2}ᶜ
        ≤ μ.real (⋃ i ∈ Finset.Icc 1 (M - 1), ⋃ u : BinCoord d g i, ⋃ k : Bool, bad i u k) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ i ∈ Finset.Icc 1 (M - 1), ∑ u : BinCoord d g i, ∑ k : Bool, μ.real (bad i u k) :=
          (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ ↦
            (measureReal_iUnion_fintype_le _).trans
              (Finset.sum_le_sum fun u _ ↦ measureReal_iUnion_fintype_le _))
      _ ≤ ∑ i ∈ Finset.Icc 1 (M - 1), ((tGrid i - tGrid (i - 1) : ℕ) : ℝ) / (4 * (T : ℝ) ^ 6) :=
          Finset.sum_le_sum fun i hi ↦ by
            have hu : ∀ u : BinCoord d g i, ∑ k : Bool, μ.real (bad i u k) ≤
                2 * (mStar P tGrid i (binCell d g i u) / (8 * (T : ℝ) ^ 6)) := fun u ↦ by
              rw [Fintype.sum_bool]; linarith [hbad_le i hi u true, hbad_le i hi u false]
            refine (Finset.sum_le_sum fun u _ ↦ hu u).trans_eq ?_
            calc ∑ u : BinCoord d g i,
                  2 * (mStar P tGrid i (binCell d g i u) / (8 * (T : ℝ) ^ 6))
                = (2 / (8 * (T : ℝ) ^ 6)) * ((tGrid i - tGrid (i - 1) : ℕ) : ℝ) *
                    ∑ u : BinCoord d g i, P.covariateLaw.real (binCell d g i u) := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
                    rw [mStar_def]; ring
              _ = ((tGrid i - tGrid (i - 1) : ℕ) : ℝ) / (4 * (T : ℝ) ^ 6) := by
                    rw [sum_binCell_measureReal_eq_one P g hg i]; ring
      _ = ((∑ i ∈ Finset.Icc 1 (M - 1), (tGrid i - tGrid (i - 1)) : ℕ) : ℝ) /
            (4 * (T : ℝ) ^ 6) := by push_cast; rw [← Finset.sum_div]
      _ ≤ (T : ℝ) / (4 * (T : ℝ) ^ 6) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hsum_T) (by positivity)
      _ ≤ 1 / (2 * (T : ℝ) ^ 2) := by
          have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
          have hT3 : (1 : ℝ) ≤ (T : ℝ) ^ 3 := one_le_pow₀ hT1
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg (T : ℝ)]
  rw [measureReal_compl hEm, measureReal_def, measure_univ, ENNReal.toReal_one] at hcompl; linarith

/-- Combined `RoBIN` clean event: visit concentration and Hoeffding concentration. -/
def roBINCleanEvent (β L : ℝ) {d T : ℕ} (P : ContextualBandit d) (M : ℕ)
    (g tGrid minCount : ℕ → ℕ) (obs : ObsVec d T) : Prop :=
  roBINCleanVisitEvent P M g tGrid obs ∧ roBINCleanHoeffdingEvent β L P M g tGrid minCount obs

/-- Definitional characterization of `roBINCleanEvent`. -/
theorem roBINCleanEvent_def (β L : ℝ) {d T : ℕ} (P : ContextualBandit d) (M : ℕ)
    (g tGrid minCount : ℕ → ℕ) (obs : ObsVec d T) :
    roBINCleanEvent β L P M g tGrid minCount obs ↔
      roBINCleanVisitEvent P M g tGrid obs ∧
        roBINCleanHoeffdingEvent β L P M g tGrid minCount obs := by rfl

/-- Measurability of `roBINCleanEvent`. -/
theorem measurableSet_roBINCleanEvent (β L : ℝ) {d T : ℕ} (P : ContextualBandit d) (M : ℕ)
    (g tGrid minCount : ℕ → ℕ) :
    MeasurableSet {obs : ObsVec d T | roBINCleanEvent β L P M g tGrid minCount obs} :=
  (measurableSet_roBINCleanVisitEvent P M g tGrid).inter
    (measurableSet_roBINCleanHoeffdingEvent β L P M g tGrid minCount)

/-- Combined `RoBIN` clean event holds with probability at least `1 - 1 / T^2`. -/
theorem roBIN_clean_event_prob (β L : ℝ) {d M T : ℕ} (hT : 1 ≤ T) (P : ContextualBandit d)
    {g tGrid : ℕ → ℕ} (minCount : ℕ → ℕ) (hg : ∀ l, 1 ≤ g l)
    (hv : IsValidBatchGrid M T tGrid) :
    1 - 1 / (T : ℝ) ^ 2 ≤
      ((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)).real
        {p : PolicySeed T × SampleSpace d T |
          roBINCleanEvent β L P M g tGrid minCount
            (runPolicy (roBINPolicy β L d M T g hg tGrid minCount) p.1 p.2).2} := by
  let pol := roBINPolicy β L d M T g hg tGrid minCount
  let μ := (seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)
  have h1 := roBIN_clean_visits_prob hT P pol hg hv (roBINPolicy_obs_fst hg hv minCount)
  have h2 := roBIN_clean_hoeffding_prob β L hT P minCount hg hv
  have hm1 : MeasurableSet {p : PolicySeed T × SampleSpace d T |
      roBINCleanVisitEvent P M g tGrid (runPolicy pol p.1 p.2).2} :=
    (measurable_snd.comp (measurable_runPolicy pol))
      (measurableSet_roBINCleanVisitEvent P M g tGrid)
  have hm2 : MeasurableSet {p : PolicySeed T × SampleSpace d T |
      roBINCleanHoeffdingEvent β L P M g tGrid minCount (runPolicy pol p.1 p.2).2} :=
    (measurable_snd.comp (measurable_runPolicy pol))
      (measurableSet_roBINCleanHoeffdingEvent β L P M g tGrid minCount)
  have hc1 : μ.real {p | roBINCleanVisitEvent P M g tGrid (runPolicy pol p.1 p.2).2}ᶜ ≤
      1 / (2 * (T : ℝ) ^ 2) := by
    rw [measureReal_compl hm1, measureReal_def, measure_univ, ENNReal.toReal_one]; linarith
  have hc2 : μ.real {p | roBINCleanHoeffdingEvent β L P M g tGrid minCount
      (runPolicy pol p.1 p.2).2}ᶜ ≤ 1 / (2 * (T : ℝ) ^ 2) := by
    rw [measureReal_compl hm2, measureReal_def, measure_univ, ENNReal.toReal_one]; linarith
  have hsub : {p : PolicySeed T × SampleSpace d T |
      roBINCleanEvent β L P M g tGrid minCount (runPolicy pol p.1 p.2).2}ᶜ ⊆
      {p | roBINCleanVisitEvent P M g tGrid (runPolicy pol p.1 p.2).2}ᶜ ∪
      {p | roBINCleanHoeffdingEvent β L P M g tGrid minCount (runPolicy pol p.1 p.2).2}ᶜ := by
    intro p hp; by_contra hno
    exact hp ⟨by_contra fun h ↦ hno (Or.inl h), by_contra fun h ↦ hno (Or.inr h)⟩
  have hsum_err : 1 / (2 * (T : ℝ) ^ 2) + 1 / (2 * (T : ℝ) ^ 2) = 1 / (T : ℝ) ^ 2 := by ring
  have hc : μ.real {p : PolicySeed T × SampleSpace d T |
      roBINCleanEvent β L P M g tGrid minCount (runPolicy pol p.1 p.2).2}ᶜ ≤ 1 / (T : ℝ) ^ 2 :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (by linarith [hc1, hc2, hsum_err]))
  have heq : {p : PolicySeed T × SampleSpace d T |
        roBINCleanEvent β L P M g tGrid minCount (runPolicy pol p.1 p.2).2} =
      {p | roBINCleanVisitEvent P M g tGrid (runPolicy pol p.1 p.2).2} ∩
      {p | roBINCleanHoeffdingEvent β L P M g tGrid minCount (runPolicy pol p.1 p.2).2} := rfl
  rw [heq, measureReal_compl (hm1.inter hm2), ← heq,
    measureReal_def, measure_univ, ENNReal.toReal_one] at hc
  linarith

/-- Clean elimination consequences for `roBINPolicy` on `roBINCleanEvent`. -/
theorem roBIN_clean_elim {β L : ℝ} (_hβ : 0 ≤ β) (hL : 0 ≤ L) {d M T : ℕ} (hT : 1 ≤ T)
    (P : ContextualBandit d) {g tGrid minCount : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l)
    (hv : IsValidBatchGrid M T tGrid) (hmin : ∀ r ∈ Finset.Icc 1 (M - 1), 2 ≤ minCount r)
    {seed : PolicySeed T} {ω : SampleSpace d T}
    (hclean : roBINCleanEvent β L P M g tGrid minCount
      (runPolicy (roBINPolicy β L d M T g hg tGrid minCount) seed ω).2)
    {r : ℕ} (hr : r ∈ Finset.Icc 1 (M - 1)) (w : BinCoord d g r) :
    (∀ k : Bool, IsRoBINOwnCert β L d T g tGrid minCount r w
        (runPolicy (roBINPolicy β L d M T g hg tGrid minCount) seed ω).2 k →
      0 < P.covariateLaw.real (binCell d g r w) ∧
        12 * L * (d : ℝ) ^ (β / 2) * (binWidth g r) ^ β <
          binCondMean P (binCell d g r w) k - binCondMean P (binCell d g r w) (!k)) ∧
    (roBINPreArms β L d T g tGrid minCount r w
        (runPolicy (roBINPolicy β L d M T g hg tGrid minCount) seed ω).2 = {true, false} →
      minCount r ≤ binVisitCount (binCell d g r w) (tGrid (r - 1)) (tGrid r)
        (runPolicy (roBINPolicy β L d M T g hg tGrid minCount) seed ω).2 →
      roBINOwnPost β L d T g tGrid minCount r w
        (runPolicy (roBINPolicy β L d M T g hg tGrid minCount) seed ω).2 = {true, false} →
      0 < P.covariateLaw.real (binCell d g r w) ∧
        minCount r / 2 ≤
          min (binArmCount (binCell d g r w) (tGrid (r - 1)) (tGrid r) true
                (runPolicy (roBINPolicy β L d M T g hg tGrid minCount) seed ω).2)
              (binArmCount (binCell d g r w) (tGrid (r - 1)) (tGrid r) false
                (runPolicy (roBINPolicy β L d M T g hg tGrid minCount) seed ω).2) ∧
        |binCondMean P (binCell d g r w) true - binCondMean P (binCell d g r w) false| ≤
          12 * L * (d : ℝ) ^ (β / 2) * (binWidth g r) ^ β +
            8 * √(Real.log (4 * (T : ℝ) ^ 3) / ((minCount r / 2 : ℕ) : ℝ))) := by
  let obs := (runPolicy (roBINPolicy β L d M T g hg tGrid minCount) seed ω).2
  let C := binCell d g r w
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hrM : r ≤ M := by have := (Finset.mem_Icc.mp hr).2; omega
  have hlog_nn : 0 ≤ Real.log (4 * (T : ℝ) ^ 3) :=
    Real.log_nonneg (by linarith [one_le_pow₀ (n := 3) (by exact_mod_cast hT : (1 : ℝ) ≤ T)])
  have hcore : roBINPreArms β L d T g tGrid minCount r w obs = {true, false} →
      minCount r ≤ binVisitCount C (tGrid (r - 1)) (tGrid r) obs →
      0 < P.covariateLaw.real C ∧
      minCount r / 2 ≤ min (binArmCount C (tGrid (r - 1)) (tGrid r) true obs)
          (binArmCount C (tGrid (r - 1)) (tGrid r) false obs) ∧
      ∀ k : Bool, |binEmpMean C (tGrid (r - 1)) (tGrid r) k obs - binCondMean P C k| <
        2 * √(Real.log (4 * (T : ℝ) ^ 3) /
          ((min (binArmCount C (tGrid (r - 1)) (tGrid r) true obs)
            (binArmCount C (tGrid (r - 1)) (tGrid r) false obs) : ℕ) : ℝ)) := by
    intro hpre hm; have hmin_r := hmin r hr
    have hpos : 0 < P.covariateLaw.real C := by
      refine lt_of_le_of_ne measureReal_nonneg (Ne.symm fun h0 ↦ ?_)
      have hz := ((roBINCleanVisitEvent_def P M g tGrid obs).mp hclean.1 r hr w).1 h0
      change binVisitCount C (tGrid (r - 1)) (tGrid r) obs = 0 at hz; omega
    have hrr := roBINPolicy_roundRobin_of_preArms_eq_pair hg hv minCount hr1 hrM w seed ω hpre
    have hfst : ∀ s, (obs s).1 = (ω s).1 := fun s ↦ roBINPolicy_obs_fst hg hv minCount seed ω s
    have hfun : (fun s ↦ (obs s).1) = (fun s ↦ (ω s).1) := funext hfst
    have hcnt := binArmCount_of_roundRobin C (tGrid (r - 1)) (tGrid r) obs fun t ht1 ht2 hxt ↦ by
      dsimp only [obs] at hxt ⊢
      rw [hrr t ht1 ht2 (hfst t ▸ hxt), roundRobinStep_def, hfun]
    have hmin_le : minCount r / 2 ≤ min (binArmCount C (tGrid (r - 1)) (tGrid r) true obs)
        (binArmCount C (tGrid (r - 1)) (tGrid r) false obs) := by rw [hcnt.1, hcnt.2]; omega
    have hmin1 : 1 ≤ min (binArmCount C (tGrid (r - 1)) (tGrid r) true obs)
        (binArmCount C (tGrid (r - 1)) (tGrid r) false obs) := by omega
    refine ⟨hpos, hmin_le, fun k ↦ ?_⟩
    have hk1 : 1 ≤ binArmCount C (tGrid (r - 1)) (tGrid r) k obs :=
      hmin1.trans (by cases k <;> [exact min_le_right _ _; exact min_le_left _ _])
    have hle_k : min (binArmCount C (tGrid (r - 1)) (tGrid r) true obs)
        (binArmCount C (tGrid (r - 1)) (tGrid r) false obs) ≤
        binArmCount C (tGrid (r - 1)) (tGrid r) k obs := by
      cases k <;> [exact min_le_right _ _; exact min_le_left _ _]
    exact ((roBINCleanHoeffdingEvent_def β L P M g tGrid minCount obs).mp
      hclean.2 r hr w k hpre hk1).trans_le (by gcongr)
  refine ⟨fun k hcert ↦ ?_, fun hpre hm hown ↦ ?_⟩
  · rcases (isRoBINOwnCert_def β L d T g tGrid minCount r w obs k).mp hcert with ⟨hpre, hm, hse⟩
    rcases hcore hpre hm with ⟨hpos, _, hdev⟩
    let nMin := min (binArmCount C (tGrid (r - 1)) (tGrid r) true obs)
      (binArmCount C (tGrid (r - 1)) (tGrid r) false obs)
    have hn1 : nMin ≠ 0 := by have := hmin r hr; omega
    have hth : smoothUncertainty β L d T nMin (binWidth g r) =
        12 * L * (d : ℝ) ^ (β / 2) * (binWidth g r) ^ β +
          4 * √(Real.log (4 * (T : ℝ) ^ 3) / (nMin : ℝ)) := by
      rw [smoothUncertainty_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn1]
    rw [seEliminate_pair (smoothUncertainty_nonneg hL d T nMin (binWidth_nonneg g r))] at hse
    have hgap : smoothUncertainty β L d T nMin (binWidth g r) <
        binEmpMean C (tGrid (r - 1)) (tGrid r) k obs -
          binEmpMean C (tGrid (r - 1)) (tGrid r) (!k) obs := by
      cases k <;> split_ifs at hse with h1 h2
      · have := congrArg (fun s : Finset Bool ↦ true ∈ s) hse; simp at this
      · exact h2
      · have := congrArg (fun s : Finset Bool ↦ true ∈ s) hse; simp at this
      · exact h1
      · have := congrArg (fun s : Finset Bool ↦ false ∈ s) hse; simp at this
      · have := congrArg (fun s : Finset Bool ↦ false ∈ s) hse; simp at this
    rw [hth] at hgap
    exact ⟨hpos, by linarith [(abs_lt.mp (hdev k)).2, (abs_lt.mp (hdev (!k))).1]⟩
  · rcases hcore hpre hm with ⟨hpos, hmin_le, hdev⟩
    let nMin := min (binArmCount C (tGrid (r - 1)) (tGrid r) true obs)
      (binArmCount C (tGrid (r - 1)) (tGrid r) false obs)
    have hmin_r := hmin r hr; have hn1 : nMin ≠ 0 := by omega
    rw [roBINOwnPost_eq β L d T g tGrid minCount hr1 w obs] at hown; dsimp only at hown
    have hnot1 : ¬ (roBINPreArms β L d T g tGrid minCount r w obs).card ≤ 1 := by rw [hpre]; decide
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
      at hown
    rw [hpre, seEliminate_pair (smoothUncertainty_nonneg hL d T nMin (binWidth_nonneg g r))] at hown
    have hgap : |binEmpMean C (tGrid (r - 1)) (tGrid r) true obs -
        binEmpMean C (tGrid (r - 1)) (tGrid r) false obs| ≤
        smoothUncertainty β L d T nMin (binWidth g r) := by
      split_ifs at hown with h1 h2
      · have := congrArg (fun s : Finset Bool ↦ false ∈ s) hown; simp at this
      · have := congrArg (fun s : Finset Bool ↦ true ∈ s) hown; simp at this
      · exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [smoothUncertainty_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn1] at hgap
    have hrad_le : √(Real.log (4 * (T : ℝ) ^ 3) / (nMin : ℝ)) ≤
        √(Real.log (4 * (T : ℝ) ^ 3) / ((minCount r / 2 : ℕ) : ℝ)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hlog_nn (Nat.cast_pos.mpr (by omega))
        (by exact_mod_cast hmin_le))
    have ht := abs_lt.mp (hdev true); have hf := abs_lt.mp (hdev false)
    exact ⟨hpos, hmin_le, abs_le.mpr
      ⟨by linarith [(abs_le.mp hgap).1, ht.1, ht.2, hf.1, hf.2, hrad_le],
       by linarith [(abs_le.mp hgap).2, ht.1, ht.2, hf.1, hf.2, hrad_le]⟩⟩

/-- On `roBINCleanEvent`, whenever `roBINPostArms` reduces to `{k}`, arm `k` is strictly optimal
everywhere on `binCell d g i u`. -/
theorem optReward_eq_of_roBINPostArms_singleton {β L : ℝ} {d M T : ℕ} (hT : 1 ≤ T)
    {P : ContextualBandit d} (hf : IsHolderSmooth (meanReward P) β L)
    {g tGrid minCount : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l) (hg2 : ∀ l, l < M - 1 → 2 ≤ g l)
    (hv : IsValidBatchGrid M T tGrid) (hmin : ∀ r ∈ Finset.Icc 1 (M - 1), 2 ≤ minCount r)
    {seed : PolicySeed T} {ω : SampleSpace d T}
    (hclean : roBINCleanEvent β L P M g tGrid minCount
      (runPolicy (roBINPolicy β L d M T g hg tGrid minCount) seed ω).2)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 (M - 1)) {u : BinCoord d g i} {k : Bool}
    (hpost : roBINPostArms β L d T g tGrid minCount i u
      (runPolicy (roBINPolicy β L d M T g hg tGrid minCount) seed ω).2 = {k}) :
    ∀ x ∈ binCell d g i u, optReward P x = meanReward P k x := by
  have ⟨hβ0, _, hL0, _⟩ := (isHolderSmooth_def (meanReward P) β L).mp hf
  obtain ⟨r, hr, w, hcert, hdist⟩ :=
    exists_ownElim_of_roBINPostArms_singleton (Finset.mem_Icc.mp hi).1 hpost
  have hri := (Finset.mem_Icc.mp hr).2
  have hiM := (Finset.mem_Icc.mp hi).2
  have hr_mem : r ∈ Finset.Icc 1 (M - 1) :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, by omega⟩
  have ⟨hpos, hcond⟩ := (roBIN_clean_elim hβ0.le hL0.le hT P hg hv hmin hclean hr_mem w).1 k hcert
  rcases nonempty_binCell d g r w with ⟨y, hy⟩
  intro x hx
  have hxy : ‖x - y‖ ≤ 4 * binWidth g r :=
    (hdist x hx y hy).trans (sum_two_mul_binWidth_Icc_le hri fun l _ hl ↦ hg2 l (by omega))
  have hdev : ∀ a : Bool, |meanReward P a x - binCondMean P (binCell d g r w) a| ≤
      5 * L * (d : ℝ) ^ (β / 2) * (binWidth g r) ^ β := fun a ↦ by
    have h1 := abs_sub_le_of_isHolderSmooth_of_norm_le hf (by norm_num : (1 : ℝ) ≤ 4)
      (binWidth_nonneg g r) a (binCell_subset_unitCube d g i u hx)
      (binCell_subset_unitCube d g r w hy) hxy
    have h2 := abs_binCondMean_sub_meanReward_le P hf hpos a hy
    calc |meanReward P a x - binCondMean P (binCell d g r w) a|
        ≤ |meanReward P a x - meanReward P a y| +
            |meanReward P a y - binCondMean P (binCell d g r w) a| := abs_sub_le _ _ _
      _ = |meanReward P a x - meanReward P a y| +
            |binCondMean P (binCell d g r w) a - meanReward P a y| := by
          rw [abs_sub_comm (meanReward P a y)]
      _ ≤ 4 * L * (d : ℝ) ^ (β / 2) * (binWidth g r) ^ β +
            L * (d : ℝ) ^ (β / 2) * (binWidth g r) ^ β := add_le_add h1 h2
      _ = 5 * L * (d : ℝ) ^ (β / 2) * (binWidth g r) ^ β := by ring
  have hnn : 0 ≤ L * (d : ℝ) ^ (β / 2) * (binWidth g r) ^ β :=
    mul_nonneg (mul_nonneg hL0.le (Real.rpow_nonneg (Nat.cast_nonneg d) _))
      (Real.rpow_nonneg (binWidth_nonneg g r) β)
  have hopt_gt : meanReward P (!k) x < meanReward P k x := by
    linarith [(abs_le.mp (hdev k)).1, (abs_le.mp (hdev (!k))).2]
  rw [optReward_def]; cases k <;> [exact max_eq_right hopt_gt.le; exact max_eq_left hopt_gt.le]

end RoBINElimination

end Papers.arxiv_2511_03708
