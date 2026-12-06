module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Cinque, Enzo Orsingher,
   "Interacting point processes", arXiv:2510.12531, https://arxiv.org/abs/2510.12531, DOI:
   https://doi.org/10.1007/s10959-026-01502-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12531.Basic

import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Jump Times and Inter-Arrival Times for Point Processes

Develops $k$-th jump times `nthJumpTime` and inter-arrival times `interArrivalTime` for
$\mathbb{N}$-valued counting processes, together with almost-sure unboundedness, joint
measurability approximations, and strict monotonicity for homogeneous Poisson processes, supporting
Remark 4.1 of Cinque and Orsingher (*Interacting point processes*, `arXiv:2510.12531v1`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

/-! ### 1. Jump Times and Inter-Arrival Times -/

section JumpTimes

/-- $k$-th jump time $T_k(\omega) = \inf \{s \ge 0 : N(s, \omega) \ge k\}$ of an
$\mathbb{N}$-valued counting process $N$ (with $T_0(\omega) = 0$). -/
@[expose]
def nthJumpTime {Ω : Type*} (N : ℝ → Ω → ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ k ≤ N s ω}

lemma nthJumpTime_def {Ω : Type*} (N : ℝ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    nthJumpTime N k ω = sInf {s : ℝ | 0 ≤ s ∧ k ≤ N s ω} := rfl

/-- $k$-th inter-arrival (waiting) time $J_k(\omega) = T_{k+1}(\omega) - T_k(\omega)$ ($k \ge 0$)
between consecutive jumps of $N$. -/
@[expose]
def interArrivalTime {Ω : Type*} (N : ℝ → Ω → ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  nthJumpTime N (k + 1) ω - nthJumpTime N k ω

lemma interArrivalTime_def {Ω : Type*} (N : ℝ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    interArrivalTime N k ω = nthJumpTime N (k + 1) ω - nthJumpTime N k ω := rfl

private lemma bddBelow_jumpSet {Ω : Type*} (N : ℝ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    BddBelow {s : ℝ | 0 ≤ s ∧ k ≤ N s ω} :=
  ⟨0, fun _ hs ↦ hs.1⟩

lemma nthJumpTime_nonneg {Ω : Type*} (N : ℝ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    0 ≤ nthJumpTime N k ω := by
  rw [nthJumpTime_def]
  by_cases hne : ({s : ℝ | 0 ≤ s ∧ k ≤ N s ω} : Set ℝ).Nonempty
  · exact le_csInf hne fun _ hs ↦ hs.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

@[simp]
lemma nthJumpTime_zero {Ω : Type*} (N : ℝ → Ω → ℕ) (ω : Ω) :
    nthJumpTime N 0 ω = 0 := by
  refine le_antisymm ?_ (nthJumpTime_nonneg N 0 ω)
  rw [nthJumpTime_def]
  exact csInf_le (bddBelow_jumpSet N 0 ω) ⟨le_rfl, Nat.zero_le _⟩

lemma nthJumpTime_mono {Ω : Type*} (N : ℝ → Ω → ℕ) (ω : Ω)
    (hunb : ∀ m : ℕ, ∃ t ≥ 0, m ≤ N t ω) :
    Monotone (fun k ↦ nthJumpTime N k ω) := by
  intro j k hjk
  change nthJumpTime N j ω ≤ nthJumpTime N k ω
  rw [nthJumpTime_def, nthJumpTime_def]
  obtain ⟨t, ht0, htk⟩ := hunb k
  exact csInf_le_csInf (bddBelow_jumpSet N j ω) ⟨t, ht0, htk⟩
    fun s ⟨hs0, hks⟩ ↦ ⟨hs0, hjk.trans hks⟩

lemma nthJumpTime_le_iff {Ω : Type*} {N : ℝ → Ω → ℕ} {ω : Ω}
    (hmono : MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {k : ℕ} (hunb : ∃ t ≥ 0, k ≤ N t ω) {x : ℝ} (hx : 0 ≤ x) :
    nthJumpTime N k ω ≤ x ↔ k ≤ N x ω := by
  constructor
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · rw [nthJumpTime_def] at hlt
      obtain ⟨s, ⟨hs0, hks⟩, hsx⟩ := (csInf_lt_iff (bddBelow_jumpSet N k ω)
        (let ⟨t, ht0, htk⟩ := hunb; ⟨t, ht0, htk⟩)).mp hlt
      exact hks.trans (hmono hs0 hx hsx.le)
    · have hrcx : {r | N r ω = N x ω} ∈ 𝓝[Ici x] x := hrc x hx
      rw [Metric.mem_nhdsWithin_iff] at hrcx
      obtain ⟨δ, hδ, hball⟩ := hrcx
      have hlt : nthJumpTime N k ω < x + δ := heq.symm ▸ (by linarith)
      rw [nthJumpTime_def] at hlt
      obtain ⟨r, ⟨hr0, hkr⟩, hrδ⟩ := (csInf_lt_iff (bddBelow_jumpSet N k ω)
        (let ⟨t, ht0, htk⟩ := hunb; ⟨t, ht0, htk⟩)).mp hlt
      rcases le_or_gt r x with hrx | hxr
      · exact hkr.trans (hmono hr0 hx hrx)
      · have hrmem : r ∈ Metric.ball x δ ∩ Ici x := by
          refine ⟨?_, hxr.le⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxr)]
          linarith
        have hreq : N r ω = N x ω := hball hrmem
        exact hreq ▸ hkr
  · intro hkx
    rw [nthJumpTime_def]
    exact csInf_le (bddBelow_jumpSet N k ω) ⟨hx, hkx⟩

lemma lt_nthJumpTime_iff {Ω : Type*} {N : ℝ → Ω → ℕ} {ω : Ω}
    (hmono : MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {k : ℕ} (hunb : ∃ t ≥ 0, k ≤ N t ω) {x : ℝ} (hx : 0 ≤ x) :
    x < nthJumpTime N k ω ↔ N x ω < k := by
  rw [← not_le, nthJumpTime_le_iff hmono hrc hunb hx, not_le]

lemma nthJumpTime_pos_of_pos {Ω : Type*} {N : ℝ → Ω → ℕ} {ω : Ω}
    (hmono : MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    (h0 : N 0 ω = 0) {k : ℕ} (hk : 1 ≤ k) (hunb : ∃ t ≥ 0, k ≤ N t ω) :
    0 < nthJumpTime N k ω := by
  rw [lt_nthJumpTime_iff hmono hrc hunb le_rfl, h0]
  omega

lemma le_eval_nthJumpTime {Ω : Type*} {N : ℝ → Ω → ℕ} {ω : Ω}
    (hmono : MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {k : ℕ} (hunb : ∃ t ≥ 0, k ≤ N t ω) :
    k ≤ N (nthJumpTime N k ω) ω :=
  (nthJumpTime_le_iff hmono hrc hunb (nthJumpTime_nonneg N k ω)).mp le_rfl

lemma ae_unboundedAbove_of_isNonhomogeneousPoissonProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 < lam_bar)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0)) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ t ≥ 0, k ≤ N t ω := by
  have := hN.isProbabilityMeasure
  rw [ae_all_iff]
  intro k
  have htend : Tendsto (fun m : ℕ ↦ P {ω | N (m : ℝ) ω < k}) atTop (𝓝 0) := by
    have heq : ∀ m : ℕ, P {ω | N (m : ℝ) ω < k} =
        ENNReal.ofReal (∑ j ∈ Finset.range k,
          Real.exp (-(lam_bar * (m : ℝ))) * (lam_bar * (m : ℝ)) ^ j /
            (j.factorial : ℝ)) := by
      intro m
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hlaw := (hN.hasLaw_eval hm0).map_eq
      have hpre : {ω | N (m : ℝ) ω < k} = N (m : ℝ) ⁻¹' Iio k := rfl
      rw [hpre, ← Measure.map_apply (hN.measurable_eval hm0) measurableSet_Iio, hlaw]
      have hunion : Iio k = ⋃ j ∈ Finset.range k, ({j} : Set ℕ) := by
        ext j; simp [Finset.mem_range]
      rw [hunion, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ measurableSet_singleton _)]
      have hsing : ∀ j : ℕ,
          (poissonMeasure (cumulativeRate (fun _ ↦ lam_bar) 0 (m : ℝ)).toNNReal) {j} =
            ENNReal.ofReal (Real.exp (-(lam_bar * (m : ℝ))) *
              (lam_bar * (m : ℝ)) ^ j / (j.factorial : ℝ)) := by
        intro j
        rw [← ofReal_measureReal, ProbabilityTheory.poissonMeasure_real_singleton]
        have hcr : cumulativeRate (fun _ ↦ lam_bar) 0 (m : ℝ) = lam_bar * (m : ℝ) := by
          simp [cumulativeRate_def, smul_eq_mul, mul_comm]
        rw [hcr, Real.coe_toNNReal _ (mul_nonneg hlam.le hm0)]
      simp_rw [hsing]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by positivity)]
    simp_rw [heq]
    have hsum_tend : ∀ K : ℕ, Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range K,
        Real.exp (-(lam_bar * (m : ℝ))) * (lam_bar * (m : ℝ)) ^ j / (j.factorial : ℝ))
        atTop (𝓝 0) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        simp_rw [Finset.sum_range_succ]
        have hbase : Tendsto (fun m : ℕ ↦ Real.exp (-(lam_bar * (m : ℝ))) *
            (lam_bar * (m : ℝ)) ^ K) atTop (𝓝 0) := by
          have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero K).comp
            (Tendsto.const_mul_atTop hlam tendsto_natCast_atTop_atTop)
          simpa [Function.comp_def, mul_comm (Real.exp _)] using h1
        simpa [zero_add, zero_div] using ih.add (hbase.div_const (K.factorial : ℝ))
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hsum_tend k)
  have hzero : P {ω | ∀ m : ℕ, N (m : ℝ) ω < k} = 0 := by
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun m ↦ ?_) bot_le
    exact measure_mono fun _ hω ↦ hω m
  have hnot : ∀ᵐ ω ∂P, ∃ m : ℕ, k ≤ N (m : ℝ) ω := by
    have hcmpl : {ω | ¬ ∃ m : ℕ, k ≤ N (m : ℝ) ω} = {ω | ∀ m : ℕ, N (m : ℝ) ω < k} := by
      ext ω; push Not; rfl
    rw [ae_iff, hcmpl, hzero]
  filter_upwards [hnot, hmono] with ω ⟨m, hm⟩ _
  exact ⟨(m : ℝ), Nat.cast_nonneg m, hm⟩

private lemma nthJumpTime_eq_iInf_rat {Ω : Type*} {N : ℝ → Ω → ℕ} {k : ℕ} {ω : Ω}
    (hmono : MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hunb : ∃ t ≥ 0, k ≤ N t ω) :
    nthJumpTime N k ω =
      (⨅ q : {q : ℚ // 0 ≤ q},
        if k ≤ N (q.1 : ℝ) ω then ENNReal.ofReal (q.1 : ℝ) else ⊤ : ℝ≥0∞).toReal := by
  have hnne : ∃ q : {q : ℚ // 0 ≤ q}, k ≤ N (q.1 : ℝ) ω := by
    obtain ⟨t, ht0, hkt⟩ := hunb
    obtain ⟨q, htq, _⟩ := exists_rat_btwn (lt_add_one t)
    refine ⟨⟨q, Rat.cast_nonneg.mp (ht0.trans htq.le)⟩, ?_⟩
    exact hkt.trans (hmono ht0 (ht0.trans htq.le) htq.le)
  have hbdd_ne_top : (⨅ q : {q : ℚ // 0 ≤ q},
      if k ≤ N (q.1 : ℝ) ω then ENNReal.ofReal (q.1 : ℝ) else ⊤ : ℝ≥0∞) ≠ ⊤ := by
    obtain ⟨q, hq⟩ := hnne
    have hle := iInf_le (fun r : {q : ℚ // 0 ≤ q} ↦
      if k ≤ N (r.1 : ℝ) ω then ENNReal.ofReal (r.1 : ℝ) else (⊤ : ℝ≥0∞)) q
    simp only [hq, ↓reduceIte] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  refine le_antisymm ?_ ?_
  · rw [← ENNReal.ofReal_le_iff_le_toReal hbdd_ne_top]
    refine le_iInf fun q ↦ ?_
    split_ifs with hqk
    · exact ENNReal.ofReal_le_ofReal (csInf_le (bddBelow_jumpSet N k ω)
        ⟨Rat.cast_nonneg.mpr q.2, hqk⟩)
    · exact le_top
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨s, ⟨hs0, hks⟩, hslt⟩ := (csInf_lt_iff (bddBelow_jumpSet N k ω)
      (let ⟨t, ht0, htk⟩ := hunb; ⟨t, ht0, htk⟩)).mp
      (lt_add_of_pos_right (nthJumpTime N k ω) (half_pos hε))
    obtain ⟨q, hsq, hqlt⟩ := exists_rat_btwn (by linarith : s < s + ε / 2)
    have hq0 : 0 ≤ q := Rat.cast_nonneg.mp (hs0.trans hsq.le)
    have hkq : k ≤ N (q : ℝ) ω := hks.trans (hmono hs0 (hs0.trans hsq.le) hsq.le)
    have hle := iInf_le (fun r : {q : ℚ // 0 ≤ q} ↦
      if k ≤ N (r.1 : ℝ) ω then ENNReal.ofReal (r.1 : ℝ) else (⊤ : ℝ≥0∞)) ⟨q, hq0⟩
    simp only [hkq, ↓reduceIte] at hle
    have htoReal : (⨅ r : {q : ℚ // 0 ≤ q},
        if k ≤ N (r.1 : ℝ) ω then ENNReal.ofReal (r.1 : ℝ) else (⊤ : ℝ≥0∞)).toReal ≤
        (q : ℝ) := by
      rw [← ENNReal.toReal_ofReal (show (0 : ℝ) ≤ q from Rat.cast_nonneg.mpr hq0)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    linarith

lemma aemeasurable_nthJumpTime_of_isNonhomogeneousPoissonProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 < lam_bar)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0)) (k : ℕ) :
    AEMeasurable (nthJumpTime N k) P := by
  let g : Ω → ℝ := fun ω ↦ (⨅ q : {q : ℚ // 0 ≤ q},
    if k ≤ N (q.1 : ℝ) ω then ENNReal.ofReal (q.1 : ℝ) else ⊤ : ℝ≥0∞).toReal
  have hm_g : Measurable g := by
    refine ENNReal.measurable_toReal.comp (Measurable.iInf fun q ↦ ?_)
    have hmeas_set : MeasurableSet {ω | k ≤ N (q.1 : ℝ) ω} :=
      measurableSet_Ici.preimage (hN.measurable_eval (Rat.cast_nonneg.mpr q.2))
    exact Measurable.ite hmeas_set measurable_const measurable_const
  refine ⟨g, hm_g, ?_⟩
  filter_upwards [hmono, ae_unboundedAbove_of_isNonhomogeneousPoissonProcess hN hlam hmono]
    with ω hωm hωu
  simpa [g] using nthJumpTime_eq_iInf_rat hωm (hωu k)

lemma aemeasurable_interArrivalTime_of_isNonhomogeneousPoissonProcess {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 < lam_bar)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0)) (k : ℕ) :
    AEMeasurable (interArrivalTime N k) P :=
  (aemeasurable_nthJumpTime_of_isNonhomogeneousPoissonProcess hN hlam hmono (k + 1)).sub
    (aemeasurable_nthJumpTime_of_isNonhomogeneousPoissonProcess hN hlam hmono k)

lemma exists_measurable_monotone_nthJumpTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 < lam_bar)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0)) :
    ∃ T' : ℕ → Ω → ℝ,
      (∀ k, Measurable (T' k)) ∧
      (∀ ω, T' 0 ω = 0) ∧
      (∀ ω, Monotone (fun k ↦ T' k ω)) ∧
      (∀ k, T' k =ᵐ[P] nthJumpTime N k) := by
  have hunb := ae_unboundedAbove_of_isNonhomogeneousPoissonProcess hN hlam hmono
  have hchoose : ∀ k : ℕ, ∃ f : Ω → ℝ, Measurable f ∧ nthJumpTime N k =ᵐ[P] f :=
    fun k ↦ aemeasurable_nthJumpTime_of_isNonhomogeneousPoissonProcess hN hlam hmono k
  choose f hf_meas hf_ae using hchoose
  let T' : ℕ → Ω → ℝ := Nat.rec (fun _ ↦ 0) (fun k prev ω ↦ max (prev ω) (f (k + 1) ω))
  refine ⟨T', ?_, fun _ ↦ rfl, ?_, ?_⟩
  · intro k
    induction k with
    | zero => exact measurable_const
    | succ k ih => exact ih.max (hf_meas (k + 1))
  · intro ω
    exact monotone_nat_of_le_succ fun k ↦ le_max_left _ _
  · intro k
    induction k with
    | zero => exact Eventually.of_forall fun ω ↦ by simp [T']
    | succ k ih =>
      filter_upwards [ih, hf_ae (k + 1), hunb] with ω hprev hnext hωu
      have hle : nthJumpTime N k ω ≤ nthJumpTime N (k + 1) ω :=
        nthJumpTime_mono N ω hωu (Nat.le_succ k)
      change max (T' k ω) (f (k + 1) ω) = nthJumpTime N (k + 1) ω
      rw [hprev, ← hnext, max_eq_right hle]

private lemma poissonMeasure_real_two_le_le {r : ℝ≥0} :
    (poissonMeasure r).real {n : ℕ | 2 ≤ n} ≤ (r : ℝ) ^ 2 / 2 := by
  have h1 : ({n : ℕ | 2 ≤ n} : Set ℕ) = ({0, 1} : Set ℕ)ᶜ := by
    ext n; simp only [mem_ofPred_eq, mem_compl_iff, mem_insert_iff, mem_singleton_iff]; omega
  have h01 : ({0, 1} : Set ℕ) = ({0} : Set ℕ) ∪ ({1} : Set ℕ) := by
    ext n; simp [or_comm]
  have hcompl : (poissonMeasure r).real {n : ℕ | 2 ≤ n} =
      1 - Real.exp (-(r : ℝ)) - (r : ℝ) * Real.exp (-(r : ℝ)) := by
    rw [h1, measureReal_compl (Set.toFinite _).measurableSet,
      show (poissonMeasure r).real Set.univ = 1 by simp [measureReal_def], h01,
      measureReal_union (Set.disjoint_singleton.mpr (by decide)) (measurableSet_singleton _),
      ProbabilityTheory.poissonMeasure_real_singleton,
      ProbabilityTheory.poissonMeasure_real_singleton]
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_one, Nat.factorial_one]
    ring
  rw [hcompl]
  have hmono : MonotoneOn
      (fun t : ℝ ↦ t ^ 2 / 2 + Real.exp (-t) + t * Real.exp (-t) - 1) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x hx ↦ ?_
    have hd : HasDerivAt
        (fun t : ℝ ↦ t ^ 2 / 2 + Real.exp (-t) + t * Real.exp (-t) - 1)
        (x * (1 - Real.exp (-x))) x := by
      have hd1 := (hasDerivAt_pow 2 x).div_const 2
      have hd2 := (hasDerivAt_neg x).exp
      have hd3 := (hasDerivAt_id' x).mul ((hasDerivAt_neg x).exp)
      exact (((hd1.add hd2).add hd3).sub_const 1).congr_deriv (by simp; ring)
    rw [hd.deriv]
    have hx0 : 0 ≤ x := interior_subset hx
    exact mul_nonneg hx0 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  have h0val : (0 : ℝ) ≤ (r : ℝ) ^ 2 / 2 + Real.exp (-(r : ℝ)) +
      (r : ℝ) * Real.exp (-(r : ℝ)) - 1 := by
    simpa using hmono (le_refl (0 : ℝ)) r.2 r.2
  linarith

lemma ae_strictMono_nthJumpTime_of_isNonhomogeneousPoissonProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 < lam_bar)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω) :
    ∀ᵐ ω ∂P, StrictMono (fun k ↦ nthJumpTime N k ω) := by
  have := hN.isProbabilityMeasure
  have hunb := ae_unboundedAbove_of_isNonhomogeneousPoissonProcess hN hlam hmono
  have hbad_M : ∀ M : ℕ, 0 < M →
      P {ω | ∃ k ≥ 1, nthJumpTime N k ω = nthJumpTime N (k + 1) ω ∧
          nthJumpTime N k ω ≤ (M : ℝ)} = 0 := by
    intro M hM
    have hbound : ∀ n : ℕ, 0 < n →
        P.real {ω | ∃ k ≥ 1, nthJumpTime N k ω = nthJumpTime N (k + 1) ω ∧
            nthJumpTime N k ω ≤ (M : ℝ)} ≤
          ((M : ℝ) * lam_bar ^ 2 / 2) / (n : ℝ) := by
      intro n hn
      let A : Set Ω := {ω | MonotoneOn (fun s ↦ N s ω) (Ici 0) ∧
        (∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω) ∧
        N 0 ω = 0 ∧ (∀ m : ℕ, ∃ t ≥ 0, m ≤ N t ω)}
      have hAc : P Aᶜ = 0 := by
        rw [compl_ofPred, ← ae_iff]
        filter_upwards [hmono, hrc, hN.ae_zero, hunb] with ω h1 h2 h3 h4
        exact ⟨h1, h2, h3, h4⟩
      let B : Fin (M * n) → Set Ω := fun j ↦
        {ω | 2 ≤ N (((j.1 : ℝ) + 1) / (n : ℝ)) ω - N ((j.1 : ℝ) / (n : ℝ)) ω}
      have hsub : {ω | ∃ k ≥ 1, nthJumpTime N k ω = nthJumpTime N (k + 1) ω ∧
            nthJumpTime N k ω ≤ (M : ℝ)} ∩ A ⊆ ⋃ j : Fin (M * n), B j := by
        intro ω ⟨⟨k, hk1, hkeq, hkM⟩, ⟨hωm, hωrc, hω0, hωu⟩⟩
        have hpos : 0 < nthJumpTime N k ω := nthJumpTime_pos_of_pos hωm hωrc hω0 hk1 (hωu k)
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hex : ∃ j : ℕ, j < M * n ∧
            (j : ℝ) / (n : ℝ) < nthJumpTime N k ω ∧
            nthJumpTime N k ω ≤ ((j : ℝ) + 1) / (n : ℝ) := by
          let m0 : ℕ := Nat.ceil (nthJumpTime N k ω * (n : ℝ))
          have hm0_pos : 1 ≤ m0 := Nat.one_le_ceil_iff.mpr (mul_pos hpos hn_pos)
          have hm0_le : m0 ≤ M * n := by
            rw [Nat.ceil_le]; push_cast; exact mul_le_mul_of_nonneg_right hkM hn_pos.le
          refine ⟨m0 - 1, by omega, ?_, ?_⟩
          · have hlt := Nat.lt_ceil.mp (show m0 - 1 < m0 by omega)
            rw [Nat.cast_sub hm0_pos, Nat.cast_one] at hlt ⊢
            exact (div_lt_iff₀ hn_pos).mpr hlt
          · have hle : nthJumpTime N k ω * (n : ℝ) ≤ (m0 : ℝ) := Nat.le_ceil _
            rw [le_div_iff₀ hn_pos]
            convert hle using 2
            rw [Nat.cast_sub hm0_pos, Nat.cast_one]; ring
        obtain ⟨j, hjlt, hj1, hj2⟩ := hex
        refine mem_iUnion.mpr ⟨⟨j, hjlt⟩, ?_⟩
        have hj0 : (0 : ℝ) ≤ (j : ℝ) / (n : ℝ) := by positivity
        have hlt_k : N ((j : ℝ) / (n : ℝ)) ω < k :=
          (lt_nthJumpTime_iff hωm hωrc (hωu k) hj0).mp hj1
        have hle_k1 : k + 1 ≤ N (((j : ℝ) + 1) / (n : ℝ)) ω := by
          refine (nthJumpTime_le_iff hωm hωrc (hωu (k + 1)) (by positivity)).mp ?_
          rw [← hkeq]; exact hj2
        change 2 ≤ N (((j : ℝ) + 1) / (n : ℝ)) ω - N ((j : ℝ) / (n : ℝ)) ω
        omega
      have hP_le : P.real {ω | ∃ k ≥ 1, nthJumpTime N k ω = nthJumpTime N (k + 1) ω ∧
            nthJumpTime N k ω ≤ (M : ℝ)} ≤
          ∑ j : Fin (M * n), P.real (B j) := by
        have heq_inter : P.real {ω | ∃ k ≥ 1, nthJumpTime N k ω = nthJumpTime N (k + 1) ω ∧
              nthJumpTime N k ω ≤ (M : ℝ)} =
            P.real ({ω | ∃ k ≥ 1, nthJumpTime N k ω = nthJumpTime N (k + 1) ω ∧
              nthJumpTime N k ω ≤ (M : ℝ)} ∩ A) := by
          rw [measureReal_def, measureReal_def]
          congr 1
          refine le_antisymm ?_ (measure_mono inter_subset_left)
          calc P {ω | ∃ k ≥ 1, nthJumpTime N k ω = nthJumpTime N (k + 1) ω ∧
                nthJumpTime N k ω ≤ (M : ℝ)}
              ≤ P ({ω | ∃ k ≥ 1, nthJumpTime N k ω = nthJumpTime N (k + 1) ω ∧
                  nthJumpTime N k ω ≤ (M : ℝ)} ∩ A ∪ Aᶜ) :=
                measure_mono fun ω hω ↦ by by_cases hA : ω ∈ A <;> simp [hω, hA]
            _ ≤ P ({ω | ∃ k ≥ 1, nthJumpTime N k ω = nthJumpTime N (k + 1) ω ∧
                  nthJumpTime N k ω ≤ (M : ℝ)} ∩ A) + P Aᶜ := measure_union_le _ _
            _ = P ({ω | ∃ k ≥ 1, nthJumpTime N k ω = nthJumpTime N (k + 1) ω ∧
                  nthJumpTime N k ω ≤ (M : ℝ)} ∩ A) := by rw [hAc, add_zero]
        rw [heq_inter]
        calc P.real ({ω | ∃ k ≥ 1, nthJumpTime N k ω = nthJumpTime N (k + 1) ω ∧
                nthJumpTime N k ω ≤ (M : ℝ)} ∩ A)
            ≤ P.real (⋃ j : Fin (M * n), B j) :=
              measureReal_mono hsub
          _ ≤ ∑ j : Fin (M * n), P.real (B j) :=
              measureReal_iUnion_fintype_le B
      have hterm : ∀ j : Fin (M * n), P.real (B j) ≤ (lam_bar / (n : ℝ)) ^ 2 / 2 := by
        intro j
        have ha0 : (0 : ℝ) ≤ (j.1 : ℝ) / (n : ℝ) := by positivity
        have hab : (j.1 : ℝ) / (n : ℝ) ≤ ((j.1 : ℝ) + 1) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
        have hlaw := (hN.hasLaw_sub ha0 hab).map_eq
        have hB_eq : B j = (fun ω ↦ N (((j.1 : ℝ) + 1) / (n : ℝ)) ω -
            N ((j.1 : ℝ) / (n : ℝ)) ω) ⁻¹' Ici 2 := rfl
        have hm_sub : Measurable (fun ω ↦ N (((j.1 : ℝ) + 1) / (n : ℝ)) ω -
            N ((j.1 : ℝ) / (n : ℝ)) ω) :=
          (hN.measurable_eval (ha0.trans hab)).sub (hN.measurable_eval ha0)
        rw [hB_eq, measureReal_def,
          ← Measure.map_apply hm_sub measurableSet_Ici, hlaw, ← measureReal_def]
        have hrate : cumulativeRate (fun _ ↦ lam_bar) ((j.1 : ℝ) / (n : ℝ))
            (((j.1 : ℝ) + 1) / (n : ℝ)) = lam_bar / (n : ℝ) := by
          rw [cumulativeRate_def, setIntegral_const, smul_eq_mul,
            Real.volume_real_Ioc_of_le hab]
          have hsub_len : ((j.1 : ℝ) + 1) / (n : ℝ) - (j.1 : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
            ring
          rw [hsub_len]; ring
        change (poissonMeasure (cumulativeRate (fun _ ↦ lam_bar) ((j.1 : ℝ) / (n : ℝ))
          (((j.1 : ℝ) + 1) / (n : ℝ))).toNNReal).real {m : ℕ | 2 ≤ m} ≤
          (lam_bar / (n : ℝ)) ^ 2 / 2
        rw [hrate]
        have hle := poissonMeasure_real_two_le_le (r := (lam_bar / (n : ℝ)).toNNReal)
        rw [Real.coe_toNNReal _ (div_nonneg hlam.le (Nat.cast_nonneg n))] at hle
        exact hle
      calc P.real {ω | ∃ k ≥ 1, nthJumpTime N k ω = nthJumpTime N (k + 1) ω ∧
              nthJumpTime N k ω ≤ (M : ℝ)}
          ≤ ∑ j : Fin (M * n), P.real (B j) := hP_le
        _ ≤ ∑ _j : Fin (M * n), (lam_bar / (n : ℝ)) ^ 2 / 2 := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = ((M : ℝ) * (n : ℝ)) * ((lam_bar / (n : ℝ)) ^ 2 / 2) := by
            simp [Finset.sum_const]
        _ = ((M : ℝ) * lam_bar ^ 2 / 2) / (n : ℝ) := by
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
            field_simp [hn0]
    have hreal0 : P.real {ω | ∃ k ≥ 1, nthJumpTime N k ω = nthJumpTime N (k + 1) ω ∧
          nthJumpTime N k ω ≤ (M : ℝ)} ≤ 0 := by
      have htend0 : Tendsto (fun n : ℕ ↦ ((M : ℝ) * lam_bar ^ 2 / 2) / (n : ℝ)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      exact le_of_tendsto_of_tendsto tendsto_const_nhds htend0
        (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ hbound n hn⟩)
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm hreal0 measureReal_nonneg)
  have hno_eq : ∀ᵐ ω ∂P, ∀ M : ℕ, 0 < M → ¬ ∃ k ≥ 1,
      nthJumpTime N k ω = nthJumpTime N (k + 1) ω ∧ nthJumpTime N k ω ≤ (M : ℝ) := by
    rw [ae_all_iff]
    intro M
    by_cases hM : 0 < M
    · have hae : ∀ᵐ ω ∂P, ¬ ∃ k ≥ 1,
          nthJumpTime N k ω = nthJumpTime N (k + 1) ω ∧ nthJumpTime N k ω ≤ (M : ℝ) := by
        rw [ae_iff]
        convert hbad_M M hM using 2
        ext ω; simp
      filter_upwards [hae] with ω hω _
      exact hω
    · exact Eventually.of_forall fun _ hM' ↦ absurd hM' hM
  filter_upwards [hmono, hrc, hN.ae_zero, hunb, hno_eq] with ω hωm hωrc hω0 hωu hωno
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [nthJumpTime_zero]
    exact nthJumpTime_pos_of_pos hωm hωrc hω0 le_rfl (hωu 1)
  · have hle := nthJumpTime_mono N ω hωu (Nat.le_succ k)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    obtain ⟨M, hMgt⟩ := exists_nat_gt (nthJumpTime N k ω)
    have hMpos : 0 < M := Nat.cast_pos.mp ((nthJumpTime_nonneg N k ω).trans_lt hMgt)
    exact hωno M hMpos ⟨k, Nat.pos_of_ne_zero hk0, heq, hMgt.le⟩

end JumpTimes

end Papers.arxiv_2510_12531
