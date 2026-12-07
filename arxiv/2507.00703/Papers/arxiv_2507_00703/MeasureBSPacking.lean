module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxuan Yang, "Variational principles for
   BS dimension under amenable group actions", arXiv:2507.00703,
   https://arxiv.org/abs/2507.00703v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2507_00703.MeasureBS
public import Papers.arxiv_2507_00703.PackingBS

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# Measure-Theoretic BS Packing Dimension, Katok Equivalence, and Inverse Variational Principle

Formalizes Section 5.1 (`Proposition \ref{prop 2.10}`, `Theorem \ref{billing-2}`,
`Proposition \ref{prop 2.13}`) and Section 6 (`Theorem \ref{inverse-packing}`, `= \ref{m4}`) of
Zhongxuan Yang, *Variational principles for BS dimension under amenable group actions*
(`1.tex`, `arXiv:2507.00703v2`) under standard Lean axioms:
- equivalence of measure BS packing dimension and Katok BS packing dimension
  (`katokBSPackingScaleDim_le_measureBSPackingScaleDim`,
  `katokBSPackingScaleDim_eq_measureBSPackingScaleDim`, `measureBSPackingDim_eq_katokBSPackingDim`);
- Billingsley-type upper and lower bounds for BS packing dimension via upper local measure BS
  dimension (`bsPackingDim_le_of_upperLocalMeasureBS_le`,
  `le_bsPackingDim_of_le_upperLocalMeasureBS`, `bsPackingDim_eq_of_upperLocalMeasureBS_eq`);
- upper measure-theoretic BS dimension lower bounds and full-measure upper bounds
  (`upperMeasureBSDim_le_katokBSPackingDim`, `upperMeasureBSDim_le_measureBSPackingDim`,
  `measureBSPackingDim_le_bsPackingDim_of_measure_eq_one`,
  `katokBSPackingDim_le_bsPackingDim_of_measure_eq_one`,
  `upperMeasureBSDim_le_bsPackingDim_of_measure_eq_one`);
- scale-supremum characterization and the inverse variational principle for BS packing dimension
  (`measureBSPackingDim_eq_iSup_bsPackingScaleDim`,
  `iSup_iInf_bsPackingScaleDim_eq_measureBSPackingDim`, `tendsto_iInf_bsPackingScaleDim`,
  `measureBSPackingDim_eq_iInf_bsPackingDim`, `inverse_variational_principle_bsPackingDim`).

## Source correspondence

- `Proposition \ref{prop 2.10}`: `katokBSPackingScaleDim_eq_measureBSPackingScaleDim`,
  `measureBSPackingDim_eq_katokBSPackingDim`
- `Theorem \ref{billing-2}`: `bsPackingDim_le_of_upperLocalMeasureBS_le`,
  `le_bsPackingDim_of_le_upperLocalMeasureBS`, `bsPackingDim_eq_of_upperLocalMeasureBS_eq`
- `Proposition \ref{prop 2.13}`: `upperMeasureBSDim_le_katokBSPackingDim`,
  `upperMeasureBSDim_le_measureBSPackingDim`
- `Theorem \ref{inverse-packing}` (`= \ref{m4}`):
  `iSup_iInf_bsPackingScaleDim_eq_measureBSPackingDim`, `tendsto_iInf_bsPackingScaleDim`,
  `measureBSPackingDim_eq_iInf_bsPackingDim`, `inverse_variational_principle_bsPackingDim`

## Formalization Notes

- `Proposition \ref{prop 2.10}` and the `katokBSPackingDim` equality in
  `Theorem \ref{inverse-packing}` use the paper's standing Følner cardinality growth condition
  `|(F n).card| → ∞` (which follows from `IsFolnerSeq.tendsto_card` on infinite groups);
  `katokBSPackingScaleDim_le_measureBSPackingScaleDim` holds unconditionally.
- `Theorem \ref{billing-2}` and `Proposition \ref{prop 2.13}` require the superlogarithmic
  growth condition `|F n| / log n → ∞`; see `README.md#formalization-notes` and
  `SlowFolnerCounterexamples.lean` for a counterexample to `Proposition \ref{prop 2.13}` under
  slow Følner growth.
- `Theorem \ref{inverse-packing}` replaces arbitrary full-measure subsets with Borel `G_δ` hulls
  before taking countable intersections so full measure is preserved without completeness of `μ`.
-/

public section

open Dynamics ENNReal Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2507_00703

section Helpers

private lemma ennreal_le_of_forall_nnreal_lt {a b : ℝ≥0∞}
    (h : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a → (t : ℝ≥0∞) ≤ b) : a ≤ b := by
  by_contra! hgt
  obtain ⟨x, hbx, hxa⟩ := exists_between hgt
  lift x to ℝ≥0 using (hxa.trans_le le_top).ne
  exact not_lt_of_ge (h x hxa) hbx

private lemma ennreal_eq_top_of_forall_nat_le {x : ℝ≥0∞}
    (h : ∀ M : ℕ, (M : ℝ≥0∞) ≤ x) : x = ⊤ := by
  by_contra htop
  obtain ⟨M, hM⟩ := exists_nat_gt x.toReal
  have hle : (M : ℝ) ≤ x.toReal := by simpa using ENNReal.toReal_mono htop (h M)
  linarith

private lemma one_div_nat_add_pos (k : ℕ) (c : ℝ) (hc : 0 < c) : 0 < (1 : ℝ) / ((k : ℝ) + c) :=
  one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hc)

private lemma exists_nat_one_div_add_one_le {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 1 / ((k : ℝ) + 1) ≤ ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  refine ⟨k, ?_⟩
  rw [div_le_iff₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one)]
  have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
  nlinarith

private lemma tendsto_one_div_add_const (c : ℝ) :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + c)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (Filter.tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop)

private lemma tendsto_add_ofReal_one_div_add_one (S : ℝ≥0∞) :
    Tendsto (fun m : ℕ ↦ S + ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 S) := by
  have ht : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_const 1)
  simpa using tendsto_const_nhds.add ht

private lemma tendsto_ofReal_sub_div_add_two (z : ℝ) :
    Tendsto (fun k : ℕ ↦ ENNReal.ofReal (z - z / ((k : ℝ) + 2)))
      atTop (𝓝 (ENNReal.ofReal z)) := by
  have hdiv : Tendsto (fun k : ℕ ↦ z / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    rw [show (fun k : ℕ ↦ z / ((k : ℝ) + 2)) = fun k : ℕ ↦ z * (1 / ((k : ℝ) + 2)) by
      ext k; ring]
    simpa using tendsto_const_nhds.mul (tendsto_one_div_add_const 2)
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto z).comp
    (by simpa using tendsto_const_nhds.sub hdiv)

private lemma tendsto_ofReal_one_sub_one_div_add_two :
    Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 1) := by
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp
    (by simpa using tendsto_const_nhds.sub (tendsto_one_div_add_const 2))

private lemma measure_iUnion_eq_one_of_one_sub {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A : ℕ → Set X)
    (hA : ∀ k : ℕ, ENNReal.ofReal (1 - 1 / ((k : ℝ) + 2)) ≤ μ (A k)) :
    μ (⋃ k : ℕ, A k) = 1 :=
  le_antisymm ((measure_mono (subset_univ _)).trans_eq measure_univ)
    (le_of_tendsto' tendsto_ofReal_one_sub_one_div_add_two fun k ↦
      (hA k).trans (measure_mono (subset_iUnion A k)))

private lemma measure_iInter_eq_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {A : ℕ → Set X}
    (hm : ∀ k : ℕ, MeasurableSet (A k)) (h1 : ∀ k : ℕ, μ (A k) = 1) :
    μ (⋂ k : ℕ, A k) = 1 := by
  have hcompl0 : μ (⋂ k : ℕ, A k)ᶜ = 0 := by
    rw [compl_iInter]
    exact nonpos_iff_eq_zero.mp ((measure_iUnion_le _).trans (by
      simp [measure_compl (hm _) (measure_ne_top μ _), h1]))
  have h := measure_compl (MeasurableSet.iInter hm) (measure_ne_top μ _)
  rw [hcompl0, measure_univ] at h
  exact le_antisymm ((measure_mono (subset_univ _)).trans_eq measure_univ)
    (tsub_eq_zero_iff_le.mp h.symm)

private lemma tendsto_nhdsWithin_Ioi_of_antitoneOn {f : ℝ → ℝ≥0∞}
    (hf : AntitoneOn f (Set.Ioi 0)) :
    Tendsto f (𝓝[>] 0) (𝓝 (⨆ (ε : ℝ) (_ : 0 < ε), f ε)) := by
  rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · simp only [lt_iSup_iff] at ha
    obtain ⟨ε₀, hε₀, ha₀⟩ := ha
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε; exact ha₀.trans_le (hf hε.1 hε₀ hε.2.le)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (le_iSup₂ (f := fun e (_ : 0 < e) ↦ f e) ε hε).trans_lt ha

private lemma nonempty_of_measure_pos {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {H : Set X} (h : 0 < μ H) : Nonempty X := by
  by_contra! hemp
  have : H = ∅ := Set.eq_empty_of_isEmpty H
  rw [this, measure_empty] at h
  exact lt_irrefl 0 h

private lemma nonempty_of_isProbabilityMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] : Nonempty X :=
  nonempty_of_measure_pos (μ := μ) (by rw [measure_univ]; exact zero_lt_one)

private lemma tendsto_card_real_of_div_log_tendsto {G : Type*} {F : ℕ → Finset G}
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop) :
    Tendsto (fun n : ℕ ↦ ((F n).card : ℝ)) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  filter_upwards [tendsto_atTop.mp hgrow (max b 0 / Real.log 2), eventually_ge_atTop 2]
    with n hn hn2
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log zero_lt_two hn_real
  have hlog_pos : 0 < Real.log (n : ℝ) := hlog2.trans_le hlog_ge
  have h1 : (max b 0 / Real.log 2) * Real.log (n : ℝ) ≤ ((F n).card : ℝ) :=
    (le_div_iff₀ hlog_pos).mp hn
  have h2 : max b 0 ≤ (max b 0 / Real.log 2) * Real.log (n : ℝ) := by
    calc max b 0 = (max b 0 / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ hlog2.ne').symm
      _ ≤ (max b 0 / Real.log 2) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_ge (div_nonneg (le_max_right b 0) hlog2.le)
  exact (le_max_left b 0).trans (h2.trans h1)

private lemma tendsto_card_nat_of_div_log_tendsto {G : Type*} {F : ℕ → Finset G}
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (F n).card) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  filter_upwards [tendsto_atTop.mp (tendsto_card_real_of_div_log_tendsto hgrow) (M : ℝ)]
    with n hn
  exact_mod_cast hn

private lemma eventually_nonempty_of_div_log_tendsto {G : Type*} {F : ℕ → Finset G}
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop) :
    ∀ᶠ n : ℕ in atTop, (F n).Nonempty := by
  filter_upwards [(tendsto_card_real_of_div_log_tendsto hgrow).eventually_gt_atTop 0] with n hn
  exact Finset.card_pos.mp (Nat.cast_pos.mp hn)

private lemma eventually_nat_mul_le_exp_of_div_log_tendsto {G : Type*} {F : ℕ → Finset G}
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ Real.exp (((F n).card : ℝ) * c) := by
  filter_upwards [tendsto_atTop.mp hgrow (3 / c), eventually_ge_atTop 3] with n hn hn3
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hpoly : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ (n : ℝ) ^ 3 := by
    nlinarith [show 0 ≤ ((n : ℝ) - 3) * (n : ℝ) ^ 2 by positivity]
  have hlog_le : Real.log (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ 3 * Real.log (n : ℝ) :=
    (Real.log_le_log (by positivity) hpoly).trans_eq (by rw [Real.log_pow]; norm_num)
  have hcard : 3 * Real.log (n : ℝ) ≤ ((F n).card : ℝ) * c :=
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ hlog_pos).mp hn) hc.le).trans_eq' (by field_simp)
  exact (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr (hlog_le.trans hcard))

private lemma tsum_ennreal_tail_one_div_nat_add_mul (M : ℕ) :
    (∑' k : ℕ, ENNReal.ofReal
      (1 / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2)))) =
      ENNReal.ofReal (1 / ((M : ℝ) + 1)) := by
  have hsum : HasSum (fun k : ℕ ↦
      1 / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2)))
      (1 / ((M : ℝ) + 1)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
    have htele : (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
        1 / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2))) =
        fun K : ℕ ↦ 1 / ((M : ℝ) + 1) - 1 / (((M + K : ℕ) : ℝ) + 1) := by
      ext K
      have hsub : ∀ k : ℕ,
          1 / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2)) =
            1 / (((M + k : ℕ) : ℝ) + 1) - 1 / (((M + (k + 1) : ℕ) : ℝ) + 1) := fun k ↦ by
        push_cast
        have h1 : (M : ℝ) + (k : ℝ) + 1 ≠ 0 := by positivity
        have h2 : (M : ℝ) + (k : ℝ) + 2 ≠ 0 := by positivity
        rw [show (M : ℝ) + ((k : ℝ) + 1) + 1 = (M : ℝ) + (k : ℝ) + 2 from by ring]
        field_simp; ring
      simp_rw [hsub, Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (((M + k : ℕ) : ℝ) + 1)) K]
      simp
    rw [htele]
    have h0 : Tendsto (fun K : ℕ ↦ (1 : ℝ) / (((M + K : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
      rw [show (fun K : ℕ ↦ (1 : ℝ) / (((M + K : ℕ) : ℝ) + 1)) =
        fun K : ℕ ↦ (1 : ℝ) / ((K : ℝ) + ((M : ℝ) + 1)) by ext K; push_cast; ring]
      exact tendsto_one_div_add_const ((M : ℝ) + 1)
    simpa using tendsto_const_nhds.sub h0
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable, hsum.tsum_eq]

private lemma ofReal_le_localMeasureBSRatio_of_measure_le {G X : Type*} [Monoid G]
    [PseudoMetricSpace X] [MeasurableSpace X] [MulAction G X]
    (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) {ε r : ℝ} (hr : 0 ≤ r)
    {n : ℕ} {x : X} (hΦn : 0 < orbitPotentialSum (F n) Φ x)
    (hm : μ (actionBowenBall (F n : Set G) x ε) ≤
      ENNReal.ofReal (Real.exp (-r * orbitPotentialSum (F n) Φ x))) :
    ENNReal.ofReal r ≤ localMeasureBSRatio F Φ μ ε n x := by
  let Φn : ℝ := orbitPotentialSum (F n) Φ x
  let m : ℝ≥0∞ := μ (actionBowenBall (F n : Set G) x ε)
  rw [localMeasureBSRatio_def]
  change ENNReal.ofReal r ≤ (-ENNReal.log m).toENNReal / ENNReal.ofReal Φn
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hΦn).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hr]
  rcases eq_or_ne m 0 with hm0 | hm0
  · rw [hm0, ENNReal.log_zero, EReal.neg_bot, EReal.toENNReal_top]; exact le_top
  have hm_top : m ≠ ⊤ := (hm.trans_lt ENNReal.ofReal_lt_top).ne
  have hm_pos : 0 < m.toReal := ENNReal.toReal_pos hm0 hm_top
  have hm_le : m.toReal ≤ Real.exp (-r * Φn) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h1
  have hlog : Real.log m.toReal ≤ -r * Φn := (Real.log_le_iff_le_exp hm_pos).mpr hm_le
  rw [ENNReal.log_pos_real hm0 hm_top, ← EReal.coe_neg]
  change ENNReal.ofReal (r * Φn) ≤ ENNReal.ofReal (-Real.log m.toReal)
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma localMeasureBSRatio_le_ofReal_of_le_measure {G X : Type*} [Monoid G]
    [PseudoMetricSpace X] [MeasurableSpace X] [MulAction G X]
    (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) {ε r : ℝ} (hr : 0 ≤ r)
    {n : ℕ} {x : X} (hΦn : 0 < orbitPotentialSum (F n) Φ x)
    (hm : ENNReal.ofReal (Real.exp (-r * orbitPotentialSum (F n) Φ x)) ≤
      μ (actionBowenBall (F n : Set G) x ε)) :
    localMeasureBSRatio F Φ μ ε n x ≤ ENNReal.ofReal r := by
  let Φn : ℝ := orbitPotentialSum (F n) Φ x
  let m : ℝ≥0∞ := μ (actionBowenBall (F n : Set G) x ε)
  rw [localMeasureBSRatio_def]
  change (-ENNReal.log m).toENNReal / ENNReal.ofReal Φn ≤ ENNReal.ofReal r
  rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hΦn).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hr]
  rcases eq_or_ne m ⊤ with hm_top | hm_top
  · rw [hm_top, ENNReal.log_top, EReal.neg_top, EReal.toENNReal_bot]; exact zero_le
  have hm0 : m ≠ 0 := ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le hm).ne'
  have hm_pos : 0 < m.toReal := ENNReal.toReal_pos hm0 hm_top
  have hm_ge : Real.exp (-r * Φn) ≤ m.toReal := by
    have h1 := ENNReal.toReal_mono hm_top hm
    rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h1
  have hlog : -r * Φn ≤ Real.log m.toReal := (Real.le_log_iff_exp_le hm_pos).mpr hm_ge
  rw [ENNReal.log_pos_real hm0 hm_top, ← EReal.coe_neg]
  change ENNReal.ofReal (-Real.log m.toReal) ≤ ENNReal.ofReal (r * Φn)
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma altBSPackingMeasure_antitone_s {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [MulAction G X] (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 ≤ Φ x) (H : Set X) (ε : ℝ) :
    Antitone (altBSPackingMeasure F Φ H · ε) := by
  intro s₁ s₂ hs
  simp_rw [altBSPackingMeasure_def]
  exact iInf_mono fun N ↦ altBSPackingPremeasure_antitone_s F hΦ H N ε hs

private lemma katokBSPackingPremeasure_antitone_s {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [MeasurableSpace X] [MulAction G X] (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 ≤ Φ x)
    (μ : Measure X) (ε δ : ℝ) : Antitone (katokBSPackingPremeasure F Φ μ · ε δ) := by
  intro s₁ s₂ hs
  simp_rw [katokBSPackingPremeasure_def]
  exact iInf_mono fun _ ↦ iInf_mono fun _ ↦ tsum_le_tsum fun i ↦
    altBSPackingMeasure_antitone_s F hΦ _ ε hs

end Helpers

section KatokPacking

/-- Scale-level upper bound `katokBSPackingScaleDim ≤ measureBSPackingScaleDim`
(`Proposition \ref{prop 2.10}`, inequality `(1)`). -/
theorem katokBSPackingScaleDim_le_measureBSPackingScaleDim {G X : Type*} [Monoid G]
    [PseudoMetricSpace X] [MeasurableSpace X] [MulAction G X] (F : ℕ → Finset G)
    (Φ : C(X, ℝ)) (μ : Measure X) (ε : ℝ) :
    katokBSPackingScaleDim F Φ μ ε ≤ measureBSPackingScaleDim F Φ μ ε := by
  rw [katokBSPackingScaleDim_def, measureBSPackingScaleDim_def]
  refine iSup₂_mono fun δ _ ↦ le_iInf₂ fun H hH ↦ ?_
  rw [katokBSPackingThreshold_def, altBSPackingScaleDim_def]
  refine iInf₂_mono' fun s hs ↦ ⟨s, nonpos_iff_eq_zero.mp ?_, le_rfl⟩
  refine le_of_forall_gt_imp_ge_of_dense fun η hη ↦ ?_
  rw [altBSPackingOuterMeasure_def] at hs
  have hlt : (⨅ (U : ℕ → Set X) (_ : H ⊆ ⋃ i, U i),
      ∑' i : ℕ, altBSPackingMeasure F Φ (U i) (s : ℝ) ε) < η := hs.symm ▸ hη
  simp only [iInf_lt_iff] at hlt
  obtain ⟨U, hU_cov, hU_cost⟩ := hlt
  rw [katokBSPackingPremeasure_def]
  exact (iInf_le_of_le U (iInf_le _ (hH.trans (measure_mono hU_cov)))).trans hU_cost.le

/-- Scale-level equality between Katok BS packing dimension and measure BS packing dimension
(`Proposition \ref{prop 2.10}`, first statement). -/
theorem katokBSPackingScaleDim_eq_measureBSPackingScaleDim {G X : Type*} [Monoid G]
    [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [MulAction G X]
    (F : ℕ → Finset G) (hcard : Tendsto (fun n ↦ (F n).card) atTop atTop)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) (μ : Measure X) [IsProbabilityMeasure μ]
    {ε : ℝ} (_ : 0 < ε) :
    katokBSPackingScaleDim F Φ μ ε = measureBSPackingScaleDim F Φ μ ε := by
  refine le_antisymm (katokBSPackingScaleDim_le_measureBSPackingScaleDim F Φ μ ε) ?_
  have hne : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have hmin : 0 < minPotential Φ := minPotential_pos hΦ
  refine ennreal_le_of_forall_nnreal_lt fun s hs ↦ ?_
  obtain ⟨r0, hsr0, hr0_lt⟩ := exists_between hs
  lift r0 to ℝ≥0 using (hr0_lt.trans_le le_top).ne
  have hsr : (s : ℝ) < (r0 : ℝ) := ENNReal.coe_lt_coe.mp hsr0
  rw [measureBSPackingScaleDim_def, lt_iSup_iff] at hr0_lt
  obtain ⟨δ', hr_inf⟩ := hr0_lt
  rw [lt_iSup_iff] at hr_inf
  obtain ⟨hδ'_mem, hr_inf⟩ := hr_inf
  let δ : ℝ := δ' / 2
  have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos hδ'_mem.1, by dsimp only [δ]; linarith [hδ'_mem.2]⟩
  have hpre_top : katokBSPackingPremeasure F Φ μ (s : ℝ) ε δ = ⊤ := by
    rw [katokBSPackingPremeasure_def, eq_top_iff]
    refine le_iInf₂ fun U hU ↦ ?_
    have hU_mem : ENNReal.ofReal (1 - δ') ≤ μ (⋃ i, U i) :=
      (ENNReal.ofReal_le_ofReal (by dsimp only [δ]; linarith [hδ'_mem.1])).trans hU
    have hr_lt_dim : (r0 : ℝ≥0∞) < altBSPackingScaleDim F Φ (⋃ i, U i) ε :=
      hr_inf.trans_le (iInf₂_le (⋃ i, U i) hU_mem)
    have houter_ne0 : altBSPackingOuterMeasure F Φ (⋃ i, U i) (r0 : ℝ) ε ≠ 0 := fun h0 ↦ by
      have hle : altBSPackingScaleDim F Φ (⋃ i, U i) ε ≤ (r0 : ℝ≥0∞) := by
        rw [altBSPackingScaleDim_def]; exact iInf₂_le r0 h0
      exact not_lt_of_ge hle hr_lt_dim
    have hsum_pos : 0 < ∑' i : ℕ, altBSPackingMeasure F Φ (U i) (r0 : ℝ) ε := by
      refine pos_iff_ne_zero.mpr fun h0 ↦ houter_ne0 (nonpos_iff_eq_zero.mp ?_)
      rw [altBSPackingOuterMeasure_def]
      exact (iInf_le_of_le U (iInf_le _ subset_rfl)).trans_eq h0
    have hex_i₀ : ∃ i₀ : ℕ, 0 < altBSPackingMeasure F Φ (U i₀) (r0 : ℝ) ε := by
      by_contra! hall0
      have h0 : ∀ i : ℕ, altBSPackingMeasure F Φ (U i) (r0 : ℝ) ε = 0 :=
        fun i ↦ nonpos_iff_eq_zero.mp (hall0 i)
      exact hsum_pos.ne' (by simp [h0])
    obtain ⟨i₀, hi₀_pos⟩ := hex_i₀
    obtain ⟨y, hy0, hya⟩ := exists_between hi₀_pos
    lift y to ℝ≥0 using (hya.trans_le le_top).ne
    have hy_pos : 0 < (y : ℝ) := ENNReal.coe_pos.mp hy0
    have hmeas_top : altBSPackingMeasure F Φ (U i₀) (s : ℝ) ε = ⊤ := by
      rw [altBSPackingMeasure_def, eq_top_iff]
      refine le_iInf fun N ↦ eq_top_iff.mp (ennreal_eq_top_of_forall_nat_le fun M ↦ ?_)
      have hrs : 0 < (r0 : ℝ) - (s : ℝ) := sub_pos.mpr hsr
      let C : ℝ := (max (M : ℝ) 1 / (y : ℝ)) / ((r0 - s : ℝ) * minPotential Φ)
      have hC_nat : ∃ N₁ : ℕ, ∀ n ≥ N₁, C ≤ ((F n).card : ℝ) :=
        eventually_atTop.mp ((tendsto_natCast_atTop_atTop.comp hcard).eventually_ge_atTop C)
      obtain ⟨N₁, hN₁⟩ := hC_nat
      let N₂ : ℕ := max N N₁
      have hpre_lt : (y : ℝ≥0∞) < altBSPackingPremeasure F Φ (U i₀) (r0 : ℝ) N₂ ε := by
        refine hya.trans_le ?_
        rw [altBSPackingMeasure_def]
        exact iInf_le (fun n ↦ altBSPackingPremeasure F Φ (U i₀) (r0 : ℝ) n ε) N₂
      rw [altBSPackingPremeasure_def, lt_iSup_iff] at hpre_lt
      obtain ⟨u, hpre_lt⟩ := hpre_lt
      rw [lt_iSup_iff] at hpre_lt
      obtain ⟨huN, hpre_lt⟩ := hpre_lt
      rw [lt_iSup_iff] at hpre_lt
      obtain ⟨hdisj, hcost_gt⟩ := hpre_lt
      let c : ℝ := Real.exp (((r0 : ℝ) - (s : ℝ)) * C * minPotential Φ)
      have hM_le_cy : (M : ℝ≥0∞) ≤ ENNReal.ofReal c * (y : ℝ≥0∞) := by
        have hcexp : max (M : ℝ) 1 / (y : ℝ) ≤ c := by
          have hexp : ((r0 : ℝ) - (s : ℝ)) * C * minPotential Φ ≤ c :=
            (Real.add_one_le_exp _).trans' (by linarith)
          have hval : ((r0 : ℝ) - (s : ℝ)) * C * minPotential Φ = max (M : ℝ) 1 / (y : ℝ) := by
            dsimp only [C]; field_simp [hrs.ne', hmin.ne']
          exact hval ▸ hexp
        have hmul : (M : ℝ) ≤ c * (y : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right hcexp hy_pos.le
          rw [div_mul_cancel₀ _ hy_pos.ne'] at h1
          exact (le_max_left (M : ℝ) 1).trans h1
        calc (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_natCast M).symm
          _ ≤ ENNReal.ofReal (c * (y : ℝ)) := ENNReal.ofReal_le_ofReal hmul
          _ = ENNReal.ofReal c * ENNReal.ofReal (y : ℝ) := ENNReal.ofReal_mul (Real.exp_nonneg _)
          _ = ENNReal.ofReal c * (y : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal]
      have huN_le : ∀ i p, u i = some p → N ≤ p.2 ∧ p.1 ∈ U i₀ := fun i p hp ↦
        ⟨(le_max_left N N₁).trans (huN i p hp).1, (huN i p hp).2⟩
      have hscale_tsum :
          ENNReal.ofReal c * (∑' i : ℕ, match u i with
            | none => 0
            | some p => ENNReal.ofReal (Real.exp (-(r0 : ℝ) * orbitPotentialSum (F p.2) Φ p.1))) ≤
            ∑' i : ℕ, match u i with
            | none => 0
            | some p =>
                ENNReal.ofReal (Real.exp (-(s : ℝ) * orbitPotentialSum (F p.2) Φ p.1)) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun i ↦ ?_
        cases hi : u i with
        | none => simp
        | some p =>
          dsimp only
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hpN₁ : N₁ ≤ p.2 := (le_max_right N N₁).trans (huN i p hi).1
          have hcard_p : C ≤ ((F p.2).card : ℝ) := hN₁ p.2 hpN₁
          have hpot : C * minPotential Φ ≤ orbitPotentialSum (F p.2) Φ p.1 :=
            (mul_le_mul_of_nonneg_right hcard_p hmin.le).trans
              (card_mul_minPotential_le_orbitPotentialSum (F p.2) Φ p.1)
          nlinarith [mul_le_mul_of_nonneg_left hpot hrs.le]
      refine hM_le_cy.trans ((mul_le_mul_of_nonneg_left hcost_gt.le zero_le).trans
        (hscale_tsum.trans ?_))
      rw [altBSPackingPremeasure_def]
      exact le_iSup_of_le u (le_iSup₂_of_le huN_le hdisj le_rfl)
    rw [← le_top.antisymm (hmeas_top ▸ le_tsum (f := fun i ↦
      altBSPackingMeasure F Φ (U i) (s : ℝ) ε) i₀)]
  have hs_le_thr : (s : ℝ≥0∞) ≤ katokBSPackingThreshold F Φ μ ε δ := by
    rw [katokBSPackingThreshold_def]
    refine le_iInf₂ fun t ht ↦ ?_
    have hst : s < t := by
      by_contra! hts
      have hle := katokBSPackingPremeasure_antitone_s F (fun x ↦ (hΦ x).le) μ ε δ
        (NNReal.coe_le_coe.mpr hts)
      dsimp only at hle
      rw [ht, hpre_top] at hle
      exact top_ne_zero (nonpos_iff_eq_zero.mp hle)
    exact ENNReal.coe_le_coe.mpr hst.le
  refine hs_le_thr.trans ?_
  rw [katokBSPackingScaleDim_def]
  exact le_iSup₂ (f := fun d (_ : d ∈ Set.Ioo 0 1) ↦ katokBSPackingThreshold F Φ μ ε d) δ hδ

/-- Global equality between measure BS packing dimension and Katok BS packing dimension
(`Proposition \ref{prop 2.10}`, second statement). -/
theorem measureBSPackingDim_eq_katokBSPackingDim {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [MulAction G X] (F : ℕ → Finset G)
    (hcard : Tendsto (fun n ↦ (F n).card) atTop atTop) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    measureBSPackingDim F Φ μ = katokBSPackingDim F Φ μ := by
  rw [measureBSPackingDim_def, katokBSPackingDim_def]
  exact iSup_congr fun ε ↦ iSup_congr fun hε ↦
    (katokBSPackingScaleDim_eq_measureBSPackingScaleDim F hcard hΦ μ hε).symm

end KatokPacking

section BillingsleyBSPacking

/-- Upper Billingsley bound for BS packing dimension (`Theorem \ref{billing-2}(1)`): under
superlogarithmic growth `|F n| / log n → ∞` and a positive continuous potential `Φ`, if a Borel
probability measure `μ` satisfies `upperLocalMeasureBS F Φ μ x ≤ s` for every `x ∈ H`, then
`bsPackingDim F Φ H ≤ s`. -/
theorem bsPackingDim_le_of_upperLocalMeasureBS_le {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {F : ℕ → Finset G}
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) (μ : Measure X) [IsProbabilityMeasure μ]
    {H : Set X} {s : ℝ≥0∞} (hs : ∀ x ∈ H, upperLocalMeasureBS F Φ μ x ≤ s) :
    bsPackingDim F Φ H ≤ s := by
  rcases eq_or_ne s ⊤ with rfl | hs_top
  · exact le_top
  have hne_X : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have hmin : 0 < minPotential Φ := minPotential_pos hΦ
  let r : ℝ := s.toReal
  have hr_nonneg : 0 ≤ r := ENNReal.toReal_nonneg
  have hr_eq : ENNReal.ofReal r = s := ENNReal.ofReal_toReal hs_top
  have h_beta : ∀ θ : ℝ, 0 < θ → bsPackingDim F Φ H ≤ ENNReal.ofReal (r + 2 * θ) := by
    intro θ hθ
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (eventually_nonempty_of_div_log_tendsto hgrow)
    rw [bsPackingDim_eq_altBSPackingDim F hΦ H, altBSPackingDim_def]
    refine iSup₂_le fun ε hε ↦ ?_
    let E : ℕ → Set X := fun N ↦
      {x ∈ H | ∀ n ≥ N, ENNReal.ofReal (Real.exp (-(r + θ) * orbitPotentialSum (F n) Φ x)) ≤
        μ (actionBowenBall (F n : Set G) x ε)}
    have hH_cov : H ⊆ ⋃ N : ℕ, E N := by
      intro x hx
      have hlimsup_lt : upperLocalMeasureBSAtScale F Φ μ ε x < ENNReal.ofReal (r + θ) := by
        have h1 : upperLocalMeasureBSAtScale F Φ μ ε x ≤ upperLocalMeasureBS F Φ μ x := by
          rw [upperLocalMeasureBS_def]
          exact le_iSup₂ (f := fun e (_ : 0 < e) ↦ upperLocalMeasureBSAtScale F Φ μ e x) ε hε
        exact (h1.trans (hs x hx)).trans_lt
          (hr_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
      rw [upperLocalMeasureBSAtScale_def] at hlimsup_lt
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hlimsup_lt)
      refine mem_iUnion.mpr ⟨max N₁ N₂, hx, fun n hn ↦ ?_⟩
      by_contra! hlt
      have hratio := ofReal_le_localMeasureBSRatio_of_measure_le F Φ μ (by positivity)
        (orbitPotentialSum_pos (hN₁ n ((le_max_left N₁ N₂).trans hn)) hΦ x) hlt.le
      exact not_lt_of_ge hratio (hN₂ n ((le_max_right N₁ N₂).trans hn))
    have hEN_zero : ∀ N : ℕ, altBSPackingMeasure F Φ (E N) (r + 2 * θ) ε = 0 := fun N ↦ by
      rw [altBSPackingMeasure_def]
      refine nonpos_iff_eq_zero.mp <| le_of_forall_gt_imp_ge_of_dense fun η hη ↦ ?_
      obtain ⟨y, hy0, hyη⟩ := exists_between hη
      lift y to ℝ≥0 using (hyη.trans_le le_top).ne
      have hy_pos : 0 < (y : ℝ) := ENNReal.coe_pos.mp hy0
      let C : ℝ := (1 / (y : ℝ)) / (θ * minPotential Φ)
      obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp
        (tendsto_atTop.mp (tendsto_card_real_of_div_log_tendsto hgrow) C)
      let J : ℕ := max N J₀
      refine (iInf_le (fun n ↦ altBSPackingPremeasure F Φ (E N) (r + 2 * θ) n ε) J).trans ?_
      rw [altBSPackingPremeasure_def]
      refine iSup_le fun u ↦ iSup_le fun huJ ↦ iSup_le fun hdisj ↦ ?_
      let B : ℕ → Set X := fun i ↦ match u i with
        | none => ∅
        | some p => actionBowenBall (F p.2 : Set G) p.1 ε
      have hB_meas : ∀ i : ℕ, MeasurableSet (B i) := fun i ↦ by
        cases h : u i with
        | none => simp [B, h]
        | some p =>
          simpa [B, h] using (isOpen_actionBowenBall (F p.2).finite_toSet p.1 ε).measurableSet
      have hB_disj : Pairwise (Function.onFun Disjoint B) := fun i j hij ↦ by
        dsimp only [Function.onFun, B]
        cases hi : u i with
        | none => simp
        | some p =>
          cases hj : u j with
          | none => simp
          | some q =>
            exact (hdisj hij p hi q hj).mono
              (actionBowenBall_subset_actionBowenClosedBall _ _ _)
              (actionBowenBall_subset_actionBowenClosedBall _ _ _)
      have hB_sum : (∑' i : ℕ, μ (B i)) ≤ 1 := by
        rw [← measure_iUnion hB_disj hB_meas]
        exact prob_le_one
      have hterm : ∀ i : ℕ, (match u i with
          | none => 0
          | some p => ENNReal.ofReal (Real.exp (-(r + 2 * θ) * orbitPotentialSum (F p.2) Φ p.1)))
          ≤ ENNReal.ofReal (Real.exp (-θ * C * minPotential Φ)) * μ (B i) := fun i ↦ by
        cases hi : u i with
        | none => simp
        | some p =>
          dsimp only [B]; rw [hi]
          have hpJ := huJ i p hi
          have hmu : ENNReal.ofReal (Real.exp (-(r + θ) * orbitPotentialSum (F p.2) Φ p.1)) ≤
              μ (actionBowenBall (F p.2 : Set G) p.1 ε) :=
            hpJ.2.2 p.2 ((le_max_left N J₀).trans hpJ.1)
          have hcard_p : C ≤ ((F p.2).card : ℝ) := hJ₀ p.2 ((le_max_right N J₀).trans hpJ.1)
          have hpot : C * minPotential Φ ≤ orbitPotentialSum (F p.2) Φ p.1 :=
            (mul_le_mul_of_nonneg_right hcard_p hmin.le).trans
              (card_mul_minPotential_le_orbitPotentialSum (F p.2) Φ p.1)
          have hexp : Real.exp (-(r + 2 * θ) * orbitPotentialSum (F p.2) Φ p.1) ≤
              Real.exp (-θ * C * minPotential Φ) *
                Real.exp (-(r + θ) * orbitPotentialSum (F p.2) Φ p.1) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hpot hθ.le])
          calc ENNReal.ofReal (Real.exp (-(r + 2 * θ) * orbitPotentialSum (F p.2) Φ p.1))
              ≤ ENNReal.ofReal (Real.exp (-θ * C * minPotential Φ) *
                  Real.exp (-(r + θ) * orbitPotentialSum (F p.2) Φ p.1)) :=
                ENNReal.ofReal_le_ofReal hexp
            _ = ENNReal.ofReal (Real.exp (-θ * C * minPotential Φ)) *
                  ENNReal.ofReal (Real.exp (-(r + θ) * orbitPotentialSum (F p.2) Φ p.1)) :=
                ENNReal.ofReal_mul (Real.exp_nonneg _)
            _ ≤ ENNReal.ofReal (Real.exp (-θ * C * minPotential Φ)) *
                  μ (actionBowenBall (F p.2 : Set G) p.1 ε) := by gcongr
      have hdecay : ENNReal.ofReal (Real.exp (-θ * C * minPotential Φ)) ≤ (y : ℝ≥0∞) := by
        have hval : θ * C * minPotential Φ = 1 / (y : ℝ) := by
          dsimp only [C]; field_simp [hθ.ne', hmin.ne']
        have hexp_le : Real.exp (-θ * C * minPotential Φ) ≤ (y : ℝ) := by
          rw [show -θ * C * minPotential Φ = -(1 / (y : ℝ)) by linarith, Real.exp_neg]
          have h1 : 1 / (y : ℝ) ≤ Real.exp (1 / (y : ℝ)) :=
            (Real.add_one_le_exp _).trans' (by linarith)
          exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr h1 |>.trans_eq (by simp)
        exact (ENNReal.ofReal_le_ofReal hexp_le).trans_eq ENNReal.ofReal_coe_nnreal
      calc (∑' i : ℕ, match u i with
            | none => 0
            | some p =>
                ENNReal.ofReal (Real.exp (-(r + 2 * θ) * orbitPotentialSum (F p.2) Φ p.1)))
          ≤ ∑' i : ℕ, ENNReal.ofReal (Real.exp (-θ * C * minPotential Φ)) * μ (B i) :=
            tsum_le_tsum hterm
        _ = ENNReal.ofReal (Real.exp (-θ * C * minPotential Φ)) * ∑' i : ℕ, μ (B i) :=
            ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (Real.exp (-θ * C * minPotential Φ)) * 1 := by gcongr
        _ ≤ (y : ℝ≥0∞) := by simpa only [mul_one] using hdecay
        _ ≤ η := hyη.le
    have houter0 : altBSPackingOuterMeasure F Φ H (r + 2 * θ) ε = 0 := by
      refine nonpos_iff_eq_zero.mp ?_
      calc altBSPackingOuterMeasure F Φ H (r + 2 * θ) ε
          ≤ altBSPackingOuterMeasure F Φ (⋃ N : ℕ, E N) (r + 2 * θ) ε :=
            altBSPackingOuterMeasure_mono_subset F Φ hH_cov (r + 2 * θ) ε
        _ ≤ ∑' N : ℕ, altBSPackingOuterMeasure F Φ (E N) (r + 2 * θ) ε :=
            altBSPackingOuterMeasure_iUnion_le F Φ E (r + 2 * θ) ε
        _ ≤ ∑' N : ℕ, altBSPackingMeasure F Φ (E N) (r + 2 * θ) ε :=
            tsum_le_tsum fun N ↦ altBSPackingOuterMeasure_le_altBSPackingMeasure F Φ (E N) _ ε
        _ = 0 := by simp [hEN_zero]
    let s₀ : ℝ≥0 := ⟨r + 2 * θ, by positivity⟩
    rw [altBSPackingScaleDim_def]
    exact (iInf₂_le s₀ houter0).trans_eq ENNReal.ofReal_coe_nnreal.symm
  have ht : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (r + 2 * (1 / (2 * ((k : ℝ) + 1)))))
      atTop (𝓝 s) := by
    have ht0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (r + 1 / ((k : ℝ) + 1)))
        atTop (𝓝 (ENNReal.ofReal r)) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto r).comp
        (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_const 1))
    rw [hr_eq] at ht0
    refine ht0.congr fun k ↦ ?_
    congr 1; field_simp
  exact ge_of_tendsto' ht fun k : ℕ ↦ h_beta (1 / (2 * ((k : ℝ) + 1))) (by positivity)

private lemma altBSPackingMeasure_eq_top_of_frequently_ball_lt {G X : Type*} [Monoid G]
    [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {F : ℕ → Finset G}
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) (μ : Measure X) [IsProbabilityMeasure μ]
    {E : Set X} (hμE : 0 < μ E) {β δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hE : ∀ x ∈ E, ∃ᶠ n : ℕ in atTop, μ (actionBowenBall (F n : Set G) x ε) <
      ENNReal.ofReal (Real.exp (-(β + δ) * orbitPotentialSum (F n) Φ x))) :
    altBSPackingMeasure F Φ E β (ε / 10) = ⊤ := by
  have hne : Nonempty X := nonempty_of_measure_pos hμE
  have hmin : 0 < minPotential Φ := minPotential_pos hΦ
  have hμE_top : μ E ≠ ⊤ :=
    ((measure_mono (subset_univ E)).trans_eq measure_univ |>.trans_lt ENNReal.one_lt_top).ne
  have hμE_pos : 0 < (μ E).toReal := ENNReal.toReal_pos hμE.ne' hμE_top
  rw [altBSPackingMeasure_def, eq_top_iff]
  refine le_iInf fun N ↦ eq_top_iff.mp (ennreal_eq_top_of_forall_nat_le fun M ↦ ?_)
  let c : ℝ := δ * minPotential Φ / 2
  have hc : 0 < c := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (eventually_nat_mul_le_exp_of_div_log_tendsto hgrow hc)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (tendsto_atTop.mp
    (tendsto_card_real_of_div_log_tendsto hgrow) (((M : ℝ) + 1) / (μ E).toReal / c))
  let n₀ : ℕ := max N (max N₁ N₂)
  let E_seq : ℕ → Set X := fun n ↦ {x ∈ E | μ (actionBowenBall (F n : Set G) x ε) <
    ENNReal.ofReal (Real.exp (-(β + δ) * orbitPotentialSum (F n) Φ x))}
  have hE_cov : E ⊆ ⋃ k : ℕ, E_seq (n₀ + k) := fun x hx ↦ by
    obtain ⟨n, hn, hxn⟩ := Filter.frequently_atTop.mp (hE x hx) n₀
    refine mem_iUnion.mpr ⟨n - n₀, ?_⟩
    rw [Nat.add_sub_of_le hn]
    exact ⟨hx, hxn⟩
  let p : ℕ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal (1 / ((((n₀ + k : ℕ) : ℝ) + 1) * (((n₀ + k : ℕ) : ℝ) + 2)))
  have hp_sum : (∑' k : ℕ, p k) ≤ 1 := by
    rw [tsum_ennreal_tail_one_div_nat_add_mul n₀, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (div_le_one_of_le₀ (by linarith) (by positivity))
  have hex_k : ∃ k : ℕ, p k * μ E ≤ μ (E_seq (n₀ + k)) := by
    by_contra! hlt
    have hsum_top : (∑' k : ℕ, p k * μ E) ≤ μ E := by
      rw [ENNReal.tsum_mul_right]
      exact (mul_le_mul_of_nonneg_right hp_sum zero_le).trans_eq (one_mul _)
    have hsum_lt : (∑' k : ℕ, μ (E_seq (n₀ + k))) < ∑' k : ℕ, p k * μ E := by
      rw [tsum_eq_add_tsum_ite (0 : ℕ), tsum_eq_add_tsum_ite (0 : ℕ) (f := fun k ↦ p k * μ E)]
      refine ENNReal.add_lt_add_of_lt_of_le ?_ (hlt 0)
        (tsum_le_tsum fun k ↦ by by_cases hk : k = 0 <;> simp [hk, (hlt k).le])
      exact ne_of_lt (lt_of_le_of_lt (le_trans (tsum_le_tsum (g := fun k : ℕ ↦ p k * μ E)
        fun k ↦ by by_cases hk : k = 0 <;> simp [hk, (hlt k).le]) hsum_top) hμE_top.lt_top)
    have hcontr := (measure_mono (μ := μ) hE_cov).trans (measure_iUnion_le fun k ↦ E_seq (n₀ + k))
    exact not_lt_of_ge hcontr (hsum_lt.trans_le hsum_top)
  obtain ⟨k, hk_mu⟩ := hex_k
  let n : ℕ := n₀ + k
  have hnN : N ≤ n := (le_max_left N _).trans (Nat.le_add_right n₀ k)
  have hnN₁ : N₁ ≤ n := ((le_max_left N₁ N₂).trans (le_max_right N _)).trans (Nat.le_add_right n₀ k)
  have hnN₂ : N₂ ≤ n :=
    ((le_max_right N₁ N₂).trans (le_max_right N _)).trans (Nat.le_add_right n₀ k)
  obtain ⟨J, hJ_pair, hJ_cov⟩ :=
    exists_finset_actionBowenClosedBall_five_cover (F n) (fun x : E_seq n ↦ x.1)
      (by positivity : 0 < ε / 10)
  have hJ_disj : (J : Set (E_seq n)).Pairwise fun i j ↦
      Disjoint (actionBowenClosedBall (F n : Set G) i.1 (ε / 10))
        (actionBowenClosedBall (F n : Set G) j.1 (ε / 10)) := fun i hi j hj hij ↦
    Set.disjoint_left.mpr fun z hzi hzj ↦
      Set.disjoint_left.mp (hJ_pair hi hj hij)
        ⟨i.1, mem_actionBowenClosedBall_self _ i.1 (by positivity),
          mem_actionBowenClosedBall_self _ i.1 (by positivity)⟩ ⟨z, hzi, hzj⟩
  have hEn_cov : E_seq n ⊆ ⋃ j ∈ J, actionBowenBall (F n : Set G) j.1 ε := fun x hx ↦ by
    have hx_sub := hJ_cov (mem_iUnion.mpr ⟨⟨x, hx⟩,
      mem_actionBowenClosedBall_self _ x (by positivity)⟩)
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx_sub
    refine mem_iUnion₂.mpr ⟨j, hj, mem_actionBowenBall_iff.mpr fun g hg ↦ ?_⟩
    exact (mem_actionBowenClosedBall_iff.mp hxj g hg).trans_lt (by linarith)
  have hEn_sum : μ (E_seq n) ≤ ∑ j ∈ J, μ (actionBowenBall (F n : Set G) j.1 ε) :=
    (measure_mono hEn_cov).trans (measure_biUnion_finset_le J _)
  let A : ℝ := Real.exp (((F n).card : ℝ) * (δ * minPotential Φ))
  have hM_le_A : ((M : ℝ) + 1) * (((n : ℝ) + 1) * ((n : ℝ) + 2)) / (μ E).toReal ≤ A := by
    have h1 : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ Real.exp (((F n).card : ℝ) * c) := hN₁ n hnN₁
    have h2 : ((M : ℝ) + 1) / (μ E).toReal ≤ Real.exp (((F n).card : ℝ) * c) := by
      have hcard_c : ((M : ℝ) + 1) / (μ E).toReal ≤ ((F n).card : ℝ) * c :=
        (div_le_iff₀ hc).mp (hN₂ n hnN₂)
      exact hcard_c.trans ((Real.add_one_le_exp _).trans' (by linarith))
    have hmul := mul_le_mul h2 h1 (by positivity) (Real.exp_nonneg _)
    have hA_eq : Real.exp (((F n).card : ℝ) * c) * Real.exp (((F n).card : ℝ) * c) = A := by
      rw [← Real.exp_add]; dsimp only [A, c]; congr 1; ring
    linarith [hA_eq, show ((M : ℝ) + 1) / (μ E).toReal * (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
      ((M : ℝ) + 1) * (((n : ℝ) + 1) * ((n : ℝ) + 2)) / (μ E).toReal from by ring]
  have hM_bound : (M : ℝ≥0∞) ≤ ENNReal.ofReal A * μ (E_seq n) := by
    have hnat : ((n : ℝ) + 1) * ((n : ℝ) + 2) =
        (((n₀ + k : ℕ) : ℝ) + 1) * (((n₀ + k : ℕ) : ℝ) + 2) := by
      dsimp only [n]
    have hM_mul : (M : ℝ) ≤ A * (1 / ((((n₀ + k : ℕ) : ℝ) + 1) * (((n₀ + k : ℕ) : ℝ) + 2))) *
        (μ E).toReal := by
      rw [← hnat]
      have h3 : (M : ℝ) + 1 ≤ A * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * (μ E).toReal := by
        have hpos_den : 0 < (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by positivity
        rw [div_le_iff₀ hμE_pos] at hM_le_A
        calc (M : ℝ) + 1 = ((M : ℝ) + 1) * (((n : ℝ) + 1) * ((n : ℝ) + 2)) *
              (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by field_simp [hpos_den.ne']
          _ ≤ A * (μ E).toReal * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) :=
              mul_le_mul_of_nonneg_right hM_le_A (by positivity)
          _ = A * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * (μ E).toReal := by ring
      linarith
    calc (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_natCast M).symm
      _ ≤ ENNReal.ofReal (A * (1 / ((((n₀ + k : ℕ) : ℝ) + 1) * (((n₀ + k : ℕ) : ℝ) + 2))) *
            (μ E).toReal) := ENNReal.ofReal_le_ofReal hM_mul
      _ = ENNReal.ofReal A * p k * μ E := by
          rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (by positivity)),
            ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_toReal hμE_top]
      _ = ENNReal.ofReal A * (p k * μ E) := mul_assoc _ _ _
      _ ≤ ENNReal.ofReal A * μ (E_seq n) := by gcongr
  have hJ_term : ∀ j ∈ J, ENNReal.ofReal A * μ (actionBowenBall (F n : Set G) j.1 ε) ≤
      ENNReal.ofReal (Real.exp (-β * orbitPotentialSum (F n) Φ j.1)) := fun j _ ↦ by
    have hA_le : A ≤ Real.exp (δ * orbitPotentialSum (F n) Φ j.1) := Real.exp_le_exp.mpr <| by
      have hm := mul_le_mul_of_nonneg_left
        (card_mul_minPotential_le_orbitPotentialSum (F n) Φ j.1) hδ.le
      linarith
    calc ENNReal.ofReal A * μ (actionBowenBall (F n : Set G) j.1 ε)
        ≤ ENNReal.ofReal (Real.exp (δ * orbitPotentialSum (F n) Φ j.1)) *
            ENNReal.ofReal (Real.exp (-(β + δ) * orbitPotentialSum (F n) Φ j.1)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hA_le) j.2.2.le
      _ = ENNReal.ofReal (Real.exp (-β * orbitPotentialSum (F n) Φ j.1)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          congr 2; ring
  calc (M : ℝ≥0∞)
      ≤ ENNReal.ofReal A * μ (E_seq n) := hM_bound
    _ ≤ ENNReal.ofReal A * ∑ j ∈ J, μ (actionBowenBall (F n : Set G) j.1 ε) := by gcongr
    _ = ∑ j ∈ J, ENNReal.ofReal A * μ (actionBowenBall (F n : Set G) j.1 ε) := Finset.mul_sum ..
    _ ≤ ∑ j ∈ J, ENNReal.ofReal (Real.exp (-β * orbitPotentialSum (F n) Φ j.1)) :=
        Finset.sum_le_sum hJ_term
    _ ≤ altBSPackingPremeasure F Φ E β N (ε / 10) :=
        finset_sum_le_altBSPackingPremeasure F Φ E β N (ε / 10) J (fun j ↦ (j.1, n))
          (fun j _ ↦ ⟨hnN, j.2.1⟩) hJ_disj

/-- Lower Billingsley bound for BS packing dimension (`Theorem \ref{billing-2}(2)`): under
superlogarithmic growth `|F n| / log n → ∞`, for a positive continuous potential `Φ` and a Borel
probability measure `μ` assigning positive outer measure `0 < μ H` to `H`, if
`s ≤ upperLocalMeasureBS F Φ μ x` for every `x ∈ H`, then `s ≤ bsPackingDim F Φ H`. -/
theorem le_bsPackingDim_of_le_upperLocalMeasureBS {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {F : ℕ → Finset G} (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) (μ : Measure X) [IsProbabilityMeasure μ]
    {H : Set X} (hμH : 0 < μ H) {s : ℝ≥0∞}
    (hs : ∀ x ∈ H, s ≤ upperLocalMeasureBS F Φ μ x) :
    s ≤ bsPackingDim F Φ H := by
  refine ennreal_le_of_forall_nnreal_lt fun b hb ↦ ?_
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  have hb_pos : 0 < (b : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb0)
  let Hm : ℕ → Set X := fun M ↦
    {x ∈ H | (b : ℝ≥0∞) < upperLocalMeasureBSAtScale F Φ μ (1 / ((M : ℝ) + 1)) x}
  have hH_sub : H ⊆ ⋃ M : ℕ, Hm M := fun x hx ↦ by
    have hlt : (b : ℝ≥0∞) < upperLocalMeasureBS F Φ μ x := hb.trans_le (hs x hx)
    rw [upperLocalMeasureBS_eq_iSup_nat, lt_iSup_iff] at hlt
    obtain ⟨M, hM⟩ := hlt; exact mem_iUnion.mpr ⟨M, hx, hM⟩
  have hex_M : ∃ M : ℕ, 0 < μ (Hm M) := by
    by_contra! hall0
    have hm0 : ∀ M : ℕ, μ (Hm M) = 0 := fun M ↦ nonpos_iff_eq_zero.mp (hall0 M)
    exact hμH.ne' (nonpos_iff_eq_zero.mp ((measure_mono hH_sub).trans
      ((measure_iUnion_le Hm).trans (by simp [hm0]))))
  obtain ⟨M, hM_pos⟩ := hex_M
  let ε : ℝ := 1 / ((M : ℝ) + 1)
  have hε_pos : 0 < ε := one_div_nat_add_pos M 1 zero_lt_one
  have h_approx : ∀ k : ℕ, ENNReal.ofReal ((b : ℝ) - (b : ℝ) / ((k : ℝ) + 2)) ≤
      bsPackingDim F Φ H := fun k ↦ by
    let r : ℝ := (b : ℝ) - (b : ℝ) / ((k : ℝ) + 2)
    let δ : ℝ := (b : ℝ) / (2 * ((k : ℝ) + 2))
    have hδ_pos : 0 < δ := by positivity
    have hsum_eq : r + δ = (b : ℝ) - δ := by dsimp only [r, δ]; field_simp; ring
    have hsum_lt : r + δ < (b : ℝ) := by linarith
    have houter_top : altBSPackingOuterMeasure F Φ (Hm M) r (ε / 10) = ⊤ := by
      rw [altBSPackingOuterMeasure_def, eq_top_iff]
      refine le_iInf₂ fun U hU ↦ ?_
      have hex_i : ∃ i : ℕ, 0 < μ (Hm M ∩ U i) := by
        by_contra! hall0
        have hi0 : ∀ i : ℕ, μ (Hm M ∩ U i) = 0 := fun i ↦ nonpos_iff_eq_zero.mp (hall0 i)
        have hcov : Hm M ⊆ ⋃ i : ℕ, Hm M ∩ U i := fun x hx ↦ by
          obtain ⟨i, hxi⟩ := mem_iUnion.mp (hU hx); exact mem_iUnion.mpr ⟨i, hx, hxi⟩
        exact hM_pos.ne' (nonpos_iff_eq_zero.mp ((measure_mono hcov).trans
          ((measure_iUnion_le _).trans (by simp [hi0]))))
      obtain ⟨i, hi_pos⟩ := hex_i
      have hfreq : ∀ x ∈ Hm M ∩ U i, ∃ᶠ n : ℕ in atTop,
          μ (actionBowenBall (F n : Set G) x ε) <
            ENNReal.ofReal (Real.exp (-(r + δ) * orbitPotentialSum (F n) Φ x)) := fun x hx ↦ by
        have hlt_lim : ENNReal.ofReal (r + δ) <
            limsup (fun n ↦ localMeasureBSRatio F Φ μ ε n x) atTop := by
          rw [← upperLocalMeasureBSAtScale_def]
          have h1 : ENNReal.ofReal (r + δ) < (b : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_coe_nnreal]
            exact (ENNReal.ofReal_lt_ofReal_iff hb_pos).mpr hsum_lt
          exact h1.trans hx.1.2
        have hfr := Filter.frequently_lt_of_lt_limsup (h := hlt_lim)
        refine (hfr.and_eventually (eventually_nonempty_of_div_log_tendsto hgrow)).mono
          fun n ⟨hn_rat, hn_ne⟩ ↦ ?_
        by_contra! hge
        have hr_nn : 0 ≤ r + δ := by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hdiv : (b : ℝ) / ((k : ℝ) + 2) ≤ (b : ℝ) / 2 :=
            div_le_div_of_nonneg_left hb_pos.le two_pos hk2
          dsimp only [r, δ]; linarith
        exact not_lt_of_ge (localMeasureBSRatio_le_ofReal_of_le_measure F Φ μ hr_nn
          (orbitPotentialSum_pos hn_ne hΦ x) hge) hn_rat
      have hmeas_top := altBSPackingMeasure_eq_top_of_frequently_ball_lt hgrow hΦ μ hi_pos
        hδ_pos hε_pos hfreq
      have hUi_top : altBSPackingMeasure F Φ (U i) r (ε / 10) = ⊤ := eq_top_iff.mpr <|
        hmeas_top ▸ altBSPackingMeasure_mono_subset F Φ inter_subset_right r (ε / 10)
      exact eq_top_iff.mp <| eq_top_iff.mpr (hUi_top ▸ le_tsum (f := fun j ↦
        altBSPackingMeasure F Φ (U j) r (ε / 10)) i)
    have hscale_ge : ENNReal.ofReal r ≤ altBSPackingScaleDim F Φ (Hm M) (ε / 10) := by
      rw [altBSPackingScaleDim_def]
      refine le_iInf₂ fun t ht ↦ ?_
      have hrt : r < (t : ℝ) := by
        by_contra! htr
        have hle := altBSPackingOuterMeasure_antitone_s F (fun x ↦ (hΦ x).le) (Hm M)
          (ε / 10) htr
        dsimp only at hle
        rw [ht, houter_top] at hle
        exact top_ne_zero (nonpos_iff_eq_zero.mp hle)
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hrt.le
    calc ENNReal.ofReal r
        ≤ altBSPackingScaleDim F Φ (Hm M) (ε / 10) := hscale_ge
      _ ≤ altBSPackingDim F Φ (Hm M) := by
          rw [altBSPackingDim_def]
          exact le_iSup₂ (f := fun e (_ : 0 < e) ↦ altBSPackingScaleDim F Φ (Hm M) e)
            (ε / 10) (by positivity)
      _ ≤ altBSPackingDim F Φ H := altBSPackingDim_mono F Φ (fun _ hx ↦ hx.1)
      _ = bsPackingDim F Φ H := (bsPackingDim_eq_altBSPackingDim F hΦ H).symm
  rw [← ENNReal.ofReal_coe_nnreal]
  exact le_of_tendsto' (tendsto_ofReal_sub_div_add_two (b : ℝ)) h_approx

/-- Exact Billingsley formula for BS packing dimension on sets of constant upper local
measure-theoretic BS dimension (`Theorem \ref{billing-2}`). -/
theorem bsPackingDim_eq_of_upperLocalMeasureBS_eq {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {F : ℕ → Finset G}
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) (μ : Measure X) [IsProbabilityMeasure μ]
    {H : Set X} (hμH : 0 < μ H) {s : ℝ≥0∞}
    (hs : ∀ x ∈ H, upperLocalMeasureBS F Φ μ x = s) :
    bsPackingDim F Φ H = s :=
  le_antisymm
    (bsPackingDim_le_of_upperLocalMeasureBS_le hgrow hΦ μ fun x hx ↦ (hs x hx).le)
    (le_bsPackingDim_of_le_upperLocalMeasureBS hgrow hΦ μ hμH fun x hx ↦ (hs x hx).ge)

end BillingsleyBSPacking

section Prop213AndUpperBounds

/-- Katok BS packing dimension bounds upper measure-theoretic BS dimension from above
(`Proposition \ref{prop 2.13}`) under superlogarithmic growth `|F n| / log n → ∞`. -/
theorem upperMeasureBSDim_le_katokBSPackingDim {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {F : ℕ → Finset G}
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) (μ : Measure X) [IsProbabilityMeasure μ] :
    upperMeasureBSDim F Φ μ ≤ katokBSPackingDim F Φ μ := by
  refine ennreal_le_of_forall_nnreal_lt fun b hb ↦ ?_
  obtain ⟨x', hbx', hx'_lt⟩ := exists_between hb
  lift x' to ℝ≥0 using (hx'_lt.trans_le le_top).ne
  have hbb' : (b : ℝ) < (x' : ℝ) := ENNReal.coe_lt_coe.mp hbx'
  let δ_pot : ℝ := ((x' : ℝ) - (b : ℝ)) / 2
  have hδ_pot : 0 < δ_pot := half_pos (sub_pos.mpr hbb')
  have hb'_pos : 0 < (x' : ℝ) := by linarith [b.coe_nonneg]
  have hS_pos : 0 < μ {x : X | (x' : ℝ≥0∞) < upperLocalMeasureBS F Φ μ x} := by
    by_contra! h0
    have hae : ∀ᵐ x ∂μ, upperLocalMeasureBS F Φ μ x ≤ (x' : ℝ≥0∞) := by
      rw [ae_iff, show {x : X | ¬upperLocalMeasureBS F Φ μ x ≤ (x' : ℝ≥0∞)} =
        {x : X | (x' : ℝ≥0∞) < upperLocalMeasureBS F Φ μ x} by ext x; exact not_le]
      exact nonpos_iff_eq_zero.mp h0
    have hlint : upperMeasureBSDim F Φ μ ≤ (x' : ℝ≥0∞) := by
      rw [upperMeasureBSDim_def]
      exact (lintegral_mono_ae hae).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    exact not_lt_of_ge hlint hx'_lt
  let A : ℕ → Set X := fun M ↦
    {x : X | (x' : ℝ≥0∞) < upperLocalMeasureBSAtScale F Φ μ (1 / ((M : ℝ) + 1)) x}
  have hS_sub : {x : X | (x' : ℝ≥0∞) < upperLocalMeasureBS F Φ μ x} ⊆ ⋃ M : ℕ, A M := by
    intro x hx
    rw [mem_ofPred_eq, upperLocalMeasureBS_eq_iSup_nat, lt_iSup_iff] at hx
    obtain ⟨M, hM⟩ := hx; exact mem_iUnion.mpr ⟨M, hM⟩
  have hex_M : ∃ M : ℕ, 0 < μ (A M) := by
    by_contra! hall0
    have h0 : ∀ M : ℕ, μ (A M) = 0 := fun M ↦ nonpos_iff_eq_zero.mp (hall0 M)
    exact hS_pos.ne' (nonpos_iff_eq_zero.mp ((measure_mono hS_sub).trans
      ((measure_iUnion_le A).trans (by simp [h0]))))
  obtain ⟨M, hAM_pos⟩ := hex_M
  let ε : ℝ := 1 / ((M : ℝ) + 1)
  have hε_pos : 0 < ε := one_div_nat_add_pos M 1 zero_lt_one
  have hAM_meas : MeasurableSet (A M) :=
    (measurable_upperLocalMeasureBSAtScale F Φ μ ε) measurableSet_Ioi
  have hAM_top : μ (A M) ≠ ⊤ :=
    ((measure_mono (subset_univ _)).trans_eq measure_univ |>.trans_lt ENNReal.one_lt_top).ne
  let δ : ℝ := (μ (A M)).toReal / 2
  have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos (ENNReal.toReal_pos hAM_pos.ne' hAM_top), by
    have hle1 : (μ (A M)).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using (measure_mono (subset_univ (A M))).trans_eq measure_univ)
    dsimp only [δ]; linarith⟩
  have hpre_top : katokBSPackingPremeasure F Φ μ (b : ℝ) (ε / 10) δ = ⊤ := by
    rw [katokBSPackingPremeasure_def, eq_top_iff]
    refine le_iInf₂ fun U hU ↦ ?_
    let V : Set X := ⋃ i, U i
    have hAV_ge : ENNReal.ofReal δ ≤ μ (A M ∩ V) := by
      have hsub : V ⊆ (A M ∩ V) ∪ (A M)ᶜ := fun x hxV ↦ by
        by_cases hxA : x ∈ A M
        · exact Or.inl ⟨hxA, hxV⟩
        · exact Or.inr hxA
      have h2δ : ENNReal.ofReal (2 * δ) = μ (A M) := by
        rw [show 2 * δ = (μ (A M)).toReal by dsimp only [δ]; ring, ENNReal.ofReal_toReal hAM_top]
      have hadd_1 : 1 + ENNReal.ofReal δ = ENNReal.ofReal (1 - δ) + μ (A M) := by
        rw [← h2δ, ← ENNReal.ofReal_add (by linarith [hδ.2]) (by linarith [hδ.1]),
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hδ.1.le]
        congr 1; ring
      have hcompl : μ (A M)ᶜ + μ (A M) = 1 := by
        rw [measure_compl hAM_meas hAM_top, measure_univ,
          tsub_add_cancel_of_le ((measure_mono (subset_univ _)).trans_eq measure_univ)]
      have hle := calc 1 + ENNReal.ofReal δ
          = ENNReal.ofReal (1 - δ) + μ (A M) := hadd_1
        _ ≤ μ V + μ (A M) := add_le_add hU le_rfl
        _ ≤ (μ (A M ∩ V) + μ (A M)ᶜ) + μ (A M) :=
            add_le_add ((measure_mono hsub).trans (measure_union_le _ _)) le_rfl
        _ = μ (A M ∩ V) + 1 := by rw [add_assoc, hcompl]
      rw [add_comm (μ (A M ∩ V)) 1] at hle
      exact (ENNReal.add_le_add_iff_left one_ne_top).mp hle
    have hAV_pos : 0 < μ (A M ∩ V) := (ENNReal.ofReal_pos.mpr hδ.1).trans_le hAV_ge
    have hex_i : ∃ i : ℕ, 0 < μ (A M ∩ U i) := by
      by_contra! hall0
      have hi0 : ∀ i : ℕ, μ (A M ∩ U i) = 0 := fun i ↦ nonpos_iff_eq_zero.mp (hall0 i)
      have heq : A M ∩ V = ⋃ i : ℕ, (A M ∩ U i) := by dsimp only [V]; rw [inter_iUnion]
      exact hAV_pos.ne' (nonpos_iff_eq_zero.mp
        (heq ▸ (measure_iUnion_le _).trans (by simp [hi0])))
    obtain ⟨i, hi_pos⟩ := hex_i
    have hfreq : ∀ x ∈ A M ∩ U i, ∃ᶠ n : ℕ in atTop,
        μ (actionBowenBall (F n : Set G) x ε) <
          ENNReal.ofReal (Real.exp (-((b : ℝ) + δ_pot) * orbitPotentialSum (F n) Φ x)) :=
      fun x hx ↦ by
        have hlt_lim : ENNReal.ofReal ((b : ℝ) + δ_pot) <
            limsup (fun n ↦ localMeasureBSRatio F Φ μ ε n x) atTop := by
          rw [← upperLocalMeasureBSAtScale_def]
          have h1 : ENNReal.ofReal ((b : ℝ) + δ_pot) < (x' : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_coe_nnreal]
            exact (ENNReal.ofReal_lt_ofReal_iff hb'_pos).mpr (by dsimp only [δ_pot]; linarith)
          exact h1.trans hx.1
        have hfr := Filter.frequently_lt_of_lt_limsup (h := hlt_lim)
        refine (hfr.and_eventually (eventually_nonempty_of_div_log_tendsto hgrow)).mono
          fun n ⟨hn_rat, hn_ne⟩ ↦ ?_
        by_contra! hge
        exact not_lt_of_ge (localMeasureBSRatio_le_ofReal_of_le_measure F Φ μ (by positivity)
          (orbitPotentialSum_pos hn_ne hΦ x) hge) hn_rat
    have hmeas_top := altBSPackingMeasure_eq_top_of_frequently_ball_lt hgrow hΦ μ hi_pos
      hδ_pot hε_pos hfreq
    have hUi_top : altBSPackingMeasure F Φ (U i) (b : ℝ) (ε / 10) = ⊤ := eq_top_iff.mpr <|
      hmeas_top ▸ altBSPackingMeasure_mono_subset F Φ inter_subset_right (b : ℝ) (ε / 10)
    exact eq_top_iff.mp <| eq_top_iff.mpr (hUi_top ▸ le_tsum (f := fun j ↦
      altBSPackingMeasure F Φ (U j) (b : ℝ) (ε / 10)) i)
  have hb_le_thr : (b : ℝ≥0∞) ≤ katokBSPackingThreshold F Φ μ (ε / 10) δ := by
    rw [katokBSPackingThreshold_def]
    refine le_iInf₂ fun t ht ↦ ?_
    have hbt : b < t := by
      by_contra! htb
      have hle := katokBSPackingPremeasure_antitone_s F (fun x ↦ (hΦ x).le) μ (ε / 10) δ
        (NNReal.coe_le_coe.mpr htb)
      dsimp only at hle
      rw [ht, hpre_top] at hle
      exact top_ne_zero (nonpos_iff_eq_zero.mp hle)
    exact ENNReal.coe_le_coe.mpr hbt.le
  refine hb_le_thr.trans ?_
  calc katokBSPackingThreshold F Φ μ (ε / 10) δ
      ≤ katokBSPackingScaleDim F Φ μ (ε / 10) := by
        rw [katokBSPackingScaleDim_def]
        exact le_iSup₂ (f := fun d (_ : d ∈ Set.Ioo 0 1) ↦
          katokBSPackingThreshold F Φ μ (ε / 10) d) δ hδ
    _ ≤ katokBSPackingDim F Φ μ := by
        rw [katokBSPackingDim_def]
        exact le_iSup₂ (f := fun e (_ : 0 < e) ↦ katokBSPackingScaleDim F Φ μ e)
          (ε / 10) (by positivity)

/-- Measure BS packing dimension bounds upper measure-theoretic BS dimension from above
(`Proposition \ref{prop 2.13}`) under superlogarithmic growth `|F n| / log n → ∞`. -/
theorem upperMeasureBSDim_le_measureBSPackingDim {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {F : ℕ → Finset G}
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) (μ : Measure X) [IsProbabilityMeasure μ] :
    upperMeasureBSDim F Φ μ ≤ measureBSPackingDim F Φ μ :=
  (upperMeasureBSDim_le_katokBSPackingDim hgrow hΦ μ).trans
    (measureBSPackingDim_eq_katokBSPackingDim F
      (tendsto_card_nat_of_div_log_tendsto hgrow) hΦ μ).symm.le

/-- For any Borel measure `μ` concentrated on `H` (`μ H = 1`), `measureBSPackingDim F Φ μ`
does not exceed `bsPackingDim F Φ H`. -/
theorem measureBSPackingDim_le_bsPackingDim_of_measure_eq_one {G X : Type*} [Monoid G]
    [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    {H : Set X} (μ : Measure X) (hμH : μ H = 1) :
    measureBSPackingDim F Φ μ ≤ bsPackingDim F Φ H := by
  rw [measureBSPackingDim_def, bsPackingDim_eq_altBSPackingDim F hΦ H, altBSPackingDim_def]
  refine iSup₂_mono fun ε _ ↦ ?_
  rw [measureBSPackingScaleDim_def]
  refine iSup₂_le fun δ hδ ↦ ?_
  have hδ_le : ENNReal.ofReal (1 - δ) ≤ μ H := by
    rw [hμH, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hδ.1])
  exact iInf₂_le H hδ_le

/-- For any Borel measure `μ` concentrated on `H` (`μ H = 1`), `katokBSPackingDim F Φ μ` does
not exceed `bsPackingDim F Φ H`. -/
theorem katokBSPackingDim_le_bsPackingDim_of_measure_eq_one {G X : Type*} [Monoid G]
    [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    {H : Set X} (μ : Measure X) (hμH : μ H = 1) :
    katokBSPackingDim F Φ μ ≤ bsPackingDim F Φ H := by
  have hkatok_le : katokBSPackingDim F Φ μ ≤ measureBSPackingDim F Φ μ := by
    rw [katokBSPackingDim_def, measureBSPackingDim_def]
    exact iSup₂_mono fun ε _ ↦ katokBSPackingScaleDim_le_measureBSPackingScaleDim F Φ μ ε
  exact hkatok_le.trans (measureBSPackingDim_le_bsPackingDim_of_measure_eq_one F hΦ μ hμH)

/-- For any Borel probability measure `μ` concentrated on `H` (`μ H = 1`), under superlogarithmic
growth `|F n| / log n → ∞`, `upperMeasureBSDim F Φ μ ≤ bsPackingDim F Φ H`. -/
theorem upperMeasureBSDim_le_bsPackingDim_of_measure_eq_one {G X : Type*} [Monoid G]
    [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {F : ℕ → Finset G}
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) {H : Set X} (μ : Measure X) [IsProbabilityMeasure μ]
    (hμH : μ H = 1) :
    upperMeasureBSDim F Φ μ ≤ bsPackingDim F Φ H :=
  (upperMeasureBSDim_le_katokBSPackingDim hgrow hΦ μ).trans
    (katokBSPackingDim_le_bsPackingDim_of_measure_eq_one F hΦ μ hμH)

end Prop213AndUpperBounds

section InverseVariationalPrinciplePacking

/-- Characterization of `measureBSPackingDim` via supremum-evaluated `bsPackingScaleDim`. -/
theorem measureBSPackingDim_eq_iSup_bsPackingScaleDim {G X : Type*} [Monoid G]
    [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    (μ : Measure X) :
    measureBSPackingDim F Φ μ =
      ⨆ (ε : ℝ) (_ : 0 < ε), ⨆ (δ : ℝ) (_ : δ ∈ Set.Ioo 0 1),
        ⨅ (H : Set X) (_ : ENNReal.ofReal (1 - δ) ≤ μ H), bsPackingScaleDim F Φ H ε := by
  refine le_antisymm ?_ ?_
  · rcases isEmpty_or_nonempty X with _ | _
    · rw [measureBSPackingDim_def]
      refine iSup₂_le fun ε hε ↦ (le_iSup₂ (f := fun e (_ : 0 < e) ↦
        ⨆ (δ : ℝ) (_ : δ ∈ Set.Ioo 0 1),
          ⨅ (H : Set X) (_ : ENNReal.ofReal (1 - δ) ≤ μ H), bsPackingScaleDim F Φ H e)
        ε hε).trans' ?_
      rw [measureBSPackingScaleDim_def]
      refine iSup₂_mono fun δ _ ↦ iInf₂_mono fun H _ ↦ ?_
      obtain rfl := Set.eq_empty_of_isEmpty H
      rw [altBSPackingScaleDim_empty]; exact zero_le
    have hmin : 0 < minPotential Φ := minPotential_pos hΦ
    rw [measureBSPackingDim_def]
    refine iSup₂_le fun ε₀ hε₀ ↦ ?_
    have h_mul : ∀ r : ℝ, r < 1 → 0 < r →
        ENNReal.ofReal r * measureBSPackingScaleDim F Φ μ ε₀ ≤
          ⨆ (ε : ℝ) (_ : 0 < ε), ⨆ (δ : ℝ) (_ : δ ∈ Set.Ioo 0 1),
            ⨅ (H : Set X) (_ : ENNReal.ofReal (1 - δ) ≤ μ H), bsPackingScaleDim F Φ H ε := by
      intro r hr1 _
      obtain ⟨η, hη, hη_uc⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_potOsc_zero Φ)
        ((1 - r) * minPotential Φ) (mul_pos (sub_pos.mpr hr1) hmin)
      let ε : ℝ := min (η / 2) (ε₀ / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hη) (half_pos hε₀)
      have hε_lt_η : ε < η := (min_le_left _ _).trans_lt (half_lt_self hη)
      have hε_lt_ε₀ : ε < ε₀ := (min_le_right _ _).trans_lt (half_lt_self hε₀)
      have hosc_lt : potOsc Φ ε < (1 - r) * minPotential Φ := by
        have h1 := hη_uc hε_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt_η)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (potOsc_nonneg Φ ε)] at h1
      have hosc_le : potOsc Φ ε ≤ minPotential Φ :=
        (hosc_lt.trans_le (mul_le_of_le_one_left hmin.le (by linarith))).le
      have hr_le : r ≤ 1 - potOsc Φ ε / minPotential Φ := by
        have hdiv : potOsc Φ ε / minPotential Φ ≤ 1 - r := (div_le_iff₀ hmin).mpr hosc_lt.le
        linarith
      rw [measureBSPackingScaleDim_def, ENNReal.mul_iSup]; refine iSup_le fun δ ↦ ?_
      rw [ENNReal.mul_iSup]; refine iSup_le fun hδ ↦ ?_
      have hinf : ENNReal.ofReal r *
          (⨅ (H : Set X) (_ : ENNReal.ofReal (1 - δ) ≤ μ H), altBSPackingScaleDim F Φ H ε₀) ≤
          ⨅ (H : Set X) (_ : ENNReal.ofReal (1 - δ) ≤ μ H), bsPackingScaleDim F Φ H ε := by
        refine le_iInf₂ fun H hH ↦ ?_
        calc ENNReal.ofReal r *
              (⨅ (H' : Set X) (_ : ENNReal.ofReal (1 - δ) ≤ μ H'),
                altBSPackingScaleDim F Φ H' ε₀)
            ≤ ENNReal.ofReal r * altBSPackingScaleDim F Φ H ε₀ := by gcongr; exact iInf₂_le H hH
          _ ≤ ENNReal.ofReal (1 - potOsc Φ ε / minPotential Φ) *
                altBSPackingScaleDim F Φ H ε := by
              gcongr; exact altBSPackingScaleDim_antitone_radius F Φ H hε_lt_ε₀.le
          _ ≤ bsPackingScaleDim F Φ H ε :=
              mul_altBSPackingScaleDim_le_bsPackingScaleDim F hΦ H hε_pos hosc_le
      exact hinf.trans <| (le_iSup₂ (f := fun d (_ : d ∈ Set.Ioo 0 1) ↦
        ⨅ (H : Set X) (_ : ENNReal.ofReal (1 - d) ≤ μ H), bsPackingScaleDim F Φ H ε) δ hδ).trans
        (le_iSup₂ (f := fun e (_ : 0 < e) ↦ ⨆ (d : ℝ) (_ : d ∈ Set.Ioo 0 1),
          ⨅ (H : Set X) (_ : ENNReal.ofReal (1 - d) ≤ μ H), bsPackingScaleDim F Φ H e)
          ε hε_pos)
    rcases eq_or_ne (measureBSPackingScaleDim F Φ μ ε₀) ⊤ with htop | hfin
    · have hhalf := h_mul (1 / 2) (by norm_num) (by norm_num)
      rw [htop, ENNReal.mul_top (by simp)] at hhalf; exact htop ▸ hhalf
    · have htend_mul : Tendsto (fun k : ℕ ↦
          ENNReal.ofReal (1 - 1 / ((k : ℝ) + 2)) * measureBSPackingScaleDim F Φ μ ε₀)
          atTop (𝓝 (1 * measureBSPackingScaleDim F Φ μ ε₀)) :=
        ENNReal.Tendsto.mul_const tendsto_ofReal_one_sub_one_div_add_two (Or.inr hfin)
      rw [one_mul] at htend_mul
      exact le_of_tendsto htend_mul (Eventually.of_forall fun k ↦
        h_mul (1 - 1 / ((k : ℝ) + 2))
          (by linarith [one_div_nat_add_pos k 2 zero_lt_two])
          (by have hle : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 :=
                one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
              linarith))
  · rw [measureBSPackingDim_def]
    refine iSup₂_mono fun ε hε ↦ ?_
    rw [measureBSPackingScaleDim_def]
    exact iSup₂_mono fun _ _ ↦ iInf₂_mono fun H _ ↦
      bsPackingScaleDim_le_altBSPackingScaleDim F Φ H hε.le

/-- Scale-level inverse variational principle for BS packing dimension
(`Theorem \ref{inverse-packing}`, fourth equality):
`sup_{ε > 0} inf_{μ H = 1} bsPackingScaleDim F Φ H ε = measureBSPackingDim F Φ μ`. -/
theorem iSup_iInf_bsPackingScaleDim_eq_measureBSPackingDim {G X : Type*} [Monoid G]
    [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    (⨆ (ε : ℝ) (_ : 0 < ε), ⨅ (H : Set X) (_ : μ H = 1), bsPackingScaleDim F Φ H ε) =
      measureBSPackingDim F Φ μ := by
  refine le_antisymm ?_ ?_
  · by_cases htop : measureBSPackingDim F Φ μ = ⊤
    · exact htop ▸ le_top
    let S : ℝ≥0∞ := measureBSPackingDim F Φ μ
    have h_eta : ∀ η : ℝ, 0 < η →
        (⨆ (ε : ℝ) (_ : 0 < ε), ⨅ (H : Set X) (_ : μ H = 1), bsPackingScaleDim F Φ H ε) ≤
          S + ENNReal.ofReal η := by
      intro η hη; refine iSup₂_le fun ε hε ↦ ?_
      have hex_H : ∀ k : ℕ, ∃ H : Set X,
          ENNReal.ofReal (1 - 1 / ((k : ℝ) + 2)) ≤ μ H ∧
          bsPackingScaleDim F Φ H ε < S + ENNReal.ofReal η := by
        intro k
        let δk : ℝ := 1 / ((k : ℝ) + 2)
        have hδk : δk ∈ Set.Ioo (0 : ℝ) 1 := ⟨one_div_nat_add_pos k 2 zero_lt_two, by
          have hle : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
          dsimp only [δk]; linarith⟩
        have hinf_lt : (⨅ (H : Set X) (_ : ENNReal.ofReal (1 - δk) ≤ μ H),
            altBSPackingScaleDim F Φ H ε) < S + ENNReal.ofReal η := by
          have h1 : (⨅ (H : Set X) (_ : ENNReal.ofReal (1 - δk) ≤ μ H),
              altBSPackingScaleDim F Φ H ε) ≤ measureBSPackingScaleDim F Φ μ ε := by
            rw [measureBSPackingScaleDim_def]
            exact le_iSup₂ (f := fun d (_ : d ∈ Set.Ioo 0 1) ↦
              ⨅ (H : Set X) (_ : ENNReal.ofReal (1 - d) ≤ μ H),
                altBSPackingScaleDim F Φ H ε) δk hδk
          have h2 : measureBSPackingScaleDim F Φ μ ε ≤ S := by
            dsimp only [S]; rw [measureBSPackingDim_def]
            exact le_iSup₂ (f := fun e (_ : 0 < e) ↦ measureBSPackingScaleDim F Φ μ e) ε hε
          exact (h1.trans h2).trans_lt
            (ENNReal.lt_add_right htop (ENNReal.ofReal_pos.mpr hη).ne')
        simp only [iInf_lt_iff] at hinf_lt
        obtain ⟨H, hH_meas, hH_dim⟩ := hinf_lt
        exact ⟨H, hH_meas, (bsPackingScaleDim_le_altBSPackingScaleDim F Φ H hε.le).trans_lt hH_dim⟩
      choose H hH_meas hH_dim using hex_H
      let U : Set X := ⋃ k : ℕ, H k
      have hU_prob : μ U = 1 := measure_iUnion_eq_one_of_one_sub μ H hH_meas
      have hU_dim : bsPackingScaleDim F Φ U ε ≤ S + ENNReal.ofReal η := by
        dsimp only [U]
        rw [bsPackingScaleDim_iUnion_eq_iSup F (fun x ↦ (hΦ x).le) H hε.le]
        exact iSup_le fun k ↦ (hH_dim k).le
      exact (iInf₂_le U hU_prob).trans hU_dim
    exact ge_of_tendsto'
      (b := ⨆ (ε : ℝ) (_ : 0 < ε), ⨅ (H : Set X) (_ : μ H = 1), bsPackingScaleDim F Φ H ε)
      (tendsto_add_ofReal_one_div_add_one S) fun m : ℕ ↦
      h_eta (1 / ((m : ℝ) + 1)) (one_div_nat_add_pos m 1 zero_lt_one)
  · rw [measureBSPackingDim_eq_iSup_bsPackingScaleDim F hΦ μ]
    refine iSup₂_mono fun ε _ ↦ iSup₂_le fun δ hδ ↦ le_iInf₂ fun H hH ↦ ?_
    have hδ_le : ENNReal.ofReal (1 - δ) ≤ μ H := by
      rw [hH, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hδ.1])
    exact iInf₂_le H hδ_le

/-- Scale limit `lim_{ε → 0⁺} inf_{μ H = 1} bsPackingScaleDim F Φ H ε = measureBSPackingDim F Φ μ`.
-/
theorem tendsto_iInf_bsPackingScaleDim {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    Tendsto (fun ε : ℝ ↦ ⨅ (H : Set X) (_ : μ H = 1), bsPackingScaleDim F Φ H ε) (𝓝[>] 0)
      (𝓝 (measureBSPackingDim F Φ μ)) := by
  rw [← iSup_iInf_bsPackingScaleDim_eq_measureBSPackingDim F hΦ μ]
  refine tendsto_nhdsWithin_Ioi_of_antitoneOn fun ε₁ hε₁ ε₂ hε₂ hε ↦ ?_
  exact iInf₂_mono fun H _ ↦
    bsPackingScaleDim_antitoneOn_radius F Φ H (le_of_lt hε₁) (le_of_lt hε₂) hε

/-- Inverse variational principle for BS packing dimension (`Theorem \ref{inverse-packing}`,
third equality): `measureBSPackingDim F Φ μ = inf_{μ H = 1} bsPackingDim F Φ H`. -/
theorem measureBSPackingDim_eq_iInf_bsPackingDim {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    measureBSPackingDim F Φ μ = ⨅ (H : Set X) (_ : μ H = 1), bsPackingDim F Φ H := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun H hH ↦ ?_
    rw [measureBSPackingDim_eq_iSup_bsPackingScaleDim F hΦ μ]
    refine iSup₂_le fun ε hε ↦ iSup₂_le fun δ hδ ↦ ?_
    have hδ_le : ENNReal.ofReal (1 - δ) ≤ μ H := by
      rw [hH, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hδ.1])
    calc (⨅ (H' : Set X) (_ : ENNReal.ofReal (1 - δ) ≤ μ H'), bsPackingScaleDim F Φ H' ε)
        ≤ bsPackingScaleDim F Φ H ε := iInf₂_le H hδ_le
      _ ≤ bsPackingDim F Φ H := by
          rw [bsPackingDim_def]
          exact le_iSup₂ (f := fun e (_ : 0 < e) ↦ bsPackingScaleDim F Φ H e) ε hε
  · by_cases htop : measureBSPackingDim F Φ μ = ⊤
    · exact htop ▸ le_top
    let S : ℝ≥0∞ := measureBSPackingDim F Φ μ
    have h_eta : ∀ η : ℝ, 0 < η →
        (⨅ (H : Set X) (_ : μ H = 1), bsPackingDim F Φ H) ≤ S + ENNReal.ofReal η := by
      intro η hη
      have hex_G : ∀ j : ℕ, ∃ G_j : Set X,
          MeasurableSet G_j ∧ μ G_j = 1 ∧
          bsPackingScaleDim F Φ G_j (1 / ((j : ℝ) + 1)) ≤ S + ENNReal.ofReal η := by
        intro j
        let εj : ℝ := 1 / ((j : ℝ) + 1)
        have hεj : 0 < εj := one_div_nat_add_pos j 1 zero_lt_one
        have hinf_lt : (⨅ (H : Set X) (_ : μ H = 1), bsPackingScaleDim F Φ H εj) <
            S + ENNReal.ofReal η := by
          have hle : (⨅ (H : Set X) (_ : μ H = 1), bsPackingScaleDim F Φ H εj) ≤ S := by
            dsimp only [S]
            rw [← iSup_iInf_bsPackingScaleDim_eq_measureBSPackingDim F hΦ μ]
            exact le_iSup₂ (f := fun e (_ : 0 < e) ↦
              ⨅ (H : Set X) (_ : μ H = 1), bsPackingScaleDim F Φ H e) εj hεj
          exact hle.trans_lt (ENNReal.lt_add_right htop (ENNReal.ofReal_pos.mpr hη).ne')
        simp only [iInf_lt_iff] at hinf_lt
        obtain ⟨Hj, hHj_prob, hHj_dim⟩ := hinf_lt
        obtain ⟨Gj, hHj_sub, hGj_meas, hGj_dim⟩ :=
          exists_measurableSet_superset_bsPackingScaleDim_eq F (fun x ↦ (hΦ x).le) Hj hεj.le
        have hGj_prob : μ Gj = 1 :=
          le_antisymm ((measure_mono (subset_univ _)).trans_eq measure_univ)
            (hHj_prob ▸ measure_mono hHj_sub)
        exact ⟨Gj, hGj_meas, hGj_prob, (hGj_dim ▸ hHj_dim).le⟩
      choose G_j hG_meas hG_prob hG_dim using hex_G
      let G : Set X := ⋂ j : ℕ, G_j j
      have hG_inter_prob : μ G = 1 := measure_iInter_eq_one μ hG_meas hG_prob
      have hG_bsDim : bsPackingDim F Φ G ≤ S + ENNReal.ofReal η := by
        rw [bsPackingDim_def]; refine iSup₂_le fun ε hε ↦ ?_
        obtain ⟨j, hle⟩ := exists_nat_one_div_add_one_le hε
        calc bsPackingScaleDim F Φ G ε
            ≤ bsPackingScaleDim F Φ G (1 / ((j : ℝ) + 1)) :=
              bsPackingScaleDim_antitoneOn_radius F Φ G
                (one_div_nat_add_pos j 1 zero_lt_one).le hε.le hle
          _ ≤ bsPackingScaleDim F Φ (G_j j) (1 / ((j : ℝ) + 1)) :=
              bsPackingScaleDim_mono F Φ (iInter_subset _ j) _
          _ ≤ S + ENNReal.ofReal η := hG_dim j
      exact (iInf₂_le G hG_inter_prob).trans hG_bsDim
    exact ge_of_tendsto' (b := ⨅ (H : Set X) (_ : μ H = 1), bsPackingDim F Φ H)
      (tendsto_add_ofReal_one_div_add_one S) fun m : ℕ ↦
      h_eta (1 / ((m : ℝ) + 1)) (one_div_nat_add_pos m 1 zero_lt_one)

/-- Complete inverse variational principle for BS packing dimension
(`Theorem \ref{inverse-packing}`, `= \ref{m4}`). -/
theorem inverse_variational_principle_bsPackingDim {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (F : ℕ → Finset G)
    (hcard : Tendsto (fun n ↦ (F n).card) atTop atTop) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    measureBSPackingDim F Φ μ = katokBSPackingDim F Φ μ ∧
      measureBSPackingDim F Φ μ = ⨅ (H : Set X) (_ : μ H = 1), bsPackingDim F Φ H ∧
      measureBSPackingDim F Φ μ =
        ⨆ (ε : ℝ) (_ : 0 < ε), ⨅ (H : Set X) (_ : μ H = 1), bsPackingScaleDim F Φ H ε :=
  ⟨measureBSPackingDim_eq_katokBSPackingDim F hcard hΦ μ,
    measureBSPackingDim_eq_iInf_bsPackingDim F hΦ μ,
    (iSup_iInf_bsPackingScaleDim_eq_measureBSPackingDim F hΦ μ).symm⟩

end InverseVariationalPrinciplePacking

end Papers.arxiv_2507_00703
