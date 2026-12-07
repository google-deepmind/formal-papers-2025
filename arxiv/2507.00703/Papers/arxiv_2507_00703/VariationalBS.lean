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
public import Papers.arxiv_2507_00703.WeightedDim

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Billingsley-Type Bounds and Variational Principles for BS Dimension

Establishes the Billingsley-type upper and lower local dimension bounds for BS dimension, the
variational principle equating BS dimension on compact subsets to the suprema of lower
measure-theoretic BS dimension, measure BS dimension, and Katok BS dimension over Borel probability
measures concentrated on the subset, and the specialization to unit potential (Bowen's topological
entropy on subsets). All results are proved under standard Lean axioms.

## Main declarations

- **Billingsley-type theorem for BS dimension (`Theorem \ref{billing-1}`)**:
  `bsDim_le_of_lowerLocalMeasureBS_le`, `le_bsDim_of_le_lowerLocalMeasureBS`,
  `bsDim_eq_of_lowerLocalMeasureBS_eq`.
- **Measure-theoretic upper bounds on full-measure subsets**:
  `measureBSDim_le_bsDim_of_measure_eq_one`, `katokBSDim_le_bsDim_of_measure_eq_one`,
  `lowerMeasureBSDim_le_bsDim_of_measure_eq_one`.
- **Variational principles for BS dimension (`Theorem \ref{thm3.5}`, `Theorem \ref{main thm1}`
  `= \ref{m1}`, and `Φ = 1` specialization)**:
  `bsDim_eq_iSup_lowerMeasureBSDim`, `bsDim_eq_iSup_measureBSDim`, `bsDim_eq_iSup_katokBSDim`,
  `variational_principle_bsDim`, `orbitPotentialSum_one`, `variational_principle_bsDim_one`.

## Source correspondence

Corresponds to Sections 1, 2.3, 3.2, and 3.3 of Zhongxuan Yang, *Variational principles for BS
dimension under amenable group actions* (`1.tex`,
`arXiv:2507.00703v2`):
- `Theorem \ref{thm3.5}`: `bsDim_eq_iSup_lowerMeasureBSDim`
- `Theorem \ref{main thm1}` (`= \ref{m1}`): `variational_principle_bsDim`,
  `bsDim_eq_iSup_measureBSDim`, `bsDim_eq_iSup_katokBSDim`
- `Remark` (`Φ ≡ 1`, Bowen topological entropy): `orbitPotentialSum_one`,
  `variational_principle_bsDim_one`
- `Theorem \ref{billing-1}`: `bsDim_le_of_lowerLocalMeasureBS_le`,
  `le_bsDim_of_le_lowerLocalMeasureBS`, `bsDim_eq_of_lowerLocalMeasureBS_eq`

## Formalization Notes

- `Theorem \ref{billing-1}(1)`, `Theorem \ref{thm3.5}`, and `Theorem \ref{main thm1}` (`= \ref{m1}`)
  require the superlogarithmic growth condition `|F n| / log n → ∞` (already assumed in
  `Proposition \ref{equality-1}` and `Theorem \ref{thm 1.1}`); see
  `README.md#formalization-notes` and `SlowFolnerCounterexamples.lean` for a compact shift
  counterexample with slow Følner growth. `Theorem \ref{billing-1}(2)` holds unconditionally.
- In `bsDim_eq_iSup_lowerMeasureBSDim` and `variational_principle_bsDim`, `H.Nonempty` is omitted
  because in `ℝ≥0∞` both `bsDim F Φ ∅` and the supremum over
  `{μ | IsProbabilityMeasure μ ∧ μ ∅ = 1}` evaluate to `0`, while for nonempty `H` Dirac measures
  concentrated on `H` inhabit the index set.
-/

public section

open Dynamics ENNReal Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2507_00703

section LocalRatioHelpers

private lemma ennreal_le_of_forall_nnreal_lt {a b : ℝ≥0∞}
    (h : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a → (t : ℝ≥0∞) ≤ b) : a ≤ b := by
  by_contra! hgt
  obtain ⟨x, hbx, hxa⟩ := exists_between hgt
  lift x to ℝ≥0 using (hxa.trans_le le_top).ne
  exact not_lt_of_ge (h x hxa) hbx

private lemma const_le_liminf_of_eventually_le {u : ℕ → ℝ≥0∞} {a : ℝ≥0∞}
    (h : ∀ᶠ n : ℕ in atTop, a ≤ u n) : a ≤ liminf u atTop :=
  (Filter.liminf_const (f := (atTop : Filter ℕ)) a).symm.trans_le (Filter.liminf_le_liminf h)

private lemma one_div_nat_add_pos (k : ℕ) (c : ℝ) (hc : 0 < c) : 0 < (1 : ℝ) / ((k : ℝ) + c) :=
  one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hc)

private lemma tendsto_one_div_add_const (c : ℝ) :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + c)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (Filter.tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop)

private lemma tendsto_ofReal_add_one_div_add_one (z : ℝ) :
    Tendsto (fun k : ℕ ↦ ENNReal.ofReal (z + 1 / ((k : ℝ) + 1)))
      atTop (𝓝 (ENNReal.ofReal z)) := by
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto z).comp
    (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_const 1))

private lemma tendsto_ofReal_sub_div_add_two (z : ℝ) :
    Tendsto (fun k : ℕ ↦ ENNReal.ofReal (z - z / ((k : ℝ) + 2)))
      atTop (𝓝 (ENNReal.ofReal z)) := by
  have hdiv : Tendsto (fun k : ℕ ↦ z / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    rw [show (fun k : ℕ ↦ z / ((k : ℝ) + 2)) = fun k : ℕ ↦ z * (1 / ((k : ℝ) + 2)) by
      ext k; ring]
    simpa using tendsto_const_nhds.mul (tendsto_one_div_add_const 2)
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto z).comp
    (by simpa using tendsto_const_nhds.sub hdiv)

private lemma tendsto_card_of_div_log_tendsto {G : Type*} {F : ℕ → Finset G}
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
    calc max b 0 = (max b 0 / Real.log 2) * Real.log 2 :=
          (div_mul_cancel₀ _ hlog2.ne').symm
      _ ≤ (max b 0 / Real.log 2) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_ge (div_nonneg (le_max_right b 0) hlog2.le)
  exact (le_max_left b 0).trans (h2.trans h1)

private lemma eventually_nonempty_of_div_log_tendsto {G : Type*} {F : ℕ → Finset G}
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop) :
    ∀ᶠ n : ℕ in atTop, (F n).Nonempty := by
  filter_upwards [(tendsto_card_of_div_log_tendsto hgrow).eventually_gt_atTop 0] with n hn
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

end LocalRatioHelpers

section BillingsleyBS

private lemma altBSPremeasure_five_mul_le_of_level_sets {G X : Type*} [Monoid G]
    [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (F : ℕ → Finset G) (Φ : C(X, ℝ))
    (μ : Measure X) [IsProbabilityMeasure μ] {H : Set X} {r θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    {N M : ℕ} (hNM : N ≤ M) (A : ℕ → Set X) (hH_cov : H ⊆ ⋃ k : ℕ, A (M + k))
    (hA_mu : ∀ k : ℕ, ∀ x ∈ A (M + k),
      ENNReal.ofReal (Real.exp (-(r + θ) * orbitPotentialSum (F (M + k)) Φ x)) ≤
        μ (actionBowenBall (F (M + k) : Set G) x ε))
    (hdecay_exp : ∀ k : ℕ, (((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2) ≤
      Real.exp (((F (M + k)).card : ℝ) * (θ * minPotential Φ))) :
    altBSPremeasure F Φ H (r + 2 * θ) N (5 * ε) ≤ ENNReal.ofReal (1 / ((M : ℝ) + 1)) := by
  have hex_J : ∀ k : ℕ, ∃ J : Finset (A (M + k)),
      (A (M + k) ⊆ ⋃ j ∈ J, actionBowenBall (F (M + k) : Set G) j.1 (5 * ε)) ∧
      (∑ j ∈ J, ENNReal.ofReal
        (Real.exp (-(r + 2 * θ) * orbitPotentialSum (F (M + k)) Φ j.1))) ≤
        ENNReal.ofReal (1 / ((((M + k : ℕ) : ℝ) + 1) * (((M + k : ℕ) : ℝ) + 2))) := by
    intro k
    let n : ℕ := M + k
    obtain ⟨J, hJ_pair, hJ_cov⟩ :=
      exists_finset_actionBowenBall_five_cover (F n) (fun y : A n ↦ y.1) hε
    refine ⟨J, Subset.trans (fun y hy ↦ mem_iUnion.mpr
      ⟨⟨y, hy⟩, mem_actionBowenBall_self (F n : Set G) y hε⟩) hJ_cov, ?_⟩
    have hdisj : (J : Set (A n)).PairwiseDisjoint
        (fun j : A n ↦ actionBowenBall (F n : Set G) j.1 ε) := by
      intro j₁ hj₁ j₂ hj₂ hne
      rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
      by_contra! hinter
      obtain ⟨z, hz₁, hz₂⟩ := hinter
      exact Set.disjoint_left.mp (hJ_pair hj₁ hj₂ hne) ⟨z, hz₂, hz₁⟩
        ⟨j₂.1, mem_actionBowenBall_self _ j₂.1 hε, mem_actionBowenBall_self _ j₂.1 hε⟩
    have hsum_mu : (∑ j ∈ J, μ (actionBowenBall (F n : Set G) j.1 ε)) ≤ 1 := by
      rw [← measure_biUnion_finset hdisj (fun j _ ↦
        (isOpen_actionBowenBall (F n).finite_toSet j.1 ε).measurableSet)]
      exact (measure_mono (subset_univ _)).trans_eq measure_univ
    have hterm : ∀ j ∈ J, ENNReal.ofReal
        (Real.exp (-(r + 2 * θ) * orbitPotentialSum (F n) Φ j.1)) ≤
        ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          μ (actionBowenBall (F n : Set G) j.1 ε) := by
      intro j _
      have hexp_split : Real.exp (-(r + 2 * θ) * orbitPotentialSum (F n) Φ j.1) =
          Real.exp (-θ * orbitPotentialSum (F n) Φ j.1) *
            Real.exp (-(r + θ) * orbitPotentialSum (F n) Φ j.1) := by
        rw [← Real.exp_add]; congr 1; ring
      have hdecay : Real.exp (-θ * orbitPotentialSum (F n) Φ j.1) ≤
          1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
        have h1 := mul_le_mul_of_nonneg_left
          (card_mul_minPotential_le_orbitPotentialSum (F n) Φ j.1) hθ.le
        have hexp_le : Real.exp (-θ * orbitPotentialSum (F n) Φ j.1) ≤
            Real.exp (-(((F n).card : ℝ) * (θ * minPotential Φ))) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_neg, ← one_div] at hexp_le
        exact hexp_le.trans (one_div_le_one_div_of_le (by positivity) (hdecay_exp k))
      rw [hexp_split, ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hdecay) (hA_mu k j.1 j.2)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hsum_mu zero_le).trans_eq (mul_one _)
  choose J hJ_cov hJ_sum using hex_J
  let e : ∀ k : ℕ, Fin (J k).card ≃ J k := fun k ↦ (Finset.equivFin (J k)).symm
  let u : ℕ → Option (X × ℕ) := fun idx ↦
    if hi : (Nat.pairEquiv.symm idx).2 < (J (Nat.pairEquiv.symm idx).1).card then
      some (((e (Nat.pairEquiv.symm idx).1 ⟨(Nat.pairEquiv.symm idx).2, hi⟩).1 : X),
        M + (Nat.pairEquiv.symm idx).1)
    else none
  have huN : ∀ idx p, u idx = some p → N ≤ p.2 := by
    intro idx p hp; dsimp only [u] at hp; split_ifs at hp with hi; cases hp
    exact hNM.trans (Nat.le_add_right M _)
  have hucov : H ⊆ ⋃ idx, ⋃ p ∈ u idx, actionBowenBall (F p.2 : Set G) p.1 (5 * ε) := by
    intro x hx
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (hH_cov hx)
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hJ_cov k hxk)
    obtain ⟨i, hi_eq⟩ := (e k).surjective ⟨j, hj⟩
    refine mem_iUnion.mpr ⟨Nat.pairEquiv (k, i.1), mem_iUnion₂.mpr ⟨(j.1, M + k), ?_, hxj⟩⟩
    have hval : ((e k ⟨i.1, i.2⟩).1 : A (M + k)) = j := congrArg Subtype.val hi_eq
    dsimp only [u]; rw [Equiv.symm_apply_apply]; simp only [i.2, dite_true, Option.mem_def]
    rw [hval]
  rw [altBSPremeasure_def]
  refine (iInf_le_of_le u (iInf₂_le huN hucov)).trans ?_
  let w : X × ℕ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (Real.exp (-(r + 2 * θ) * orbitPotentialSum (F p.2) Φ p.1))
  let row : ℕ → ℕ → ℝ≥0∞ := fun k i ↦
    if hi : i < (J k).card then w (((e k ⟨i, hi⟩).1 : X), M + k) else 0
  have htsum_eq : (∑' idx : ℕ, match u idx with | none => 0 | some p => w p) =
      ∑' k : ℕ, ∑' i : ℕ, row k i := by
    have h1 : (∑' idx : ℕ, match u idx with | none => 0 | some p => w p) =
        ∑' q : ℕ × ℕ, row q.1 q.2 := by
      refine (Nat.pairEquiv.symm.tsum_eq
        (fun q : ℕ × ℕ ↦ match (if hi : q.2 < (J q.1).card then
          some (((e q.1 ⟨q.2, hi⟩).1 : X), M + q.1) else none) with
          | none => (0 : ℝ≥0∞) | some p => w p)).trans (tsum_congr fun q ↦ ?_)
      dsimp only [row]; split_ifs <;> rfl
    exact h1.trans tsum_prod'
  change (∑' idx : ℕ, match u idx with | none => 0 | some p => w p) ≤ _
  rw [htsum_eq]
  have hrow_sum : ∀ k : ℕ, (∑' i : ℕ, row k i) = ∑ j ∈ J k, w (j.1, M + k) := by
    intro k
    rw [tsum_eq_sum (s := Finset.range (J k).card) (fun i hi ↦ by
      rw [Finset.mem_range, not_lt] at hi
      dsimp only [row]; exact dite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hi)),
      ← Fin.sum_univ_eq_sum_range (row k)]
    exact ((Finset.sum_congr rfl fun i _ ↦ by simp [row, i.2]).trans
      ((e k).sum_comp (fun j : J k ↦ w ((j.1 : X), M + k)))).trans
      (Finset.sum_coe_sort (J k) (fun j ↦ w (j.1, M + k)))
  simp_rw [hrow_sum]
  exact (tsum_le_tsum hJ_sum).trans_eq (tsum_ennreal_tail_one_div_nat_add_mul M)

/-- Upper Billingsley bound for BS dimension: under superlogarithmic growth
`|F n| / log n → ∞` and a positive continuous potential `Φ`, if a Borel probability measure `μ`
satisfies `lowerLocalMeasureBS F Φ μ x ≤ s` for every `x ∈ H`, then `bsDim F Φ H ≤ s`. -/
theorem bsDim_le_of_lowerLocalMeasureBS_le {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {F : ℕ → Finset G}
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) (μ : Measure X) [IsProbabilityMeasure μ]
    {H : Set X} {s : ℝ≥0∞} (hs : ∀ x ∈ H, lowerLocalMeasureBS F Φ μ x ≤ s) :
    bsDim F Φ H ≤ s := by
  rcases eq_or_ne s ⊤ with rfl | hs_top
  · exact le_top
  have hne_X : Nonempty X := by
    by_contra! hemp
    have huniv : (Set.univ : Set X) = ∅ := Set.eq_empty_of_isEmpty _
    exact one_ne_zero (by rw [← measure_univ (μ := μ), huniv, measure_empty] : (1 : ℝ≥0∞) = 0)
  have hmin : 0 < minPotential Φ := minPotential_pos hΦ
  let r : ℝ := s.toReal
  have hr_nonneg : 0 ≤ r := ENNReal.toReal_nonneg
  have hr_eq : ENNReal.ofReal r = s := ENNReal.ofReal_toReal hs_top
  have h_beta : ∀ β : ℝ, 0 < β → bsDim F Φ H ≤ ENNReal.ofReal (r + β) := by
    intro β hβ
    let θ : ℝ := β / 2
    have hθ_pos : 0 < θ := half_pos hβ
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (eventually_nonempty_of_div_log_tendsto hgrow)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (eventually_nat_mul_le_exp_of_div_log_tendsto hgrow (mul_pos hθ_pos hmin))
    let N₀ : ℕ := max N₁ N₂
    let A : ℝ → ℕ → Set X := fun ε n ↦
      {x ∈ H | ENNReal.ofReal (Real.exp (-(r + θ) * orbitPotentialSum (F n) Φ x)) ≤
        μ (actionBowenBall (F n : Set G) x ε)}
    have h_meas_zero : ∀ ε : ℝ, 0 < ε → altBSMeasure F Φ H (r + β) (5 * ε) = 0 := by
      intro ε hε
      rw [altBSMeasure_def, ENNReal.iSup_eq_zero]
      intro N
      have h_tail : ∀ m : ℕ, altBSPremeasure F Φ H (r + β) N (5 * ε) ≤
          ENNReal.ofReal (1 / (((max N N₀ + m : ℕ) : ℝ) + 1)) := by
        intro m
        let M : ℕ := max N N₀ + m
        have hNM : N ≤ M := (le_max_left N N₀).trans (Nat.le_add_right _ m)
        have hN₀M : N₀ ≤ M := (le_max_right N N₀).trans (Nat.le_add_right _ m)
        have hH_cov : H ⊆ ⋃ k : ℕ, A ε (M + k) := by
          intro x hx
          by_contra hnot
          simp only [mem_iUnion, not_exists] at hnot
          have hev : ∀ᶠ n : ℕ in atTop,
              ENNReal.ofReal (r + θ) ≤ localMeasureBSRatio F Φ μ ε n x := by
            filter_upwards [eventually_ge_atTop M] with n hn
            have hx_not : x ∉ A ε n := by simpa [Nat.add_sub_of_le hn] using hnot (n - M)
            dsimp only [A] at hx_not
            simp only [mem_ofPred_eq, hx, true_and, not_le] at hx_not
            exact ofReal_le_localMeasureBSRatio_of_measure_le F Φ μ (by positivity)
              (orbitPotentialSum_pos (hN₁ n ((le_max_left N₁ N₂).trans (hN₀M.trans hn))) hΦ x)
              hx_not.le
          have hle_liminf : ENNReal.ofReal (r + θ) ≤ lowerLocalMeasureBSAtScale F Φ μ ε x := by
            rw [lowerLocalMeasureBSAtScale_def]; exact const_le_liminf_of_eventually_le hev
          have hle_s : lowerLocalMeasureBSAtScale F Φ μ ε x ≤ ENNReal.ofReal r := by
            rw [hr_eq]
            refine (?_ : lowerLocalMeasureBSAtScale F Φ μ ε x ≤
              lowerLocalMeasureBS F Φ μ x).trans (hs x hx)
            rw [lowerLocalMeasureBS_def]
            exact le_iSup₂ (f := fun e (_ : 0 < e) ↦ lowerLocalMeasureBSAtScale F Φ μ e x) ε hε
          exact not_lt_of_ge (hle_liminf.trans hle_s)
            ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
        rw [show r + β = r + 2 * θ by dsimp only [θ]; ring]
        exact altBSPremeasure_five_mul_le_of_level_sets F Φ μ hθ_pos hε hNM (A ε) hH_cov
          (fun _ _ hx ↦ hx.2)
          (fun k ↦ hN₂ (M + k) ((le_max_right N₁ N₂).trans (hN₀M.trans (Nat.le_add_right M k))))
      have htend0 : Tendsto (fun m : ℕ ↦
          ENNReal.ofReal (1 / (((max N N₀ + m : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
        have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (((max N N₀ + m : ℕ) : ℝ) + 1))
            atTop (𝓝 0) := by
          rw [show (fun m : ℕ ↦ (1 : ℝ) / (((max N N₀ + m : ℕ) : ℝ) + 1)) =
            fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + ((max N N₀ : ℝ) + 1)) by ext m; push_cast; ring]
          exact tendsto_one_div_add_const ((max N N₀ : ℝ) + 1)
        simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h0
      exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend0 h_tail)
    rw [bsDim_eq_altBSDim F hΦ H, altBSDim_def]
    refine iSup₂_le fun ε hε ↦ ?_
    let s₀ : ℝ≥0 := ⟨r + β, by positivity⟩
    have hm0 : altBSMeasure F Φ H (s₀ : ℝ) (5 * (ε / 5)) = 0 := h_meas_zero (ε / 5) (by positivity)
    rw [show 5 * (ε / 5) = ε from by ring] at hm0
    rw [altBSScaleDim_def]
    exact (iInf₂_le s₀ hm0).trans_eq ENNReal.ofReal_coe_nnreal.symm
  exact ge_of_tendsto' (b := bsDim F Φ H) (hr_eq ▸ tendsto_ofReal_add_one_div_add_one r)
    fun k : ℕ ↦ h_beta (1 / ((k : ℝ) + 1)) (one_div_nat_add_pos k 1 zero_lt_one)

private lemma measure_le_altBSPremeasure_of_ball_le {G X : Type*} [Monoid G]
    [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [MulAction G X]
    (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) (hmin : 0 < minPotential Φ)
    (μ : Measure X) {S : Set X} {r β rM ε₀ : ℝ} (hrb : 0 < r - β) (hε₀ : 0 < ε₀)
    (h2ε₀ : 2 * ε₀ ≤ rM) (hosc_lt : potOsc Φ ε₀ < (β / 2) * minPotential Φ / (r - β))
    {N₀ : ℕ} (hS : ∀ x ∈ S, ∀ n ≥ N₀, μ (actionBowenBall (F n : Set G) x rM) ≤
      ENNReal.ofReal (Real.exp (-(r - β / 2) * orbitPotentialSum (F n) Φ x))) :
    μ S ≤ altBSPremeasure F Φ S (r - β) N₀ ε₀ := by
  rw [altBSPremeasure_def]
  refine le_iInf₂ fun u huN ↦ le_iInf fun hucov ↦ ?_
  have hterm : ∀ i : ℕ, μ (S ∩ ⋃ p ∈ u i, actionBowenBall (F p.2 : Set G) p.1 ε₀) ≤
      match u i with
      | none => 0
      | some p => ENNReal.ofReal (Real.exp (-(r - β) * orbitPotentialSum (F p.2) Φ p.1)) := by
    intro i; cases hpi : u i with
    | none => simp
    | some p =>
      rw [show (⋃ q ∈ (some p : Option (X × ℕ)), actionBowenBall (F q.2 : Set G) q.1 ε₀) =
          actionBowenBall (F p.2 : Set G) p.1 ε₀ by ext z; simp]
      rcases (S ∩ actionBowenBall (F p.2 : Set G) p.1 ε₀).eq_empty_or_nonempty with
        hemp | ⟨x, hxS, hxB⟩
      · simp [hemp]
      have hpB : p.1 ∈ actionBowenBall (F p.2 : Set G) x ε₀ := fun g hg ↦ by
        rw [dist_comm]; exact mem_actionBowenBall_iff.mp hxB g hg
      have hsub_rM : actionBowenBall (F p.2 : Set G) p.1 ε₀ ⊆
          actionBowenBall (F p.2 : Set G) x rM :=
        (actionBowenBall_subset_of_mem hpB).trans (actionBowenBall_mono (F p.2 : Set G) x h2ε₀)
      have hosc := abs_orbitPotentialSum_sub_le (F p.2) Φ hε₀
        (actionBowenBall_subset_actionBowenClosedBall _ _ _ hpB)
      have hdiv : ((F p.2).card : ℝ) ≤ orbitPotentialSum (F p.2) Φ x / minPotential Φ :=
        (le_div_iff₀ hmin).mpr (card_mul_minPotential_le_orbitPotentialSum (F p.2) Φ x)
      have hcard_osc : ((F p.2).card : ℝ) * potOsc Φ ε₀ ≤
          (potOsc Φ ε₀ / minPotential Φ) * orbitPotentialSum (F p.2) Φ x := by
        have hm := mul_le_mul_of_nonneg_right hdiv (potOsc_nonneg Φ ε₀)
        linarith [show orbitPotentialSum (F p.2) Φ x / minPotential Φ * potOsc Φ ε₀ =
          potOsc Φ ε₀ / minPotential Φ * orbitPotentialSum (F p.2) Φ x from by ring]
      have hpot_y : orbitPotentialSum (F p.2) Φ p.1 ≤
          (1 + potOsc Φ ε₀ / minPotential Φ) * orbitPotentialSum (F p.2) Φ x := by
        linarith [le_abs_self (orbitPotentialSum (F p.2) Φ p.1 - orbitPotentialSum (F p.2) Φ x)]
      have hfactor_le : (r - β) * (1 + potOsc Φ ε₀ / minPotential Φ) ≤ r - β / 2 := by
        have h1 : (r - β) * potOsc Φ ε₀ < (β / 2) * minPotential Φ :=
          (lt_div_iff₀' hrb).mp hosc_lt
        have h2 : (r - β) * (potOsc Φ ε₀ / minPotential Φ) ≤ β / 2 := by
          rw [← mul_div_assoc]; exact (div_le_iff₀ hmin).mpr h1.le
        linarith
      have hexp_le : -(r - β / 2) * orbitPotentialSum (F p.2) Φ x ≤
          -(r - β) * orbitPotentialSum (F p.2) Φ p.1 := by
        have hm1 := mul_le_mul_of_nonneg_left hpot_y hrb.le
        have hm2 := mul_le_mul_of_nonneg_right hfactor_le
          (orbitPotentialSum_nonneg (fun z ↦ (hΦ z).le) (F p.2) x)
        linarith
      exact ((measure_mono inter_subset_right).trans
        ((measure_mono hsub_rM).trans (hS x hxS p.2 (huN i p hpi)))).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp_le))
  have hcov_eq : S = ⋃ i, (S ∩ ⋃ p ∈ u i, actionBowenBall (F p.2 : Set G) p.1 ε₀) := by
    refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun _ ↦ inter_subset_left)
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hucov hx); exact mem_iUnion.mpr ⟨i, hx, hxi⟩
  rw [hcov_eq]; exact (measure_iUnion_le _).trans (tsum_le_tsum hterm)

/-- Lower Billingsley bound for BS dimension: for a sequence of nonempty finite subsets `F`, a
positive continuous potential `Φ`, and a measure `μ` assigning positive outer measure `0 < μ H`
to `H`, if `s ≤ lowerLocalMeasureBS F Φ μ x` for every `x ∈ H`, then `s ≤ bsDim F Φ H`. -/
theorem le_bsDim_of_le_lowerLocalMeasureBS {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {F : ℕ → Finset G} (hF : ∀ n, (F n).Nonempty) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    (μ : Measure X) {H : Set X} (hμH : 0 < μ H) {s : ℝ≥0∞}
    (hs : ∀ x ∈ H, s ≤ lowerLocalMeasureBS F Φ μ x) :
    s ≤ bsDim F Φ H := by
  refine ennreal_le_of_forall_nnreal_lt fun b hb ↦ ?_
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  let r : ℝ := (b : ℝ)
  have hr_pos : 0 < r := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb0)
  have hb_eq : ENNReal.ofReal r = (b : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  have hne_X : Nonempty X := by
    by_contra! hemp
    have : H = ∅ := Set.eq_empty_of_isEmpty H
    rw [this, measure_empty] at hμH; exact lt_irrefl 0 hμH
  have hmin : 0 < minPotential Φ := minPotential_pos hΦ
  have h_beta : ∀ β : ℝ, 0 < β → β < r → ENNReal.ofReal (r - β) ≤ bsDim F Φ H := by
    intro β hβ hβr
    let Hm : ℕ → Set X := fun k ↦
      {x ∈ H | ENNReal.ofReal (r - β / 2) <
        lowerLocalMeasureBSAtScale F Φ μ (1 / ((k : ℝ) + 1)) x}
    have hH_sub : H ⊆ ⋃ k : ℕ, Hm k := by
      intro x hx
      have hlt : ENNReal.ofReal (r - β / 2) < lowerLocalMeasureBS F Φ μ x := by
        refine ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by linarith)).trans_le ?_
        rw [hb_eq]; exact hb.le.trans (hs x hx)
      rw [lowerLocalMeasureBS_eq_iSup_nat, lt_iSup_iff] at hlt
      obtain ⟨k, hk⟩ := hlt; exact mem_iUnion.mpr ⟨k, hx, hk⟩
    have hex_M : ∃ M : ℕ, 0 < μ (Hm M) := by
      by_contra! hall0
      have hm0 : ∀ k : ℕ, μ (Hm k) = 0 := fun k ↦ nonpos_iff_eq_zero.mp (hall0 k)
      exact hμH.ne' (nonpos_iff_eq_zero.mp ((measure_mono hH_sub).trans
        ((measure_iUnion_le Hm).trans (by rw [tsum_congr hm0, tsum_zero]))))
    obtain ⟨M, hM_pos⟩ := hex_M
    let rM : ℝ := 1 / ((M : ℝ) + 1)
    let E : ℕ → Set X := fun N ↦
      {x ∈ Hm M | ∀ n ≥ N, μ (actionBowenBall (F n : Set G) x rM) ≤
        ENNReal.ofReal (Real.exp (-(r - β / 2) * orbitPotentialSum (F n) Φ x))}
    have hHm_sub : Hm M ⊆ ⋃ N : ℕ, E N := by
      intro x hx
      have hlt_liminf : ENNReal.ofReal (r - β / 2) <
          liminf (fun n ↦ localMeasureBSRatio F Φ μ rM n x) atTop := by
        rw [← lowerLocalMeasureBSAtScale_def]; exact hx.2
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hlt_liminf)
      refine mem_iUnion.mpr ⟨N₀, hx, fun n hn ↦ ?_⟩
      by_contra! hgt_m
      exact not_lt_of_ge (localMeasureBSRatio_le_ofReal_of_le_measure F Φ μ (by linarith)
        (orbitPotentialSum_pos (hF n) hΦ x) hgt_m.le) (hN₀ n hn)
    have hex_N₀ : ∃ N₀ : ℕ, 0 < μ (E N₀) := by
      by_contra! hall0
      have hm0 : ∀ N : ℕ, μ (E N) = 0 := fun N ↦ nonpos_iff_eq_zero.mp (hall0 N)
      exact hM_pos.ne' (nonpos_iff_eq_zero.mp ((measure_mono hHm_sub).trans
        ((measure_iUnion_le E).trans (by rw [tsum_congr hm0, tsum_zero]))))
    obtain ⟨N₀, hN₀_pos⟩ := hex_N₀
    have hrb_pos : 0 < r - β := sub_pos.mpr hβr
    obtain ⟨η, hη, hη_uc⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_potOsc_zero Φ)
      ((β / 2) * minPotential Φ / (r - β)) (by positivity)
    let ε₀ : ℝ := min (η / 2) (rM / 2)
    have hε₀_pos : 0 < ε₀ := lt_min (half_pos hη) (half_pos (one_div_nat_add_pos M 1 zero_lt_one))
    have hosc_lt : potOsc Φ ε₀ < (β / 2) * minPotential Φ / (r - β) := by
      have hlt_η : ε₀ < η := (min_le_left _ _).trans_lt (half_lt_self hη)
      have h1 := hη_uc hε₀_pos (by rwa [Real.dist_eq, sub_zero, abs_of_pos hε₀_pos])
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (potOsc_nonneg Φ ε₀)] at h1
    have hpre_pos : μ (E N₀) ≤ altBSPremeasure F Φ (E N₀) (r - β) N₀ ε₀ :=
      measure_le_altBSPremeasure_of_ball_le F hΦ hmin μ hrb_pos hε₀_pos
        (by linarith [min_le_right (η / 2) (rM / 2)]) hosc_lt (fun _ hx ↦ hx.2)
    have hmeas_pos : 0 < altBSMeasure F Φ (E N₀) (r - β) ε₀ := by
      refine hN₀_pos.trans_le (hpre_pos.trans ?_)
      rw [altBSMeasure_def]
      exact le_iSup (fun N : ℕ ↦ altBSPremeasure F Φ (E N₀) (r - β) N ε₀) N₀
    have hscale_ge : ENNReal.ofReal (r - β) ≤ altBSScaleDim F Φ (E N₀) ε₀ := by
      rw [altBSScaleDim_def]; refine le_iInf₂ fun t ht ↦ ?_
      have hgt_t : r - β < (t : ℝ) := by
        by_contra! hle_t
        have hm_le := altBSMeasure_antitone_s F (fun z ↦ (hΦ z).le) (E N₀) ε₀ hle_t
        exact hmeas_pos.ne' (nonpos_iff_eq_zero.mp (hm_le.trans_eq ht))
      rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hgt_t.le
    calc ENNReal.ofReal (r - β)
        ≤ altBSScaleDim F Φ (E N₀) ε₀ := hscale_ge
      _ ≤ altBSDim F Φ (E N₀) := by
          rw [altBSDim_def]
          exact le_iSup₂ (f := fun e (_ : 0 < e) ↦ altBSScaleDim F Φ (E N₀) e) ε₀ hε₀_pos
      _ = bsDim F Φ (E N₀) := (bsDim_eq_altBSDim F hΦ (E N₀)).symm
      _ ≤ bsDim F Φ H := bsDim_mono F Φ (fun _ hx ↦ hx.1.1)
  rw [← hb_eq]
  refine le_of_tendsto' (tendsto_ofReal_sub_div_add_two r) fun k : ℕ ↦ ?_
  have hdiv_pos : 0 < r / ((k : ℝ) + 2) := div_pos hr_pos (by positivity)
  have hdiv_lt : r / ((k : ℝ) + 2) < r := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k, hr_pos]
  exact h_beta (r / ((k : ℝ) + 2)) hdiv_pos hdiv_lt

/-- Exact Billingsley formula for BS dimension on sets of constant lower local measure-theoretic
BS dimension: under superlogarithmic growth `|F n| / log n → ∞`, if a Borel probability measure `μ`
satisfies `0 < μ H` and `lowerLocalMeasureBS F Φ μ x = s` for every `x ∈ H`, then
`bsDim F Φ H = s`. -/
theorem bsDim_eq_of_lowerLocalMeasureBS_eq {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {F : ℕ → Finset G} (hF : ∀ n, (F n).Nonempty)
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) (μ : Measure X) [IsProbabilityMeasure μ]
    {H : Set X} (hμH : 0 < μ H) {s : ℝ≥0∞}
    (hs : ∀ x ∈ H, lowerLocalMeasureBS F Φ μ x = s) :
    bsDim F Φ H = s :=
  le_antisymm
    (bsDim_le_of_lowerLocalMeasureBS_le hgrow hΦ μ fun x hx ↦ (hs x hx).le)
    (le_bsDim_of_le_lowerLocalMeasureBS hF hΦ μ hμH fun x hx ↦ (hs x hx).ge)

end BillingsleyBS

section UpperBoundsOnFullMeasure

variable {G X : Type*} [Monoid G] [PseudoMetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- For any Borel probability measure `μ` concentrated on `H` (`μ H = 1`), the measure BS
dimension of `μ` does not exceed the BS dimension of `H`. -/
theorem measureBSDim_le_bsDim_of_measure_eq_one (F : ℕ → Finset G) {Φ : C(X, ℝ)}
    (hΦ : ∀ x, 0 < Φ x) {H : Set X} (μ : Measure X) [IsProbabilityMeasure μ] (hμH : μ H = 1) :
    measureBSDim F Φ μ ≤ bsDim F Φ H := by
  rw [measureBSDim_eq_iInf_bsDim F hΦ μ]
  exact iInf₂_le H hμH

/-- For any Borel probability measure `μ` concentrated on `H` (`μ H = 1`), the Katok BS
dimension of `μ` does not exceed the BS dimension of `H`. -/
theorem katokBSDim_le_bsDim_of_measure_eq_one (F : ℕ → Finset G) {Φ : C(X, ℝ)}
    (hΦ : ∀ x, 0 < Φ x) {H : Set X} (μ : Measure X) [IsProbabilityMeasure μ] (hμH : μ H = 1) :
    katokBSDim F Φ μ ≤ bsDim F Φ H :=
  (measureBSDim_eq_katokBSDim F hΦ μ).symm.trans_le
    (measureBSDim_le_bsDim_of_measure_eq_one F hΦ μ hμH)

/-- For any Borel probability measure `μ` concentrated on `H` (`μ H = 1`) and sequence `F` of
nonempty finite sets, the lower measure-theoretic BS dimension of `μ` does not exceed the BS
dimension of `H`. -/
theorem lowerMeasureBSDim_le_bsDim_of_measure_eq_one {F : ℕ → Finset G}
    (hF : ∀ n, (F n).Nonempty) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) {H : Set X}
    (μ : Measure X) [IsProbabilityMeasure μ] (hμH : μ H = 1) :
    lowerMeasureBSDim F Φ μ ≤ bsDim F Φ H :=
  (lowerMeasureBSDim_le_measureBSDim hF hΦ μ).trans
    (measureBSDim_le_bsDim_of_measure_eq_one F hΦ μ hμH)

end UpperBoundsOnFullMeasure

section VariationalPrincipleBS

/-- Variational principle relating BS dimension of a compact subset `H` to the supremum of lower
measure-theoretic BS dimensions over Borel probability measures concentrated on `H`, under
superlogarithmic growth `|F n| / log n → ∞`. -/
theorem bsDim_eq_iSup_lowerMeasureBSDim {G X : Type*} [Monoid G] [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {F : ℕ → Finset G} (hF : ∀ n, (F n).Nonempty)
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) {H : Set X} (hH : IsCompact H) :
    bsDim F Φ H =
      ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ H = 1),
        lowerMeasureBSDim F Φ μ := by
  refine le_antisymm ?_ (iSup_le fun μ ↦ iSup_le fun hμ ↦ iSup_le fun hμH ↦
    lowerMeasureBSDim_le_bsDim_of_measure_eq_one hF hΦ μ hμH)
  rw [bsDim_eq_weightedBSDim F hgrow hΦ H]
  refine ennreal_le_of_forall_nnreal_lt fun b hb ↦ ?_
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  let s : ℝ := (b : ℝ)
  have hs_pos : 0 < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb0)
  have hb_eq : ENNReal.ofReal s = (b : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  rw [weightedBSDim_def, lt_iSup_iff] at hb
  obtain ⟨ε, hb⟩ := hb
  rw [lt_iSup_iff] at hb
  obtain ⟨hε, hb⟩ := hb
  have hw_pos : 0 < weightedBSMeasure F Φ H s ε := by
    by_contra! hw0
    have hw_eq : weightedBSMeasure F Φ H (b : ℝ) ε = 0 := nonpos_iff_eq_zero.mp hw0
    have hle : weightedBSScaleDim F Φ H ε ≤ (b : ℝ≥0∞) := by
      rw [weightedBSScaleDim_def]
      exact iInf₂_le b hw_eq
    exact not_lt_of_ge hle hb
  rw [weightedBSMeasure_def, lt_iSup_iff] at hw_pos
  obtain ⟨N, hpos⟩ := hw_pos
  obtain ⟨μ, hμ_prob, hμH, hμ_bound⟩ :=
    exists_probabilityMeasure_actionBowenBall_le_of_weightedBSPremeasure_pos' F Φ hH hs_pos.le
      hε hpos
  have : IsProbabilityMeasure μ := hμ_prob
  let c : ℝ≥0∞ := weightedBSPremeasure F Φ (Set.indicator H 1) s N ε
  have hc_lt_top : c < ⊤ := weightedBSPremeasure_indicator_lt_top_of_isCompact F Φ hH s N hε
  let cr : ℝ := c.toReal
  have hcr_pos : 0 < cr := ENNReal.toReal_pos hpos.ne' hc_lt_top.ne
  have hcr_eq : ENNReal.ofReal cr = c := ENNReal.ofReal_toReal hc_lt_top.ne
  have hne_X : Nonempty X := by
    by_contra! hemp
    have huniv : (Set.univ : Set X) = ∅ := Set.eq_empty_of_isEmpty _
    exact one_ne_zero (by rw [← measure_univ (μ := μ), huniv, measure_empty] : (1 : ℝ≥0∞) = 0)
  have hmin : 0 < minPotential Φ := minPotential_pos hΦ
  have hcard_top : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ)) atTop atTop :=
    tendsto_card_of_div_log_tendsto hgrow
  have h_local : ∀ x : X, ENNReal.ofReal s ≤ lowerLocalMeasureBS F Φ μ x := by
    intro x
    have h_scale_sub : ∀ s' : ℝ, 0 < s' → s' < s →
        ENNReal.ofReal s' ≤ lowerLocalMeasureBSAtScale F Φ μ ε x := by
      intro s' hs'_pos hs'_lt
      have hdiff_pos : 0 < (s - s') * minPotential Φ := mul_pos (sub_pos.mpr hs'_lt) hmin
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        (tendsto_atTop.mp hcard_top (-Real.log cr / ((s - s') * minPotential Φ)))
      have hev : ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal s' ≤ localMeasureBSRatio F Φ μ ε n x := by
        filter_upwards [eventually_ge_atTop (max N N₁)] with n hn
        have hnN : N ≤ n := (le_max_left N N₁).trans hn
        have hnN₁ : N₁ ≤ n := (le_max_right N N₁).trans hn
        have hlog_le : -Real.log cr ≤ (s - s') * orbitPotentialSum (F n) Φ x := by
          have h1 : -Real.log cr ≤ ((F n).card : ℝ) * ((s - s') * minPotential Φ) :=
            (div_le_iff₀ hdiff_pos).mp (hN₁ n hnN₁)
          have h2 : ((F n).card : ℝ) * ((s - s') * minPotential Φ) ≤
              (s - s') * orbitPotentialSum (F n) Φ x := by
            have hm := mul_le_mul_of_nonneg_left
              (card_mul_minPotential_le_orbitPotentialSum (F n) Φ x) (sub_pos.mpr hs'_lt).le
            linarith
          exact h1.trans h2
        have hmu_le : μ (actionBowenBall (F n : Set G) x ε) ≤
            ENNReal.ofReal (Real.exp (-s' * orbitPotentialSum (F n) Φ x)) := by
          refine (hμ_bound x hnN).trans ?_
          change ENNReal.ofReal (Real.exp (-s * orbitPotentialSum (F n) Φ x)) / c ≤ _
          rw [← hcr_eq, ← ENNReal.ofReal_div_of_pos hcr_pos,
            ← Real.exp_log hcr_pos, ← Real.exp_sub]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
        exact ofReal_le_localMeasureBSRatio_of_measure_le F Φ μ hs'_pos.le
          (orbitPotentialSum_pos (hF n) hΦ x) hmu_le
      rw [lowerLocalMeasureBSAtScale_def]
      exact const_le_liminf_of_eventually_le hev
    have h_at_scale : ENNReal.ofReal s ≤ lowerLocalMeasureBSAtScale F Φ μ ε x := by
      refine le_of_tendsto' (tendsto_ofReal_sub_div_add_two s) fun k : ℕ ↦ ?_
      have hdiv_pos : 0 < s / ((k : ℝ) + 2) := div_pos hs_pos (by positivity)
      have hdiv_le : s / ((k : ℝ) + 2) ≤ s / 2 :=
        div_le_div_of_nonneg_left hs_pos.le (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact h_scale_sub (s - s / ((k : ℝ) + 2)) (by linarith) (by linarith)
    refine h_at_scale.trans ?_
    rw [lowerLocalMeasureBS_def]
    exact le_iSup₂ (f := fun e (_ : 0 < e) ↦ lowerLocalMeasureBSAtScale F Φ μ e x) ε hε
  have hs_le_dim : (b : ℝ≥0∞) ≤ lowerMeasureBSDim F Φ μ := by
    rw [← hb_eq, lowerMeasureBSDim_def]
    calc ENNReal.ofReal s = ENNReal.ofReal s * μ Set.univ := by rw [measure_univ, mul_one]
      _ = ∫⁻ _ : X, ENNReal.ofReal s ∂μ := (lintegral_const (ENNReal.ofReal s)).symm
      _ ≤ ∫⁻ x : X, lowerLocalMeasureBS F Φ μ x ∂μ := lintegral_mono h_local
  exact hs_le_dim.trans <|
    le_iSup_of_le μ (le_iSup_of_le hμ_prob (le_iSup_of_le hμH le_rfl))

/-- Variational principle relating BS dimension of a compact subset `H` to the supremum of
measure BS dimensions over Borel probability measures concentrated on `H`, under
superlogarithmic growth `|F n| / log n → ∞`. -/
theorem bsDim_eq_iSup_measureBSDim {G X : Type*} [Monoid G] [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {F : ℕ → Finset G} (hF : ∀ n, (F n).Nonempty)
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) {H : Set X} (hH : IsCompact H) :
    bsDim F Φ H =
      ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ H = 1),
        measureBSDim F Φ μ := by
  refine le_antisymm ?_ (iSup_le fun μ ↦ iSup_le fun _ ↦ iSup_le fun hμH ↦
    measureBSDim_le_bsDim_of_measure_eq_one F hΦ μ hμH)
  rw [bsDim_eq_iSup_lowerMeasureBSDim hF hgrow hΦ hH]
  exact iSup_mono fun μ ↦ iSup_mono fun _ ↦ iSup_mono fun _ ↦
    lowerMeasureBSDim_le_measureBSDim hF hΦ μ

/-- Variational principle relating BS dimension of a compact subset `H` to the supremum of Katok
BS dimensions over Borel probability measures concentrated on `H`, under superlogarithmic growth
`|F n| / log n → ∞`. -/
theorem bsDim_eq_iSup_katokBSDim {G X : Type*} [Monoid G] [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {F : ℕ → Finset G} (hF : ∀ n, (F n).Nonempty)
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) {H : Set X} (hH : IsCompact H) :
    bsDim F Φ H =
      ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ H = 1),
        katokBSDim F Φ μ := by
  rw [bsDim_eq_iSup_measureBSDim hF hgrow hΦ hH]
  exact iSup_congr fun μ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦
    measureBSDim_eq_katokBSDim F hΦ μ

/-- Complete variational principle for BS dimension on a compact subset `H` across lower
measure-theoretic BS dimension, measure BS dimension, and Katok BS dimension under
superlogarithmic growth `|F n| / log n → ∞`. -/
theorem variational_principle_bsDim {G X : Type*} [Monoid G] [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {F : ℕ → Finset G} (hF : ∀ n, (F n).Nonempty)
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) {H : Set X} (hH : IsCompact H) :
    bsDim F Φ H =
      (⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ H = 1),
        lowerMeasureBSDim F Φ μ) ∧
    bsDim F Φ H =
      (⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ H = 1),
        measureBSDim F Φ μ) ∧
    bsDim F Φ H =
      (⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ H = 1),
        katokBSDim F Φ μ) :=
  ⟨bsDim_eq_iSup_lowerMeasureBSDim hF hgrow hΦ hH,
    bsDim_eq_iSup_measureBSDim hF hgrow hΦ hH,
    bsDim_eq_iSup_katokBSDim hF hgrow hΦ hH⟩

/-- For the constant unit potential `1 : C(X, ℝ)`, the orbit potential sum along `F` equals
`(F.card : ℝ)`. -/
theorem orbitPotentialSum_one {G X : Type*} [TopologicalSpace X] [Monoid G] [MulAction G X]
    (F : Finset G) (x : X) :
    orbitPotentialSum F (1 : C(X, ℝ)) x = (F.card : ℝ) := by
  simp

/-- Specialization of the BS dimension variational principle to the unit potential `1 : C(X, ℝ)`
(Bowen's topological entropy on subsets). -/
theorem variational_principle_bsDim_one {G X : Type*} [Monoid G] [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {F : ℕ → Finset G} (hF : ∀ n, (F n).Nonempty)
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop)
    {H : Set X} (hH : IsCompact H) :
    bsDim F (1 : C(X, ℝ)) H =
      (⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ H = 1),
        lowerMeasureBSDim F (1 : C(X, ℝ)) μ) ∧
    bsDim F (1 : C(X, ℝ)) H =
      (⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ H = 1),
        measureBSDim F (1 : C(X, ℝ)) μ) ∧
    bsDim F (1 : C(X, ℝ)) H =
      (⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ H = 1),
        katokBSDim F (1 : C(X, ℝ)) μ) :=
  variational_principle_bsDim hF hgrow (fun _ ↦ zero_lt_one) hH

end VariationalPrincipleBS

end Papers.arxiv_2507_00703
