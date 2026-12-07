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

public import Papers.arxiv_2507_00703.PackingTree
public import Papers.arxiv_2507_00703.ShiftSpace
public import Papers.arxiv_2507_00703.VariationalBS

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.UnitInterval

/-!
# Variational Principle for BS Packing Dimension

Formalizes `Theorem \ref{thm 1.1}` (`= \ref{m3}`) and its unit-potential specialization
(`Remark`, `1.tex:1607-1611`) in Zhongxuan Yang, *Variational principles for BS dimension under
amenable group actions* (`1.tex`, `arXiv:2507.00703v2`) under
standard Lean axioms:
- `bsPackingDim_eq_iSup_upperMeasureBSDim`: BS packing dimension on any nonempty analytic subset
  equals the supremum of upper measure-theoretic BS dimensions over Borel probability measures
  concentrated on `H`;
- `bsPackingDim_eq_iSup_measureBSPackingDim` and `bsPackingDim_eq_iSup_katokBSPackingDim`:
  corresponding variational principles for measure BS packing dimension and Katok BS packing
  dimension;
- `variational_principle_bsPackingDim` and `variational_principle_bsPackingDim_one`: combined
  variational principle and `Φ = 1` specialization;
- `shiftSeq_bool_variational_nonvacuous`: joint intended-domain non-vacuity on
  `(Multiplicative ℤ, ShiftSeq Bool, stdFolner, 1, Set.univ)`, computing
  `bsDim = bsPackingDim = ENNReal.ofReal (Real.log 2) ∈ (0, ⊤)` and verifying unique Bowen roots.

## Source correspondence

- `Theorem \ref{thm 1.1}` (`= \ref{m3}`, `1.tex:158-167, 1410-1603`):
  `bsPackingDim_eq_iSup_upperMeasureBSDim`, `bsPackingDim_eq_iSup_measureBSPackingDim`,
  `bsPackingDim_eq_iSup_katokBSPackingDim`, `variational_principle_bsPackingDim`.
- `Remark` (`Φ = 1`, `1.tex:1607-1611`): `variational_principle_bsPackingDim_one`.

## Formalization Notes

- In `1.tex:163, 1415`, the middle expression writes `dim_μ^{\widetilde{BSP}}(..., Φ, ε)` with a
  stray `, ε`; as in `1.tex:1426`, the variational equality holds for the scale-limit measure BS
  packing dimension `measureBSPackingDim F Φ μ`.
- Notice that `[Group G]` and `IsFolnerSeq F` are not required once the superlogarithmic growth
  condition `|F n| / log n → ∞` holds, so the theorems below hold for any monoid action.
-/

public section

open Dynamics ENNReal Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2507_00703

open scoped NNReal Papers.arxiv_2507_00703

section VariationalPrincipleBSPacking

private lemma ennreal_le_of_forall_nnreal_lt_pv {a b : ℝ≥0∞}
    (h : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a → (t : ℝ≥0∞) ≤ b) : a ≤ b := by
  by_contra! hgt
  obtain ⟨x, hbx, hxa⟩ := exists_between hgt
  lift x to ℝ≥0 using (hxa.trans_le le_top).ne
  exact not_lt_of_ge (h x hxa) hbx

/-- Variational principle equating the BS packing dimension of a nonempty analytic subset `H` to
the supremum of upper measure-theoretic BS dimensions over Borel probability measures concentrated
on `H`, under superlogarithmic growth `|F n| / log n → ∞`. -/
theorem bsPackingDim_eq_iSup_upperMeasureBSDim {G X : Type*} [Monoid G] [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {F : ℕ → Finset G}
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) {H : Set X} (hH_ana : AnalyticSet H)
    (hH_ne : H.Nonempty) :
    bsPackingDim F Φ H =
      ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ H = 1),
        upperMeasureBSDim F Φ μ := by
  refine le_antisymm ?_ (iSup_le fun μ ↦ iSup_le fun _ ↦ iSup_le fun hμH ↦
    upperMeasureBSDim_le_bsPackingDim_of_measure_eq_one hgrow hΦ μ hμH)
  refine ennreal_le_of_forall_nnreal_lt_pv fun b hb ↦ ?_
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  have hb_pos : 0 < (b : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb0)
  have hb_lt : ENNReal.ofReal (b : ℝ) < bsPackingDim F Φ H := by
    rwa [ENNReal.ofReal_coe_nnreal]
  obtain ⟨K, μ, _, hKH, hμ_prob, hμK, hdim⟩ :=
    exists_compact_subset_measure_upperMeasureBSDim_ge hgrow hΦ hH_ana hH_ne hb_pos hb_lt
  have : IsProbabilityMeasure μ := hμ_prob
  have hμH : μ H = 1 :=
    le_antisymm ((measure_mono (subset_univ _)).trans_eq measure_univ)
      (hμK ▸ measure_mono hKH)
  have hb_dim : (b : ℝ≥0∞) ≤ upperMeasureBSDim F Φ μ := by
    rwa [← ENNReal.ofReal_coe_nnreal]
  exact hb_dim.trans (le_iSup_of_le μ (le_iSup_of_le hμ_prob (le_iSup_of_le hμH le_rfl)))

/-- Variational principle equating the BS packing dimension of a nonempty analytic subset `H` to
the supremum of measure BS packing dimensions over Borel probability measures concentrated on `H`,
under superlogarithmic growth `|F n| / log n → ∞`. -/
theorem bsPackingDim_eq_iSup_measureBSPackingDim {G X : Type*} [Monoid G] [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {F : ℕ → Finset G}
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) {H : Set X} (hH_ana : AnalyticSet H)
    (hH_ne : H.Nonempty) :
    bsPackingDim F Φ H =
      ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ H = 1),
        measureBSPackingDim F Φ μ := by
  refine le_antisymm ?_ (iSup_le fun μ ↦ iSup_le fun _ ↦ iSup_le fun hμH ↦
    measureBSPackingDim_le_bsPackingDim_of_measure_eq_one F hΦ μ hμH)
  rw [bsPackingDim_eq_iSup_upperMeasureBSDim hgrow hΦ hH_ana hH_ne]
  exact iSup_mono fun μ ↦ iSup_mono fun _ ↦ iSup_mono fun _ ↦
    upperMeasureBSDim_le_measureBSPackingDim hgrow hΦ μ

/-- Variational principle equating the BS packing dimension of a nonempty analytic subset `H` to
the supremum of Katok BS packing dimensions over Borel probability measures concentrated on `H`,
under superlogarithmic growth `|F n| / log n → ∞`. -/
theorem bsPackingDim_eq_iSup_katokBSPackingDim {G X : Type*} [Monoid G] [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {F : ℕ → Finset G}
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) {H : Set X} (hH_ana : AnalyticSet H)
    (hH_ne : H.Nonempty) :
    bsPackingDim F Φ H =
      ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ H = 1),
        katokBSPackingDim F Φ μ := by
  refine le_antisymm ?_ (iSup_le fun μ ↦ iSup_le fun _ ↦ iSup_le fun hμH ↦
    katokBSPackingDim_le_bsPackingDim_of_measure_eq_one F hΦ μ hμH)
  rw [bsPackingDim_eq_iSup_upperMeasureBSDim hgrow hΦ hH_ana hH_ne]
  exact iSup_mono fun μ ↦ iSup_mono fun _ ↦ iSup_mono fun _ ↦
    upperMeasureBSDim_le_katokBSPackingDim hgrow hΦ μ

/-- Complete variational principle for BS packing dimension on a nonempty analytic subset `H`
across upper measure-theoretic BS dimension, measure BS packing dimension, and Katok BS packing
dimension (`Theorem \ref{thm 1.1}`, `= \ref{m3}`). -/
theorem variational_principle_bsPackingDim {G X : Type*} [Monoid G] [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {F : ℕ → Finset G}
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) {H : Set X} (hH_ana : AnalyticSet H)
    (hH_ne : H.Nonempty) :
    bsPackingDim F Φ H =
      (⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ H = 1),
        upperMeasureBSDim F Φ μ) ∧
    bsPackingDim F Φ H =
      (⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ H = 1),
        measureBSPackingDim F Φ μ) ∧
    bsPackingDim F Φ H =
      (⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ H = 1),
        katokBSPackingDim F Φ μ) :=
  ⟨bsPackingDim_eq_iSup_upperMeasureBSDim hgrow hΦ hH_ana hH_ne,
    bsPackingDim_eq_iSup_measureBSPackingDim hgrow hΦ hH_ana hH_ne,
    bsPackingDim_eq_iSup_katokBSPackingDim hgrow hΦ hH_ana hH_ne⟩

/-- Specialization of the BS packing dimension variational principle to the unit potential
`1 : C(X, ℝ)` (packing topological entropy on subsets, `Remark` `1.tex:1607-1611`). -/
theorem variational_principle_bsPackingDim_one {G X : Type*} [Monoid G] [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {F : ℕ → Finset G}
    (hgrow : Tendsto (fun n : ℕ ↦ ((F n).card : ℝ) / Real.log n) atTop atTop)
    {H : Set X} (hH_ana : AnalyticSet H) (hH_ne : H.Nonempty) :
    bsPackingDim F (1 : C(X, ℝ)) H =
      (⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ H = 1),
        upperMeasureBSDim F (1 : C(X, ℝ)) μ) ∧
    bsPackingDim F (1 : C(X, ℝ)) H =
      (⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ H = 1),
        measureBSPackingDim F (1 : C(X, ℝ)) μ) ∧
    bsPackingDim F (1 : C(X, ℝ)) H =
      (⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ H = 1),
        katokBSPackingDim F (1 : C(X, ℝ)) μ) :=
  variational_principle_bsPackingDim hgrow (fun _ ↦ zero_lt_one) hH_ana hH_ne

end VariationalPrincipleBSPacking

section IntendedDomainNonVacuity

private noncomputable def fairCoinHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def fairBernoulliShiftMeas : Measure (ShiftSeq Bool) :=
  let _ : IsProbabilityMeasure (bernoulliMeasure true false fairCoinHalf) := inferInstance
  (Measure.infinitePi fun _ : ℤ ↦ bernoulliMeasure true false fairCoinHalf).map
    (shiftSeqHomeomorph Bool).symm

private lemma isProbabilityMeasure_fairBernoulliShiftMeas :
    IsProbabilityMeasure fairBernoulliShiftMeas :=
  let _ : IsProbabilityMeasure (bernoulliMeasure true false fairCoinHalf) := inferInstance
  (Measure.isProbabilityMeasure_map_iff
    (shiftSeqHomeomorph Bool).symm.measurable.aemeasurable).mpr inferInstance

private lemma fairBernoulli_singleton (b : Bool) :
    (bernoulliMeasure true false fairCoinHalf) {b} = ENNReal.ofReal (Real.exp (-Real.log 2)) := by
  have hval : (bernoulliMeasure true false fairCoinHalf) {b} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    cases b
    · rw [bernoulliMeasure_apply_of_notMem_of_mem _ MeasurableSet.of_discrete (by simp) rfl]
      congr 1; apply Subtype.ext; change 1 - (1 / 2 : ℝ) = 1 / 2; norm_num
    · rw [bernoulliMeasure_apply_of_mem_of_notMem _ MeasurableSet.of_discrete rfl (by simp)]; rfl
  rw [hval, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]
  norm_num [ENNReal.coe_div, ENNReal.coe_one, ENNReal.coe_ofNat]

private lemma fairBernoulliShiftMeas_ball_half_le (x : ShiftSeq Bool) (n : ℕ) :
    fairBernoulliShiftMeas (actionBowenBall (stdFolner n : Set (Multiplicative ℤ)) x (1 / 2)) ≤
      ENNReal.ofReal (Real.exp (-Real.log 2 * ((n : ℝ) + 1))) := by
  have _ := isProbabilityMeasure_fairBernoulliShiftMeas
  let _ : IsProbabilityMeasure (bernoulliMeasure true false fairCoinHalf) := inferInstance
  let I_n : Finset ℤ := Finset.Ico (0 : ℤ) ((n : ℤ) + 1)
  have hsub : actionBowenBall (stdFolner n : Set (Multiplicative ℤ)) x (1 / 2) ⊆
      {y : ShiftSeq Bool | ∀ j ∈ I_n, y.val j ∈ ({x.val j} : Set Bool)} := fun y hy j hj ↦ by
    have hlt := (dist_zero_le_dist_shiftSeq _ _).trans_lt (mem_actionBowenBall_iff.mp hy _
      ((stdFolner_def n).symm ▸ Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, hj, rfl⟩)))
    simp only [shiftSeq_smul_val, toAdd_ofAdd, zero_add, dist_bool_eq_ite] at hlt
    by_contra hne
    rw [Set.mem_singleton_iff] at hne
    rw [ite_eq_right (fun h ↦ False.elim (hne h))] at hlt
    linarith
  refine (measure_mono hsub).trans ?_
  rw [fairBernoulliShiftMeas, shiftSeq_bool_infinitePi_map_pi_eq _ I_n _]
  rw [Finset.prod_congr rfl fun j _ ↦ fairBernoulli_singleton (x.val j), Finset.prod_const,
    show I_n.card = n + 1 by dsimp only [I_n]; rw [Int.card_Ico]; omega,
    ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  refine le_of_eq (congrArg ENNReal.ofReal (congrArg Real.exp ?_))
  push_cast; ring

private lemma fairBernoulliShiftMeas_le_ball (x : ShiftSeq Bool) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (-Real.log 2 * ((n : ℝ) + 1 + 2 * (R : ℝ)))) ≤
        fairBernoulliShiftMeas (actionBowenBall (stdFolner n : Set (Multiplicative ℤ)) x ε) := by
  have _ := isProbabilityMeasure_fairBernoulliShiftMeas
  let _ : IsProbabilityMeasure (bernoulliMeasure true false fairCoinHalf) := inferInstance
  have ht2 : Tendsto (fun R : ℕ ↦ (2 : ℝ) / (2 : ℝ) ^ R) atTop (𝓝 0) := by
    rw [show (fun R : ℕ ↦ (2 : ℝ) / (2 : ℝ) ^ R) = fun R : ℕ ↦ (2 : ℝ) * (1 / 2 : ℝ) ^ R by
      ext R; rw [one_div, inv_pow, div_eq_mul_inv]]
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨R, hR⟩ := eventually_atTop.mp (ht2.eventually (gt_mem_nhds hε))
  refine ⟨R, fun n ↦ ?_⟩
  let I : Finset ℤ := Finset.Ico (-(R : ℤ)) ((n : ℤ) + 1 + (R : ℤ))
  have hsub : {y : ShiftSeq Bool | ∀ j ∈ I, y.val j ∈ ({x.val j} : Set Bool)} ⊆
      actionBowenBall (stdFolner n : Set (Multiplicative ℤ)) x ε := by
    intro y hy
    rw [mem_actionBowenBall_iff]
    intro g hg
    rw [stdFolner_def] at hg
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hg) with ⟨a, ha, rfl⟩
    rw [Finset.mem_Ico] at ha
    refine (dist_shiftSeq_bool_le_of_eq_on_Icc R fun k hk ↦ ?_).trans_lt (hR R le_rfl)
    have hka : k + a ∈ I := by
      rw [Finset.mem_Ico]
      have hk_abs : -(R : ℤ) ≤ k ∧ k ≤ (R : ℤ) := by omega
      omega
    simpa using hy (k + a) hka
  refine le_trans ?_ (measure_mono hsub)
  rw [fairBernoulliShiftMeas, shiftSeq_bool_infinitePi_map_pi_eq _ I _,
    Finset.prod_congr rfl fun j _ ↦ fairBernoulli_singleton (x.val j), Finset.prod_const,
    show I.card = n + 1 + 2 * R by dsimp only [I]; rw [Int.card_Ico]; omega,
    ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  refine le_of_eq (congrArg ENNReal.ofReal (congrArg Real.exp ?_))
  push_cast; ring

private lemma ofReal_le_localMeasureBSRatio_pv (x : ShiftSeq Bool) (n : ℕ) :
    ENNReal.ofReal (Real.log 2) ≤
      localMeasureBSRatio stdFolner (1 : C(ShiftSeq Bool, ℝ))
        fairBernoulliShiftMeas (1 / 2) n x := by
  let Φn : ℝ := orbitPotentialSum (stdFolner n) (1 : C(ShiftSeq Bool, ℝ)) x
  have hΦn_eq : Φn = (n : ℝ) + 1 := by
    dsimp only [Φn]; rw [orbitPotentialSum_one, card_stdFolner]; push_cast; ring
  have hΦn_pos : 0 < Φn := by rw [hΦn_eq]; positivity
  let m : ℝ≥0∞ :=
    fairBernoulliShiftMeas (actionBowenBall (stdFolner n : Set (Multiplicative ℤ)) x (1 / 2))
  have hm : m ≤ ENNReal.ofReal (Real.exp (-Real.log 2 * Φn)) := by
    rw [hΦn_eq]; exact fairBernoulliShiftMeas_ball_half_le x n
  rw [localMeasureBSRatio_def]
  change ENNReal.ofReal (Real.log 2) ≤ (-ENNReal.log m).toENNReal / ENNReal.ofReal Φn
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hΦn_pos).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (Real.log_pos one_lt_two).le]
  rcases eq_or_ne m 0 with hm0 | hm0
  · rw [hm0, ENNReal.log_zero, EReal.neg_bot, EReal.toENNReal_top]; exact le_top
  have hm_top : m ≠ ⊤ := (hm.trans_lt ENNReal.ofReal_lt_top).ne
  have hm_pos : 0 < m.toReal := ENNReal.toReal_pos hm0 hm_top
  have hm_le : m.toReal ≤ Real.exp (-Real.log 2 * Φn) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h1
  have hlog : Real.log m.toReal ≤ -Real.log 2 * Φn := (Real.log_le_iff_le_exp hm_pos).mpr hm_le
  rw [ENNReal.log_pos_real hm0 hm_top, ← EReal.coe_neg]
  change ENNReal.ofReal (Real.log 2 * Φn) ≤ ENNReal.ofReal (-Real.log m.toReal)
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma upperLocalMeasureBS_fairBernoulli_le (x : ShiftSeq Bool) :
    upperLocalMeasureBS stdFolner (1 : C(ShiftSeq Bool, ℝ)) fairBernoulliShiftMeas x ≤
      ENNReal.ofReal (Real.log 2) := by
  have _ := isProbabilityMeasure_fairBernoulliShiftMeas
  rw [upperLocalMeasureBS_def]
  refine iSup₂_le fun ε hε ↦ ?_
  obtain ⟨R, hR⟩ := fairBernoulliShiftMeas_le_ball x hε
  have hrat : ∀ n : ℕ,
      localMeasureBSRatio stdFolner (1 : C(ShiftSeq Bool, ℝ)) fairBernoulliShiftMeas ε n x ≤
        ENNReal.ofReal (Real.log 2 + 2 * (R : ℝ) * Real.log 2 / ((n : ℝ) + 1)) := fun n ↦ by
    let Φn : ℝ := orbitPotentialSum (stdFolner n) (1 : C(ShiftSeq Bool, ℝ)) x
    have hΦn_eq : Φn = (n : ℝ) + 1 := by
      dsimp only [Φn]; rw [orbitPotentialSum_one, card_stdFolner]; push_cast; ring
    have hΦn_pos : 0 < Φn := by rw [hΦn_eq]; positivity
    let a : ℝ := Real.exp (-Real.log 2 * ((n : ℝ) + 1 + 2 * (R : ℝ)))
    have ha_pos : 0 < a := Real.exp_pos _
    let m : ℝ≥0∞ :=
      fairBernoulliShiftMeas (actionBowenBall (stdFolner n : Set (Multiplicative ℤ)) x ε)
    have ha_le : ENNReal.ofReal a ≤ m := hR n
    have hm0 : m ≠ 0 := ((ENNReal.ofReal_pos.mpr ha_pos).trans_le ha_le).ne'
    have hm_top : m ≠ ⊤ :=
      ((measure_mono (subset_univ _)).trans_eq measure_univ |>.trans_lt ENNReal.one_lt_top).ne
    have ha_toReal : a ≤ m.toReal := by
      have h1 := ENNReal.toReal_mono hm_top ha_le
      rwa [ENNReal.toReal_ofReal ha_pos.le] at h1
    have hlog_ge : -Real.log 2 * ((n : ℝ) + 1 + 2 * (R : ℝ)) ≤ Real.log m.toReal := by
      calc -Real.log 2 * ((n : ℝ) + 1 + 2 * (R : ℝ)) = Real.log a := (Real.log_exp _).symm
        _ ≤ Real.log m.toReal := Real.log_le_log ha_pos ha_toReal
    rw [localMeasureBSRatio_def]
    change (-ENNReal.log m).toENNReal / ENNReal.ofReal Φn ≤
      ENNReal.ofReal (Real.log 2 + 2 * (R : ℝ) * Real.log 2 / ((n : ℝ) + 1))
    rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hΦn_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top), ENNReal.log_pos_real hm0 hm_top, ← EReal.coe_neg]
    change ENNReal.ofReal (-Real.log m.toReal) ≤
      ENNReal.ofReal (Real.log 2 + 2 * (R : ℝ) * Real.log 2 / ((n : ℝ) + 1)) * ENNReal.ofReal Φn
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have halg : (Real.log 2 + 2 * (R : ℝ) * Real.log 2 / ((n : ℝ) + 1)) * Φn =
        Real.log 2 * ((n : ℝ) + 1 + 2 * (R : ℝ)) := by
      rw [hΦn_eq]; field_simp
    linarith
  have htend : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (Real.log 2 + 2 * (R : ℝ) * Real.log 2 / ((n : ℝ) + 1)))
      atTop (𝓝 (ENNReal.ofReal (Real.log 2))) := by
    have h0 : Tendsto (fun n : ℕ ↦ 2 * (R : ℝ) * Real.log 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa [Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto (Real.log 2)).comp
        (by simpa using tendsto_const_nhds.add h0)
  rw [upperLocalMeasureBSAtScale_def]
  exact (Filter.limsup_le_limsup (Eventually.of_forall hrat)).trans_eq htend.limsup_eq

/-- Joint intended-domain non-vacuity witness on `(Multiplicative ℤ, ShiftSeq Bool)` with standard
Følner intervals `stdFolner`, unit potential `1`, and `H = Set.univ`: all standing hypotheses
(`IsFolnerSeq`, `|F n| / log n → ∞`, positive continuous potential, compactness, analyticity,
nonemptiness, finite positive dimension `bsDim = bsPackingDim = ENNReal.ofReal (Real.log 2)`) hold
simultaneously, and both variational principles and Bowen equations apply non-trivially with root
`Real.log 2`. -/
theorem shiftSeq_bool_variational_nonvacuous :
    IsFolnerSeq stdFolner ∧
    Tendsto (fun n : ℕ ↦ ((stdFolner n).card : ℝ) / Real.log n) atTop atTop ∧
    (∀ x : ShiftSeq Bool, 0 < (1 : C(ShiftSeq Bool, ℝ)) x) ∧
    IsCompact (Set.univ : Set (ShiftSeq Bool)) ∧
    AnalyticSet (Set.univ : Set (ShiftSeq Bool)) ∧
    (Set.univ : Set (ShiftSeq Bool)).Nonempty ∧
    bsDim stdFolner (1 : C(ShiftSeq Bool, ℝ)) Set.univ = ENNReal.ofReal (Real.log 2) ∧
    bsPackingDim stdFolner (1 : C(ShiftSeq Bool, ℝ)) Set.univ = ENNReal.ofReal (Real.log 2) ∧
    (0 < bsPackingDim stdFolner (1 : C(ShiftSeq Bool, ℝ)) Set.univ ∧
      bsPackingDim stdFolner (1 : C(ShiftSeq Bool, ℝ)) Set.univ < ⊤) ∧
    (∃! t : ℝ, pesinPitskelPressure stdFolner (-(t • (1 : C(ShiftSeq Bool, ℝ))))
      Set.univ = 0) ∧
    (∃! t : ℝ, packingPressure stdFolner (-(t • (1 : C(ShiftSeq Bool, ℝ)))) Set.univ = 0) := by
  have _ := isProbabilityMeasure_fairBernoulliShiftMeas
  have hlow_local : ∀ x ∈ (Set.univ : Set (ShiftSeq Bool)),
      ENNReal.ofReal (Real.log 2) ≤
        lowerLocalMeasureBS stdFolner (1 : C(ShiftSeq Bool, ℝ)) fairBernoulliShiftMeas x :=
    fun x _ ↦ calc
      ENNReal.ofReal (Real.log 2)
          ≤ lowerLocalMeasureBSAtScale stdFolner (1 : C(ShiftSeq Bool, ℝ))
              fairBernoulliShiftMeas (1 / 2) x := by
            rw [lowerLocalMeasureBSAtScale_def]
            exact (Filter.liminf_const (f := (atTop : Filter ℕ))
              (ENNReal.ofReal (Real.log 2))).symm.trans_le
              (Filter.liminf_le_liminf (Eventually.of_forall fun n ↦
                ofReal_le_localMeasureBSRatio_pv x n))
        _ ≤ lowerLocalMeasureBS stdFolner (1 : C(ShiftSeq Bool, ℝ))
              fairBernoulliShiftMeas x := by
            rw [lowerLocalMeasureBS_def]
            exact le_iSup₂ (f := fun e (_ : 0 < e) ↦
              lowerLocalMeasureBSAtScale stdFolner 1 fairBernoulliShiftMeas e x)
              (1 / 2 : ℝ) (by norm_num)
  have hdim_ge : ENNReal.ofReal (Real.log 2) ≤
      bsDim stdFolner (1 : C(ShiftSeq Bool, ℝ)) Set.univ :=
    le_bsDim_of_le_lowerLocalMeasureBS
      (fun n ↦ Finset.card_pos.mp (by rw [card_stdFolner]; omega)) (fun _ ↦ zero_lt_one)
      fairBernoulliShiftMeas (by rw [measure_univ]; exact zero_lt_one) hlow_local
  have hpack_le : bsPackingDim stdFolner (1 : C(ShiftSeq Bool, ℝ)) Set.univ ≤
      ENNReal.ofReal (Real.log 2) :=
    bsPackingDim_le_of_upperLocalMeasureBS_le tendsto_card_stdFolner_div_log (fun _ ↦ zero_lt_one)
      fairBernoulliShiftMeas fun x _ ↦ upperLocalMeasureBS_fairBernoulli_le x
  have hdim_le_pack : bsDim stdFolner (1 : C(ShiftSeq Bool, ℝ)) Set.univ ≤
      bsPackingDim stdFolner (1 : C(ShiftSeq Bool, ℝ)) Set.univ :=
    bsDim_le_bsPackingDim stdFolner (fun _ ↦ zero_lt_one) Set.univ
  have hdim_eq : bsDim stdFolner (1 : C(ShiftSeq Bool, ℝ)) Set.univ = ENNReal.ofReal (Real.log 2) :=
    le_antisymm (hdim_le_pack.trans hpack_le) hdim_ge
  have hpack_eq : bsPackingDim stdFolner (1 : C(ShiftSeq Bool, ℝ)) Set.univ =
      ENNReal.ofReal (Real.log 2) :=
    le_antisymm hpack_le (hdim_ge.trans hdim_le_pack)
  have hpos : 0 < bsPackingDim stdFolner (1 : C(ShiftSeq Bool, ℝ)) Set.univ := by
    rw [hpack_eq]; exact ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)
  have hfin : bsPackingDim stdFolner (1 : C(ShiftSeq Bool, ℝ)) Set.univ < ⊤ := by
    rw [hpack_eq]; exact ENNReal.ofReal_lt_top
  refine ⟨isFolnerSeq_stdFolner, tendsto_card_stdFolner_div_log, fun _ ↦ zero_lt_one,
    isCompact_univ, isClosed_univ.analyticSet, Set.univ_nonempty, hdim_eq, hpack_eq,
    ⟨hpos, hfin⟩,
    existsUnique_pesinPitskelPressure_eq_zero stdFolner (fun _ ↦ zero_lt_one) Set.univ_nonempty
      (hdim_eq ▸ ENNReal.ofReal_lt_top),
    existsUnique_packingPressure_eq_zero stdFolner (fun _ ↦ zero_lt_one) Set.univ_nonempty hfin⟩

end IntendedDomainNonVacuity

end Papers.arxiv_2507_00703
