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

public import Papers.arxiv_2507_00703.BasicBS
public import Mathlib.MeasureTheory.Group.FoelnerFilter

import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Measure-Theoretic BS Dimension, Katok Equivalence, and Inverse Variational Principle

Formalizes Sections 2.2, 2.3 (`Remark \ref{rem2.8}`, `Theorem \ref{equ}`,
`Proposition \ref{prop 2.5}`), and Section 3 (`Theorem \ref{inverse}`, `= \ref{m2}`) of
Zhongxuan Yang, *Variational principles for BS dimension under amenable group actions*
(`1.tex`, `arXiv:2507.00703v2`) under standard Lean axioms:
- `IsFolnerSeq.isFoelner`, `lowerSemicontinuous_measure_actionBowenBall`, and Borel measurability /
  scale-antitonicity of local measure-theoretic BS dimensions (`measurable_lowerLocalMeasureBS`,
  `measurable_upperLocalMeasureBS`);
- monotone-convergence scale-limit identities (`lowerMeasureBSDim_eq_iSup_scale`,
  `tendsto_lowerMeasureBSDimAtScale`, `upperMeasureBSDim_eq_iSup_scale`,
  `tendsto_upperMeasureBSDimAtScale`);
- Borel `G_δ` hulls and equivalence between measure BS dimension and Katok BS dimension
  (`measureBSDim_eq_iSup_bsScaleDim`, `katokBSScaleDim_eq_measureBSScaleDim`,
  `measureBSDim_eq_katokBSDim`);
- lower measure-theoretic BS dimension upper bounds (`lowerMeasureBSDim_le_katokBSDim`,
  `lowerMeasureBSDim_le_measureBSDim`) and the inverse variational principle
  (`iSup_iInf_bsScaleDim_eq_measureBSDim`, `tendsto_iInf_bsScaleDim`,
  `measureBSDim_eq_iInf_bsDim`, `inverse_variational_principle_bsDim`).

## Formalization Notes

- `Remark \ref{rem2.8}(2)` at fixed scale `ε` is omitted because supremum- and center-evaluated
  Katok thresholds differ at fixed scale; `Proposition \ref{prop 2.5}` bounds `katokBSDim`
  directly without passing through fixed-scale `altKatokBSScaleThreshold`.
- `Theorem \ref{inverse}` replaces arbitrary full-measure subsets with Borel `G_δ` hulls before
  taking countable intersections so full measure is preserved without assuming completeness of `μ`.
-/

public section

open Dynamics ENNReal Filter MeasureTheory Set Topology
open scoped NNReal Pointwise symmDiff

namespace Papers.arxiv_2507_00703

section Helpers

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

private lemma tendsto_ofReal_one_div_add_one :
    Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_const 1)

private lemma tendsto_ofReal_add_one_div_add_one (z : ℝ) :
    Tendsto (fun j : ℕ ↦ ENNReal.ofReal (z + 1 / ((j : ℝ) + 1))) atTop (𝓝 (ENNReal.ofReal z)) := by
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto z).comp
    (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_const 1))

private lemma tendsto_add_ofReal_one_div_add_one (S : ℝ≥0∞) :
    Tendsto (fun m : ℕ ↦ S + ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 S) := by
  simpa using tendsto_const_nhds.add tendsto_ofReal_one_div_add_one

private lemma tendsto_ofReal_one_sub_one_div_add_two :
    Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 1) := by
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp
    (by simpa using tendsto_const_nhds.sub (tendsto_one_div_add_const 2))

private lemma ennreal_eq_zero_of_le_tendsto_zero {f : ℕ → ℝ≥0∞} {x : ℝ≥0∞}
    (hf : Tendsto f atTop (𝓝 0)) (hx : ∀ k : ℕ, x ≤ f k) : x = 0 :=
  nonpos_iff_eq_zero.mp (ge_of_tendsto' hf hx)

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

private lemma tsum_inv_two_pow_succ : (∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (m + 1)) = 1 := by
  have heq : (∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (m + 1)) = (2⁻¹ : ℝ≥0∞) * ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ m := by
    simp_rw [pow_succ', ENNReal.tsum_mul_left]
  rw [heq, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
    ENNReal.mul_inv_cancel (by simp) (by simp)]

private lemma ofReal_one_div_mul_two_pow (k m : ℕ) :
    ENNReal.ofReal (1 / (((k : ℝ) + 1) * 2 ^ (m + 1))) =
      ENNReal.ofReal (1 / ((k : ℝ) + 1)) * (2⁻¹ : ℝ≥0∞) ^ (m + 1) := by
  have hdiv : 1 / (((k : ℝ) + 1) * (2 : ℝ) ^ (m + 1)) =
      (1 / ((k : ℝ) + 1)) * ((1 / 2 : ℝ) ^ (m + 1)) := by rw [one_div_pow]; field_simp
  rw [hdiv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
  congr 2; rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

private lemma tendsto_nhdsWithin_Ioi_of_antitoneOn {f : ℝ → ℝ≥0∞}
    (hf : AntitoneOn f (Set.Ioi 0)) :
    Tendsto f (𝓝[>] 0) (𝓝 (⨆ (ε : ℝ) (_ : 0 < ε), f ε)) := by
  rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · simp only [lt_iSup_iff] at ha
    obtain ⟨ε₀, hε₀, ha₀⟩ := ha
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε; exact ha₀.trans_le (hf hε.1 hε₀ hε.2.le)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (le_iSup₂ (f := fun e (_ : 0 < e) ↦ f e) ε hε).trans_lt ha

private lemma iSup_nat_eq_iSup_pos {f : ℝ → ℝ≥0∞} (hf : Antitone f) :
    (⨆ k : ℕ, f (1 / ((k : ℝ) + 1))) = ⨆ (ε : ℝ) (_ : 0 < ε), f ε := by
  refine le_antisymm (iSup_le fun k ↦
    le_iSup₂ (f := fun e (_ : 0 < e) ↦ f e) (1 / ((k : ℝ) + 1))
      (one_div_nat_add_pos k 1 zero_lt_one)) (iSup₂_le fun ε hε ↦ ?_)
  obtain ⟨k, hk⟩ := exists_nat_one_div_add_one_le hε
  exact (hf hk).trans (le_iSup (fun m : ℕ ↦ f (1 / ((m : ℝ) + 1))) k)

end Helpers

section FolnerAndMeasurability

/-- Every `IsFolnerSeq F` on a discrete measurable group induces
`IsFoelner G Measure.count atTop (fun n ↦ (F n : Set G))`. -/
theorem IsFolnerSeq.isFoelner {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
    {F : ℕ → Finset G} (hF : IsFolnerSeq F) :
    IsFoelner G Measure.count atTop (fun n ↦ (F n : Set G)) where
  eventually_measurableSet := Eventually.of_forall fun _ ↦ MeasurableSet.of_discrete
  eventually_meas_ne_zero := Eventually.of_forall fun n ↦ by
    rw [Measure.count_apply_finset' MeasurableSet.of_discrete]
    exact Nat.cast_ne_zero.mpr (hF.nonempty n).card_pos.ne'
  eventually_meas_ne_top := Eventually.of_forall fun n ↦ by
    rw [Measure.count_apply_finset' MeasurableSet.of_discrete]
    exact ENNReal.natCast_ne_top _
  tendsto_meas_smul_symmDiff g := by
    classical
    rw [show (fun n : ℕ ↦ Measure.count ((g • (F n : Set G)) ∆ (F n : Set G)) /
          Measure.count (F n : Set G)) =
        fun n : ℕ ↦ ENNReal.ofReal
          ((((g • (F n : Set G)) ∆ (F n : Set G)).ncard : ℝ) / ((F n).card : ℝ)) by
      ext n; rw [← Finset.coe_smul_finset, ← Finset.coe_symmDiff,
        Measure.count_apply_finset' MeasurableSet.of_discrete,
        Measure.count_apply_finset' MeasurableSet.of_discrete, Set.ncard_coe_finset,
        ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (hF.nonempty n).card_pos),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]]
    simpa [Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp ((isFolnerSeq_iff.mp hF).2 g)

/-- The measure of an open Bowen ball `x ↦ μ (actionBowenBall K x ε)` is lower semicontinuous
under a continuous group action on a pseudometric space. -/
theorem lowerSemicontinuous_measure_actionBowenBall {G X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [SMul G X] [ContinuousConstSMul G X] (μ : Measure X) (K : Finset G)
    (ε : ℝ) : LowerSemicontinuous (fun x : X ↦ μ (actionBowenBall (K : Set G) x ε)) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rw [show (fun x : X ↦ μ (actionBowenBall ((∅ : Finset G) : Set G) x ε)) =
        fun _ ↦ μ Set.univ by ext x; congr 1; ext y; simp]
    exact lowerSemicontinuous_const
  rcases le_or_gt ε 0 with hε | hε
  · rw [show (fun x : X ↦ μ (actionBowenBall (K : Set G) x ε)) = fun _ ↦ 0 by
      ext x
      have hemp : actionBowenBall (K : Set G) x ε = ∅ := by
        ext y; simp only [mem_actionBowenBall_iff, Finset.mem_coe, mem_empty_iff_false, iff_false,
          not_forall]
        obtain ⟨g, hg⟩ := hKne; exact ⟨g, hg, not_lt.mpr (hε.trans dist_nonneg)⟩
      rw [hemp, measure_empty]]
    exact lowerSemicontinuous_const
  intro x c hc
  let r : ℕ → ℝ := fun k ↦ ε - ε / ((k : ℝ) + 2)
  have hr_lt : ∀ k : ℕ, r k < ε := fun k ↦ by
    dsimp only [r]; linarith [div_pos hε (show (0 : ℝ) < (k : ℝ) + 2 by positivity)]
  have hr_mono : Monotone r := fun k₁ k₂ hk ↦
    sub_le_sub_left (div_le_div_of_nonneg_left hε.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hk 2)) ε
  have hunion : actionBowenBall (K : Set G) x ε =
      ⋃ k : ℕ, actionBowenClosedBall (K : Set G) x (r k) := by
    ext y; simp only [mem_actionBowenBall_iff, mem_iUnion, mem_actionBowenClosedBall_iff,
      Finset.mem_coe]
    refine ⟨fun hy ↦ ?_, fun ⟨k, hk⟩ g hg ↦ (hk g hg).trans_lt (hr_lt k)⟩
    let d : ℝ := K.sup' hKne (fun g ↦ dist (g • y) (g • x))
    have hd_lt : d < ε := (Finset.sup'_lt_iff hKne).mpr hy
    obtain ⟨k, hk⟩ := exists_nat_gt (ε / (ε - d))
    refine ⟨k, fun g hg ↦ ?_⟩
    have hgd := Finset.le_sup' (fun g ↦ dist (g • y) (g • x)) hg
    have h1 : ε < (k : ℝ) * (ε - d) := (div_lt_iff₀ (sub_pos.mpr hd_lt)).mp hk
    have hdiv : ε / ((k : ℝ) + 2) < ε - d := by
      rw [div_lt_iff₀ (show (0 : ℝ) < (k : ℝ) + 2 by positivity)]; nlinarith [sub_pos.mpr hd_lt]
    dsimp only [r]; linarith
  have htend : Tendsto (fun k : ℕ ↦ μ (actionBowenClosedBall (K : Set G) x (r k))) atTop
      (𝓝 (μ (actionBowenBall (K : Set G) x ε))) := by
    rw [hunion]; exact tendsto_measure_iUnion_atTop fun k₁ k₂ hk ↦
      actionBowenClosedBall_mono (K : Set G) x (hr_mono hk)
  obtain ⟨k, hk⟩ := (htend.eventually (lt_mem_nhds hc)).exists
  let δ : ℝ := (ε - r k) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr (hr_lt k))
  filter_upwards [(isOpen_actionBowenBall K.finite_toSet x δ).mem_nhds
    (mem_actionBowenBall_self (K : Set G) x hδ)] with y hy
  refine hk.trans_le (measure_mono fun z hz g hg ↦ ?_)
  have hz' := mem_actionBowenClosedBall_iff.mp hz g hg
  have hy' : dist (g • x) (g • y) < δ := by
    rw [dist_comm]; exact mem_actionBowenBall_iff.mp hy g hg
  dsimp only [δ] at hy'
  linarith [dist_triangle (g • z) (g • x) (g • y), sub_pos.mpr (hr_lt k)]

section Measurability

variable {G X : Type*} [Monoid G] [PseudoMetricSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- Borel measurability of `x ↦ μ (actionBowenBall (K : Set G) x ε)`. -/
theorem measurable_measure_actionBowenBall (μ : Measure X) (K : Finset G) (ε : ℝ) :
    Measurable (fun x : X ↦ μ (actionBowenBall (K : Set G) x ε)) :=
  (lowerSemicontinuous_measure_actionBowenBall μ K ε).measurable

/-- Borel measurability of `localMeasureBSRatio F Φ μ ε n`. -/
theorem measurable_localMeasureBSRatio (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (ε : ℝ) (n : ℕ) : Measurable (localMeasureBSRatio F Φ μ ε n) := by
  rw [show localMeasureBSRatio F Φ μ ε n = fun x : X ↦
      (ENNReal.log ((μ (actionBowenBall (F n : Set G) x ε))⁻¹)).toENNReal /
        ENNReal.ofReal (orbitPotentialSum (F n) Φ x) by
    ext x; rw [localMeasureBSRatio_def, ENNReal.log_inv]]
  exact ((measurable_measure_actionBowenBall μ (F n) ε).inv.ennreal_log).ereal_toENNReal.div
    ((continuous_orbitPotentialSum (F n) Φ).measurable).ennreal_ofReal

/-- Borel measurability of `lowerLocalMeasureBSAtScale F Φ μ ε`. -/
theorem measurable_lowerLocalMeasureBSAtScale (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (ε : ℝ) : Measurable (lowerLocalMeasureBSAtScale F Φ μ ε) := by
  rw [show lowerLocalMeasureBSAtScale F Φ μ ε =
      fun x ↦ liminf (fun n ↦ localMeasureBSRatio F Φ μ ε n x) atTop from
    funext (lowerLocalMeasureBSAtScale_def F Φ μ ε)]
  exact Measurable.liminf fun n ↦ measurable_localMeasureBSRatio F Φ μ ε n

/-- Borel measurability of `upperLocalMeasureBSAtScale F Φ μ ε`. -/
theorem measurable_upperLocalMeasureBSAtScale (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (ε : ℝ) : Measurable (upperLocalMeasureBSAtScale F Φ μ ε) := by
  rw [show upperLocalMeasureBSAtScale F Φ μ ε =
      fun x ↦ limsup (fun n ↦ localMeasureBSRatio F Φ μ ε n x) atTop from
    funext (upperLocalMeasureBSAtScale_def F Φ μ ε)]
  exact Measurable.limsup fun n ↦ measurable_localMeasureBSRatio F Φ μ ε n

omit [OpensMeasurableSpace X] [ContinuousConstSMul G X] in
/-- Antitonicity of `localMeasureBSRatio` in radius `ε`. -/
theorem localMeasureBSRatio_antitone_radius (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (n : ℕ) (x : X) : Antitone (fun ε : ℝ ↦ localMeasureBSRatio F Φ μ ε n x) := fun _ _ hε ↦ by
  simp only [localMeasureBSRatio_def]
  refine ENNReal.div_le_div_right (EReal.toENNReal_le_toENNReal ?_) _
  rw [← ENNReal.log_inv, ← ENNReal.log_inv]
  exact ENNReal.log_monotone (ENNReal.inv_le_inv.mpr
    (measure_mono (actionBowenBall_mono (F n : Set G) x hε)))

omit [OpensMeasurableSpace X] [ContinuousConstSMul G X] in
/-- Antitonicity of `lowerLocalMeasureBSAtScale` in radius `ε`. -/
theorem lowerLocalMeasureBSAtScale_antitone_radius (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (x : X) : Antitone (fun ε : ℝ ↦ lowerLocalMeasureBSAtScale F Φ μ ε x) := fun _ _ hε ↦ by
  simp only [lowerLocalMeasureBSAtScale_def]
  exact liminf_le_liminf
    (Eventually.of_forall fun n ↦ localMeasureBSRatio_antitone_radius F Φ μ n x hε)

omit [OpensMeasurableSpace X] [ContinuousConstSMul G X] in
/-- Antitonicity of `upperLocalMeasureBSAtScale` in radius `ε`. -/
theorem upperLocalMeasureBSAtScale_antitone_radius (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (x : X) : Antitone (fun ε : ℝ ↦ upperLocalMeasureBSAtScale F Φ μ ε x) := fun _ _ hε ↦ by
  simp only [upperLocalMeasureBSAtScale_def]
  exact limsup_le_limsup
    (Eventually.of_forall fun n ↦ localMeasureBSRatio_antitone_radius F Φ μ n x hε)

omit [OpensMeasurableSpace X] [ContinuousConstSMul G X] in
/-- Countable-scale representation of `lowerLocalMeasureBS`. -/
theorem lowerLocalMeasureBS_eq_iSup_nat (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (x : X) :
    lowerLocalMeasureBS F Φ μ x =
      ⨆ k : ℕ, lowerLocalMeasureBSAtScale F Φ μ (1 / ((k : ℝ) + 1)) x := by
  rw [lowerLocalMeasureBS_def]
  exact (iSup_nat_eq_iSup_pos (lowerLocalMeasureBSAtScale_antitone_radius F Φ μ x)).symm

omit [OpensMeasurableSpace X] [ContinuousConstSMul G X] in
/-- Countable-scale representation of `upperLocalMeasureBS`. -/
theorem upperLocalMeasureBS_eq_iSup_nat (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X)
    (x : X) :
    upperLocalMeasureBS F Φ μ x =
      ⨆ k : ℕ, upperLocalMeasureBSAtScale F Φ μ (1 / ((k : ℝ) + 1)) x := by
  rw [upperLocalMeasureBS_def]
  exact (iSup_nat_eq_iSup_pos (upperLocalMeasureBSAtScale_antitone_radius F Φ μ x)).symm

/-- Borel measurability of `lowerLocalMeasureBS F Φ μ`. -/
theorem measurable_lowerLocalMeasureBS (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) :
    Measurable (lowerLocalMeasureBS F Φ μ) := by
  rw [show lowerLocalMeasureBS F Φ μ =
      fun x ↦ ⨆ k : ℕ, lowerLocalMeasureBSAtScale F Φ μ (1 / ((k : ℝ) + 1)) x from
    funext (lowerLocalMeasureBS_eq_iSup_nat F Φ μ)]
  exact Measurable.iSup fun k ↦ measurable_lowerLocalMeasureBSAtScale F Φ μ (1 / ((k : ℝ) + 1))

/-- Borel measurability of `upperLocalMeasureBS F Φ μ`. -/
theorem measurable_upperLocalMeasureBS (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) :
    Measurable (upperLocalMeasureBS F Φ μ) := by
  rw [show upperLocalMeasureBS F Φ μ =
      fun x ↦ ⨆ k : ℕ, upperLocalMeasureBSAtScale F Φ μ (1 / ((k : ℝ) + 1)) x from
    funext (upperLocalMeasureBS_eq_iSup_nat F Φ μ)]
  exact Measurable.iSup fun k ↦ measurable_upperLocalMeasureBSAtScale F Φ μ (1 / ((k : ℝ) + 1))

end Measurability

end FolnerAndMeasurability

section MonotoneScaleLimit

variable {G X : Type*} [Monoid G] [PseudoMetricSpace X] [MeasurableSpace X] [MulAction G X]

/-- Antitonicity of `lowerMeasureBSDimAtScale` in radius `ε`. -/
theorem lowerMeasureBSDimAtScale_antitone_radius (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) :
    Antitone (lowerMeasureBSDimAtScale F Φ μ) := fun _ _ hε ↦ by
  simp only [lowerMeasureBSDimAtScale_def]
  exact lintegral_mono fun x ↦ lowerLocalMeasureBSAtScale_antitone_radius F Φ μ x hε

/-- Antitonicity of `upperMeasureBSDimAtScale` in radius `ε`. -/
theorem upperMeasureBSDimAtScale_antitone_radius (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) :
    Antitone (upperMeasureBSDimAtScale F Φ μ) := fun _ _ hε ↦ by
  simp only [upperMeasureBSDimAtScale_def]
  exact lintegral_mono fun x ↦ upperLocalMeasureBSAtScale_antitone_radius F Φ μ x hε

/-- Monotone-convergence scale-supremum identity for `lowerMeasureBSDim`. -/
theorem lowerMeasureBSDim_eq_iSup_scale [OpensMeasurableSpace X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) :
    lowerMeasureBSDim F Φ μ = ⨆ (ε : ℝ) (_ : 0 < ε), lowerMeasureBSDimAtScale F Φ μ ε := by
  rw [lowerMeasureBSDim_def,
    show lowerLocalMeasureBS F Φ μ =
      fun x ↦ ⨆ k : ℕ, lowerLocalMeasureBSAtScale F Φ μ (1 / ((k : ℝ) + 1)) x from
    funext (lowerLocalMeasureBS_eq_iSup_nat F Φ μ),
    MeasureTheory.lintegral_iSup
      (fun k ↦ measurable_lowerLocalMeasureBSAtScale F Φ μ (1 / ((k : ℝ) + 1)))
      (fun k₁ k₂ hk x ↦ lowerLocalMeasureBSAtScale_antitone_radius F Φ μ x (one_div_le_one_div_of_le
        (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)))]
  simp_rw [← lowerMeasureBSDimAtScale_def]
  exact iSup_nat_eq_iSup_pos (lowerMeasureBSDimAtScale_antitone_radius F Φ μ)

/-- Scale limit `lim_{ε → 0⁺} lowerMeasureBSDimAtScale F Φ μ ε = lowerMeasureBSDim F Φ μ`. -/
theorem tendsto_lowerMeasureBSDimAtScale [OpensMeasurableSpace X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) :
    Tendsto (lowerMeasureBSDimAtScale F Φ μ) (𝓝[>] 0) (𝓝 (lowerMeasureBSDim F Φ μ)) := by
  rw [lowerMeasureBSDim_eq_iSup_scale]
  exact tendsto_nhdsWithin_Ioi_of_antitoneOn
    ((lowerMeasureBSDimAtScale_antitone_radius F Φ μ).antitoneOn (Set.Ioi 0))

/-- Monotone-convergence scale-supremum identity for `upperMeasureBSDim`. -/
theorem upperMeasureBSDim_eq_iSup_scale [OpensMeasurableSpace X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) :
    upperMeasureBSDim F Φ μ = ⨆ (ε : ℝ) (_ : 0 < ε), upperMeasureBSDimAtScale F Φ μ ε := by
  rw [upperMeasureBSDim_def,
    show upperLocalMeasureBS F Φ μ =
      fun x ↦ ⨆ k : ℕ, upperLocalMeasureBSAtScale F Φ μ (1 / ((k : ℝ) + 1)) x from
    funext (upperLocalMeasureBS_eq_iSup_nat F Φ μ),
    MeasureTheory.lintegral_iSup
      (fun k ↦ measurable_upperLocalMeasureBSAtScale F Φ μ (1 / ((k : ℝ) + 1)))
      (fun k₁ k₂ hk x ↦ upperLocalMeasureBSAtScale_antitone_radius F Φ μ x (one_div_le_one_div_of_le
        (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)))]
  simp_rw [← upperMeasureBSDimAtScale_def]
  exact iSup_nat_eq_iSup_pos (upperMeasureBSDimAtScale_antitone_radius F Φ μ)

/-- Scale limit `lim_{ε → 0⁺} upperMeasureBSDimAtScale F Φ μ ε = upperMeasureBSDim F Φ μ`. -/
theorem tendsto_upperMeasureBSDimAtScale [OpensMeasurableSpace X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) (Φ : C(X, ℝ)) (μ : Measure X) :
    Tendsto (upperMeasureBSDimAtScale F Φ μ) (𝓝[>] 0) (𝓝 (upperMeasureBSDim F Φ μ)) := by
  rw [upperMeasureBSDim_eq_iSup_scale]
  exact tendsto_nhdsWithin_Ioi_of_antitoneOn
    ((upperMeasureBSDimAtScale_antitone_radius F Φ μ).antitoneOn (Set.Ioi 0))

end MonotoneScaleLimit

section KatokAndMeasureBS

private lemma exists_measurableSet_superset_scaleDim_aux {X : Type*} [MeasurableSpace X]
    (pre : Set X → ℝ → ℕ → ℝ≥0∞)
    (hpre_mono : ∀ {A₁ A₂ : Set X}, A₁ ⊆ A₂ → ∀ s N, pre A₁ s N ≤ pre A₂ s N)
    (hanti : ∀ A : Set X, ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → ∀ N, pre A s₂ N ≤ pre A s₁ N)
    (happrox : ∀ (A : Set X) (s : ℝ) (N : ℕ) {r : ℝ≥0∞},
      pre A s N < r → ∃ U : Set X, MeasurableSet U ∧ A ⊆ U ∧ pre U s N ≤ r) (H : Set X) :
    let d : Set X → ℝ≥0∞ := fun A ↦ ⨅ (s : ℝ≥0) (_ : (⨆ N : ℕ, pre A (s : ℝ) N) = 0), (s : ℝ≥0∞)
    ∃ B : Set X, MeasurableSet B ∧ H ⊆ B ∧ d B = d H := by
  intro d
  have hd_mono : ∀ {A₁ A₂ : Set X}, A₁ ⊆ A₂ → d A₁ ≤ d A₂ := fun hsub ↦
    iInf₂_mono' fun s hs ↦ ⟨s, nonpos_iff_eq_zero.mp
      (hs ▸ iSup_mono fun N ↦ hpre_mono hsub (s : ℝ) N), le_rfl⟩
  by_cases htop : d H = ⊤
  · exact ⟨Set.univ, MeasurableSet.univ, subset_univ H,
      le_antisymm (htop ▸ le_top) (hd_mono (subset_univ H))⟩
  let r₀ : ℝ := (d H).toReal
  have hr₀_eq : ENNReal.ofReal r₀ = d H := ENNReal.ofReal_toReal htop
  let s : ℕ → ℝ := fun m ↦ r₀ + 1 / ((m : ℝ) + 1)
  have hs_pos : ∀ m : ℕ, 0 < s m := fun m ↦
    add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (one_div_nat_add_pos m 1 zero_lt_one)
  have hm0 : ∀ m : ℕ, (⨆ N : ℕ, pre H (s m) N) = 0 := fun m ↦ by
    let sm : ℝ≥0 := ⟨s m, (hs_pos m).le⟩
    have hlt : d H < (sm : ℝ≥0∞) := by
      rw [← hr₀_eq, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (hs_pos m)).mpr
        (by dsimp only [sm, s, NNReal.coe_mk]; linarith [one_div_nat_add_pos m 1 zero_lt_one])
    dsimp only [d] at hlt; simp only [iInf_lt_iff] at hlt
    obtain ⟨s', hs'0, hs'lt⟩ := hlt
    have hs'le : (s' : ℝ) ≤ s m := NNReal.coe_le_coe.mpr (ENNReal.coe_lt_coe.mp hs'lt).le
    exact nonpos_iff_eq_zero.mp ((iSup_mono fun N ↦ hanti H _ _ hs'le N).trans_eq hs'0)
  choose U hU_meas hU_sub hU_pre using fun m N k ↦ happrox H (s m) N (by
    rw [nonpos_iff_eq_zero.mp ((le_iSup (fun n ↦ pre H (s m) n) N).trans_eq (hm0 m))]
    exact ENNReal.ofReal_pos.mpr (one_div_nat_add_pos k 1 zero_lt_one))
  let B : Set X := ⋂ m : ℕ, ⋂ N : ℕ, ⋂ k : ℕ, U m N k
  have hHB : H ⊆ B :=
    subset_iInter fun m ↦ subset_iInter fun N ↦ subset_iInter fun k ↦ hU_sub m N k
  refine ⟨B, MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun N ↦
    MeasurableSet.iInter fun k ↦ hU_meas m N k, hHB, le_antisymm ?_ (hd_mono hHB)⟩
  have hBm0 : ∀ m : ℕ, (⨆ N : ℕ, pre B (s m) N) = 0 := fun m ↦ by
    rw [ENNReal.iSup_eq_zero]; intro N
    refine ennreal_eq_zero_of_le_tendsto_zero tendsto_ofReal_one_div_add_one fun k ↦ ?_
    exact (hpre_mono ((iInter_subset _ m).trans ((iInter_subset _ N).trans (iInter_subset _ k)))
      (s m) N).trans (hU_pre m N k)
  exact ge_of_tendsto' (hr₀_eq ▸ tendsto_ofReal_add_one_div_add_one r₀) fun m ↦
    (iInf₂_le (⟨s m, (hs_pos m).le⟩ : ℝ≥0) (hBm0 m)).trans_eq (ENNReal.ofReal_coe_nnreal).symm

/-- Every subset `H : Set X` is contained in a Borel measurable subset `B` with the same
center-evaluated scale BS dimension `altBSScaleDim F Φ B ε = altBSScaleDim F Φ H ε`. -/
theorem exists_measurableSet_superset_altBSScaleDim_eq {G X : Type*} [Monoid G]
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 ≤ Φ x)
    (H : Set X) (ε : ℝ) :
    ∃ B : Set X, MeasurableSet B ∧ H ⊆ B ∧ altBSScaleDim F Φ B ε = altBSScaleDim F Φ H ε := by
  have hres := exists_measurableSet_superset_scaleDim_aux (fun A s N ↦ altBSPremeasure F Φ A s N ε)
    (fun hsub s N ↦ by
      rw [altBSPremeasure_def, altBSPremeasure_def]
      exact iInf_mono fun u ↦ iInf_mono fun _ ↦ iInf_mono' fun hc ↦ ⟨hsub.trans hc, le_rfl⟩)
    (fun A s₁ s₂ hs N ↦ by
      rw [altBSPremeasure_def, altBSPremeasure_def]
      refine iInf_mono fun u ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ tsum_le_tsum fun i ↦ ?_
      cases u i with
      | none => exact le_rfl
      | some p => exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (by nlinarith [orbitPotentialSum_nonneg hΦ (F p.2) p.1])))
    (fun A s N r hr ↦ by
      rw [altBSPremeasure_def] at hr; simp only [iInf_lt_iff] at hr
      obtain ⟨u, huN, hucov, hucost⟩ := hr
      refine ⟨⋃ i, ⋃ p ∈ u i, actionBowenBall (F p.2 : Set G) p.1 ε,
        (isOpen_iUnion fun i ↦ isOpen_iUnion fun (p : X × ℕ) ↦ isOpen_iUnion fun _ ↦
          isOpen_actionBowenBall (F p.2).finite_toSet p.1 ε).measurableSet, hucov, ?_⟩
      rw [altBSPremeasure_def]; exact (iInf_le_of_le u (iInf₂_le huN subset_rfl)).trans hucost.le) H
  simpa only [altBSScaleDim_def, altBSMeasure_def] using hres

/-- Every subset `H : Set X` is contained in a Borel measurable subset `B` with the same
scale-level BS dimension `bsScaleDim F Φ B ε = bsScaleDim F Φ H ε` for `0 < ε`. -/
theorem exists_measurableSet_superset_bsScaleDim_eq {G X : Type*} [Monoid G]
    [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (F : ℕ → Finset G) {Φ : C(X, ℝ)}
    (hΦ : ∀ x, 0 ≤ Φ x) (H : Set X) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Set X, MeasurableSet B ∧ H ⊆ B ∧ bsScaleDim F Φ B ε = bsScaleDim F Φ H ε := by
  have hres := exists_measurableSet_superset_scaleDim_aux (fun A s N ↦ bsPremeasure F Φ A s N ε)
    (fun hsub s N ↦ by
      rw [bsPremeasure_def, bsPremeasure_def]
      exact iInf_mono fun u ↦ iInf_mono fun _ ↦ iInf_mono' fun hc ↦ ⟨hsub.trans hc, le_rfl⟩)
    (fun A s₁ s₂ hs N ↦ by
      rw [bsPremeasure_def, bsPremeasure_def]
      refine iInf_mono fun u ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ tsum_le_tsum fun i ↦ ?_
      cases u i with
      | none => exact le_rfl
      | some p => exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (by nlinarith [supOrbitPotentialSum_nonneg hΦ (F p.2) p.1 hε])))
    (fun A s N r hr ↦ by
      rw [bsPremeasure_def] at hr; simp only [iInf_lt_iff] at hr
      obtain ⟨u, huN, hucov, hucost⟩ := hr
      refine ⟨⋃ i, ⋃ p ∈ u i, actionBowenBall (F p.2 : Set G) p.1 ε,
        (isOpen_iUnion fun i ↦ isOpen_iUnion fun (p : X × ℕ) ↦ isOpen_iUnion fun _ ↦
          isOpen_actionBowenBall (F p.2).finite_toSet p.1 ε).measurableSet, hucov, ?_⟩
      rw [bsPremeasure_def]; exact (iInf_le_of_le u (iInf₂_le huN subset_rfl)).trans hucost.le) H
  simpa only [bsScaleDim_def, bsMeasure_def] using hres

/-- Characterization of `measureBSDim` via supremum-evaluated `bsScaleDim`
(`Remark \ref{rem2.8}(1)`). -/
theorem measureBSDim_eq_iSup_bsScaleDim {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) (μ : Measure X) :
    measureBSDim F Φ μ =
      ⨆ (ε : ℝ) (_ : 0 < ε), ⨆ (δ : ℝ) (_ : δ ∈ Set.Ioo 0 1),
        ⨅ (H : Set X) (_ : ENNReal.ofReal (1 - δ) ≤ μ H), bsScaleDim F Φ H ε := by
  refine le_antisymm ?_ ?_
  · rcases isEmpty_or_nonempty X with hX | hne
    · rw [measureBSDim_def]
      refine iSup₂_le fun ε hε ↦ (le_iSup₂ (f := fun e (_ : 0 < e) ↦
        ⨆ (δ : ℝ) (_ : δ ∈ Set.Ioo 0 1),
          ⨅ (H : Set X) (_ : ENNReal.ofReal (1 - δ) ≤ μ H), bsScaleDim F Φ H e) ε hε).trans' ?_
      rw [measureBSScaleDim_def]; refine iSup₂_mono fun δ _ ↦ iInf₂_mono fun H _ ↦ ?_
      have : H = ∅ := Set.eq_empty_of_isEmpty H; subst this
      have hzero : altBSScaleDim F Φ ∅ ε = 0 := by
        rw [altBSScaleDim_def]; refine nonpos_iff_eq_zero.mp (iInf₂_le (0 : ℝ≥0) ?_)
        rw [altBSMeasure_def, ENNReal.iSup_eq_zero]; intro N; rw [altBSPremeasure_def]
        exact nonpos_iff_eq_zero.mp ((iInf_le_of_le (fun _ ↦ none)
          (iInf₂_le (fun _ _ h ↦ by simp at h) (empty_subset _))).trans_eq (by simp))
      rw [hzero]; exact zero_le
    have hmin : 0 < minPotential Φ := minPotential_pos hΦ
    rw [measureBSDim_def]; refine iSup₂_le fun ε₀ hε₀ ↦ ?_
    have h_mul : ∀ r : ℝ, r < 1 → 0 < r →
        ENNReal.ofReal r * measureBSScaleDim F Φ μ ε₀ ≤
          ⨆ (ε : ℝ) (_ : 0 < ε), ⨆ (δ : ℝ) (_ : δ ∈ Set.Ioo 0 1),
            ⨅ (H : Set X) (_ : ENNReal.ofReal (1 - δ) ≤ μ H), bsScaleDim F Φ H ε := by
      intro r hr1 hr0
      obtain ⟨η, hη, hη_uc⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_potOsc_zero Φ)
        ((1 - r) * minPotential Φ) (mul_pos (sub_pos.mpr hr1) hmin)
      let ε : ℝ := min (η / 2) (ε₀ / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hη) (half_pos hε₀)
      have hε_lt_ε₀ : ε < ε₀ := (min_le_right _ _).trans_lt (half_lt_self hε₀)
      have hε_lt_η : ε < η := (min_le_left _ _).trans_lt (half_lt_self hη)
      have hosc_lt : potOsc Φ ε < (1 - r) * minPotential Φ := by
        have h1 := hη_uc hε_pos (by rwa [Real.dist_eq, sub_zero, abs_of_pos hε_pos])
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (potOsc_nonneg Φ ε)] at h1
      have hosc_le : potOsc Φ ε ≤ minPotential Φ :=
        (hosc_lt.trans_le (mul_le_of_le_one_left hmin.le (by linarith))).le
      have hr_le : r ≤ 1 - potOsc Φ ε / minPotential Φ := by
        have hdiv : potOsc Φ ε / minPotential Φ ≤ 1 - r := (div_le_iff₀ hmin).mpr hosc_lt.le
        linarith
      rw [measureBSScaleDim_def, ENNReal.mul_iSup]; refine iSup_le fun δ ↦ ?_
      rw [ENNReal.mul_iSup]; refine iSup_le fun hδ ↦ ?_
      have hinf : ENNReal.ofReal r *
          (⨅ (H : Set X) (_ : ENNReal.ofReal (1 - δ) ≤ μ H), altBSScaleDim F Φ H ε₀) ≤
          ⨅ (H : Set X) (_ : ENNReal.ofReal (1 - δ) ≤ μ H), bsScaleDim F Φ H ε := by
        refine le_iInf₂ fun H hH ↦ ?_
        calc ENNReal.ofReal r *
              (⨅ (H' : Set X) (_ : ENNReal.ofReal (1 - δ) ≤ μ H'), altBSScaleDim F Φ H' ε₀)
            ≤ ENNReal.ofReal r * altBSScaleDim F Φ H ε₀ := by gcongr; exact iInf₂_le H hH
          _ ≤ ENNReal.ofReal (1 - potOsc Φ ε / minPotential Φ) * altBSScaleDim F Φ H ε := by
              gcongr; exact altBSScaleDim_antitone_radius F Φ H hε_lt_ε₀.le
          _ ≤ bsScaleDim F Φ H ε := mul_altBSScaleDim_le_bsScaleDim F hΦ H hε_pos hosc_le
      exact hinf.trans <| (le_iSup₂ (f := fun d (_ : d ∈ Set.Ioo 0 1) ↦
        ⨅ (H : Set X) (_ : ENNReal.ofReal (1 - d) ≤ μ H), bsScaleDim F Φ H ε) δ hδ).trans
        (le_iSup₂ (f := fun e (_ : 0 < e) ↦ ⨆ (d : ℝ) (_ : d ∈ Set.Ioo 0 1),
          ⨅ (H : Set X) (_ : ENNReal.ofReal (1 - d) ≤ μ H), bsScaleDim F Φ H e) ε hε_pos)
    rcases eq_or_ne (measureBSScaleDim F Φ μ ε₀) ⊤ with htop | hfin
    · have hhalf := h_mul (1 / 2) (by norm_num) (by norm_num)
      rw [htop, ENNReal.mul_top (by simp)] at hhalf; exact htop ▸ hhalf
    · have htend_mul : Tendsto (fun k : ℕ ↦
          ENNReal.ofReal (1 - 1 / ((k : ℝ) + 2)) * measureBSScaleDim F Φ μ ε₀)
          atTop (𝓝 (1 * measureBSScaleDim F Φ μ ε₀)) :=
        ENNReal.Tendsto.mul_const tendsto_ofReal_one_sub_one_div_add_two (Or.inr hfin)
      rw [one_mul] at htend_mul
      exact le_of_tendsto htend_mul (Eventually.of_forall fun k ↦ h_mul (1 - 1 / ((k : ℝ) + 2))
        (by linarith [one_div_nat_add_pos k 2 zero_lt_two])
        (by have hle : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
            linarith))
  · rw [measureBSDim_def]; refine iSup₂_mono fun ε hε ↦ ?_; rw [measureBSScaleDim_def]
    exact iSup₂_mono fun _ _ ↦ iInf₂_mono fun H _ ↦ bsScaleDim_le_altBSScaleDim F Φ H hε

private lemma katokBSMeasure_antitone_s {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [MeasurableSpace X] [MulAction G X] (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 ≤ Φ x)
    (μ : Measure X) (ε δ : ℝ) : Antitone (fun s : ℝ ↦ katokBSMeasure F Φ μ s ε δ) := by
  intro s₁ s₂ hs
  simp only [katokBSMeasure_def, katokBSPremeasure_def]
  refine iSup_mono fun N ↦ iInf_mono fun u ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦
    tsum_le_tsum fun i ↦ ?_
  cases u i with
  | none => exact le_rfl
  | some p => exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (by nlinarith [orbitPotentialSum_nonneg hΦ (F p.2) p.1]))

/-- Scale-level equality between Katok BS dimension and measure BS dimension
(`Theorem \ref{equ}`, first statement). -/
theorem katokBSScaleDim_eq_measureBSScaleDim {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    (μ : Measure X) [IsProbabilityMeasure μ] {ε : ℝ} (_ : 0 < ε) :
    katokBSScaleDim F Φ μ ε = measureBSScaleDim F Φ μ ε := by
  refine le_antisymm ?_ ?_
  · rw [katokBSScaleDim_def, measureBSScaleDim_def]
    refine iSup₂_le fun δ hδ ↦ ?_
    have hδ' : δ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos hδ.1, by linarith [hδ.2]⟩
    refine (le_iSup₂ (f := fun d (_ : d ∈ Set.Ioo 0 1) ↦
      ⨅ (H : Set X) (_ : ENNReal.ofReal (1 - d) ≤ μ H), altBSScaleDim F Φ H ε)
      (δ / 2) hδ').trans' ?_
    refine le_iInf₂ fun H hH ↦ ?_
    rw [katokBSScaleThreshold_def, altBSScaleDim_def]
    refine iInf₂_mono' fun s hs ↦ ⟨s, nonpos_iff_eq_zero.mp ?_, le_rfl⟩
    rw [← hs, katokBSMeasure_def, altBSMeasure_def]; refine iSup_mono fun N ↦ ?_
    rw [katokBSPremeasure_def, altBSPremeasure_def]
    refine iInf_mono fun u ↦ iInf_mono fun _ ↦ iInf_mono' fun hcov ↦ ⟨?_, le_rfl⟩
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hδ.2])).mpr
      (by linarith [hδ.1])).trans_le (hH.trans (measure_mono hcov))
  · by_cases htop : katokBSScaleDim F Φ μ ε = ⊤
    · exact htop ▸ le_top
    let z : ℝ := (katokBSScaleDim F Φ μ ε).toReal
    have hz_eq : ENNReal.ofReal z = katokBSScaleDim F Φ μ ε := ENNReal.ofReal_toReal htop
    have hz_nonneg : 0 ≤ z := ENNReal.toReal_nonneg
    have h_eta : ∀ η : ℝ, 0 < η → measureBSScaleDim F Φ μ ε ≤ ENNReal.ofReal (z + η) := by
      intro η hη
      let s₀ : ℝ≥0 := ⟨z + η, by positivity⟩
      have hex_cov : ∀ (k N m : ℕ), ∃ u : ℕ → Option (X × ℕ),
          (∀ i p, u i = some p → N ≤ p.2) ∧
          (ENNReal.ofReal (1 - 1 / ((m : ℝ) + 2)) <
            μ (⋃ i, ⋃ p ∈ u i, actionBowenBall (F p.2 : Set G) p.1 ε)) ∧
          (∑' i : ℕ, match u i with
            | none => 0
            | some p => ENNReal.ofReal (Real.exp (-(z + η) * orbitPotentialSum (F p.2) Φ p.1))) <
            ENNReal.ofReal (1 / (((k : ℝ) + 1) * 2 ^ (m + 1))) := by
        intro k N m
        let δm : ℝ := 1 / ((m : ℝ) + 2)
        have hδm : δm ∈ Set.Ioo (0 : ℝ) 1 := ⟨one_div_nat_add_pos m 2 zero_lt_two, by
          have hle : 1 / ((m : ℝ) + 2) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
          dsimp only [δm]; linarith⟩
        have hthr_lt : katokBSScaleThreshold F Φ μ ε δm < (s₀ : ℝ≥0∞) := by
          have hle : katokBSScaleThreshold F Φ μ ε δm ≤ katokBSScaleDim F Φ μ ε := by
            rw [katokBSScaleDim_def]
            exact le_iSup₂ (f := fun d (_ : d ∈ Set.Ioo 0 1) ↦
              katokBSScaleThreshold F Φ μ ε d) δm hδm
          refine hle.trans_lt ?_
          rw [← hz_eq, ← ENNReal.ofReal_coe_nnreal]
          have hs₀_val : (s₀ : ℝ) = z + η := rfl
          rw [hs₀_val]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
        rw [katokBSScaleThreshold_def] at hthr_lt; simp only [iInf_lt_iff] at hthr_lt
        obtain ⟨s', hs'0, hs'lt⟩ := hthr_lt
        have hm0 : katokBSMeasure F Φ μ (z + η) ε δm = 0 := nonpos_iff_eq_zero.mp
          ((katokBSMeasure_antitone_s F (fun x ↦ (hΦ x).le) μ ε δm
            (NNReal.coe_le_coe.mpr (ENNReal.coe_lt_coe.mp hs'lt).le)).trans_eq hs'0)
        have hpre0 : katokBSPremeasure F Φ μ (z + η) N ε δm <
            ENNReal.ofReal (1 / (((k : ℝ) + 1) * 2 ^ (m + 1))) := by
          rw [katokBSMeasure_def] at hm0
          rw [(ENNReal.iSup_eq_zero (f := fun n : ℕ ↦
            katokBSPremeasure F Φ μ (z + η) n ε δm)).mp hm0 N]
          exact ENNReal.ofReal_pos.mpr (by positivity)
        rw [katokBSPremeasure_def] at hpre0; simp only [iInf_lt_iff] at hpre0
        obtain ⟨u, huN, hucov, hucost⟩ := hpre0; exact ⟨u, huN, hucov, hucost⟩
      choose u huN hucov hucost using hex_cov
      let U : ℕ → ℕ → ℕ → Set X := fun k N m ↦
        ⋃ i, ⋃ p ∈ u k N m i, actionBowenBall (F p.2 : Set G) p.1 ε
      have hU_meas : ∀ k N m, MeasurableSet (U k N m) := fun k N m ↦
        (isOpen_iUnion fun i ↦ isOpen_iUnion fun (p : X × ℕ) ↦ isOpen_iUnion fun _ ↦
          isOpen_actionBowenBall (F p.2).finite_toSet p.1 ε).measurableSet
      let H₁ : ℕ → ℕ → Set X := fun k N ↦ ⋃ m : ℕ, U k N m
      have hH₁_meas : ∀ k N, MeasurableSet (H₁ k N) := fun k N ↦ MeasurableSet.iUnion (hU_meas k N)
      let H : Set X := ⋂ k : ℕ, ⋂ N : ℕ, H₁ k N
      have hH_prob : μ H = 1 :=
        measure_iInter_eq_one μ (fun k ↦ MeasurableSet.iInter (hH₁_meas k)) fun k ↦
          measure_iInter_eq_one μ (hH₁_meas k) fun N ↦
            measure_iUnion_eq_one_of_one_sub μ (U k N) fun m ↦ (hucov k N m).le
      have hH_meas0 : altBSMeasure F Φ H (z + η) ε = 0 := by
        rw [altBSMeasure_def, ENNReal.iSup_eq_zero]; intro N
        refine ennreal_eq_zero_of_le_tendsto_zero tendsto_ofReal_one_div_add_one fun k ↦ ?_
        let v : ℕ → Option (X × ℕ) := fun j ↦
          u k N (Nat.pairEquiv.symm j).1 (Nat.pairEquiv.symm j).2
        have hvN : ∀ j p, v j = some p → N ≤ p.2 := fun j p hj ↦ huN k N _ _ _ hj
        have hvcov : H ⊆ ⋃ j, ⋃ p ∈ v j, actionBowenBall (F p.2 : Set G) p.1 ε := by
          intro x hx
          obtain ⟨m, hm⟩ := mem_iUnion.mp (mem_iInter.mp (mem_iInter.mp hx k) N)
          obtain ⟨i, hi⟩ := mem_iUnion.mp hm
          refine mem_iUnion.mpr ⟨Nat.pairEquiv (m, i), ?_⟩; simpa [v] using hi
        rw [altBSPremeasure_def]; refine (iInf_le_of_le v (iInf₂_le hvN hvcov)).trans ?_
        let w : X × ℕ → ℝ≥0∞ := fun p ↦
          ENNReal.ofReal (Real.exp (-(z + η) * orbitPotentialSum (F p.2) Φ p.1))
        have hcost_eq : (∑' j : ℕ, match v j with | none => 0 | some p => w p) =
            ∑' m : ℕ, ∑' i : ℕ, match u k N m i with | none => 0 | some p => w p :=
          (Nat.pairEquiv.symm.tsum_eq
            (fun q : ℕ × ℕ ↦ match u k N q.1 q.2 with | none => 0 | some p => w p)).trans
            tsum_prod'
        change (∑' j : ℕ, match v j with | none => 0 | some p => w p) ≤ _; rw [hcost_eq]
        refine (tsum_le_tsum fun m ↦ (hucost k N m).le.trans_eq
          (ofReal_one_div_mul_two_pow k m)).trans_eq ?_
        rw [ENNReal.tsum_mul_left, tsum_inv_two_pow_succ, mul_one]
      have haltH : altBSScaleDim F Φ H ε ≤ ENNReal.ofReal (z + η) := by
        rw [altBSScaleDim_def]
        exact (iInf₂_le s₀ hH_meas0).trans_eq (ENNReal.ofReal_coe_nnreal).symm
      rw [measureBSScaleDim_def]; refine iSup₂_le fun δ hδ ↦ ?_
      have hδ_le : ENNReal.ofReal (1 - δ) ≤ μ H := by
        rw [hH_prob, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hδ.1])
      exact (iInf₂_le H hδ_le).trans haltH
    exact ge_of_tendsto' (b := measureBSScaleDim F Φ μ ε)
      (hz_eq ▸ tendsto_ofReal_add_one_div_add_one z) fun j : ℕ ↦
      h_eta (1 / ((j : ℝ) + 1)) (one_div_nat_add_pos j 1 zero_lt_one)

/-- Global equality between measure BS dimension and Katok BS dimension
(`Theorem \ref{equ}`, second statement). -/
theorem measureBSDim_eq_katokBSDim {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    measureBSDim F Φ μ = katokBSDim F Φ μ := by
  rw [measureBSDim_def, katokBSDim_def]
  exact iSup_congr fun ε ↦ iSup_congr fun hε ↦ (katokBSScaleDim_eq_measureBSScaleDim F hΦ μ hε).symm

end KatokAndMeasureBS

section LowerMeasureBSBound

private lemma ennreal_le_of_forall_nnreal_lt {a b : ℝ≥0∞}
    (h : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a → (t : ℝ≥0∞) ≤ b) : a ≤ b := by
  by_contra! hgt
  obtain ⟨x, hbx, hxa⟩ := exists_between hgt
  lift x to ℝ≥0 using (hxa.trans_le le_top).ne
  exact not_lt_of_ge (h x hxa) hbx

/-- Katok BS dimension bounds lower measure-theoretic BS dimension from above
(`Proposition \ref{prop 2.5}`). -/
theorem lowerMeasureBSDim_le_katokBSDim {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {F : ℕ → Finset G} (hF : ∀ n, (F n).Nonempty)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) (μ : Measure X) [IsProbabilityMeasure μ] :
    lowerMeasureBSDim F Φ μ ≤ katokBSDim F Φ μ := by
  by_cases hkatok_top : katokBSDim F Φ μ = ⊤
  · exact hkatok_top ▸ le_top
  have hne : Nonempty X := by
    by_contra! hempty
    have huniv : (Set.univ : Set X) = ∅ := Set.eq_empty_of_isEmpty _
    exact one_ne_zero (by rw [← measure_univ (μ := μ), huniv, measure_empty] : (1 : ℝ≥0∞) = 0)
  have hmin : 0 < minPotential Φ := minPotential_pos hΦ
  have hscale : ∀ ε : ℝ, 0 < ε →
      lowerMeasureBSDimAtScale F Φ μ (2 * ε) ≤
        ENNReal.ofReal (1 + potOsc Φ ε / minPotential Φ) * katokBSDim F Φ μ := by
    intro ε hε
    let c : ℝ := 1 + potOsc Φ ε / minPotential Φ
    have hc_ge1 : 1 ≤ c := le_add_of_nonneg_right (div_nonneg (potOsc_nonneg Φ ε) hmin.le)
    have hc_pos : 0 < c := by linarith
    refine ennreal_le_of_forall_nnreal_lt fun b hb ↦ ?_
    rcases eq_or_ne b 0 with rfl | hb0
    · simp
    let s : ℝ := (b : ℝ)
    have hs_pos : 0 < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb0)
    have hb_eq : ENNReal.ofReal s = (b : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    let E : ℕ → Set X := fun N ↦ {x : X | ∀ n ≥ N,
      μ (actionBowenBall (F n : Set G) x (2 * ε)) <
        ENNReal.ofReal (Real.exp (-s * orbitPotentialSum (F n) Φ x))}
    let A : Set X := {x : X | ENNReal.ofReal s < lowerLocalMeasureBSAtScale F Φ μ (2 * ε) x}
    have hA_pos : 0 < μ A := by
      by_contra! hA0
      have hae : ∀ᵐ x ∂μ, lowerLocalMeasureBSAtScale F Φ μ (2 * ε) x ≤ ENNReal.ofReal s := by
        rw [ae_iff, show {x : X | ¬lowerLocalMeasureBSAtScale F Φ μ (2 * ε) x ≤ ENNReal.ofReal s} =
          A by ext x; exact not_le]
        exact nonpos_iff_eq_zero.mp hA0
      have hlint : lowerMeasureBSDimAtScale F Φ μ (2 * ε) ≤ ENNReal.ofReal s := by
        rw [lowerMeasureBSDimAtScale_def]
        exact (lintegral_mono_ae hae).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
      exact (hb_eq ▸ hb).not_ge hlint
    have hA_sub : A ⊆ ⋃ N : ℕ, E N := by
      intro x hx
      rw [mem_ofPred_eq, lowerLocalMeasureBSAtScale_def] at hx
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hx)
      refine mem_iUnion.mpr ⟨N₀, fun n hn ↦ ?_⟩
      have hrat := hN₀ n hn; rw [localMeasureBSRatio_def] at hrat
      let Φn : ℝ := orbitPotentialSum (F n) Φ x
      have hΦn_pos : 0 < Φn := (mul_pos (Nat.cast_pos.mpr (hF n).card_pos) hmin).trans_le
        (card_mul_minPotential_le_orbitPotentialSum (F n) Φ x)
      have hprod_lt : ENNReal.ofReal (s * Φn) <
          (-ENNReal.log (μ (actionBowenBall (F n : Set G) x (2 * ε)))).toENNReal := by
        rw [ENNReal.ofReal_mul hs_pos.le]
        exact (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr hΦn_pos).ne')
          (Or.inl ENNReal.ofReal_ne_top)).mp hrat
      let m : ℝ≥0∞ := μ (actionBowenBall (F n : Set G) x (2 * ε))
      rcases eq_or_ne m 0 with hm0 | hm_ne0
      · change m < _; rw [hm0]; exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
      have hm_top : m ≠ ⊤ := ((measure_mono (subset_univ _)).trans_eq measure_univ |>.trans_lt
        ENNReal.one_lt_top).ne
      have hm_pos : 0 < m.toReal := ENNReal.toReal_pos hm_ne0 hm_top
      rw [show -ENNReal.log m = ((-Real.log m.toReal : ℝ) : EReal) by
        rw [ENNReal.log_pos_real hm_ne0 hm_top, ← EReal.coe_neg]] at hprod_lt
      have hneg_pos : 0 < -Real.log m.toReal := by
        by_contra! hle
        rw [EReal.toENNReal_eq_zero_iff.mpr (EReal.coe_nonpos.mpr hle)] at hprod_lt
        exact not_lt_of_ge bot_le hprod_lt
      have hcoe : ((-Real.log m.toReal : ℝ) : EReal).toENNReal =
          ENNReal.ofReal (-Real.log m.toReal) := rfl
      rw [hcoe, ENNReal.ofReal_lt_ofReal_iff hneg_pos] at hprod_lt
      have hexp : m.toReal < Real.exp (-s * Φn) := by rw [← Real.log_lt_iff_lt_exp hm_pos]; linarith
      change m < ENNReal.ofReal (Real.exp (-s * Φn))
      rw [← ENNReal.ofReal_toReal hm_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr hexp
    have hex_N₀ : ∃ N₀ : ℕ, 0 < μ (E N₀) := by
      by_contra! hAll0
      have hE0 : ∀ N : ℕ, μ (E N) = 0 := fun N ↦ nonpos_iff_eq_zero.mp (hAll0 N)
      exact hA_pos.ne' (nonpos_iff_eq_zero.mp ((measure_mono hA_sub).trans
        ((measure_iUnion_le E).trans (by rw [tsum_congr hE0, tsum_zero]))))
    obtain ⟨N₀, hN₀_pos⟩ := hex_N₀
    have hE_top : μ (E N₀) ≠ ⊤ :=
      ((measure_mono (subset_univ _)).trans_eq measure_univ |>.trans_lt ENNReal.one_lt_top).ne
    let δ₀ : ℝ := (μ (E N₀)).toReal / 2
    have hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos (ENNReal.toReal_pos hN₀_pos.ne' hE_top), by
      have hle1 : (μ (E N₀)).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using (measure_mono (subset_univ (E N₀))).trans_eq measure_univ)
      dsimp only [δ₀]; linarith⟩
    have hthr : ENNReal.ofReal (s / c) ≤ katokBSScaleThreshold F Φ μ ε δ₀ := by
      rw [katokBSScaleThreshold_def]; refine le_iInf₂ fun t ht ↦ ?_
      have hpre0 : katokBSPremeasure F Φ μ (t : ℝ) N₀ ε δ₀ < ENNReal.ofReal δ₀ := by
        rw [katokBSMeasure_def] at ht
        rw [ENNReal.iSup_eq_zero.mp ht N₀]; exact ENNReal.ofReal_pos.mpr hδ₀.1
      rw [katokBSPremeasure_def] at hpre0; simp only [iInf_lt_iff] at hpre0
      obtain ⟨u, huN, hucov, hucost⟩ := hpre0
      let V : Set X := ⋃ i, ⋃ p ∈ u i, actionBowenBall (F p.2 : Set G) p.1 ε
      have hV_meas : MeasurableSet V :=
        (isOpen_iUnion fun i ↦ isOpen_iUnion fun (p : X × ℕ) ↦ isOpen_iUnion fun _ ↦
          isOpen_actionBowenBall (F p.2).finite_toSet p.1 ε).measurableSet
      have hVc_lt : μ Vᶜ < ENNReal.ofReal δ₀ := by
        have hsum : μ V + μ Vᶜ = ENNReal.ofReal (1 - δ₀) + ENNReal.ofReal δ₀ := by
          have h1 : μ V + μ Vᶜ = 1 := by
            rw [measure_compl hV_meas (measure_ne_top μ V), measure_univ,
              add_tsub_cancel_of_le ((measure_mono (subset_univ V)).trans_eq measure_univ)]
          rw [h1, ← ENNReal.ofReal_add (by linarith [hδ₀.2]) hδ₀.1.le, sub_add_cancel,
            ENNReal.ofReal_one]
        by_contra! hge
        refine lt_irrefl (μ V + μ Vᶜ) ?_
        calc μ V + μ Vᶜ = ENNReal.ofReal (1 - δ₀) + ENNReal.ofReal δ₀ := hsum
          _ < μ V + ENNReal.ofReal δ₀ := ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hucov
          _ ≤ μ V + μ Vᶜ := add_le_add_right hge _
      have hEV_ge : ENNReal.ofReal δ₀ ≤ μ (E N₀ ∩ V) := by
        have hsub : E N₀ ⊆ (E N₀ ∩ V) ∪ Vᶜ := fun x hx ↦ by
          by_cases hxV : x ∈ V
          · exact Or.inl ⟨hx, hxV⟩
          · exact Or.inr hxV
        have h1 : ENNReal.ofReal δ₀ + ENNReal.ofReal δ₀ = μ (E N₀) := by
          rw [← ENNReal.ofReal_add hδ₀.1.le hδ₀.1.le,
            show δ₀ + δ₀ = (μ (E N₀)).toReal by dsimp only [δ₀]; ring, ENNReal.ofReal_toReal hE_top]
        by_contra! hlt
        refine lt_irrefl (μ (E N₀)) ?_
        calc μ (E N₀) ≤ μ (E N₀ ∩ V) + μ Vᶜ := (measure_mono hsub).trans (measure_union_le _ _)
          _ < ENNReal.ofReal δ₀ + ENNReal.ofReal δ₀ := ENNReal.add_lt_add hlt hVc_lt
          _ = μ (E N₀) := h1
      have hsc_le_t : s / c ≤ (t : ℝ) := by
        by_contra! ht_lt
        have hterm : ∀ i : ℕ,
            μ (E N₀ ∩ ⋃ p ∈ u i, actionBowenBall (F p.2 : Set G) p.1 ε) ≤
              match u i with
              | none => 0
              | some p =>
                  ENNReal.ofReal (Real.exp (-(t : ℝ) * orbitPotentialSum (F p.2) Φ p.1)) := by
          intro i; cases hpi : u i with
          | none => simp
          | some p =>
            rw [show (⋃ q ∈ (some p : Option (X × ℕ)),
                actionBowenBall (F q.2 : Set G) q.1 ε) =
                actionBowenBall (F p.2 : Set G) p.1 ε by ext z; simp]
            rcases (E N₀ ∩ actionBowenBall (F p.2 : Set G) p.1 ε).eq_empty_or_nonempty with
              hemp | ⟨y, hyE, hyB⟩
            · simp [hemp]
            have hyB' : p.1 ∈ actionBowenBall (F p.2 : Set G) y ε := fun g hg ↦ by
              rw [dist_comm]; exact mem_actionBowenBall_iff.mp hyB g hg
            have hy_closed : p.1 ∈ actionBowenClosedBall (F p.2 : Set G) y ε :=
              mem_actionBowenClosedBall_iff.mpr fun g hg ↦ by
                rw [dist_comm]; exact (mem_actionBowenBall_iff.mp hyB g hg).le
            have hosc := abs_orbitPotentialSum_sub_le (F p.2) Φ hε hy_closed
            have hdiv : ((F p.2).card : ℝ) ≤ orbitPotentialSum (F p.2) Φ y / minPotential Φ :=
              (le_div_iff₀ hmin).mpr (card_mul_minPotential_le_orbitPotentialSum (F p.2) Φ y)
            have hosc_bound : ((F p.2).card : ℝ) * potOsc Φ ε ≤
                (potOsc Φ ε / minPotential Φ) * orbitPotentialSum (F p.2) Φ y := by
              have hm := mul_le_mul_of_nonneg_right hdiv (potOsc_nonneg Φ ε)
              linarith [show orbitPotentialSum (F p.2) Φ y / minPotential Φ * potOsc Φ ε =
                potOsc Φ ε / minPotential Φ * orbitPotentialSum (F p.2) Φ y from by ring]
            have hpot_le : orbitPotentialSum (F p.2) Φ p.1 ≤ c * orbitPotentialSum (F p.2) Φ y := by
              have h1 :=
                le_abs_self (orbitPotentialSum (F p.2) Φ p.1 - orbitPotentialSum (F p.2) Φ y)
              dsimp only [c]; linarith
            have hexp_le : -s * orbitPotentialSum (F p.2) Φ y ≤
                -(t : ℝ) * orbitPotentialSum (F p.2) Φ p.1 := by
              have ht_mul : (t : ℝ) * orbitPotentialSum (F p.2) Φ p.1 ≤
                  (s / c) * (c * orbitPotentialSum (F p.2) Φ y) :=
                mul_le_mul ht_lt.le hpot_le
                  (orbitPotentialSum_nonneg (fun z ↦ (hΦ z).le) (F p.2) p.1) (by positivity)
              have hsc_cancel : (s / c) * (c * orbitPotentialSum (F p.2) Φ y) =
                  s * orbitPotentialSum (F p.2) Φ y := by field_simp [hc_pos.ne']
              linarith
            exact ((measure_mono inter_subset_right).trans
              ((measure_mono (actionBowenBall_subset_of_mem hyB')).trans
                (hyE p.2 (huN i p hpi)).le)).trans
              (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp_le))
        have hEV_le : μ (E N₀ ∩ V) ≤ ∑' i : ℕ, match u i with
            | none => 0
            | some p => ENNReal.ofReal (Real.exp (-(t : ℝ) * orbitPotentialSum (F p.2) Φ p.1)) := by
          rw [show E N₀ ∩ V = ⋃ i, (E N₀ ∩ ⋃ p ∈ u i, actionBowenBall (F p.2 : Set G) p.1 ε) by
            dsimp only [V]; rw [inter_iUnion]]
          exact (measure_iUnion_le _).trans (tsum_le_tsum hterm)
        exact not_lt_of_ge (hEV_ge.trans hEV_le) hucost
      rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hsc_le_t
    have hthr_le_katok : katokBSScaleThreshold F Φ μ ε δ₀ ≤ katokBSDim F Φ μ := by
      have h1 : katokBSScaleThreshold F Φ μ ε δ₀ ≤ katokBSScaleDim F Φ μ ε := by
        rw [katokBSScaleDim_def]
        exact le_iSup₂ (f := fun d (_ : d ∈ Set.Ioo 0 1) ↦
          katokBSScaleThreshold F Φ μ ε d) δ₀ hδ₀
      refine h1.trans ?_
      rw [katokBSDim_def]; exact le_iSup₂ (f := fun e (_ : 0 < e) ↦ katokBSScaleDim F Φ μ e) ε hε
    calc (b : ℝ≥0∞) = ENNReal.ofReal c * ENNReal.ofReal (s / c) := by
          rw [← ENNReal.ofReal_mul hc_pos.le, mul_div_cancel₀ _ hc_pos.ne', hb_eq]
      _ ≤ ENNReal.ofReal c * katokBSDim F Φ μ := by gcongr; exact hthr.trans hthr_le_katok
  have htend_lhs : Tendsto (fun ε : ℝ ↦ lowerMeasureBSDimAtScale F Φ μ (2 * ε)) (𝓝[>] 0)
      (𝓝 (lowerMeasureBSDim F Φ μ)) := by
    refine (tendsto_lowerMeasureBSDimAtScale F Φ μ).comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hc : ContinuousWithinAt (fun ε : ℝ ↦ (2 : ℝ) * ε) (Set.Ioi 0) 0 :=
        (continuous_const.mul continuous_id).continuousWithinAt
      rwa [ContinuousWithinAt, mul_zero] at hc
    · filter_upwards [self_mem_nhdsWithin] with ε hε; exact mul_pos two_pos hε
  have htend_rhs : Tendsto (fun ε : ℝ ↦
      ENNReal.ofReal (1 + potOsc Φ ε / minPotential Φ) * katokBSDim F Φ μ) (𝓝[>] 0)
      (𝓝 (1 * katokBSDim F Φ μ)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr hkatok_top)
    have hlim : Tendsto (fun ε : ℝ ↦ 1 + potOsc Φ ε / minPotential Φ) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.add ((tendsto_potOsc_zero Φ).div_const (minPotential Φ))
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp hlim
  rw [one_mul] at htend_rhs
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs
    (eventually_nhdsWithin_of_forall fun ε hε ↦ hscale ε hε)

/-- Measure BS dimension bounds lower measure-theoretic BS dimension from above. -/
theorem lowerMeasureBSDim_le_measureBSDim {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {F : ℕ → Finset G} (hF : ∀ n, (F n).Nonempty)
    {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x) (μ : Measure X) [IsProbabilityMeasure μ] :
    lowerMeasureBSDim F Φ μ ≤ measureBSDim F Φ μ :=
  (lowerMeasureBSDim_le_katokBSDim hF hΦ μ).trans (measureBSDim_eq_katokBSDim F hΦ μ).symm.le

end LowerMeasureBSBound

section InverseVariationalPrinciple

/-- Scale-level inverse variational principle for BS dimension (`Theorem \ref{inverse}`,
fourth equality): `sup_{ε > 0} inf_{μ H = 1} bsScaleDim F Φ H ε = measureBSDim F Φ μ`. -/
theorem iSup_iInf_bsScaleDim_eq_measureBSDim {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    (⨆ (ε : ℝ) (_ : 0 < ε), ⨅ (H : Set X) (_ : μ H = 1), bsScaleDim F Φ H ε) =
      measureBSDim F Φ μ := by
  refine le_antisymm ?_ ?_
  · by_cases htop : measureBSDim F Φ μ = ⊤
    · exact htop ▸ le_top
    let S : ℝ≥0∞ := measureBSDim F Φ μ
    have h_eta : ∀ η : ℝ, 0 < η →
        (⨆ (ε : ℝ) (_ : 0 < ε), ⨅ (H : Set X) (_ : μ H = 1), bsScaleDim F Φ H ε) ≤
          S + ENNReal.ofReal η := by
      intro η hη; refine iSup₂_le fun ε hε ↦ ?_
      have hex_H : ∀ k : ℕ, ∃ H : Set X,
          ENNReal.ofReal (1 - 1 / ((k : ℝ) + 2)) ≤ μ H ∧
          bsScaleDim F Φ H ε < S + ENNReal.ofReal η := by
        intro k
        let δk : ℝ := 1 / ((k : ℝ) + 2)
        have hδk : δk ∈ Set.Ioo (0 : ℝ) 1 := ⟨one_div_nat_add_pos k 2 zero_lt_two, by
          have hle : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
          dsimp only [δk]; linarith⟩
        have hinf_lt : (⨅ (H : Set X) (_ : ENNReal.ofReal (1 - δk) ≤ μ H),
            altBSScaleDim F Φ H ε) < S + ENNReal.ofReal η := by
          have h1 : (⨅ (H : Set X) (_ : ENNReal.ofReal (1 - δk) ≤ μ H),
              altBSScaleDim F Φ H ε) ≤ measureBSScaleDim F Φ μ ε := by
            rw [measureBSScaleDim_def]
            exact le_iSup₂ (f := fun d (_ : d ∈ Set.Ioo 0 1) ↦
              ⨅ (H : Set X) (_ : ENNReal.ofReal (1 - d) ≤ μ H), altBSScaleDim F Φ H ε) δk hδk
          have h2 : measureBSScaleDim F Φ μ ε ≤ S := by
            dsimp only [S]; rw [measureBSDim_def]
            exact le_iSup₂ (f := fun e (_ : 0 < e) ↦ measureBSScaleDim F Φ μ e) ε hε
          exact (h1.trans h2).trans_lt
            (ENNReal.lt_add_right htop (ENNReal.ofReal_pos.mpr hη).ne')
        simp only [iInf_lt_iff] at hinf_lt
        obtain ⟨H, hH_meas, hH_dim⟩ := hinf_lt
        exact ⟨H, hH_meas, (bsScaleDim_le_altBSScaleDim F Φ H hε).trans_lt hH_dim⟩
      choose H hH_meas hH_dim using hex_H
      let U : Set X := ⋃ k : ℕ, H k
      have hU_prob : μ U = 1 := measure_iUnion_eq_one_of_one_sub μ H hH_meas
      have hU_dim : bsScaleDim F Φ U ε ≤ S + ENNReal.ofReal η := by
        dsimp only [U]; rw [bsScaleDim_iUnion_eq_iSup F (fun x ↦ (hΦ x).le) H hε]
        exact iSup_le fun k ↦ (hH_dim k).le
      exact (iInf₂_le U hU_prob).trans hU_dim
    exact ge_of_tendsto'
      (b := ⨆ (ε : ℝ) (_ : 0 < ε), ⨅ (H : Set X) (_ : μ H = 1), bsScaleDim F Φ H ε)
      (tendsto_add_ofReal_one_div_add_one S) fun m : ℕ ↦
      h_eta (1 / ((m : ℝ) + 1)) (one_div_nat_add_pos m 1 zero_lt_one)
  · rw [measureBSDim_eq_iSup_bsScaleDim F hΦ μ]
    refine iSup₂_mono fun ε hε ↦ iSup₂_le fun δ hδ ↦ le_iInf₂ fun H hH ↦ ?_
    have hδ_le : ENNReal.ofReal (1 - δ) ≤ μ H := by
      rw [hH, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hδ.1])
    exact iInf₂_le H hδ_le

/-- Scale limit `lim_{ε → 0⁺} inf_{μ H = 1} bsScaleDim F Φ H ε = measureBSDim F Φ μ`. -/
theorem tendsto_iInf_bsScaleDim {G X : Type*} [Monoid G] [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    Tendsto (fun ε : ℝ ↦ ⨅ (H : Set X) (_ : μ H = 1), bsScaleDim F Φ H ε) (𝓝[>] 0)
      (𝓝 (measureBSDim F Φ μ)) := by
  rw [← iSup_iInf_bsScaleDim_eq_measureBSDim F hΦ μ]
  refine tendsto_nhdsWithin_Ioi_of_antitoneOn fun ε₁ hε₁ ε₂ hε₂ hε ↦ ?_
  exact iInf₂_mono fun H _ ↦ bsScaleDim_antitoneOn_radius F Φ H hε₁ hε₂ hε

/-- Inverse variational principle for BS dimension (`Theorem \ref{inverse}`, third equality):
`measureBSDim F Φ μ = inf_{μ H = 1} bsDim F Φ H`. -/
theorem measureBSDim_eq_iInf_bsDim {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    measureBSDim F Φ μ = ⨅ (H : Set X) (_ : μ H = 1), bsDim F Φ H := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun H hH ↦ ?_
    rw [measureBSDim_eq_iSup_bsScaleDim F hΦ μ]
    refine iSup₂_le fun ε hε ↦ iSup₂_le fun δ hδ ↦ ?_
    have hδ_le : ENNReal.ofReal (1 - δ) ≤ μ H := by
      rw [hH, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hδ.1])
    calc (⨅ (H' : Set X) (_ : ENNReal.ofReal (1 - δ) ≤ μ H'), bsScaleDim F Φ H' ε)
        ≤ bsScaleDim F Φ H ε := iInf₂_le H hδ_le
      _ ≤ bsDim F Φ H := by
          rw [bsDim_def]; exact le_iSup₂ (f := fun e (_ : 0 < e) ↦ bsScaleDim F Φ H e) ε hε
  · by_cases htop : measureBSDim F Φ μ = ⊤
    · exact htop ▸ le_top
    let S : ℝ≥0∞ := measureBSDim F Φ μ
    have h_eta : ∀ η : ℝ, 0 < η →
        (⨅ (H : Set X) (_ : μ H = 1), bsDim F Φ H) ≤ S + ENNReal.ofReal η := by
      intro η hη
      have hex_G : ∀ j : ℕ, ∃ G_j : Set X,
          MeasurableSet G_j ∧ μ G_j = 1 ∧
          bsScaleDim F Φ G_j (1 / ((j : ℝ) + 1)) ≤ S + ENNReal.ofReal η := by
        intro j
        let εj : ℝ := 1 / ((j : ℝ) + 1)
        have hεj : 0 < εj := one_div_nat_add_pos j 1 zero_lt_one
        have hinf_lt : (⨅ (H : Set X) (_ : μ H = 1), bsScaleDim F Φ H εj) <
            S + ENNReal.ofReal η := by
          have hle : (⨅ (H : Set X) (_ : μ H = 1), bsScaleDim F Φ H εj) ≤ S := by
            dsimp only [S]; rw [← iSup_iInf_bsScaleDim_eq_measureBSDim F hΦ μ]
            exact le_iSup₂ (f := fun e (_ : 0 < e) ↦
              ⨅ (H : Set X) (_ : μ H = 1), bsScaleDim F Φ H e) εj hεj
          exact hle.trans_lt (ENNReal.lt_add_right htop (ENNReal.ofReal_pos.mpr hη).ne')
        simp only [iInf_lt_iff] at hinf_lt
        obtain ⟨Hj, hHj_prob, hHj_dim⟩ := hinf_lt
        obtain ⟨Gj, hGj_meas, hHj_sub, hGj_dim⟩ :=
          exists_measurableSet_superset_bsScaleDim_eq F (fun x ↦ (hΦ x).le) Hj hεj
        have hGj_prob : μ Gj = 1 :=
          le_antisymm ((measure_mono (subset_univ _)).trans_eq measure_univ)
            (hHj_prob ▸ measure_mono hHj_sub)
        exact ⟨Gj, hGj_meas, hGj_prob, (hGj_dim ▸ hHj_dim).le⟩
      choose G_j hG_meas hG_prob hG_dim using hex_G
      let G : Set X := ⋂ j : ℕ, G_j j
      have hG_inter_prob : μ G = 1 := measure_iInter_eq_one μ hG_meas hG_prob
      have hG_bsDim : bsDim F Φ G ≤ S + ENNReal.ofReal η := by
        rw [bsDim_def]; refine iSup₂_le fun ε hε ↦ ?_
        obtain ⟨j, hle⟩ := exists_nat_one_div_add_one_le hε
        calc bsScaleDim F Φ G ε
            ≤ bsScaleDim F Φ G (1 / ((j : ℝ) + 1)) :=
              bsScaleDim_antitoneOn_radius F Φ G (one_div_nat_add_pos j 1 zero_lt_one) hε hle
          _ ≤ bsScaleDim F Φ (G_j j) (1 / ((j : ℝ) + 1)) :=
              bsScaleDim_mono F Φ (iInter_subset _ j) _
          _ ≤ S + ENNReal.ofReal η := hG_dim j
      exact (iInf₂_le G hG_inter_prob).trans hG_bsDim
    exact ge_of_tendsto' (b := ⨅ (H : Set X) (_ : μ H = 1), bsDim F Φ H)
      (tendsto_add_ofReal_one_div_add_one S) fun m : ℕ ↦
      h_eta (1 / ((m : ℝ) + 1)) (one_div_nat_add_pos m 1 zero_lt_one)

/-- Complete inverse variational principle for BS dimension (`Theorem \ref{inverse}`,
`= \ref{m2}`). -/
theorem inverse_variational_principle_bsDim {G X : Type*} [Monoid G] [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (F : ℕ → Finset G) {Φ : C(X, ℝ)} (hΦ : ∀ x, 0 < Φ x)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    measureBSDim F Φ μ = katokBSDim F Φ μ ∧
      measureBSDim F Φ μ = ⨅ (H : Set X) (_ : μ H = 1), bsDim F Φ H ∧
      measureBSDim F Φ μ =
        ⨆ (ε : ℝ) (_ : 0 < ε), ⨅ (H : Set X) (_ : μ H = 1), bsScaleDim F Φ H ε :=
  ⟨measureBSDim_eq_katokBSDim F hΦ μ,
    measureBSDim_eq_iInf_bsDim F hΦ μ,
    (iSup_iInf_bsScaleDim_eq_measureBSDim F hΦ μ).symm⟩

end InverseVariationalPrinciple

end Papers.arxiv_2507_00703
