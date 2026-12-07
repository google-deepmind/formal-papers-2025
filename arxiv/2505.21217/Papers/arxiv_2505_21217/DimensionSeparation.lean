module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth J. Falconer, Shuqin Zhang,
   "Frostman and Fourier characterisations of fractal dimensions", arXiv:2505.21217v2,
   https://arxiv.org/abs/2505.21217v1, DOI: https://doi.org/10.1007/s00209-026-03961-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.PackingMeasure
public import PaperLib.Topology.MetricSpace.AssouadDimension
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Papers.arxiv_2505_21217.Defs

import Papers.arxiv_2505_21217.Correlation
import Papers.arxiv_2505_21217.ExampleModifiedLowerBox
import Papers.arxiv_2505_21217.ExampleUpperCorrelation
import Papers.arxiv_2505_21217.ModifiedLowerBoxInequality
import Papers.arxiv_2505_21217.PackingDimEquiv
import Papers.arxiv_2505_21217.UpperCorrelation

/-!
# Relationships Between Fractal Dimensions and Separation Results

Formalization of the dimension inequality diagram, Proposition 3.1 (`\label{ine}`, `\label{ineqs}`),
the incomparability of upper correlation dimension and packing dimension with lower box-counting
dimension, Proposition 3.4 (simultaneous separation of modified lower box, upper correlation, and
packing dimensions), and the Section 2.1 incomparability of upper correlation dimension and lower
Minkowski dimension for Borel probability measures from Falconer and Zhang, *Frostman and Fourier
characterisations of fractal dimensions*.

All results in this file are proved under standard Lean axioms.

## Main declarations

- `upperCorrelationDimSet_le_packingDim`: general upper bound $\overline{\dim}_{\mathrm{C}} E \le
  \dim_{\mathrm{P}} E$ on any separable Borel metric space.
- `modifiedLowerBoxDim_le_upperCorrelationDimSet_and_le_packingDim_of_analyticSet` and
  `modifiedLowerBoxDim_le_upperCorrelationDimSet_and_le_packingDim`: Proposition 3.1
  ($\underline{\dim}_{\mathrm{MB}} E \le \overline{\dim}_{\mathrm{C}} E \le \dim_{\mathrm{P}} E$).
- `dimension_diagram_of_analyticSet` and `dimension_diagram_of_isBounded`: the full Section 3.1
  dimension inequality diagram, including $\overline{\dim}_{\mathrm{B}} E \le \dim_{\mathrm{A}} E$
  for bounded sets.
- `exists_countable_compact_upperCorrelationDimSet_lt_lowerBoxDim`,
  `incomparable_upperCorrelationDimSet_lowerBoxDim`, and `incomparable_lowerBoxDim_packingDim`:
  countable compact witness $\{0\} \cup \{1/(n+1) : n \in \mathbb{N}\}$ embedded in $\mathbb{R}^d$
  and bilateral incomparability results.
- `exists_compact_modifiedLowerBoxDim_upperCorrelationDimSet_packingDim`: Proposition 3.4,
  realizing any triple $0 < a < b < c < 1$ as $(\underline{\dim}_{\mathrm{MB}} E,
  \overline{\dim}_{\mathrm{C}} E, \dim_{\mathrm{P}} E)$ on a compact set $E \subseteq \mathbb{R}^d$.
- `incomparable_upperCorrelationDim_lowerMinkowskiDimMeasure`: bilateral incomparability of
  $\overline{\dim}_{\mathrm{C}} \mu$ and $\underline{\dim}_{\mathrm{M}} \mu$ for Borel probability
  measures on $\mathbb{R}^d$ ($d \ge 1$).

## Source correspondence

Corresponds to `FalconerZhang-MZ-05-01-26.tex`, §2.1 (lines
315–318), §3.1 (lines 627–657), and §3.2, Proposition 3.4 (lines 944–953).
-/

public section

namespace Papers.arxiv_2505_21217

open Bornology Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### 1. Upper Bound by Packing Dimension and Double Inequality -/

section PropositionInequalities

/-- On any separable metric space equipped with a Borel-compatible measurable space, the upper
correlation dimension of an arbitrary subset is bounded above by its packing dimension:
$$\overline{\dim}_{\mathrm{C}} E \le \dim_{\mathrm{P}} E.$$ -/
theorem upperCorrelationDimSet_le_packingDim {X : Type*} [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (E : Set X) :
    upperCorrelationDimSet E ≤ Metric.packingDim E := by
  rw [upperCorrelationDimSet_eq_iSup_limsup_iInf_mem]
  refine iSup₂_le fun μ hμ ↦ ?_
  have : IsProbabilityMeasure μ := hμ.1
  have hμE : 0 < μ E := by
    rw [measure_eq_one_of_mem_probMeasuresOn hμ]
    exact zero_lt_one
  refine le_packingDim_of_forall_le_limsup_scaleLogRatio_ennreal hμE fun x hx ↦ ?_
  exact Filter.limsup_le_limsup (Filter.Eventually.of_forall fun r ↦ iInf₂_le x hx)

/-- Every analytic subset $E \subseteq \mathbb{R}^d$ satisfies
$$\underline{\dim}_{\mathrm{MB}} E \le \overline{\dim}_{\mathrm{C}} E \le \dim_{\mathrm{P}} E.$$ -/
theorem modifiedLowerBoxDim_le_upperCorrelationDimSet_and_le_packingDim_of_analyticSet
    {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} (hE : AnalyticSet E) :
    modifiedLowerBoxDim E ≤ upperCorrelationDimSet E ∧
      upperCorrelationDimSet E ≤ Metric.packingDim E :=
  ⟨modifiedLowerBoxDim_le_upperCorrelationDimSet_of_analyticSet hE,
    upperCorrelationDimSet_le_packingDim E⟩

/-- Every Borel subset $E \subseteq \mathbb{R}^d$ satisfies
$$\underline{\dim}_{\mathrm{MB}} E \le \overline{\dim}_{\mathrm{C}} E \le \dim_{\mathrm{P}} E.$$ -/
theorem modifiedLowerBoxDim_le_upperCorrelationDimSet_and_le_packingDim
    {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    modifiedLowerBoxDim E ≤ upperCorrelationDimSet E ∧
      upperCorrelationDimSet E ≤ Metric.packingDim E :=
  modifiedLowerBoxDim_le_upperCorrelationDimSet_and_le_packingDim_of_analyticSet hE.analyticSet

end PropositionInequalities

/-! ### 2. Full Dimension Inequality Diagram -/

section DimensionDiagram

/-- Full dimension inequality diagram for every analytic subset $E \subseteq \mathbb{R}^d$:
$$\dim_{\mathrm{H}} E = \underline{\dim}_{\mathrm{C}} E \le \underline{\dim}_{\mathrm{MB}} E
  \le \underline{\dim}_{\mathrm{B}} E \le \overline{\dim}_{\mathrm{B}} E$$
and
$$\underline{\dim}_{\mathrm{MB}} E \le \overline{\dim}_{\mathrm{C}} E \le \dim_{\mathrm{P}} E
  = \overline{\dim}_{\mathrm{MB}} E \le \overline{\dim}_{\mathrm{B}} E.$$ -/
theorem dimension_diagram_of_analyticSet {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : AnalyticSet E) :
    dimH E = lowerCorrelationDimSet E ∧
      lowerCorrelationDimSet E ≤ modifiedLowerBoxDim E ∧
      modifiedLowerBoxDim E ≤ lowerBoxDim E ∧
      lowerBoxDim E ≤ upperBoxDim E ∧
      modifiedLowerBoxDim E ≤ upperCorrelationDimSet E ∧
      upperCorrelationDimSet E ≤ Metric.packingDim E ∧
      Metric.packingDim E = modifiedUpperBoxDim E ∧
      modifiedUpperBoxDim E ≤ upperBoxDim E := by
  have hdimH : dimH E = lowerCorrelationDimSet E :=
    dimH_eq_lowerCorrelationDimSet_of_analyticSet hE
  refine ⟨hdimH, hdimH ▸ dimH_le_modifiedLowerBoxDim E,
    modifiedLowerBoxDim_le_lowerBoxDim E, lowerBoxDim_le_upperBoxDim E,
    modifiedLowerBoxDim_le_upperCorrelationDimSet_of_analyticSet hE,
    upperCorrelationDimSet_le_packingDim E, packingDim_eq_modifiedUpperBoxDim E,
    modifiedUpperBoxDim_le_upperBoxDim E⟩

/-- Full dimension inequality diagram for every bounded analytic (in particular bounded Borel)
subset $E \subseteq \mathbb{R}^d$, adjoining the Assouad dimension upper bound
$\overline{\dim}_{\mathrm{B}} E \le \dim_{\mathrm{A}} E$. -/
theorem dimension_diagram_of_isBounded {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : AnalyticSet E) (hb : Bornology.IsBounded E) :
    dimH E = lowerCorrelationDimSet E ∧
      lowerCorrelationDimSet E ≤ modifiedLowerBoxDim E ∧
      modifiedLowerBoxDim E ≤ lowerBoxDim E ∧
      lowerBoxDim E ≤ upperBoxDim E ∧
      modifiedLowerBoxDim E ≤ upperCorrelationDimSet E ∧
      upperCorrelationDimSet E ≤ Metric.packingDim E ∧
      Metric.packingDim E = modifiedUpperBoxDim E ∧
      modifiedUpperBoxDim E ≤ upperBoxDim E ∧
      upperBoxDim E ≤ Metric.assouadDim E := by
  rcases dimension_diagram_of_analyticSet hE with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hb.upperBoxDim_le_assouadDim⟩

end DimensionDiagram

/-! ### 3. Countable Compact Witness and Incomparability with Lower Box Dimension -/

section CountableWitness

private noncomputable def reciprocalSeq (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private noncomputable def reciprocalCompact : Set ℝ :=
  insert 0 (Set.range reciprocalSeq)

private lemma reciprocalSeq_injective : Function.Injective reciprocalSeq := by
  intro m n h
  have h' : (m : ℝ) + 1 = (n : ℝ) + 1 := inv_injective h
  exact Nat.cast_injective (add_right_cancel h')

private lemma isCompact_reciprocalCompact : IsCompact reciprocalCompact := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact htend.isCompact_insert_range

private lemma countable_reciprocalCompact : reciprocalCompact.Countable :=
  (Set.countable_range reciprocalSeq).insert 0

private lemma packingNumber_reciprocalCompact_ge {ρ : ℝ} (hρ0 : 0 < ρ) :
    ((⌊(Real.sqrt ρ)⁻¹⌋₊ : ℕ) : ℕ∞) ≤
      Metric.packingNumber (Real.toNNReal ρ) reciprocalCompact := by
  set N : ℕ := ⌊(Real.sqrt ρ)⁻¹⌋₊
  let C : Set ℝ := reciprocalSeq '' (↑(Finset.range N) : Set ℕ)
  have hC_sub : C ⊆ reciprocalCompact := by
    rintro _ ⟨k, _, rfl⟩
    exact Set.mem_insert_of_mem 0 (Set.mem_range_self k)
  have hC_card : C.encard = (N : ℕ∞) := by
    rw [reciprocalSeq_injective.injOn.encard_image, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_range]
  have hC_sep : Metric.IsSeparated (Real.toNNReal ρ : ℝ≥0∞) C := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have hij : i ≠ j := fun h ↦ hne (congrArg reciprocalSeq h)
    have hsqrt_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ0
    have hN_le : (N : ℝ) ≤ (Real.sqrt ρ)⁻¹ := Nat.floor_le (inv_nonneg.mpr hsqrt_pos.le)
    have hdist_gt : ∀ {a b : ℕ}, a < b → b < N →
        ρ < dist (reciprocalSeq a) (reciprocalSeq b) := by
      intro a b hab hbN
      have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
      have hb1 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
      have hab1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Nat.zero_le a).trans_lt hab
      have hsub : reciprocalSeq b < reciprocalSeq a :=
        inv_strictAnti₀ ha1 (by linarith)
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsub)]
      have hinv_ge : ((b : ℝ) * ((b : ℝ) + 1))⁻¹ ≤ reciprocalSeq a - reciprocalSeq b := by
        have h1 : ((b : ℝ))⁻¹ ≤ reciprocalSeq a := inv_anti₀ ha1 hab1
        have h2 : ((b : ℝ))⁻¹ - ((b : ℝ) + 1)⁻¹ = ((b : ℝ) * ((b : ℝ) + 1))⁻¹ := by
          field_simp [hb_pos.ne', hb1.ne']
          ring
        change ((b : ℝ) * ((b : ℝ) + 1))⁻¹ ≤ reciprocalSeq a - ((b : ℝ) + 1)⁻¹
        linarith
      have hmul_lt : (b : ℝ) * ((b : ℝ) + 1) < ρ⁻¹ := by
        have hb1_le : (b : ℝ) + 1 ≤ (Real.sqrt ρ)⁻¹ := by
          have : (b : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hbN
          exact this.trans hN_le
        have hsq : ((b : ℝ) + 1) ^ 2 ≤ ρ⁻¹ := by
          calc ((b : ℝ) + 1) ^ 2 ≤ ((Real.sqrt ρ)⁻¹) ^ 2 :=
                pow_le_pow_left₀ hb1.le hb1_le 2
            _ = (Real.sqrt ρ ^ 2)⁻¹ := by rw [inv_pow]
            _ = ρ⁻¹ := by rw [Real.sq_sqrt hρ0.le]
        have hlt : (b : ℝ) * ((b : ℝ) + 1) < ((b : ℝ) + 1) ^ 2 := by nlinarith
        exact hlt.trans_le hsq
      have hρ_lt : ρ < ((b : ℝ) * ((b : ℝ) + 1))⁻¹ := by
        have hprod_pos : 0 < (b : ℝ) * ((b : ℝ) + 1) := mul_pos hb_pos hb1
        rw [← inv_inv ρ]
        exact inv_strictAnti₀ hprod_pos hmul_lt
      exact hρ_lt.trans_le hinv_ge
    have hgt : ρ < dist (reciprocalSeq i) (reciprocalSeq j) := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hdist_gt hlt hj
      · rw [dist_comm]; exact hdist_gt hgt hi
    rw [edist_dist]
    have hcoe : (Real.toNNReal ρ : ℝ≥0∞) = ENNReal.ofReal ρ := by
      rw [ENNReal.ofReal, ENNReal.coe_inj]
    rw [hcoe]
    exact (ENNReal.ofReal_lt_ofReal_iff (hρ0.trans hgt)).mpr hgt
  rw [← hC_card]
  exact hC_sep.encard_le_packingNumber hC_sub

private lemma half_le_lowerBoxDim_reciprocalCompact :
    (1 / 2 : ℝ≥0∞) ≤ lowerBoxDim reciprocalCompact := by
  let N : ℝ → ℕ := fun ρ ↦ ⌊(Real.sqrt ρ)⁻¹⌋₊
  have hlim : Filter.liminf
      (fun ρ : ℝ ↦ ENNReal.ofReal (Real.log (N ρ : ℝ) / (-Real.log ρ))) (𝓝[>] 0) ≤
      lowerBoxDim reciprocalCompact := by
    refine Metric.liminf_log_div_neg_log_le_lowerBoxDim (c := 1) (r₀ := 1 / 4)
      one_pos (by norm_num) fun ρ hρ ↦ ?_
    simpa [one_mul, N] using packingNumber_reciprocalCompact_ge hρ.1
  refine le_trans ?_ hlim
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos two_pos]
    simp
  rw [hhalf]
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  have ha_top : a ≠ ⊤ := ne_top_of_lt ha
  set s : ℝ := a.toReal
  have hs_lt : s < 1 / 2 := by
    have h := (ENNReal.toReal_lt_toReal ha_top ENNReal.ofReal_ne_top).mpr ha
    simpa [s, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] using h
  have ha_eq : a = ENNReal.ofReal s := (ENNReal.ofReal_toReal ha_top).symm
  rw [ha_eq]
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  set ε : ℝ := 1 / 2 - s
  have hε : 0 < ε := sub_pos.mpr hs_lt
  set δ : ℝ := min (1 / 4) (Real.exp (-(Real.log 2 / ε)))
  have hδ : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
  refine (nhdsGT_basis (0 : ℝ)).eventually_iff.mpr ⟨δ, hδ, fun ρ hρ ↦ ?_⟩
  have hρ0 : 0 < ρ := hρ.1
  have hρ_quarter : ρ < 1 / 4 := hρ.2.trans_le (min_le_left _ _)
  have hρ_exp : ρ < Real.exp (-(Real.log 2 / ε)) := hρ.2.trans_le (min_le_right _ _)
  have hsqrt_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ0
  have hsqrt_lt : Real.sqrt ρ < 1 / 2 := by
    calc Real.sqrt ρ < Real.sqrt (1 / 4) := Real.sqrt_lt_sqrt hρ0.le hρ_quarter
      _ = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hinv_gt : 2 < (Real.sqrt ρ)⁻¹ := by
    rw [lt_inv_comm₀ two_pos hsqrt_pos]
    linarith
  have hN_ge : (1 / 2 : ℝ) * (Real.sqrt ρ)⁻¹ ≤ (N ρ : ℝ) := by
    have hfl : (Real.sqrt ρ)⁻¹ - 1 < (N ρ : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hlog_ge : -Real.log 2 + (1 / 2 : ℝ) * (-Real.log ρ) ≤ Real.log (N ρ : ℝ) := by
    have hpos : 0 < (1 / 2 : ℝ) * (Real.sqrt ρ)⁻¹ := by positivity
    have h1 := Real.log_le_log hpos hN_ge
    have h2 : Real.log ((1 / 2 : ℝ) * (Real.sqrt ρ)⁻¹) =
        -Real.log 2 + (1 / 2 : ℝ) * (-Real.log ρ) := by
      rw [Real.log_mul (by norm_num) (inv_ne_zero hsqrt_pos.ne'), Real.log_inv,
        Real.log_sqrt hρ0.le, one_div, Real.log_inv]
      ring
    linarith
  have hneg_log_pos : 0 < -Real.log ρ := by
    have hρ1 : ρ < 1 := by linarith
    exact neg_pos.mpr (Real.log_neg hρ0 hρ1)
  have hlog_lt : Real.log ρ < -(Real.log 2 / ε) := (Real.log_lt_iff_lt_exp hρ0).mpr hρ_exp
  have hlog2_lt : Real.log 2 < ε * (-Real.log ρ) := by
    have : Real.log 2 / ε < -Real.log ρ := by linarith
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp this
  have hdiv_ge : s ≤ Real.log (N ρ : ℝ) / (-Real.log ρ) := by
    rw [le_div_iff₀ hneg_log_pos]
    have hε_eq : s = 1 / 2 - ε := by simp [ε]
    rw [hε_eq]
    nlinarith
  exact ENNReal.ofReal_le_ofReal hdiv_ge

private noncomputable def embedRealToEuclidean (d : ℕ) :
    ℝ → EuclideanSpace ℝ (Fin d) :=
  fun t ↦ WithLp.toLp 2 (fun i : Fin d ↦ if i.1 = 0 then t else 0)

private lemma isometry_embedRealToEuclidean {d : ℕ} (hd : 1 ≤ d) :
    Isometry (embedRealToEuclidean d) :=
  Isometry.of_dist_eq fun a b ↦ by
    rw [EuclideanSpace.dist_eq, Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · simp [embedRealToEuclidean, Real.dist_eq, Real.sqrt_sq_eq_abs]
    · intro i _ hi
      have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
      simp [embedRealToEuclidean, hi0]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- For every ambient dimension $d \ge 1$, there exists a countable compact subset
$E \subseteq \mathbb{R}^d$ (an isometric copy of $\{0\} \cup \{1/(n+1) : n \in \mathbb{N}\}$) with
$\overline{\dim}_{\mathrm{C}} E = 0$ and $1/2 \le \underline{\dim}_{\mathrm{B}} E$. -/
theorem exists_countable_compact_upperCorrelationDimSet_lt_lowerBoxDim {d : ℕ} (hd : 1 ≤ d) :
    ∃ E : Set (EuclideanSpace ℝ (Fin d)), IsCompact E ∧ E.Countable ∧
      upperCorrelationDimSet E = 0 ∧ (1 / 2 : ℝ≥0∞) ≤ lowerBoxDim E := by
  let emb := embedRealToEuclidean d
  have hemb : Isometry emb := isometry_embedRealToEuclidean hd
  let E : Set (EuclideanSpace ℝ (Fin d)) := emb '' reciprocalCompact
  have hE_comp : IsCompact E := isCompact_reciprocalCompact.image hemb.continuous
  have hE_count : E.Countable := countable_reciprocalCompact.image emb
  have hE_pk : Metric.packingDim E = 0 := by
    rw [packingDim_eq_modifiedUpperBoxDim, modifiedUpperBoxDim_eq_zero_of_countable hE_count]
  have hE_ucd : upperCorrelationDimSet E = 0 :=
    le_antisymm ((upperCorrelationDimSet_le_packingDim E).trans_eq hE_pk) zero_le
  have hE_lb : (1 / 2 : ℝ≥0∞) ≤ lowerBoxDim E := by
    rw [(hemb.biLipschitzOnWith (s := reciprocalCompact)).lowerBoxDim_image]
    exact half_le_lowerBoxDim_reciprocalCompact
  exact ⟨E, hE_comp, hE_count, hE_ucd, hE_lb⟩

/-- In every ambient dimension $d \ge 1$, the upper correlation dimension and lower box-counting
dimension are incomparable even on compact subsets of $\mathbb{R}^d$. -/
theorem incomparable_upperCorrelationDimSet_lowerBoxDim {d : ℕ} (hd : 1 ≤ d) :
    (∃ E₁ : Set (EuclideanSpace ℝ (Fin d)), IsCompact E₁ ∧
        upperCorrelationDimSet E₁ < lowerBoxDim E₁) ∧
      (∃ E₂ : Set (EuclideanSpace ℝ (Fin d)), IsCompact E₂ ∧
        lowerBoxDim E₂ < upperCorrelationDimSet E₂) := by
  constructor
  · obtain ⟨E₁, hE₁_comp, _, hE₁_ucd, hE₁_lb⟩ :=
      exists_countable_compact_upperCorrelationDimSet_lt_lowerBoxDim hd
    refine ⟨E₁, hE₁_comp, ?_⟩
    rw [hE₁_ucd]
    have hpos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) := by norm_num
    exact hpos.trans_le hE₁_lb
  · obtain ⟨E₂, hE₂_comp, _, hE₂_lb, hE₂_ucd, _⟩ :=
      exists_compact_modifiedLowerBoxDim_eq_lowerBoxDim_and_upperCorrelationDimSet_eq_packingDim
        hd (t := (1 / 4 : ℝ)) (s := (3 / 4 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨E₂, hE₂_comp, ?_⟩
    rw [hE₂_lb, hE₂_ucd]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

/-- In every ambient dimension $d \ge 1$, the lower box-counting dimension and packing dimension are
incomparable even on compact subsets of $\mathbb{R}^d$. -/
theorem incomparable_lowerBoxDim_packingDim {d : ℕ} (hd : 1 ≤ d) :
    (∃ E₁ : Set (EuclideanSpace ℝ (Fin d)), IsCompact E₁ ∧
        Metric.packingDim E₁ < lowerBoxDim E₁) ∧
      (∃ E₂ : Set (EuclideanSpace ℝ (Fin d)), IsCompact E₂ ∧
        lowerBoxDim E₂ < Metric.packingDim E₂) := by
  constructor
  · obtain ⟨E₁, hE₁_comp, hE₁_count, _, hE₁_lb⟩ :=
      exists_countable_compact_upperCorrelationDimSet_lt_lowerBoxDim hd
    refine ⟨E₁, hE₁_comp, ?_⟩
    rw [packingDim_eq_modifiedUpperBoxDim, modifiedUpperBoxDim_eq_zero_of_countable hE₁_count]
    have hpos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) := by norm_num
    exact hpos.trans_le hE₁_lb
  · obtain ⟨E₂, hE₂_comp, _, hE₂_lb, _, hE₂_pk⟩ :=
      exists_compact_modifiedLowerBoxDim_eq_lowerBoxDim_and_upperCorrelationDimSet_eq_packingDim
        hd (t := (1 / 4 : ℝ)) (s := (3 / 4 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨E₂, hE₂_comp, ?_⟩
    rw [hE₂_lb, hE₂_pk]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end CountableWitness

/-! ### 4. Simultaneous Separation of Three Dimensions -/

section SimultaneousSeparation

/-- For every ambient dimension $d \ge 1$ and reals $0 < a < b < c < 1$, there exists a compact
set $E \subseteq \mathbb{R}^d$ with
$$\underline{\dim}_{\mathrm{MB}} E = a, \qquad \overline{\dim}_{\mathrm{C}} E = b, \qquad
  \dim_{\mathrm{P}} E = c.$$ -/
theorem exists_compact_modifiedLowerBoxDim_upperCorrelationDimSet_packingDim
    {d : ℕ} (hd : 1 ≤ d) {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c < 1) :
    ∃ E : Set (EuclideanSpace ℝ (Fin d)), IsCompact E ∧
      modifiedLowerBoxDim E = ENNReal.ofReal a ∧
      upperCorrelationDimSet E = ENNReal.ofReal b ∧
      Metric.packingDim E = ENNReal.ofReal c := by
  obtain ⟨E₁, hE₁_comp, hE₁_mlb, _, hE₁_ucd, hE₁_pk⟩ :=
    exists_compact_modifiedLowerBoxDim_eq_lowerBoxDim_and_upperCorrelationDimSet_eq_packingDim
      hd ha hab (hbc.trans hc)
  obtain ⟨E₂, hE₂_comp, hE₂_ucd, hE₂_pk⟩ :=
    exists_compact_upperCorrelationDimSet_eq_and_packingDim_eq hd ha (hab.trans hbc) hc
  refine ⟨E₁ ∪ E₂, hE₁_comp.union hE₂_comp, ?_, ?_, ?_⟩
  · rw [modifiedLowerBoxDim_union, hE₁_mlb]
    have hE₂_mlb : modifiedLowerBoxDim E₂ ≤ ENNReal.ofReal a :=
      (modifiedLowerBoxDim_le_upperCorrelationDimSet hE₂_comp.isClosed.measurableSet).trans_eq
        hE₂_ucd
    exact max_eq_left hE₂_mlb
  · rw [upperCorrelationDimSet_union_of_measurableSet
        hE₁_comp.isClosed.measurableSet hE₂_comp.isClosed.measurableSet, hE₁_ucd, hE₂_ucd]
    exact max_eq_left (ENNReal.ofReal_le_ofReal hab.le)
  · rw [Metric.packingDim_union, hE₁_pk, hE₂_pk]
    exact max_eq_right (ENNReal.ofReal_le_ofReal hbc.le)

end SimultaneousSeparation

/-! ### 5. Incomparability of Measure Upper Correlation and Lower Minkowski Dimensions -/

section MeasureDimensionIncomparability

private noncomputable def embedOneToEuclidean (d : ℕ) :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin d) :=
  fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ if i.1 = 0 then x 0 else 0)

private lemma isometry_embedOneToEuclidean {d : ℕ} (hd : 1 ≤ d) :
    Isometry (embedOneToEuclidean d) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_one]
    congr 1
    rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · simp [embedOneToEuclidean]
    · intro i _ hi
      have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
      simp [embedOneToEuclidean, hi0]
    · intro h
      exact absurd (Finset.mem_univ _) h

private lemma upperCorrelationDim_map_isometry {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {f : X → Y} (hf : Isometry f) (μ : Measure X) [IsFiniteMeasure μ] :
    upperCorrelationDim (μ.map f) = upperCorrelationDim μ := by
  have : IsFiniteMeasure (μ.map f) := Measure.isFiniteMeasure_map μ f
  have hbc : ∀ r : ℝ, ballCorrelation (μ.map f) r = ballCorrelation μ r := fun r ↦ by
    rw [ballCorrelation_def, ballCorrelation_def,
      lintegral_map (measurable_measure_closedBall (μ.map f) r) hf.continuous.measurable]
    refine lintegral_congr fun x ↦ ?_
    rw [Measure.map_apply hf.continuous.measurable Metric.isClosed_closedBall.measurableSet]
    congr 1
    ext z
    simp [Metric.mem_closedBall, hf.dist_eq]
  simp_rw [upperCorrelationDim_def, hbc]

private lemma support_map_isometry {X Y : Type*} [MetricSpace X] [CompleteSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {f : X → Y} (hf : Isometry f) (μ : Measure X) :
    (μ.map f).support = f '' μ.support := by
  have hce := hf.isClosedEmbedding
  ext y
  rw [Measure.support_eq_forall_isOpen]
  constructor
  · intro hy
    have hy_range : y ∈ Set.range f := by
      by_contra hnot
      have hopen : IsOpen (Set.range f)ᶜ := hce.isClosed_range.isOpen_compl
      have hpos : 0 < (μ.map f) (Set.range f)ᶜ := hy (Set.range f)ᶜ hnot hopen
      rw [Measure.map_apply hf.continuous.measurable hopen.measurableSet] at hpos
      have hemp : f ⁻¹' (Set.range f)ᶜ = ∅ := by ext x; simp
      rw [hemp, measure_empty] at hpos
      exact lt_irrefl 0 hpos
    rcases hy_range with ⟨x, rfl⟩
    refine ⟨x, ?_, rfl⟩
    rw [Measure.support_eq_forall_isOpen]
    intro U hxU hU
    obtain ⟨V, hV, rfl⟩ := hce.isInducing.isOpen_iff.mp hU
    have hpos : 0 < (μ.map f) V := hy V hxU hV
    rwa [Measure.map_apply hf.continuous.measurable hV.measurableSet] at hpos
  · rintro ⟨x, hx, rfl⟩
    rw [Measure.support_eq_forall_isOpen] at hx
    intro V hfxV hV
    rw [Measure.map_apply hf.continuous.measurable hV.measurableSet]
    exact hx (f ⁻¹' V) hfxV (hV.preimage hf.continuous)

private lemma lowerMinkowskiDimMeasure_map_isometry {X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {f : X → Y} (hf : Isometry f) (μ : Measure X) :
    lowerMinkowskiDimMeasure (μ.map f) = lowerMinkowskiDimMeasure μ := by
  rw [lowerMinkowskiDimMeasure_def, lowerMinkowskiDimMeasure_def]
  congr 1
  ext r
  rw [support_map_isometry hf μ, iSup_image]
  refine iSup_congr fun x ↦ iSup_congr fun _ ↦ ?_
  rw [Measure.map_apply hf.continuous.measurable Metric.isClosed_closedBall.measurableSet]
  have hpre : f ⁻¹' Metric.closedBall (f x) r = Metric.closedBall x r := by
    ext z; simp [Metric.mem_closedBall, hf.dist_eq]
  rw [hpre]

/-- In every ambient dimension $d \ge 1$, there is no general order relation between the upper
correlation dimension $\overline{\dim}_{\mathrm{C}} \mu$ and the lower Minkowski dimension
$\underline{\dim}_{\mathrm{M}} \mu$ of a Borel probability measure $\mu$ on $\mathbb{R}^d$. -/
theorem incomparable_upperCorrelationDim_lowerMinkowskiDimMeasure {d : ℕ} (hd : 1 ≤ d) :
    (∃ μ₁ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ₁ ∧
        upperCorrelationDim μ₁ < lowerMinkowskiDimMeasure μ₁) ∧
      (∃ μ₂ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ₂ ∧
        lowerMinkowskiDimMeasure μ₂ < upperCorrelationDim μ₂) := by
  let emb := embedOneToEuclidean d
  have hemb : Isometry emb := isometry_embedOneToEuclidean hd
  constructor
  · obtain ⟨μ₁, hμ₁_prob, hμ₁_ucd, hμ₁_lmd⟩ :=
      exists_upperCorrelationDim_lt_lowerMinkowskiDimMeasure_euclideanOne
    refine ⟨μ₁.map emb,
      (Measure.isProbabilityMeasure_map_iff hemb.continuous.measurable.aemeasurable).mpr hμ₁_prob,
      ?_⟩
    rw [upperCorrelationDim_map_isometry hemb μ₁, lowerMinkowskiDimMeasure_map_isometry hemb μ₁,
      hμ₁_ucd]
    exact zero_lt_one.trans_le hμ₁_lmd
  · obtain ⟨μ₂, hμ₂_prob, hlt⟩ :=
      exists_lowerMinkowskiDimMeasure_lt_upperCorrelationDim_euclideanOne
    refine ⟨μ₂.map emb,
      (Measure.isProbabilityMeasure_map_iff hemb.continuous.measurable.aemeasurable).mpr hμ₂_prob,
      ?_⟩
    rw [upperCorrelationDim_map_isometry hemb μ₂, lowerMinkowskiDimMeasure_map_isometry hemb μ₂]
    exact hlt

end MeasureDimensionIncomparability

end Papers.arxiv_2505_21217

end
