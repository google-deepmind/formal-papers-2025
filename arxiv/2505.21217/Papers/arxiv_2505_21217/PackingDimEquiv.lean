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

public import PaperLib.MeasureTheory.Geometric.MeasureDimension
public import PaperLib.MeasureTheory.Geometric.PackingMeasure
public import Papers.arxiv_2505_21217.Defs

/-!
# Packing Dimension, Modified Upper Box Dimension, and Upper Pointwise Dimension Bounds

Equivalence between packing dimension and modified upper box-counting dimension on proper metric
spaces, together with closed-ball and dyadic upper pointwise dimension lower bounds for packing
dimension. All proofs use standard Lean axioms only.

## Main declarations

- **Packing dimension vs. modified upper box dimension**:
  `packingDim_eq_modifiedUpperBoxDim`.
- **Upper pointwise dimension lower bounds**:
  `limsup_scaleLogRatio_closedBall_eq_upperPointwiseDim`,
  `le_packingDim_of_forall_le_limsup_scaleLogRatio`,
  `le_packingDim_of_forall_le_limsup_scaleLogRatio_ennreal`,
  `le_modifiedUpperBoxDim_of_forall_le_limsup_scaleLogRatio`,
  `le_packingDim_of_forall_le_limsup_dyadicLogRatio`,
  `le_packingDim_of_forall_le_limsup_dyadicLogRatio_ennreal`.

## Source correspondence

Corresponds to `FalconerZhang-MZ-05-01-26.tex`, Section 2.3.1:
- Eq. `\label{mpddef}` (line 426): `packingDim_eq_modifiedUpperBoxDim`.
- Lemma `\label{re-packing-upper-local-dimension}` (lines 438–445):
  `le_packingDim_of_forall_le_limsup_scaleLogRatio`,
  `le_modifiedUpperBoxDim_of_forall_le_limsup_scaleLogRatio`.
-/

public section

namespace Papers.arxiv_2505_21217

open Bornology Filter Function MeasureTheory Metric Set
open scoped ENNReal MeasureTheory NNReal Topology

/-! ### 1. Equivalence of Packing Dimension and Modified Upper Box Dimension -/

section PackingDimEquiv

private lemma disjoint_closedBall_of_lt_dist {X : Type*} [PseudoMetricSpace X]
    {x y : X} {r : ℝ} (h : 2 * r < dist x y) :
    Disjoint (Metric.closedBall x r) (Metric.closedBall y r) := by
  refine Set.disjoint_left.mpr fun z hzx hzy ↦ ?_
  rw [Metric.mem_closedBall] at hzx hzy
  have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
  rw [dist_comm x z] at htri
  linarith

private lemma exists_separated_fin_of_not_isBounded {X : Type*} [PseudoMetricSpace X]
    {A : Set X} (hA : ¬ Bornology.IsBounded A) (r : ℝ) :
    ∀ n : ℕ, ∃ x : Fin n → X, (∀ i, x i ∈ A) ∧ ∀ i j, i ≠ j → 2 * r < dist (x i) (x j) := by
  intro n
  induction n with
  | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨x, hxA, hxsep⟩ := ih
    have hbdd : Bornology.IsBounded (⋃ i : Fin k, Metric.closedBall (x i) (2 * r)) :=
      Bornology.isBounded_iUnion.mpr fun _ ↦ Metric.isBounded_closedBall
    have hnot : ¬ A ⊆ ⋃ i : Fin k, Metric.closedBall (x i) (2 * r) := fun hsub ↦
      hA (hbdd.subset hsub)
    obtain ⟨y, hyA, hyU⟩ := Set.not_subset.mp hnot
    simp only [Set.mem_iUnion, Metric.mem_closedBall, not_exists, not_le] at hyU
    refine ⟨Fin.snoc x y, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simpa [Fin.snoc_last] using hyA
      · simpa [Fin.snoc_castSucc] using hxA i'
    · revert hij
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · intro hij; exact absurd rfl hij
      · intro _; simpa [Fin.snoc_last, Fin.snoc_castSucc] using hyU j'
      · intro _; simpa [Fin.snoc_last, Fin.snoc_castSucc, dist_comm] using hyU i'
      · intro hij
        simpa [Fin.snoc_castSucc] using hxsep i' j' (fun h ↦ hij (congrArg Fin.castSucc h))

private lemma isBounded_of_packingPreMeasureAux_lt_one {X : Type*} [PseudoMetricSpace X]
    {s : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) {A : Set X}
    (hA : MeasureTheory.packingPreMeasureAux (s : ℝ) δ A < 1) :
    Bornology.IsBounded A := by
  by_contra hunbdd
  set r₀ : ℝ := min δ 1
  have hr₀_pos : 0 < r₀ := lt_min hδ zero_lt_one
  have hr₀_le : r₀ ≤ δ := min_le_left _ _
  have hc_pos : 0 < (2 * r₀) ^ (s : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  set N : ℕ := ⌈((2 * r₀) ^ (s : ℝ))⁻¹⌉₊ + 1
  obtain ⟨x, hxA, hxsep⟩ := exists_separated_fin_of_not_isBounded hunbdd r₀ N
  have hpack : Metric.IsClosedBallPacking δ A x (fun _ ↦ r₀) :=
    ⟨hxA, fun _ ↦ ⟨hr₀_pos, hr₀_le⟩,
      fun _ _ hij ↦ disjoint_closedBall_of_lt_dist (hxsep _ _ hij)⟩
  have hle : (∑ _i : Fin N, ENNReal.ofReal (2 * r₀) ^ (s : ℝ)) ≤
      MeasureTheory.packingPreMeasureAux (s : ℝ) δ A :=
    MeasureTheory.le_packingPreMeasureAux_of_isClosedBallPacking hpack
  have hsum : (∑ _i : Fin N, ENNReal.ofReal (2 * r₀) ^ (s : ℝ)) =
      ENNReal.ofReal ((N : ℝ) * (2 * r₀) ^ (s : ℝ)) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast,
      ENNReal.ofReal_rpow_of_pos (by positivity)]
  have hone_le : (1 : ℝ) ≤ (N : ℝ) * (2 * r₀) ^ (s : ℝ) := by
    have hN : ((2 * r₀) ^ (s : ℝ))⁻¹ ≤ (N : ℝ) := by
      have hceil := Nat.le_ceil (((2 * r₀) ^ (s : ℝ))⁻¹)
      have hinc : (⌈((2 * r₀) ^ (s : ℝ))⁻¹⌉₊ : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.le_succ _
      exact hceil.trans hinc
    calc (1 : ℝ) = ((2 * r₀) ^ (s : ℝ))⁻¹ * (2 * r₀) ^ (s : ℝ) := (inv_mul_cancel₀ hc_pos.ne').symm
      _ ≤ (N : ℝ) * (2 * r₀) ^ (s : ℝ) := mul_le_mul_of_nonneg_right hN hc_pos.le
  have h1 : (1 : ℝ≥0∞) ≤ MeasureTheory.packingPreMeasureAux (s : ℝ) δ A := by
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal ((N : ℝ) * (2 * r₀) ^ (s : ℝ)) := ENNReal.ofReal_le_ofReal hone_le
      _ ≤ MeasureTheory.packingPreMeasureAux (s : ℝ) δ A := hsum ▸ hle
  exact not_lt_of_ge h1 hA

private lemma packingNumber_le_of_packingPreMeasureAux_lt_one {X : Type*} [PseudoMetricSpace X]
    {s : ℝ≥0} {δ : ℝ} {A : Set X}
    (hA : MeasureTheory.packingPreMeasureAux (s : ℝ) δ A < 1)
    {ε : ℝ≥0} (hε0 : 0 < ε) (hεδ : (ε : ℝ) / 2 ≤ δ) :
    (Metric.packingNumber ε A : ℝ≥0∞) ≤ (ε⁻¹ ^ (s : ℝ) : ℝ≥0) := by
  set B : ℝ≥0 := ε⁻¹ ^ (s : ℝ)
  have hfin_bound : ∀ F : Finset X, (F : Set X) ⊆ A → Metric.IsSeparated (ε : ℝ≥0∞) (F : Set X) →
      F.card ≤ ⌊(B : ℝ)⌋₊ := by
    intro F hFA hFsep
    let e : Fin F.card ≃ F := (Finset.equivFin F).symm
    let x : Fin F.card → X := fun i ↦ (e i).1
    have hr_pos : 0 < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.mpr hε0)
    have hpack : Metric.IsClosedBallPacking δ A x (fun _ ↦ (ε : ℝ) / 2) := by
      refine ⟨fun i ↦ hFA (e i).2, fun _ ↦ ⟨hr_pos, hεδ⟩, fun i j hij ↦ ?_⟩
      apply disjoint_closedBall_of_lt_dist
      have hne : x i ≠ x j := fun h ↦ hij (e.injective (Subtype.ext h))
      have hed : (ε : ℝ≥0∞) < edist (x i) (x j) := hFsep (e i).2 (e j).2 hne
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hed
      have hlt : (ε : ℝ) < dist (x i) (x j) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg ε)).mp hed
      linarith
    have hle :=
      (MeasureTheory.le_packingPreMeasureAux_of_isClosedBallPacking
        (s := (s : ℝ)) hpack).trans hA.le
    have h2r : 2 * ((ε : ℝ) / 2) = (ε : ℝ) := by ring
    simp only [h2r, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hle
    have hε_ne0 : (ε : ℝ≥0∞) ^ (s : ℝ) ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.coe_pos.mpr hε0) ENNReal.coe_ne_top).ne'
    have hε_top : (ε : ℝ≥0∞) ^ (s : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg s.coe_nonneg ENNReal.coe_ne_top
    have hle' : (F.card : ℝ≥0∞) * (ε : ℝ≥0∞) ^ (s : ℝ) ≤ 1 := by
      simpa [ENNReal.ofReal_coe_nnreal] using hle
    have hmul := mul_le_mul_left hle' (((ε : ℝ≥0∞) ^ (s : ℝ))⁻¹)
    rw [mul_assoc, ENNReal.mul_inv_cancel hε_ne0 hε_top, mul_one, one_mul] at hmul
    have hcard_le : (F.card : ℝ≥0∞) ≤ (B : ℝ≥0∞) := hmul.trans_eq <| by
      rw [← ENNReal.inv_rpow, ENNReal.coe_rpow_of_nonneg _ s.coe_nonneg, ENNReal.coe_inv hε0.ne']
    have hcard_real : (F.card : ℝ) ≤ (B : ℝ) := by
      have hnn : (F.card : ℝ≥0) ≤ B := by
        simpa [ENNReal.coe_natCast] using hcard_le
      exact_mod_cast hnn
    exact Nat.le_floor hcard_real
  have hpack_le : Metric.packingNumber ε A ≤ (⌊(B : ℝ)⌋₊ : ℕ∞) := by
    rw [Metric.packingNumber]
    refine iSup_le fun C ↦ iSup_le fun hCA ↦ iSup_le fun hCsep ↦ ?_
    by_cases hCfin : C.Finite
    · rw [← hCfin.coe_toFinset] at hCA hCsep ⊢
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hfin_bound hCfin.toFinset hCA hCsep
    · exfalso
      obtain ⟨F, hFC, hFcard⟩ := Set.Infinite.exists_subset_card_eq hCfin (⌊(B : ℝ)⌋₊ + 1)
      have hle := hfin_bound F (hFC.trans hCA) (hCsep.subset hFC)
      omega
  calc (Metric.packingNumber ε A : ℝ≥0∞)
      ≤ ((⌊(B : ℝ)⌋₊ : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.mpr hpack_le
    _ = (⌊(B : ℝ)⌋₊ : ℝ≥0∞) := ENat.toENNReal_coe _
    _ ≤ (B : ℝ≥0∞) := by
          rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
          exact Nat.floor_le (NNReal.coe_nonneg B)

private lemma upperBoxDim_le_of_packingPreMeasureAux_lt_one {X : Type*} [PseudoMetricSpace X]
    {s : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) {A : Set X}
    (hA : MeasureTheory.packingPreMeasureAux (s : ℝ) δ A < 1) :
    Metric.upperBoxDim A ≤ s := by
  have hbdd : Bornology.IsBounded A := isBounded_of_packingPreMeasureAux_lt_one hδ hA
  set δnn : ℝ≥0 := ⟨δ, hδ.le⟩
  set δ₀ : ℝ≥0 := min δnn (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (NNReal.coe_pos.mp hδ) (by norm_num)
  have h2δ₀_pos : 0 < 2 * δ₀ := mul_pos two_pos hδ₀_pos
  have hδ₀_le_δ : (δ₀ : ℝ) ≤ δ := by exact_mod_cast min_le_left δnn (1 / 2)
  have h2δ₀_half : ((2 * δ₀ : ℝ≥0) : ℝ) / 2 ≤ δ := by push_cast; linarith
  set C : ℝ≥0 := max 1 ((2 * δ₀)⁻¹ ^ (s : ℝ))
  refine Metric.upperBoxDim_le_of_hasBoxScaling (C := C) ⟨hbdd, fun ε hε0 hε1 ↦ ?_⟩
  by_cases hcmp : (ε : ℝ) / 2 ≤ δ
  · calc (Metric.coveringNumber ε A : ℝ≥0∞)
        ≤ (Metric.packingNumber ε A : ℝ≥0∞) :=
            ENat.toENNReal_le.mpr (Metric.coveringNumber_le_packingNumber ε A)
      _ ≤ (ε⁻¹ ^ (s : ℝ) : ℝ≥0) := packingNumber_le_of_packingPreMeasureAux_lt_one hA hε0 hcmp
      _ ≤ ((C * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞) := by
            rw [ENNReal.coe_le_coe]
            simpa using mul_le_mul_left (le_max_left (1 : ℝ≥0) _) (ε⁻¹ ^ (s : ℝ))
  · push Not at hcmp
    have h2δ₀_le : 2 * δ₀ ≤ ε := by
      rw [← NNReal.coe_le_coe]; push_cast; linarith
    have hone_le_inv : (1 : ℝ≥0) ≤ ε⁻¹ ^ (s : ℝ) := by
      have h1 : (1 : ℝ≥0) ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
      simpa using NNReal.rpow_le_rpow h1 s.coe_nonneg
    calc (Metric.coveringNumber ε A : ℝ≥0∞)
        ≤ (Metric.coveringNumber (2 * δ₀) A : ℝ≥0∞) :=
            ENat.toENNReal_le.mpr (Metric.coveringNumber_anti h2δ₀_le)
      _ ≤ (Metric.packingNumber (2 * δ₀) A : ℝ≥0∞) :=
            ENat.toENNReal_le.mpr (Metric.coveringNumber_le_packingNumber (2 * δ₀) A)
      _ ≤ (((2 * δ₀)⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞) :=
            packingNumber_le_of_packingPreMeasureAux_lt_one hA h2δ₀_pos h2δ₀_half
      _ ≤ ((C * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞) := by
            rw [ENNReal.coe_le_coe]
            calc (2 * δ₀)⁻¹ ^ (s : ℝ) ≤ C := le_max_right _ _
              _ = C * 1 := (mul_one C).symm
              _ ≤ C * ε⁻¹ ^ (s : ℝ) := mul_le_mul_right hone_le_inv C

/-- On any proper metric space, packing dimension equals modified upper box-counting dimension
($\dim_{\mathrm{P}} E = \overline{\dim}_{\mathrm{MB}} E$). -/
theorem packingDim_eq_modifiedUpperBoxDim {X : Type*} [MetricSpace X] [ProperSpace X]
    (E : Set X) :
    Metric.packingDim E = modifiedUpperBoxDim E := by
  refine le_antisymm ?_ ?_
  · rw [modifiedUpperBoxDim_def]
    refine le_iInf fun K ↦ le_iInf fun _ ↦ le_iInf fun hEK ↦ ?_
    calc Metric.packingDim E
        ≤ Metric.packingDim (⋃ i, K i) := Metric.packingDim_mono hEK
      _ = ⨆ i, Metric.packingDim (K i) := Metric.packingDim_iUnion K
      _ ≤ ⨆ i, Metric.upperBoxDim (K i) := iSup_mono fun i ↦ Metric.packingDim_le_upperBoxDim (K i)
  · rw [Metric.packingDim_def]
    refine le_iInf fun s ↦ le_iInf fun hs0 ↦ ?_
    rw [MeasureTheory.packingOuterMeasure_apply] at hs0
    have hlt : (⨅ (t : ℕ → Set X) (_ : E ⊆ ⋃ n, t n),
        ∑' n, MeasureTheory.packingPreMeasure (s : ℝ) (t n)) < 1 := by
      rw [hs0]; exact zero_lt_one
    simp only [iInf_lt_iff, exists_prop] at hlt
    obtain ⟨t, hEt, htsum⟩ := hlt
    rw [modifiedUpperBoxDim_eq_iInf_cover]
    refine (iInf₂_le t hEt).trans (iSup_le fun n ↦ ?_)
    have htn : MeasureTheory.packingPreMeasure (s : ℝ) (t n) < 1 :=
      (le_tsum (fun m ↦ MeasureTheory.packingPreMeasure (s : ℝ) (t m)) n).trans_lt htsum
    obtain ⟨δ, hδ, hδ_lt⟩ := MeasureTheory.packingPreMeasure_lt_iff.mp htn
    exact upperBoxDim_le_of_packingPreMeasureAux_lt_one hδ hδ_lt

end PackingDimEquiv

/-! ### 2. Upper Pointwise Dimension Lower Bounds for Packing Dimension -/

section UpperLocalDimensionBounds

/-- Identification of the closed-ball logarithmic scale-ratio limsup with `upperPointwiseDim`. -/
theorem limsup_scaleLogRatio_closedBall_eq_upperPointwiseDim {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) (x : X) :
    Filter.limsup (fun r : ℝ ↦ scaleLogRatio (μ (Metric.closedBall x r)) r) (𝓝[>] 0) =
      upperPointwiseDim μ x := by
  rw [upperPointwiseDim_eq_closedBall]
  simp only [scaleLogRatio_def, Measure.real_def]

/-- Lower bound for packing dimension from a uniform lower bound on closed-ball upper local
dimension on a set of positive measure (Cutler / Falconer). -/
theorem le_packingDim_of_forall_le_limsup_scaleLogRatio {X : Type*} [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] {μ : Measure X}
    [IsLocallyFiniteMeasure μ] {E : Set X} (hμE : 0 < μ E) {s : ℝ}
    (h : ∀ x ∈ E, ENNReal.ofReal s ≤
      Filter.limsup (fun r : ℝ ↦ scaleLogRatio (μ (Metric.closedBall x r)) r) (𝓝[>] 0)) :
    ENNReal.ofReal s ≤ Metric.packingDim E := by
  refine ofReal_le_packingDim_of_forall_le_upperPointwiseDim hμE fun x hx ↦ ?_
  rw [← limsup_scaleLogRatio_closedBall_eq_upperPointwiseDim]
  exact h x hx

/-- `ℝ≥0∞`-valued form of `le_packingDim_of_forall_le_limsup_scaleLogRatio`. -/
theorem le_packingDim_of_forall_le_limsup_scaleLogRatio_ennreal {X : Type*} [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] {μ : Measure X}
    [IsLocallyFiniteMeasure μ] {E : Set X} (hμE : 0 < μ E) {s : ℝ≥0∞}
    (h : ∀ x ∈ E, s ≤
      Filter.limsup (fun r : ℝ ↦ scaleLogRatio (μ (Metric.closedBall x r)) r) (𝓝[>] 0)) :
    s ≤ Metric.packingDim E := by
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  have hatop : a ≠ ⊤ := ne_top_of_lt ha
  rw [← ENNReal.ofReal_toReal hatop]
  exact le_packingDim_of_forall_le_limsup_scaleLogRatio hμE fun x hx ↦
    (ENNReal.ofReal_toReal hatop).symm ▸ ha.le.trans (h x hx)

/-- Proper metric space version of `le_packingDim_of_forall_le_limsup_scaleLogRatio` stated in terms
of `modifiedUpperBoxDim`. -/
theorem le_modifiedUpperBoxDim_of_forall_le_limsup_scaleLogRatio {X : Type*} [MetricSpace X]
    [ProperSpace X] [MeasurableSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {E : Set X} (hμE : 0 < μ E) {s : ℝ}
    (h : ∀ x ∈ E, ENNReal.ofReal s ≤
      Filter.limsup (fun r : ℝ ↦ scaleLogRatio (μ (Metric.closedBall x r)) r) (𝓝[>] 0)) :
    ENNReal.ofReal s ≤ modifiedUpperBoxDim E := by
  rw [← packingDim_eq_modifiedUpperBoxDim]
  exact le_packingDim_of_forall_le_limsup_scaleLogRatio hμE h

private lemma exists_finset_dyadic_cover_of_hasBoxScaling {d : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin d))} {C u : ℝ≥0} (hB : Metric.HasBoxScaling C u B) (n : ℕ) :
    ∃ J : Finset (Fin d → ℤ),
      B ⊆ (⋃ j ∈ J, euclideanDyadicCube n j) ∧
      (J.card : ℝ) ≤ ((2 : ℝ) ^ d * (C : ℝ) * (4 : ℝ) ^ (u : ℝ)) * ((2 : ℝ) ^ (u : ℝ)) ^ n := by
  classical
  set ε : ℝ≥0 := (2 : ℝ≥0)⁻¹ ^ (n + 2)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hcov_le : (Metric.coveringNumber ε B : ℝ≥0∞) ≤ ((C * ε⁻¹ ^ (u : ℝ) : ℝ≥0) : ℝ≥0∞) :=
    (Metric.hasBoxScaling_iff.mp hB).2 hε0 hε1
  set M : ℝ≥0 := C * ε⁻¹ ^ (u : ℝ)
  have hcov_nat : Metric.coveringNumber ε B ≤ (⌊(M : ℝ)⌋₊ : ℕ∞) := by
    have hlt : (Metric.coveringNumber ε B : ℝ≥0∞) < ((⌊(M : ℝ)⌋₊ + 1 : ℕ) : ℝ≥0∞) := by
      refine hcov_le.trans_lt ?_
      rw [← ENNReal.coe_natCast, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
      simpa [Nat.cast_add] using Nat.lt_floor_add_one (M : ℝ)
    have hlt_enat : Metric.coveringNumber ε B < ((⌊(M : ℝ)⌋₊ + 1 : ℕ) : ℕ∞) := by
      by_contra hge
      push Not at hge
      have h1 := ENat.toENNReal_le.mpr hge
      rw [ENat.toENNReal_coe] at h1
      exact not_lt_of_ge h1 hlt
    exact Order.le_of_lt_add_one (by simpa [Nat.cast_add] using hlt_enat)
  have hlt_succ : Metric.coveringNumber ε B < ((⌊(M : ℝ)⌋₊ + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt hcov_nat (by exact_mod_cast Nat.lt_succ_self _)
  rw [Metric.coveringNumber] at hlt_succ
  simp only [iInf_lt_iff, exists_prop] at hlt_succ
  obtain ⟨G, _, hGcov, hGcard_lt⟩ := hlt_succ
  have hGcard_le : G.encard ≤ (⌊(M : ℝ)⌋₊ : ℕ∞) :=
    Order.le_of_lt_add_one (by simpa [Nat.cast_add] using hGcard_lt)
  have hGfin : G.Finite := Set.encard_lt_top_iff.mp (hGcard_lt.trans (ENat.natCast_lt_top _))
  let Gfin : Finset (EuclideanSpace ℝ (Fin d)) := hGfin.toFinset
  have hGfin_card : (Gfin.card : ℝ) ≤ (M : ℝ) := by
    have hle_nat : Gfin.card ≤ ⌊(M : ℝ)⌋₊ := by
      have h1 : (Gfin.card : ℕ∞) ≤ (⌊(M : ℝ)⌋₊ : ℕ∞) := by
        rw [← Set.encard_coe_eq_coe_finsetCard, hGfin.coe_toFinset]
        exact hGcard_le
      exact_mod_cast h1
    exact (Nat.cast_le.mpr hle_nat).trans (Nat.floor_le (NNReal.coe_nonneg M))
  let J : Finset (Fin d → ℤ) := Gfin.biUnion (adjacentDyadicIndices n)
  have hε_lt : (ε : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1) := by
    change ((2 : ℝ)⁻¹) ^ (n + 2) < ((2 : ℝ)⁻¹) ^ (n + 1)
    exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self _)
  refine ⟨J, fun x hxB ↦ ?_, ?_⟩
  · obtain ⟨y, hyG, hxy⟩ := hGcov hxB
    have hxy' : edist x y ≤ (ε : ℝ≥0∞) := hxy
    have hdist : dist x y ≤ (ε : ℝ) := by
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hxy'
      exact (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg ε)).mp hxy'
    have hxball : x ∈ Metric.closedBall y (ε : ℝ) := Metric.mem_closedBall.mpr hdist
    have hxint := closedBall_subset_interior_biUnion_adjacentDyadicIndices hε_lt hxball
    have hxmem := interior_subset hxint
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hxmem
    exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_biUnion.mpr ⟨y, hGfin.mem_toFinset.mpr hyG, hj⟩, hxj⟩
  · have hJ_le : J.card ≤ Gfin.card * 2 ^ d := by
      calc J.card ≤ ∑ y ∈ Gfin, (adjacentDyadicIndices n y).card := Finset.card_biUnion_le
        _ = ∑ _y ∈ Gfin, 2 ^ d := Finset.sum_congr rfl fun y _ ↦ card_adjacentDyadicIndices n y
        _ = Gfin.card * 2 ^ d := by simp
    have hM_eq : (M : ℝ) = (C : ℝ) * (4 : ℝ) ^ (u : ℝ) * ((2 : ℝ) ^ (u : ℝ)) ^ n := by
      have hε_inv : ((ε⁻¹ : ℝ≥0) : ℝ) = (2 : ℝ) ^ (n + 2) := by
        simp [ε, inv_pow]
      have hpow : ((2 : ℝ) ^ (n + 2)) ^ (u : ℝ) = (4 : ℝ) ^ (u : ℝ) * ((2 : ℝ) ^ (u : ℝ)) ^ n := by
        rw [pow_add, Real.mul_rpow (by positivity) (by positivity), mul_comm]
        congr 1
        · norm_num
        · rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul zero_le_two,
            mul_comm (n : ℝ) (u : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
      change ((C * ε⁻¹ ^ (u : ℝ) : ℝ≥0) : ℝ) = _
      rw [NNReal.coe_mul, NNReal.coe_rpow, hε_inv, hpow, mul_assoc]
    calc (J.card : ℝ)
        ≤ (Gfin.card : ℝ) * (2 : ℝ) ^ d := by exact_mod_cast hJ_le
      _ ≤ (M : ℝ) * (2 : ℝ) ^ d := mul_le_mul_of_nonneg_right hGfin_card (by positivity)
      _ = ((2 : ℝ) ^ d * (C : ℝ) * (4 : ℝ) ^ (u : ℝ)) * ((2 : ℝ) ^ (u : ℝ)) ^ n := by
            rw [hM_eq]; ring

/-- Lower bound for packing dimension from a uniform lower bound on dyadic upper local dimension on
a set of positive measure. -/
theorem le_packingDim_of_forall_le_limsup_dyadicLogRatio {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hμE : 0 < μ E) {s : ℝ}
    (h : ∀ x ∈ E, ENNReal.ofReal s ≤
      Filter.limsup (fun n : ℕ ↦ dyadicLogRatio (μ (euclideanDyadicCubeOf n x)) n) atTop) :
    ENNReal.ofReal s ≤ Metric.packingDim E := by
  by_cases hs0 : s ≤ 0
  · rw [ENNReal.ofReal_eq_zero.mpr hs0]; exact zero_le
  push Not at hs0
  rw [packingDim_eq_modifiedUpperBoxDim, modifiedUpperBoxDim_eq_iInf_cover]
  refine le_iInf fun A ↦ le_iInf fun hEA ↦ ?_
  have hex_pos : ∃ i : ℕ, 0 < μ (E ∩ A i) := by
    by_contra hall
    push Not at hall
    have hsub : E ⊆ ⋃ i, E ∩ A i := fun x hx ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hEA hx)
      exact Set.mem_iUnion.mpr ⟨i, hx, hi⟩
    have hzero : μ E = 0 :=
      measure_mono_null hsub (measure_iUnion_null fun i ↦ le_bot_iff.mp (hall i))
    exact hμE.ne' hzero
  obtain ⟨i₀, hi₀_pos⟩ := hex_pos
  set B : Set (EuclideanSpace ℝ (Fin d)) := E ∩ A i₀
  suffices hBdim : ENNReal.ofReal s ≤ Metric.upperBoxDim B by
    exact hBdim.trans ((Metric.upperBoxDim_mono Set.inter_subset_right).trans
      (le_iSup (fun i ↦ Metric.upperBoxDim (A i)) i₀))
  by_contra hBlt
  push Not at hBlt
  obtain ⟨u, hu_lt, C, hBscale⟩ := Metric.exists_hasBoxScaling_of_upperBoxDim_lt hBlt
  have hu_lt_s : (u : ℝ) < s := by
    rw [← ENNReal.ofReal_coe_nnreal] at hu_lt
    exact (ENNReal.ofReal_lt_ofReal_iff hs0).mp hu_lt
  let t : ℝ := ((u : ℝ) + s) / 2
  have hu_lt_t : (u : ℝ) < t := by change (u : ℝ) < ((u : ℝ) + s) / 2; linarith
  have ht_lt_s : t < s := by change ((u : ℝ) + s) / 2 < s; linarith
  have hJ_exists : ∀ n : ℕ, ∃ J : Finset (Fin d → ℤ),
      B ⊆ (⋃ j ∈ J, euclideanDyadicCube n j) ∧
      (J.card : ℝ) ≤ ((2 : ℝ) ^ d * (C : ℝ) * (4 : ℝ) ^ (u : ℝ)) * ((2 : ℝ) ^ (u : ℝ)) ^ n :=
    fun n ↦ exists_finset_dyadic_cover_of_hasBoxScaling hBscale n
  choose J hJ_cov hJ_card using hJ_exists
  classical
  let Kset : ℕ → Finset (Fin d → ℤ) := fun n ↦
    (J n).filter fun j ↦ μ (euclideanDyadicCube n j) ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ t)
  set Const : ℝ := (2 : ℝ) ^ d * (C : ℝ) * (4 : ℝ) ^ (u : ℝ)
  have hConst_nn : 0 ≤ Const := by positivity
  set ρ : ℝ := (2 : ℝ) ^ ((u : ℝ) - t)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos zero_lt_two _
  have hρ_lt_one : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hρ_enn_lt : ENNReal.ofReal ρ < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hρ_lt_one
  have hB_le_tail : ∀ N : ℕ, 1 ≤ N →
      μ B ≤ ENNReal.ofReal (Const * ρ ^ N) * (1 - ENNReal.ofReal ρ)⁻¹ := by
    intro N hN
    have hBsub : B ⊆ ⋃ m : ℕ, ⋃ j ∈ Kset (N + m), euclideanDyadicCube (N + m) j := by
      intro x hxB
      have ht_lt : ENNReal.ofReal t <
          Filter.limsup (fun n : ℕ ↦ dyadicLogRatio (μ (euclideanDyadicCubeOf n x)) n) atTop :=
        ((ENNReal.ofReal_lt_ofReal_iff hs0).mpr ht_lt_s).trans_le (h x hxB.1)
      have hfreq : ∃ᶠ n : ℕ in atTop,
          ENNReal.ofReal t < dyadicLogRatio (μ (euclideanDyadicCubeOf n x)) n :=
        Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) ht_lt
      obtain ⟨n, hnN, hnt⟩ := Filter.frequently_atTop.mp hfreq N
      have hn1 : 1 ≤ n := hN.trans hnN
      have hμ_lt : μ (euclideanDyadicCubeOf n x) < ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ t) :=
        lt_rpow_of_ofReal_lt_dyadicLogRatio hn1 hnt
      obtain ⟨j, hjJ, hxj⟩ := Set.mem_iUnion₂.mp (hJ_cov n hxB)
      have hj_eq : j = euclideanDyadicIndexOf n x := mem_euclideanDyadicCube_iff_eq_indexOf.mp hxj
      have hcube_eq : euclideanDyadicCube n j = euclideanDyadicCubeOf n x := by
        rw [euclideanDyadicCubeOf_def, hj_eq]
      have hjK : j ∈ Kset n := Finset.mem_filter.mpr ⟨hjJ, hcube_eq ▸ hμ_lt.le⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hnN
      exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion₂.mpr ⟨j, hjK, hxj⟩⟩
    have hstep : ∀ m : ℕ,
        μ (⋃ j ∈ Kset (N + m), euclideanDyadicCube (N + m) j) ≤
          ENNReal.ofReal (Const * ρ ^ N) * ENNReal.ofReal ρ ^ m := by
      intro m
      have h1 : μ (⋃ j ∈ Kset (N + m), euclideanDyadicCube (N + m) j) ≤
          ∑ j ∈ Kset (N + m), μ (euclideanDyadicCube (N + m) j) :=
        measure_biUnion_finset_le _ _
      have h2 : ∑ j ∈ Kset (N + m), μ (euclideanDyadicCube (N + m) j) ≤
          ((Kset (N + m)).card : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (N + m)) ^ t) := by
        calc ∑ j ∈ Kset (N + m), μ (euclideanDyadicCube (N + m) j)
            ≤ ∑ _j ∈ Kset (N + m), ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (N + m)) ^ t) :=
                Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2
          _ = ((Kset (N + m)).card : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (N + m)) ^ t) := by
                simp
      have hKcard : ((Kset (N + m)).card : ℝ) ≤ Const * ((2 : ℝ) ^ (u : ℝ)) ^ (N + m) :=
        (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (hJ_card (N + m))
      have hprod_eq :
          Const * ((2 : ℝ) ^ (u : ℝ)) ^ (N + m) * ((2 : ℝ)⁻¹ ^ (N + m)) ^ t =
            (Const * ρ ^ N) * ρ ^ m := by
        have hpow_u : ((2 : ℝ) ^ (u : ℝ)) ^ (N + m) = (2 : ℝ) ^ ((u : ℝ) * ((N + m : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        have hpow_t : ((2 : ℝ)⁻¹ ^ (N + m)) ^ t = (2 : ℝ) ^ (-(t * ((N + m : ℕ) : ℝ))) := by
          rw [inv_pow, ← Real.rpow_natCast (2 : ℝ) (N + m), ← Real.rpow_neg zero_le_two,
            ← Real.rpow_mul zero_le_two]; ring_nf
        have hpow_ρ : ρ ^ (N + m) = (2 : ℝ) ^ (((u : ℝ) - t) * ((N + m : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        have hexp :
            (u : ℝ) * ((N + m : ℕ) : ℝ) + -(t * ((N + m : ℕ) : ℝ)) =
              ((u : ℝ) - t) * ((N + m : ℕ) : ℝ) := by ring
        calc Const * ((2 : ℝ) ^ (u : ℝ)) ^ (N + m) * ((2 : ℝ)⁻¹ ^ (N + m)) ^ t
            = Const * (((2 : ℝ) ^ (u : ℝ)) ^ (N + m) * ((2 : ℝ)⁻¹ ^ (N + m)) ^ t) := mul_assoc ..
          _ = Const * ((2 : ℝ) ^ ((u : ℝ) * ((N + m : ℕ) : ℝ)) *
                (2 : ℝ) ^ (-(t * ((N + m : ℕ) : ℝ)))) := by rw [hpow_u, hpow_t]
          _ = Const * (2 : ℝ) ^ (((u : ℝ) - t) * ((N + m : ℕ) : ℝ)) := by
                rw [← Real.rpow_add zero_lt_two, hexp]
          _ = Const * ρ ^ (N + m) := by rw [← hpow_ρ]
          _ = (Const * ρ ^ N) * ρ ^ m := by rw [pow_add]; ring
      calc μ (⋃ j ∈ Kset (N + m), euclideanDyadicCube (N + m) j)
          ≤ ((Kset (N + m)).card : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (N + m)) ^ t) :=
              h1.trans h2
        _ = ENNReal.ofReal (((Kset (N + m)).card : ℝ) * ((2 : ℝ)⁻¹ ^ (N + m)) ^ t) := by
              rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (Const * ((2 : ℝ) ^ (u : ℝ)) ^ (N + m) * ((2 : ℝ)⁻¹ ^ (N + m)) ^ t) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKcard (by positivity))
        _ = ENNReal.ofReal ((Const * ρ ^ N) * ρ ^ m) := by rw [hprod_eq]
        _ = ENNReal.ofReal (Const * ρ ^ N) * ENNReal.ofReal ρ ^ m := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hρ_pos.le]
    calc μ B
        ≤ ∑' m : ℕ, μ (⋃ j ∈ Kset (N + m), euclideanDyadicCube (N + m) j) :=
            (measure_mono hBsub).trans (measure_iUnion_le _)
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (Const * ρ ^ N) * ENNReal.ofReal ρ ^ m :=
            tsum_le_tsum hstep
      _ = ENNReal.ofReal (Const * ρ ^ N) * ∑' m : ℕ, ENNReal.ofReal ρ ^ m :=
            ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (Const * ρ ^ N) * (1 - ENNReal.ofReal ρ)⁻¹ := by
            rw [ENNReal.tsum_geometric]
  have htend_zero :
      Tendsto (fun N : ℕ ↦ ENNReal.ofReal (Const * ρ ^ N) * (1 - ENNReal.ofReal ρ)⁻¹)
        atTop (𝓝 0) := by
    have hreal : Tendsto (fun N : ℕ ↦ Const * ρ ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt_one).const_mul Const
    have henn : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (Const * ρ ^ N)) atTop (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    have hinv_ne_top : (1 - ENNReal.ofReal ρ)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hρ_enn_lt).ne'
    simpa using ENNReal.Tendsto.mul_const henn (Or.inr hinv_ne_top)
  have hBzero : μ B ≤ 0 :=
    ge_of_tendsto htend_zero ((Filter.eventually_ge_atTop 1).mono hB_le_tail)
  exact not_lt_of_ge hBzero hi₀_pos

/-- `ℝ≥0∞`-valued form of `le_packingDim_of_forall_le_limsup_dyadicLogRatio`. -/
theorem le_packingDim_of_forall_le_limsup_dyadicLogRatio_ennreal {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hμE : 0 < μ E) {s : ℝ≥0∞}
    (h : ∀ x ∈ E, s ≤
      Filter.limsup (fun n : ℕ ↦ dyadicLogRatio (μ (euclideanDyadicCubeOf n x)) n) atTop) :
    s ≤ Metric.packingDim E := by
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  have hatop : a ≠ ⊤ := ne_top_of_lt ha
  rw [← ENNReal.ofReal_toReal hatop]
  exact le_packingDim_of_forall_le_limsup_dyadicLogRatio hμE fun x hx ↦
    (ENNReal.ofReal_toReal hatop).symm ▸ ha.le.trans (h x hx)

end UpperLocalDimensionBounds

end Papers.arxiv_2505_21217
