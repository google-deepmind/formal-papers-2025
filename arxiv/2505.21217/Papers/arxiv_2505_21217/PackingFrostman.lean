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

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Papers.arxiv_2505_21217.PackingDimEquiv

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Packing Frostman Lemmas, Analytic Approximation, and Equivalent Characterizations

Formalization of Cutler's compact and analytic packing Frostman lemmas, analytic compact-subset
approximation preserving packing dimension, and the four equivalent extremal-measure
characterizations of packing dimension (Section 2.3.1 of Falconer and Zhang). Re-exports
`packingDim_eq_modifiedUpperBoxDim` and upper local dimension lower bounds from
`Papers.«arxiv-2505.21217».PackingDimEquiv`. All proofs use standard Lean axioms only.

## Main declarations

- **Analytic compact approximation and packing Frostman lemmas (Cutler)**:
  `exists_isCompact_subset_packingDim_gt_of_analyticSet`,
  `exists_probMeasuresOn_packing_frostman_of_analyticSet`,
  `exists_probMeasuresOn_packing_frostman_of_isCompact`,
  `exists_probMeasuresOn_packing_frostman`,
  `exists_probMeasuresOn_packing_frostman_dyadic_of_analyticSet`,
  `exists_probMeasuresOn_packing_frostman_dyadic_of_isCompact`,
  `exists_probMeasuresOn_packing_frostman_dyadic`.
- **Equivalent characterizations of packing dimension**:
  `packingDim_eq_iSup_iInf_limsup_scaleLogRatio_of_analyticSet`,
  `packingDim_eq_iSup_iInf_limsup_scaleLogRatio`,
  `packingDim_eq_iSup_iInf_limsup_dyadicLogRatio_of_analyticSet`,
  `packingDim_eq_iSup_iInf_limsup_dyadicLogRatio`,
  `packingDim_eq_iSup_exists_const_ball_seq_of_analyticSet`,
  `packingDim_eq_iSup_exists_const_ball_seq`,
  `packingDim_eq_iSup_exists_frequently_dyadicCube_of_analyticSet`,
  `packingDim_eq_iSup_exists_frequently_dyadicCube`.

## Source correspondence

Corresponds to `FalconerZhang-MZ-05-01-26.tex`, Section 2.3.1:
- Lemma `\label{frostman-packing}` & analytic approximation (lines 433–436):
  `exists_isCompact_subset_packingDim_gt_of_analyticSet`,
  `exists_probMeasuresOn_packing_frostman_of_isCompact`,
  `exists_probMeasuresOn_packing_frostman_of_analyticSet`,
  `exists_probMeasuresOn_packing_frostman`.
- Eq. `\label{packingdimension}` (lines 449–456):
  `packingDim_eq_iSup_iInf_limsup_scaleLogRatio`,
  `packingDim_eq_iSup_iInf_limsup_dyadicLogRatio`,
  `packingDim_eq_iSup_exists_const_ball_seq`,
  `packingDim_eq_iSup_exists_frequently_dyadicCube`.
-/

public section

namespace Papers.arxiv_2505_21217

open Bornology Filter Function MeasureTheory Metric Set
open scoped ENNReal MeasureTheory NNReal Topology

/-! ### 1. Separated Ball-Tree Construction for Analytic Sets -/

section BallTreeConstruction

private lemma exists_finset_separated_of_lt_upperBoxDim {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hAbdd : Bornology.IsBounded A)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < Metric.upperBoxDim A)
    {η : ℝ} (hη : 0 < η) {M : ℝ} (hM : 0 < M) :
    ∃ (r : ℝ) (S : Finset (EuclideanSpace ℝ (Fin d))),
      0 < r ∧ r < η ∧ S.Nonempty ∧ (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ A ∧
      (∀ y ∈ S, ∀ z ∈ S, y ≠ z → 4 * r < dist y z) ∧
      M / (S.card : ℝ) ≤ (r / 2) ^ t := by
  have hAtb : TotallyBounded A :=
    hAbdd.isCompact_closure.totallyBounded.subset subset_closure
  have hmin_pos : 0 < min (4 * η) 1 / 2 := half_pos (lt_min (by linarith) zero_lt_one)
  set ε₀ : ℝ≥0 := min 1 ⟨min (4 * η) 1 / 2, hmin_pos.le⟩
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (NNReal.coe_pos.mp hmin_pos)
  have hε₀_lt : (ε₀ : ℝ) < 4 * η := by
    have h1 : (ε₀ : ℝ) ≤ min (4 * η) 1 / 2 :=
      by exact_mod_cast min_le_right (1 : ℝ≥0) ⟨min (4 * η) 1 / 2, hmin_pos.le⟩
    have h2 : min (4 * η) 1 ≤ 4 * η := min_le_left _ _
    linarith
  have hcov_fin : Metric.coveringNumber ε₀ A ≠ ⊤ := by
    have hex_fin : Metric.externalCoveringNumber (ε₀ / 2) A ≠ ⊤ := by
      obtain ⟨G, hGfin, hGcov⟩ :=
        (Metric.totallyBounded_iff.mp hAtb) ((ε₀ / 2 : ℝ≥0) : ℝ)
          (NNReal.coe_pos.mpr (half_pos hε₀_pos))
      have hGis : Metric.IsCover (ε₀ / 2) A G := by
        intro x hx
        obtain ⟨y, hyG, hxy⟩ := Set.mem_iUnion₂.mp (hGcov hx)
        exact ⟨y, hyG, (edist_dist x y).le.trans (by
          rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]
          exact hxy.le)⟩
      exact ne_top_of_le_ne_top (Set.encard_lt_top_iff.mpr hGfin).ne
        hGis.externalCoveringNumber_le_encard
    have hle : Metric.coveringNumber ε₀ A ≤ Metric.externalCoveringNumber (ε₀ / 2) A := by
      have heq : 2 * (ε₀ / 2) = ε₀ := mul_div_cancel₀ ε₀ two_ne_zero
      calc Metric.coveringNumber ε₀ A
          = Metric.coveringNumber (2 * (ε₀ / 2)) A := by rw [heq]
        _ ≤ Metric.packingNumber (2 * (ε₀ / 2)) A := Metric.coveringNumber_le_packingNumber _ _
        _ ≤ Metric.externalCoveringNumber (ε₀ / 2) A :=
            Metric.packingNumber_two_mul_le_externalCoveringNumber _ _
    exact ne_top_of_le_ne_top hex_fin hle
  set N₀ : ℕ := (Metric.coveringNumber ε₀ A).toNat
  have hcov_le_N₀ : (Metric.coveringNumber ε₀ A : ℝ≥0∞) ≤ (N₀ : ℝ≥0∞) := by
    rw [← ENat.natCast_toNat hcov_fin, ENat.toENNReal_coe]
  set C : ℝ≥0 := ⟨max ((N₀ : ℝ) + 1) (M * (8 : ℝ) ^ t + 1), by positivity⟩
  have hN₀_lt_C : (N₀ : ℝ≥0) < C := by
    rw [← NNReal.coe_lt_coe]
    exact lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hM8_lt_C : M * (8 : ℝ) ^ t < (C : ℝ) :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hC_pos : 0 < (C : ℝ) := lt_trans (by positivity) hM8_lt_C
  set tnn : ℝ≥0 := ⟨t, ht0⟩
  have hnot_scale : ¬ Metric.HasBoxScaling C tnn A := by
    intro hsc
    have hle := Metric.upperBoxDim_le_of_hasBoxScaling hsc
    have ht_eq : ENNReal.ofReal t = (tnn : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]; rfl
    exact not_lt_of_ge hle (ht_eq ▸ ht)
  rw [Metric.hasBoxScaling_iff] at hnot_scale
  push Not at hnot_scale
  obtain ⟨ε, hε0, hε1, hε_gt⟩ := hnot_scale hAbdd
  have hε_lt_ε₀ : ε < ε₀ := by
    by_contra hge
    push Not at hge
    have hone_le : (1 : ℝ≥0) ≤ ε⁻¹ ^ (t : ℝ) := by
      have h1 : (1 : ℝ≥0) ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
      simpa using NNReal.rpow_le_rpow h1 ht0
    have hle : (Metric.coveringNumber ε A : ℝ≥0∞) ≤ ((C * ε⁻¹ ^ (t : ℝ) : ℝ≥0) : ℝ≥0∞) := by
      calc (Metric.coveringNumber ε A : ℝ≥0∞)
          ≤ (Metric.coveringNumber ε₀ A : ℝ≥0∞) :=
              ENat.toENNReal_le.mpr (Metric.coveringNumber_anti hge)
        _ ≤ (N₀ : ℝ≥0∞) := hcov_le_N₀
        _ ≤ (C : ℝ≥0∞) := by
              rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe]; exact hN₀_lt_C.le
        _ = ((C * 1 : ℝ≥0) : ℝ≥0∞) := by simp
        _ ≤ ((C * ε⁻¹ ^ (t : ℝ) : ℝ≥0) : ℝ≥0∞) :=
              ENNReal.coe_le_coe.mpr (mul_le_mul_right hone_le C)
    exact not_lt_of_ge hle hε_gt
  have hpack_fin : Metric.packingNumber ε A ≠ ⊤ := by
    obtain ⟨G, hGfin, hGcov⟩ :=
      (Metric.totallyBounded_iff.mp hAtb) ((ε / 2 : ℝ≥0) : ℝ)
        (NNReal.coe_pos.mpr (half_pos hε0))
    have hGis : Metric.IsCover (ε / 2) A G := by
      intro x hx
      obtain ⟨y, hyG, hxy⟩ := Set.mem_iUnion₂.mp (hGcov hx)
      exact ⟨y, hyG, (edist_dist x y).le.trans (by
        rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]
        exact hxy.le)⟩
    have hle : Metric.packingNumber ε A ≤ Metric.externalCoveringNumber (ε / 2) A := by
      have heq : 2 * (ε / 2) = ε := mul_div_cancel₀ ε two_ne_zero
      simpa [heq] using Metric.packingNumber_two_mul_le_externalCoveringNumber (ε / 2) A
    exact ne_top_of_le_ne_top
      (ne_top_of_le_ne_top (Set.encard_lt_top_iff.mpr hGfin).ne
        hGis.externalCoveringNumber_le_encard)
      hle
  obtain ⟨Sset, hSsub, hSfin, hSsep, hScard⟩ := Metric.exists_set_encard_eq_packingNumber hpack_fin
  let S : Finset (EuclideanSpace ℝ (Fin d)) := hSfin.toFinset
  let r : ℝ := (ε : ℝ) / 4
  have hr_pos : 0 < r := div_pos (NNReal.coe_pos.mpr hε0) (by norm_num)
  have hr_lt : r < η := by
    have h1 : (ε : ℝ) < (ε₀ : ℝ) := NNReal.coe_lt_coe.mpr hε_lt_ε₀
    change (ε : ℝ) / 4 < η
    linarith
  have hS_gt : ((C * ε⁻¹ ^ (t : ℝ) : ℝ≥0) : ℝ≥0∞) < ((S.card : ℝ≥0) : ℝ≥0∞) := by
    have h1 : ((S.card : ℝ≥0) : ℝ≥0∞) = (Metric.packingNumber ε A : ℝ≥0∞) := by
      rw [ENNReal.coe_natCast, ← hScard, ← hSfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard,
        ENat.toENNReal_coe]
    rw [h1]
    exact hε_gt.trans_le (ENat.toENNReal_le.mpr (Metric.coveringNumber_le_packingNumber ε A))
  have hS_gt_real : (C : ℝ) * (ε : ℝ)⁻¹ ^ t < (S.card : ℝ) := by
    have hnn : C * ε⁻¹ ^ (t : ℝ) < (S.card : ℝ≥0) := ENNReal.coe_lt_coe.mp hS_gt
    have hreal : ((C * ε⁻¹ ^ (t : ℝ) : ℝ≥0) : ℝ) < ((S.card : ℝ≥0) : ℝ) :=
      NNReal.coe_lt_coe.mpr hnn
    simpa [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv] using hreal
  have hS_pos : 0 < (S.card : ℝ) :=
    lt_trans (mul_pos hC_pos (Real.rpow_pos_of_pos (inv_pos.mpr (NNReal.coe_pos.mpr hε0)) t))
      hS_gt_real
  have hSne : S.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hS_pos)
  refine ⟨r, S, hr_pos, hr_lt, hSne, by simpa [S] using hSsub, fun y hy z hz hyz ↦ ?_, ?_⟩
  · have hed : (ε : ℝ≥0∞) < edist y z :=
      hSsep (hSfin.mem_toFinset.mp hy) (hSfin.mem_toFinset.mp hz) hyz
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hed
    have hlt : (ε : ℝ) < dist y z :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg ε)).mp hed
    change 4 * ((ε : ℝ) / 4) < dist y z
    linarith
  · have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε0
    have hpow_eq : (8 : ℝ) ^ t * (ε : ℝ)⁻¹ ^ t = ((r / 2) ^ t)⁻¹ := by
      have hr2 : r / 2 = (ε : ℝ) / 8 := by change (ε : ℝ) / 4 / 2 = (ε : ℝ) / 8; ring
      rw [hr2, ← Real.mul_rpow (by norm_num) (inv_nonneg.mpr hε_pos.le),
        ← Real.inv_rpow (by positivity), inv_div, div_eq_mul_inv]
    have hM_le : M * ((r / 2) ^ t)⁻¹ ≤ (S.card : ℝ) := by
      rw [← hpow_eq, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hM8_lt_C.le
        (Real.rpow_nonneg (inv_nonneg.mpr hε_pos.le) t)).trans hS_gt_real.le
    rw [div_le_iff₀ hS_pos]
    have hr2_pos : 0 < (r / 2) ^ t := Real.rpow_pos_of_pos (half_pos hr_pos) t
    calc M = M * ((r / 2) ^ t)⁻¹ * (r / 2) ^ t := by
          rw [mul_assoc, inv_mul_cancel₀ hr2_pos.ne', mul_one]
      _ ≤ (S.card : ℝ) * (r / 2) ^ t := mul_le_mul_of_nonneg_right hM_le hr2_pos.le
      _ = (r / 2) ^ t * (S.card : ℝ) := mul_comm _ _

private def baireCylinder (k : ℕ) (σ : ℕ → ℕ) : Set (ℕ → ℕ) :=
  {τ | ∀ i : Fin k, τ i = σ i}

private lemma mem_baireCylinder_self (k : ℕ) (σ : ℕ → ℕ) : σ ∈ baireCylinder k σ :=
  fun _ ↦ rfl

private lemma isOpen_baireCylinder (k : ℕ) (σ : ℕ → ℕ) : IsOpen (baireCylinder k σ) := by
  have heq : baireCylinder k σ = ⋂ i : Fin k, (fun τ : ℕ → ℕ ↦ τ i) ⁻¹' {σ i} := by
    ext τ; simp [baireCylinder]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ (isOpen_discrete _).preimage (continuous_apply (i : ℕ))

private lemma isClosed_baireCylinder (k : ℕ) (σ : ℕ → ℕ) : IsClosed (baireCylinder k σ) := by
  have heq : baireCylinder k σ = ⋂ i : Fin k, (fun τ : ℕ → ℕ ↦ τ i) ⁻¹' {σ i} := by
    ext τ; simp [baireCylinder]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_singleton.preimage (continuous_apply (i : ℕ))

private lemma baireCylinder_mem_nhds (k : ℕ) (σ : ℕ → ℕ) : baireCylinder k σ ∈ 𝓝 σ :=
  (isOpen_baireCylinder k σ).mem_nhds (mem_baireCylinder_self k σ)

private lemma exists_baireCylinder_subset_of_mem_nhds {σ : ℕ → ℕ} {U : Set (ℕ → ℕ)}
    (hU : U ∈ 𝓝 σ) : ∃ k : ℕ, baireCylinder k σ ⊆ U := by
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, t, ht, hsub⟩ := hU
  refine ⟨I.sup id + 1, fun τ hτ ↦ hsub fun i hi ↦ ?_⟩
  have hilt : i < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have heq : τ i = σ i := hτ ⟨i, hilt⟩
  rw [heq]
  exact mem_of_mem_nhds (ht i)

private structure BallTreeNode where
  seq : ℕ → ℕ
  depth : ℕ
  rad : ℝ
  mass : ℝ

private noncomputable def treeMeasure {d : ℕ} (f : (ℕ → ℕ) → EuclideanSpace ℝ (Fin d))
    (L : List BallTreeNode) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (L.map fun u ↦ ENNReal.ofReal u.mass • Measure.dirac (f u.seq)).sum

private lemma treeMeasure_cons {d : ℕ} (f : (ℕ → ℕ) → EuclideanSpace ℝ (Fin d))
    (u : BallTreeNode) (L : List BallTreeNode) :
    treeMeasure f (u :: L) = ENNReal.ofReal u.mass • Measure.dirac (f u.seq) + treeMeasure f L :=
  rfl

private lemma treeMeasure_append {d : ℕ} (f : (ℕ → ℕ) → EuclideanSpace ℝ (Fin d))
    (L₁ L₂ : List BallTreeNode) :
    treeMeasure f (L₁ ++ L₂) = treeMeasure f L₁ + treeMeasure f L₂ := by
  simp [treeMeasure, List.map_append, List.sum_append]

private lemma treeMeasure_flatMap {d : ℕ} (f : (ℕ → ℕ) → EuclideanSpace ℝ (Fin d))
    (L : List BallTreeNode) (g : BallTreeNode → List BallTreeNode) :
    treeMeasure f (L.flatMap g) = (L.map fun u ↦ treeMeasure f (g u)).sum := by
  induction L with
  | nil => simp [treeMeasure]
  | cons u L ih => simp [List.flatMap_cons, treeMeasure_append, ih]

private lemma list_sum_measure_apply {α : Type*} [MeasurableSpace α]
    (ms : List (Measure α)) (s : Set α) :
    ms.sum s = (ms.map fun μ ↦ μ s).sum := by
  induction ms with
  | nil => simp
  | cons μ ms ih => simp [ih]

private lemma treeMeasure_apply_le {d : ℕ} (f : (ℕ → ℕ) → EuclideanSpace ℝ (Fin d))
    (L : List BallTreeNode) (hpos : ∀ u ∈ L, 0 ≤ u.mass) (s : Set (EuclideanSpace ℝ (Fin d))) :
    treeMeasure f L s ≤ ENNReal.ofReal (L.map BallTreeNode.mass).sum := by
  induction L with
  | nil => simp [treeMeasure]
  | cons u L ih =>
    have hu0 : 0 ≤ u.mass := hpos u (List.mem_cons_self ..)
    have hL0 : ∀ v ∈ L, 0 ≤ v.mass := fun v hv ↦ hpos v (List.mem_cons_of_mem _ hv)
    have hLsum : 0 ≤ (L.map BallTreeNode.mass).sum :=
      List.sum_nonneg
        (by simp only [List.mem_map, forall_exists_index, and_imp]
            rintro _ v hv rfl; exact hL0 v hv)
    rw [treeMeasure_cons, add_apply, List.map_cons, List.sum_cons,
      ENNReal.ofReal_add hu0 hLsum]
    refine add_le_add ?_ (ih hL0)
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact (mul_le_mul_right (prob_le_one (μ := Measure.dirac (f u.seq))) _).trans_eq (mul_one _)

private lemma treeMeasure_univ {d : ℕ} (f : (ℕ → ℕ) → EuclideanSpace ℝ (Fin d))
    (L : List BallTreeNode) (hpos : ∀ u ∈ L, 0 ≤ u.mass) :
    treeMeasure f L Set.univ = ENNReal.ofReal (L.map BallTreeNode.mass).sum := by
  induction L with
  | nil => simp [treeMeasure]
  | cons u L ih =>
    have hu0 : 0 ≤ u.mass := hpos u (List.mem_cons_self ..)
    have hL0 : ∀ v ∈ L, 0 ≤ v.mass := fun v hv ↦ hpos v (List.mem_cons_of_mem _ hv)
    have hLsum : 0 ≤ (L.map BallTreeNode.mass).sum :=
      List.sum_nonneg
        (by simp only [List.mem_map, forall_exists_index, and_imp]
            rintro _ v hv rfl; exact hL0 v hv)
    rw [treeMeasure_cons, add_apply, List.map_cons, List.sum_cons,
      ENNReal.ofReal_add hu0 hLsum, ih hL0]
    simp

private lemma treeMeasure_eq_zero_of_forall_notMem {d : ℕ}
    (f : (ℕ → ℕ) → EuclideanSpace ℝ (Fin d))
    (L : List BallTreeNode) {s : Set (EuclideanSpace ℝ (Fin d))}
    (h : ∀ u ∈ L, f u.seq ∉ s) :
    treeMeasure f L s = 0 := by
  induction L with
  | nil => simp [treeMeasure]
  | cons u L ih =>
    rw [treeMeasure_cons, add_apply,
      ih (fun v hv ↦ h v (List.mem_cons_of_mem _ hv)), add_zero,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hdir : Measure.dirac (f u.seq) s = 0 :=
      measure_mono_null (Set.subset_compl_singleton_iff.mpr (h u (List.mem_cons_self ..)))
        (by rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp)
    rw [hdir, mul_zero]

private lemma list_sum_flatMap {α β : Type*} [AddCommMonoid β]
    (l : List α) (g : α → List β) :
    (l.flatMap g).sum = (l.map fun a ↦ (g a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma list_pairwise_of_mem_of_symm {α : Type*} {R : α → α → Prop}
    (hR : ∀ {x y}, R x y → R y x) {l : List α} (h : l.Pairwise R) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : R a b := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons x xs ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact h.1 b hb'
    · exact hR (h.1 a ha')
    · exact ih h.2 ha' hb'

private def BallTreeValid {d : ℕ} (f : (ℕ → ℕ) → EuclideanSpace ℝ (Fin d))
    (A₀ : Set (ℕ → ℕ)) (m : ℕ) (u : BallTreeNode) : Prop :=
  u.seq ∈ A₀ ∧ m ≤ u.depth ∧ 0 < u.rad ∧ 0 < u.mass ∧
    f '' baireCylinder u.depth u.seq ⊆ Metric.ball (f u.seq) (u.rad / 4)

private def iterChildren (children : ℕ → BallTreeNode → List BallTreeNode) :
    ℕ → ℕ → BallTreeNode → List BallTreeNode
  | _, 0, u => [u]
  | m, j + 1, u => (iterChildren children m j u).flatMap (children (m + j))

private lemma exists_ballTree_branch {d : ℕ}
    {f : (ℕ → ℕ) → EuclideanSpace ℝ (Fin d)} (hf_cont : Continuous f)
    {A₀ : Set (ℕ → ℕ)} {t : ℝ} (ht0 : 0 ≤ t)
    (hA₀_local : ∀ σ ∈ A₀, ∀ k : ℕ,
      ENNReal.ofReal t < Metric.upperBoxDim (f '' (A₀ ∩ baireCylinder k σ)))
    (m : ℕ) (u : BallTreeNode) (hu : BallTreeValid f A₀ m u) :
    ∃ cs : List BallTreeNode,
      cs ≠ [] ∧
      (∀ c ∈ cs, BallTreeValid f A₀ (m + 1) c) ∧
      (∀ c ∈ cs, c.rad < (2 : ℝ)⁻¹ ^ (m + 1) ∧ c.mass ≤ (c.rad / 2) ^ t) ∧
      (∀ c ∈ cs, u.depth < c.depth ∧ baireCylinder c.depth c.seq ⊆ baireCylinder u.depth u.seq) ∧
      (∀ c ∈ cs, Metric.closedBall (f c.seq) (3 * c.rad / 2) ⊆
        Metric.closedBall (f u.seq) (u.rad / 2)) ∧
      (cs.map BallTreeNode.mass).sum = u.mass ∧
      cs.Pairwise (fun c₁ c₂ ↦ Disjoint (Metric.closedBall (f c₁.seq) (3 * c₁.rad / 2))
        (Metric.closedBall (f c₂.seq) (3 * c₂.rad / 2))) := by
  obtain ⟨huA, _, hurad, humass, hucyl⟩ := hu
  let W : Set (ℕ → ℕ) := A₀ ∩ baireCylinder u.depth u.seq
  have hWbdd : Bornology.IsBounded (f '' W) :=
    Metric.isBounded_ball.subset ((Set.image_mono Set.inter_subset_right).trans hucyl)
  have hWdim : ENNReal.ofReal t < Metric.upperBoxDim (f '' W) := hA₀_local u.seq huA u.depth
  have hη_pos : 0 < min (u.rad / 8) ((2 : ℝ)⁻¹ ^ (m + 1)) :=
    lt_min (by positivity) (by positivity)
  obtain ⟨r', S, hr'_pos, hr'_lt, hSne, hSsub, hSsep, hSmass⟩ :=
    exists_finset_separated_of_lt_upperBoxDim hWbdd ht0 hWdim hη_pos humass
  have hr'_lt_rad : r' < u.rad / 8 := hr'_lt.trans_le (min_le_left _ _)
  have hr'_lt_pow : r' < (2 : ℝ)⁻¹ ^ (m + 1) := hr'_lt.trans_le (min_le_right _ _)
  have hpick : ∀ y : EuclideanSpace ℝ (Fin d), y ∈ S →
      ∃ (σ : ℕ → ℕ) (k : ℕ), σ ∈ W ∧ f σ = y ∧ u.depth < k ∧ m + 1 ≤ k ∧
        f '' baireCylinder k σ ⊆ Metric.ball y (r' / 4) := by
    intro y hy
    obtain ⟨σ, hσW, hfy⟩ := hSsub hy
    have hpre : f ⁻¹' Metric.ball y (r' / 4) ∈ 𝓝 σ := by
      rw [← hfy]
      exact hf_cont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
    obtain ⟨k₁, hk₁⟩ := exists_baireCylinder_subset_of_mem_nhds hpre
    let k := max k₁ (max (u.depth + 1) (m + 1))
    refine ⟨σ, k, hσW, hfy, lt_of_lt_of_le (Nat.lt_succ_self _)
      ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans (le_max_right _ _), ?_⟩
    refine Set.Subset.trans
      (Set.image_mono (s := baireCylinder k σ) (t := baireCylinder k₁ σ) fun τ hτ i ↦
        hτ ⟨i.1, lt_of_lt_of_le i.2 (le_max_left _ _)⟩)
      (Set.image_subset_iff.mpr hk₁)
  classical
  let mkChild : EuclideanSpace ℝ (Fin d) → BallTreeNode := fun y ↦
    if hy : y ∈ S then
      let σ := Classical.choose (hpick y hy)
      let k := Classical.choose (Classical.choose_spec (hpick y hy))
      ⟨σ, k, r', u.mass / (S.card : ℝ)⟩
    else u
  let cs : List BallTreeNode := S.toList.map mkChild
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have hcs_mem : ∀ {c}, c ∈ cs → ∃ y ∈ S, c = mkChild y := by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
    exact ⟨y, Finset.mem_toList.mp hy, rfl⟩
  have hchild_spec : ∀ {y} (hy : y ∈ S),
      (mkChild y).seq ∈ W ∧ f (mkChild y).seq = y ∧ u.depth < (mkChild y).depth ∧
      m + 1 ≤ (mkChild y).depth ∧ (mkChild y).rad = r' ∧
      (mkChild y).mass = u.mass / (S.card : ℝ) ∧
      f '' baireCylinder (mkChild y).depth (mkChild y).seq ⊆ Metric.ball y (r' / 4) := by
    intro y hy
    have hmk : mkChild y =
        ⟨Classical.choose (hpick y hy),
          Classical.choose (Classical.choose_spec (hpick y hy)), r',
          u.mass / (S.card : ℝ)⟩ := by
      simp [mkChild, hy]
    rw [hmk]
    have hspec := Classical.choose_spec (Classical.choose_spec (hpick y hy))
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, rfl, rfl, hspec.2.2.2.2⟩
  refine ⟨cs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hnil
    have hnil' : S.toList = [] := List.map_eq_nil_iff.mp hnil
    obtain ⟨y, hy⟩ := hSne
    have : y ∈ S.toList := Finset.mem_toList.mpr hy
    rw [hnil'] at this
    exact List.not_mem_nil this
  · intro c hc
    obtain ⟨y, hy, rfl⟩ := hcs_mem hc
    obtain ⟨hσW, hfy, _, hdep, hrad, hmass, hcyl'⟩ := hchild_spec hy
    refine ⟨hσW.1, hdep, hrad ▸ hr'_pos, hmass ▸ div_pos humass hScard_pos, ?_⟩
    rwa [hfy, hrad]
  · intro c hc
    obtain ⟨y, hy, rfl⟩ := hcs_mem hc
    obtain ⟨_, _, _, _, hrad, hmass, _⟩ := hchild_spec hy
    rw [hrad, hmass]
    exact ⟨hr'_lt_pow, hSmass⟩
  · intro c hc
    obtain ⟨y, hy, rfl⟩ := hcs_mem hc
    obtain ⟨hσW, _, hlt, _, _, _, _⟩ := hchild_spec hy
    refine ⟨hlt, fun τ hτ i ↦ ?_⟩
    have h1 : τ i = (mkChild y).seq i := hτ ⟨i.1, lt_trans i.2 hlt⟩
    exact h1.trans (hσW.2 i)
  · intro c hc
    obtain ⟨y, hy, rfl⟩ := hcs_mem hc
    obtain ⟨hσW, hfy, _, _, hrad, _, _⟩ := hchild_spec hy
    rw [hfy, hrad]
    have hy_ball : y ∈ Metric.ball (f u.seq) (u.rad / 4) := hucyl ⟨(mkChild y).seq, hσW.2, hfy⟩
    rw [Metric.mem_ball] at hy_ball
    intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    linarith [dist_triangle z y (f u.seq)]
  · have hmap : cs.map BallTreeNode.mass = S.toList.map (fun _ ↦ u.mass / (S.card : ℝ)) := by
      simp only [cs, List.map_map]
      refine List.map_congr_left fun y hy ↦ ?_
      exact (hchild_spec (Finset.mem_toList.mp hy)).2.2.2.2.2.1
    rw [hmap, List.map_const', List.sum_replicate, nsmul_eq_mul, Finset.length_toList]
    exact mul_div_cancel₀ u.mass hScard_pos.ne'
  · rw [List.pairwise_map]
    refine S.nodup_toList.imp_of_mem fun {y₁ y₂} hy₁ hy₂ hne ↦ ?_
    have hy₁S : y₁ ∈ S := Finset.mem_toList.mp hy₁
    have hy₂S : y₂ ∈ S := Finset.mem_toList.mp hy₂
    obtain ⟨_, hfy₁, _, _, hrad₁, _, _⟩ := hchild_spec hy₁S
    obtain ⟨_, hfy₂, _, _, hrad₂, _, _⟩ := hchild_spec hy₂S
    rw [hfy₁, hfy₂, hrad₁, hrad₂]
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rw [Metric.mem_closedBall] at hz₁ hz₂
    have hdist : 4 * r' < dist y₁ y₂ := hSsep y₁ hy₁S y₂ hy₂S hne
    have htri : dist y₁ y₂ ≤ dist y₁ z + dist z y₂ := dist_triangle y₁ z y₂
    rw [dist_comm y₁ z] at htri
    linarith

private lemma ballTree_compact_eq_iInter {d : ℕ}
    {f : (ℕ → ℕ) → EuclideanSpace ℝ (Fin d)} (hf_cont : Continuous f)
    {A₀ : Set (ℕ → ℕ)} {t : ℝ} (children : ℕ → BallTreeNode → List BallTreeNode)
    (L : ℕ → List BallTreeNode)
    (hL_succ : ∀ m, L (m + 1) = (L m).flatMap (children m))
    (hL_valid : ∀ m, ∀ u ∈ L m, BallTreeValid f A₀ m u)
    (hL_bound : ∀ m, 1 ≤ m → ∀ u ∈ L m, u.rad < (2 : ℝ)⁻¹ ^ m ∧ u.mass ≤ (u.rad / 2) ^ t)
    (hL_pairwise : ∀ m, (L m).Pairwise (fun u v ↦
      Disjoint (Metric.closedBall (f u.seq) (3 * u.rad / 2))
        (Metric.closedBall (f v.seq) (3 * v.rad / 2))))
    (hchildren_spec : ∀ {m u}, BallTreeValid f A₀ m u →
      (∀ c ∈ children m u, u.depth < c.depth ∧
        baireCylinder c.depth c.seq ⊆ baireCylinder u.depth u.seq) ∧
      (∀ c ∈ children m u, Metric.closedBall (f c.seq) (3 * c.rad / 2) ⊆
        Metric.closedBall (f u.seq) (u.rad / 2))) :
    ∃ K ⊆ Set.range f, IsCompact K ∧
      K = ⋂ m : ℕ, ⋃ u ∈ L m, Metric.closedBall (f u.seq) (u.rad / 2) := by
  classical
  let T : Set (ℕ → ℕ) := ⋂ m : ℕ, ⋃ u ∈ L m, baireCylinder u.depth u.seq
  have hT_closed : IsClosed T := isClosed_iInter fun m ↦ by
    have heq : (⋃ u ∈ L m, baireCylinder u.depth u.seq) =
        ⋃ u ∈ (L m).toFinset, baireCylinder u.depth u.seq := by ext τ; simp
    rw [heq]
    exact (L m).toFinset.finite_toSet.isClosed_biUnion fun u _ ↦
      isClosed_baireCylinder u.depth u.seq
  have hT_compact : IsCompact T := by
    let bound : ℕ → ℕ := fun i ↦ ((L (i + 1)).map fun u ↦ u.seq i).foldr max 0
    have hle_foldr : ∀ (xs : List ℕ) (a : ℕ), a ∈ xs → a ≤ xs.foldr max 0 := by
      intro xs a ha
      induction xs with
      | nil => exact absurd ha List.not_mem_nil
      | cons b xs ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact le_max_left _ _
        · exact (ih ha').trans (le_max_right _ _)
    have hT_sub : T ⊆ Set.univ.pi (fun i : ℕ ↦ Set.Iic (bound i)) := by
      intro τ hτ i _
      obtain ⟨u, huL, hτu⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hτ (i + 1))
      have hdep : i < u.depth := lt_of_lt_of_le (Nat.lt_succ_self i) (hL_valid (i + 1) u huL).2.1
      rw [Set.mem_Iic, hτu ⟨i, hdep⟩]
      exact hle_foldr _ _ (List.mem_map.mpr ⟨u, huL, rfl⟩)
    exact (isCompact_univ_pi fun i ↦ (Set.finite_Iic (bound i)).isCompact).of_isClosed_subset
      hT_closed hT_sub
  refine ⟨f '' T, Set.image_subset_range f T, hT_compact.image hf_cont, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    refine Set.mem_iInter.mpr fun m ↦ ?_
    obtain ⟨u, huL, hτu⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hτ m)
    refine Set.mem_iUnion₂.mpr ⟨u, huL, ?_⟩
    have hball := (hL_valid m u huL).2.2.2.2 ⟨τ, hτu, rfl⟩
    rw [Metric.mem_ball] at hball
    rw [Metric.mem_closedBall]
    linarith [(hL_valid m u huL).2.2.1]
  · intro x hx
    have hex_u : ∀ m, ∃ u ∈ L m, x ∈ Metric.closedBall (f u.seq) (u.rad / 2) := fun m ↦ by
      simpa only [Set.mem_iUnion, exists_prop] using Set.mem_iInter.mp hx m
    choose u hu_mem hu_x using hex_u
    have huniq : ∀ m v, v ∈ L m → x ∈ Metric.closedBall (f v.seq) (v.rad / 2) → v = u m := by
      intro m v hvL hvx
      by_contra hne
      have hdisj := list_pairwise_of_mem_of_symm (fun h ↦ h.symm) (hL_pairwise m) hvL (hu_mem m) hne
      have hv1 : x ∈ Metric.closedBall (f v.seq) (3 * v.rad / 2) :=
        Metric.closedBall_subset_closedBall (by linarith [(hL_valid m v hvL).2.2.1]) hvx
      have hu1 : x ∈ Metric.closedBall (f (u m).seq) (3 * (u m).rad / 2) :=
        Metric.closedBall_subset_closedBall (by linarith [(hL_valid m (u m) (hu_mem m)).2.2.1])
          (hu_x m)
      exact Set.disjoint_left.mp hdisj hv1 hu1
    have hu_child : ∀ m, u (m + 1) ∈ children m (u m) := by
      intro m
      have h1 : u (m + 1) ∈ (L m).flatMap (children m) := hL_succ m ▸ hu_mem (m + 1)
      obtain ⟨v, hvL, huv⟩ := List.mem_flatMap.mp h1
      have hvx : x ∈ Metric.closedBall (f v.seq) (v.rad / 2) :=
        ((hchildren_spec (hL_valid m v hvL)).2 (u (m + 1)) huv)
          (Metric.closedBall_subset_closedBall
            (by linarith [(hL_valid (m + 1) (u (m + 1)) (hu_mem (m + 1))).2.2.1])
            (hu_x (m + 1)))
      rwa [← huniq m v hvL hvx]
    have hu_agree : ∀ a b, a ≤ b → ∀ j < (u a).depth, (u b).seq j = (u a).seq j := by
      intro a b hab
      induction hab with
      | refl => intro _ _; rfl
      | @step m hm ih =>
        intro j hj
        have hdep_le : (u a).depth ≤ (u m).depth := by
          clear ih
          induction hm with
          | refl => exact le_rfl
          | @step k hk ihk =>
            exact ihk.trans ((hchildren_spec (hL_valid k (u k) (hu_mem k))).1
              (u (k + 1)) (hu_child k)).1.le
        have hsub := ((hchildren_spec (hL_valid m (u m) (hu_mem m))).1
          (u (m + 1)) (hu_child m)).2
        exact (hsub (mem_baireCylinder_self _ _) ⟨j, lt_of_lt_of_le hj hdep_le⟩).trans (ih j hj)
    let τ : ℕ → ℕ := fun j ↦ (u (j + 1)).seq j
    have hτ_cyl : ∀ m, τ ∈ baireCylinder (u m).depth (u m).seq := by
      intro m ⟨j, hj⟩
      change (u (j + 1)).seq j = (u m).seq j
      rcases le_total (j + 1) m with hle | hle
      · have hj' : j < (u (j + 1)).depth :=
          lt_of_lt_of_le (Nat.lt_succ_self j) (hL_valid (j + 1) (u (j + 1)) (hu_mem (j + 1))).2.1
        exact (hu_agree (j + 1) m hle j hj').symm
      · exact hu_agree m (j + 1) hle j hj
    have hτT : τ ∈ T := Set.mem_iInter.mpr fun m ↦ Set.mem_iUnion₂.mpr ⟨u m, hu_mem m, hτ_cyl m⟩
    have hfx : f τ = x := by
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      have htend : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨m, hm1, hmδ⟩ := ((Filter.eventually_ge_atTop 1).and
        (htend.eventually (gt_mem_nhds hε))).exists
      have hball1 := (hL_valid m (u m) (hu_mem m)).2.2.2.2 ⟨τ, hτ_cyl m, rfl⟩
      rw [Metric.mem_ball] at hball1
      have hball2 := hu_x m
      rw [Metric.mem_closedBall] at hball2
      have hrad_lt := (hL_bound m hm1 (u m) (hu_mem m)).1
      have hrad_pos := (hL_valid m (u m) (hu_mem m)).2.2.1
      have htri := dist_triangle (f τ) (f (u m).seq) x
      rw [dist_comm (f (u m).seq) x] at htri
      linarith
    exact ⟨τ, hτT, hfx⟩

private lemma ballTree_compact_and_measure {d : ℕ}
    {f : (ℕ → ℕ) → EuclideanSpace ℝ (Fin d)} (hf_cont : Continuous f)
    {A₀ : Set (ℕ → ℕ)} {t : ℝ} (u₀ : BallTreeNode) (hu₀_valid : BallTreeValid f A₀ 0 u₀)
    (hu₀_mass : u₀.mass = 1) (children : ℕ → BallTreeNode → List BallTreeNode)
    (hchildren_spec : ∀ {m u}, BallTreeValid f A₀ m u →
      children m u ≠ [] ∧
      (∀ c ∈ children m u, BallTreeValid f A₀ (m + 1) c) ∧
      (∀ c ∈ children m u, c.rad < (2 : ℝ)⁻¹ ^ (m + 1) ∧ c.mass ≤ (c.rad / 2) ^ t) ∧
      (∀ c ∈ children m u, u.depth < c.depth ∧
        baireCylinder c.depth c.seq ⊆ baireCylinder u.depth u.seq) ∧
      (∀ c ∈ children m u, Metric.closedBall (f c.seq) (3 * c.rad / 2) ⊆
        Metric.closedBall (f u.seq) (u.rad / 2)) ∧
      ((children m u).map BallTreeNode.mass).sum = u.mass ∧
      (children m u).Pairwise (fun c₁ c₂ ↦
        Disjoint (Metric.closedBall (f c₁.seq) (3 * c₁.rad / 2))
          (Metric.closedBall (f c₂.seq) (3 * c₂.rad / 2)))) :
    ∃ K ⊆ Set.range f, IsCompact K ∧ ∃ μ ∈ probMeasuresOn K,
      ∀ x : EuclideanSpace ℝ (Fin d), ∀ δ > 0,
        ∃ r ∈ Set.Ioo 0 δ, μ (Metric.closedBall x r) ≤ ENNReal.ofReal (r ^ t) := by
  classical
  let L : ℕ → List BallTreeNode := fun m ↦ iterChildren children 0 m u₀
  have hL_zero : L 0 = [u₀] := rfl
  have hL_succ : ∀ m, L (m + 1) = (L m).flatMap (children m) := fun m ↦ by
    simp [L, iterChildren]
  have hiter_add : ∀ m j, L (m + j) = (L m).flatMap (iterChildren children m j) := by
    intro m j
    induction j with
    | zero => simp [iterChildren]
    | succ j ih =>
      rw [← Nat.add_assoc, hL_succ, ih]
      change ((L m).flatMap (iterChildren children m j)).flatMap (children (m + j)) =
        (L m).flatMap (fun u ↦ (iterChildren children m j u).flatMap (children (m + j)))
      rw [List.flatMap_assoc]
  have hiter_props : ∀ (m j : ℕ) (u : BallTreeNode), BallTreeValid f A₀ m u →
      (∀ w ∈ iterChildren children m j u, BallTreeValid f A₀ (m + j) w) ∧
      (∀ w ∈ iterChildren children m j u, Metric.closedBall (f w.seq) (w.rad / 2) ⊆
        Metric.closedBall (f u.seq) (u.rad / 2)) ∧
      ((iterChildren children m j u).map BallTreeNode.mass).sum = u.mass := by
    intro m j
    induction j with
    | zero =>
      intro u hu
      exact ⟨fun w hw ↦ by simpa [iterChildren] using (List.mem_singleton.mp hw) ▸ hu,
        fun w hw ↦ (List.mem_singleton.mp hw) ▸ Set.Subset.rfl,
        by simp [iterChildren]⟩
    | succ j ih =>
      intro u hu
      obtain ⟨hval_j, hball_j, hmass_j⟩ := ih u hu
      have hstep : iterChildren children m (j + 1) u =
          (iterChildren children m j u).flatMap (children (m + j)) := rfl
      rw [hstep]
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        obtain ⟨v, hv, hwc⟩ := List.mem_flatMap.mp hw
        exact (hchildren_spec (hval_j v hv)).2.1 w hwc
      · intro w hw
        obtain ⟨v, hv, hwc⟩ := List.mem_flatMap.mp hw
        have hwv := hchildren_spec (hval_j v hv)
        have hhalf : Metric.closedBall (f w.seq) (w.rad / 2) ⊆
            Metric.closedBall (f w.seq) (3 * w.rad / 2) :=
          Metric.closedBall_subset_closedBall (by linarith [(hwv.2.1 w hwc).2.2.1])
        exact hhalf.trans ((hwv.2.2.2.2.1 w hwc).trans (hball_j v hv))
      · rw [List.map_flatMap, list_sum_flatMap]
        have hcongr :
            (iterChildren children m j u).map
                (fun v ↦ ((children (m + j) v).map BallTreeNode.mass).sum) =
              (iterChildren children m j u).map BallTreeNode.mass := by
          refine List.map_congr_left fun v hv ↦ ?_
          exact (hchildren_spec (hval_j v hv)).2.2.2.2.2.1
        rw [hcongr, hmass_j]
  have hL_valid : ∀ m, ∀ u ∈ L m, BallTreeValid f A₀ m u := fun m u hu ↦ by
    simpa using (hiter_props 0 m u₀ hu₀_valid).1 u hu
  have hL_mass : ∀ m, ((L m).map BallTreeNode.mass).sum = 1 := fun m ↦
    (hiter_props 0 m u₀ hu₀_valid).2.2.trans hu₀_mass
  have hL_bound : ∀ m, 1 ≤ m → ∀ u ∈ L m, u.rad < (2 : ℝ)⁻¹ ^ m ∧ u.mass ≤ (u.rad / 2) ^ t := by
    intro m hm u hu
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [hL_succ] at hu
    obtain ⟨v, hv, huv⟩ := List.mem_flatMap.mp hu
    exact (hchildren_spec (hL_valid k v hv)).2.2.1 u huv
  have hL_pairwise : ∀ m, (L m).Pairwise (fun u v ↦
      Disjoint (Metric.closedBall (f u.seq) (3 * u.rad / 2))
        (Metric.closedBall (f v.seq) (3 * v.rad / 2))) := by
    intro m
    induction m with
    | zero => simp [hL_zero]
    | succ m ih =>
      rw [hL_succ, List.pairwise_flatMap]
      refine ⟨fun u hu ↦ (hchildren_spec (hL_valid m u hu)).2.2.2.2.2.2, ?_⟩
      refine ih.imp_of_mem fun {u v} hu hv hdisj c₁ hc₁ c₂ hc₂ ↦ ?_
      have hu_rad : 0 < u.rad := (hL_valid m u hu).2.2.1
      have hv_rad : 0 < v.rad := (hL_valid m v hv).2.2.1
      have hc₁_sub : Metric.closedBall (f c₁.seq) (3 * c₁.rad / 2) ⊆
          Metric.closedBall (f u.seq) (3 * u.rad / 2) :=
        ((hchildren_spec (hL_valid m u hu)).2.2.2.2.1 c₁ hc₁).trans
          (Metric.closedBall_subset_closedBall (by linarith))
      have hc₂_sub : Metric.closedBall (f c₂.seq) (3 * c₂.rad / 2) ⊆
          Metric.closedBall (f v.seq) (3 * v.rad / 2) :=
        ((hchildren_spec (hL_valid m v hv)).2.2.2.2.1 c₂ hc₂).trans
          (Metric.closedBall_subset_closedBall (by linarith))
      exact hdisj.mono hc₁_sub hc₂_sub
  have hL_nodup : ∀ m, (L m).Nodup := fun m ↦
    (hL_pairwise m).imp_of_mem fun {u v} hu _ hdisj heq ↦ by
      subst heq
      have hmem : f u.seq ∈ Metric.closedBall (f u.seq) (3 * u.rad / 2) :=
        Metric.mem_closedBall_self (by linarith [(hL_valid m u hu).2.2.1])
      exact Set.disjoint_left.mp hdisj hmem hmem
  let U : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun m ↦
    ⋃ u ∈ L m, Metric.closedBall (f u.seq) (u.rad / 2)
  have hU_eq : ∀ m, U m = ⋃ u ∈ (L m).toFinset, Metric.closedBall (f u.seq) (u.rad / 2) :=
    fun m ↦ by ext x; simp [U]
  have hU_closed : ∀ m, IsClosed (U m) := fun m ↦
    hU_eq m ▸ (L m).toFinset.finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall
  have hU_compact : ∀ m, IsCompact (U m) := fun m ↦
    hU_eq m ▸ (L m).toFinset.isCompact_biUnion fun _ _ ↦ isCompact_closedBall _ _
  obtain ⟨K, hK_range, hK_compact, hK_eq_iInter⟩ := ballTree_compact_eq_iInter hf_cont children L
    hL_succ hL_valid hL_bound hL_pairwise fun hv ↦
      ⟨(hchildren_spec hv).2.2.2.1, (hchildren_spec hv).2.2.2.2.1⟩
  let μseq : ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun k ↦ treeMeasure f (L k)
  have hμseq_univ : ∀ k, μseq k Set.univ = 1 := fun k ↦ by
    rw [treeMeasure_univ f (L k) (fun u hu ↦ (hL_valid k u hu).2.2.2.1.le), hL_mass k,
      ENNReal.ofReal_one]
  have hμseq_fin : ∀ k, IsFiniteMeasure (μseq k) := fun k ↦
    ⟨by rw [hμseq_univ k]; exact ENNReal.one_lt_top⟩
  have hμseq_supp : ∀ m k, m ≤ k → μseq k (U m)ᶜ = 0 := by
    intro m k hmk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmk
    refine treeMeasure_eq_zero_of_forall_notMem f (L (m + j)) fun w hw ↦ ?_
    rw [hiter_add] at hw
    obtain ⟨u, huL, hwu⟩ := List.mem_flatMap.mp hw
    have hw_in : f w.seq ∈ Metric.closedBall (f u.seq) (u.rad / 2) :=
      (hiter_props m j u (hL_valid m u huL)).2.1 w hwu
        (Metric.mem_closedBall_self (by
          linarith [(hiter_props m j u (hL_valid m u huL)).1 w hwu |>.2.2.1]))
    exact Set.notMem_compl_iff.mpr (Set.mem_iUnion₂.mpr ⟨u, huL, hw_in⟩)
  have hμseq_node_le : ∀ m k, m ≤ k → ∀ u ∈ L m,
      μseq k (Metric.closedBall (f u.seq) (3 * u.rad / 2)) ≤ ENNReal.ofReal u.mass := by
    intro m k hmk u huL
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmk
    set V : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall (f u.seq) (3 * u.rad / 2)
    change treeMeasure f (L (m + j)) V ≤ ENNReal.ofReal u.mass
    rw [hiter_add, treeMeasure_flatMap, list_sum_measure_apply, List.map_map]
    have hzero : ∀ v ∈ L m, v ≠ u → treeMeasure f (iterChildren children m j v) V = 0 := by
      intro v hvL hne
      refine treeMeasure_eq_zero_of_forall_notMem f (iterChildren children m j v) fun w hwu ↦ ?_
      have hdisj := list_pairwise_of_mem_of_symm (fun h ↦ h.symm) (hL_pairwise m) hvL huL hne
      have hw_ball : f w.seq ∈ Metric.closedBall (f v.seq) (v.rad / 2) :=
        (hiter_props m j v (hL_valid m v hvL)).2.1 w hwu
          (Metric.mem_closedBall_self (by
            linarith [(hiter_props m j v (hL_valid m v hvL)).1 w hwu |>.2.2.1]))
      have hw_ball3 : f w.seq ∈ Metric.closedBall (f v.seq) (3 * v.rad / 2) :=
        Metric.closedBall_subset_closedBall (by linarith [(hL_valid m v hvL).2.2.1]) hw_ball
      exact Set.disjoint_left.mp hdisj hw_ball3
    have hsum_single : ∀ (xs : List BallTreeNode), (∀ v ∈ xs, v ∈ L m) → xs.Nodup → u ∈ xs →
        (xs.map fun v ↦ treeMeasure f (iterChildren children m j v) V).sum =
          treeMeasure f (iterChildren children m j u) V := by
      intro xs hsub hnd hux
      induction xs with
      | nil => exact absurd hux List.not_mem_nil
      | cons a xs ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hux with rfl | hux'
        · have hrest : (xs.map fun v ↦ treeMeasure f (iterChildren children m j v) V).sum = 0 := by
            refine List.sum_eq_zero fun x hx ↦ ?_
            obtain ⟨v, hvxs, rfl⟩ := List.mem_map.mp hx
            exact hzero v (hsub v (List.mem_cons_of_mem _ hvxs)) (fun heq ↦ hnd.1 (heq ▸ hvxs))
          rw [hrest, add_zero]
        · have ha_ne : a ≠ u := fun heq ↦ hnd.1 (heq ▸ hux')
          rw [hzero a (hsub a (List.mem_cons_self ..)) ha_ne, zero_add]
          exact ih (fun v hv ↦ hsub v (List.mem_cons_of_mem _ hv)) hnd.2 hux'
    dsimp only [Function.comp_def]
    rw [hsum_single (L m) (fun _ h ↦ h) (hL_nodup m) huL]
    refine (treeMeasure_apply_le f (iterChildren children m j u)
      (fun w hw ↦ (hiter_props m j u (hL_valid m u huL)).1 w hw |>.2.2.2.1.le) V).trans_eq ?_
    rw [(hiter_props m j u (hL_valid m u huL)).2.2]
  let ν : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin d)) := fun k ↦ ⟨μseq k, hμseq_fin k⟩
  let Scomp : Set (FiniteMeasure (EuclideanSpace ℝ (Fin d))) := {μ | μ.mass ≤ 1 ∧ μ (U 0)ᶜ = 0}
  have hS_compact : IsCompact Scomp :=
    isCompact_setOfPred_finiteMeasure_le_of_isCompact 1 (hU_compact 0)
  have hν_mem : ∀ k, ν k ∈ Scomp := fun k ↦ by
    refine ⟨?_, ?_⟩
    · change (μseq k Set.univ).toNNReal ≤ 1
      rw [hμseq_univ k]; simp
    · change (μseq k (U 0)ᶜ).toNNReal = 0
      rw [hμseq_supp 0 k (Nat.zero_le k)]; simp
  obtain ⟨μ_fin, _, hcluster⟩ := hS_compact.exists_mapClusterPt_of_frequently
    (l := atTop) (Filter.Frequently.of_forall hν_mem)
  let Lfilt : Filter ℕ := atTop ⊓ comap ν (𝓝 μ_fin)
  have hL_neBot : Lfilt.NeBot := by
    have hmap' : (map ν atTop ⊓ 𝓝 μ_fin).NeBot := by rwa [inf_comm]
    rw [Filter.neBot_iff]
    intro hbot
    have h2 : map ν Lfilt = map ν atTop ⊓ 𝓝 μ_fin := by dsimp only [Lfilt]; rw [Filter.push_pull]
    exact hmap'.ne (h2 ▸ by rw [hbot, Filter.map_bot])
  have hL_tendsto : Tendsto ν Lfilt (𝓝 μ_fin) := tendsto_comap.mono_left inf_le_right
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := μ_fin
  have huniv_lim : Tendsto (fun k ↦ μseq k Set.univ) Lfilt (𝓝 (μ Set.univ)) := by
    have h1 : Tendsto (fun k ↦ ((ν k).mass : ℝ≥0∞)) Lfilt (𝓝 (μ_fin.mass : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.tendsto _).comp hL_tendsto.mass
    have hfun : (fun k ↦ ((ν k).mass : ℝ≥0∞)) = fun k ↦ μseq k Set.univ := by
      ext k; exact FiniteMeasure.ennreal_mass (μ := ν k)
    rw [hfun, FiniteMeasure.ennreal_mass] at h1; exact h1
  have hμ_univ : μ Set.univ = 1 := by
    have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℝ≥0∞)) Lfilt (𝓝 1) := tendsto_const_nhds
    have heq : (fun k ↦ μseq k Set.univ) = fun _ ↦ 1 := funext hμseq_univ
    rw [heq] at huniv_lim
    exact tendsto_nhds_unique huniv_lim hconst
  have hμ_prob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hμ_Um_compl : ∀ m, μ (U m)ᶜ = 0 := fun m ↦ by
    have hlimsup : Lfilt.limsup (fun k ↦ μseq k (U m)) ≤ μ (U m) :=
      FiniteMeasure.limsup_measure_closed_le_of_tendsto hL_tendsto (hU_closed m)
    have hev : ∀ᶠ k in Lfilt, μseq k (U m) = 1 := by
      filter_upwards [(Filter.eventually_ge_atTop m).filter_mono inf_le_left] with k hk
      have h1 : μseq k (U m) + μseq k (U m)ᶜ = μseq k Set.univ :=
        measure_add_measure_compl (hU_closed m).measurableSet
      rw [hμseq_supp m k hk, add_zero, hμseq_univ k] at h1
      exact h1
    have h1le : (1 : ℝ≥0∞) ≤ μ (U m) := by
      calc (1 : ℝ≥0∞) = Lfilt.limsup (fun _ ↦ (1 : ℝ≥0∞)) :=
            (Filter.limsup_const (f := Lfilt) (1 : ℝ≥0∞)).symm
        _ = Lfilt.limsup (fun k ↦ μseq k (U m)) := Filter.limsup_congr (hev.mono fun _ h ↦ h.symm)
        _ ≤ μ (U m) := hlimsup
    have hUm1 : μ (U m) = 1 := le_antisymm prob_le_one h1le
    rw [measure_compl (hU_closed m).measurableSet (measure_ne_top μ _), hμ_univ, hUm1, tsub_self]
  have hμ_K_compl : μ Kᶜ = 0 := by
    rw [hK_eq_iInter, Set.compl_iInter]
    exact measure_iUnion_null hμ_Um_compl
  have hμ_open_le : ∀ m, 1 ≤ m → ∀ u ∈ L m,
      μ (Metric.ball (f u.seq) (3 * u.rad / 2)) ≤ ENNReal.ofReal ((u.rad / 2) ^ t) := by
    intro m hm u huL
    set V : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball (f u.seq) (3 * u.rad / 2)
    set B : ℝ≥0∞ := ENNReal.ofReal ((u.rad / 2) ^ t)
    have hlimsup : Lfilt.limsup (fun k ↦ μseq k Vᶜ) ≤ μ Vᶜ :=
      FiniteMeasure.limsup_measure_closed_le_of_tendsto hL_tendsto
        (isClosed_compl_iff.mpr Metric.isOpen_ball)
    have hev_le : ∀ᶠ k in Lfilt, μseq k Set.univ ≤ B + μseq k Vᶜ := by
      filter_upwards [(Filter.eventually_ge_atTop m).filter_mono inf_le_left] with k hk
      rw [← measure_add_measure_compl (μ := μseq k) (s := V) Metric.isOpen_ball.measurableSet]
      have hV_le : μseq k V ≤ B :=
        ((measure_mono Metric.ball_subset_closedBall).trans (hμseq_node_le m k hk u huL)).trans
          (ENNReal.ofReal_le_ofReal (hL_bound m hm u huL).2)
      exact add_le_add_left hV_le _
    have hμ_univ_le : μ Set.univ ≤ B + μ Vᶜ := by
      calc μ Set.univ = Lfilt.limsup (fun k ↦ μseq k Set.univ) := huniv_lim.limsup_eq.symm
        _ ≤ Lfilt.limsup (fun k ↦ B + μseq k Vᶜ) := limsup_le_limsup hev_le
        _ = B + Lfilt.limsup (fun k ↦ μseq k Vᶜ) := by
            have hcont : Continuous (fun z : ℝ≥0∞ ↦ B + z) :=
              Continuous.add (f := fun _ : ℝ≥0∞ ↦ B) (g := fun z : ℝ≥0∞ ↦ z)
                continuous_const continuous_id
            have hmono : Monotone (fun z : ℝ≥0∞ ↦ B + z) := fun _ _ h ↦ add_le_add_right h B
            exact (hmono.map_limsup_of_continuousAt (F := Lfilt) _ hcont.continuousAt).symm
        _ ≤ B + μ Vᶜ := add_le_add_right hlimsup B
    rw [← measure_add_measure_compl (μ := μ) (s := V) Metric.isOpen_ball.measurableSet]
      at hμ_univ_le
    exact (ENNReal.add_le_add_iff_right (measure_ne_top μ _)).mp hμ_univ_le
  refine ⟨K, hK_range, hK_compact, μ, ⟨hμ_prob, hμ_K_compl⟩, fun x δ hδ ↦ ?_⟩
  by_cases hxK : x ∈ K
  · have htend : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨m, hm1, hmδ⟩ := ((Filter.eventually_ge_atTop 1).and
      (htend.eventually (gt_mem_nhds hδ))).exists
    have hxUm : x ∈ U m := (Set.mem_iInter.mp (hK_eq_iInter ▸ hxK)) m
    obtain ⟨u, huL, hxu⟩ := Set.mem_iUnion₂.mp hxUm
    have hu_rad : 0 < u.rad := (hL_valid m u huL).2.2.1
    have hu_rad_lt : u.rad < (2 : ℝ)⁻¹ ^ m := (hL_bound m hm1 u huL).1
    refine ⟨u.rad / 2, ⟨half_pos hu_rad, by linarith⟩, ?_⟩
    have hsub : Metric.closedBall x (u.rad / 2) ⊆ Metric.ball (f u.seq) (3 * u.rad / 2) := by
      intro z hz
      rw [Metric.mem_closedBall] at hz hxu
      rw [Metric.mem_ball]
      linarith [dist_triangle z x (f u.seq)]
    exact (measure_mono hsub).trans (hμ_open_le m hm1 u huL)
  · have hopen : IsOpen Kᶜ := hK_compact.isClosed.isOpen_compl
    obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp hopen x hxK
    set r : ℝ := min (ε / 2) (δ / 2)
    have hr_pos : 0 < r := lt_min (half_pos hε_pos) (half_pos hδ)
    have hr_lt : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hsub : Metric.closedBall x r ⊆ Kᶜ :=
      (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hε_pos))).trans
        hball_sub
    exact ⟨r, ⟨hr_pos, hr_lt⟩, ((measure_mono hsub).trans_eq hμ_K_compl).trans zero_le⟩

private lemma exists_isCompact_and_packing_frostman_of_analyticSet {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : AnalyticSet E)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < Metric.packingDim E) :
    ∃ K ⊆ E, IsCompact K ∧ ∃ μ ∈ probMeasuresOn K,
      ∀ x : EuclideanSpace ℝ (Fin d), ∀ δ > 0,
        ∃ r ∈ Set.Ioo 0 δ, μ (Metric.closedBall x r) ≤ ENNReal.ofReal (r ^ t) := by
  have hEne : E.Nonempty := by
    rcases E.eq_empty_or_nonempty with rfl | hne
    · simp at ht
    · exact hne
  obtain ⟨β, tβ, hβ_pol, g, hg_cont, hg_range⟩ :=
    analyticSet_iff_exists_polishSpace_range.mp hE
  let _ : TopologicalSpace β := tβ
  have _ : PolishSpace β := hβ_pol
  have _ : Nonempty β := by
    obtain ⟨y, hy⟩ := hEne
    rw [← hg_range] at hy
    obtain ⟨b, _⟩ := hy
    exact ⟨b⟩
  obtain ⟨p, hp_cont, hp_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective β
  let f : (ℕ → ℕ) → EuclideanSpace ℝ (Fin d) := g ∘ p
  have hf_cont : Continuous f := hg_cont.comp hp_cont
  have hf_range : Set.range f = E := by
    rw [Set.range_comp, hp_surj.range_eq, Set.image_univ, hg_range]
  let A₀ : Set (ℕ → ℕ) := {σ | ∀ U ∈ 𝓝 σ, ENNReal.ofReal t < Metric.packingDim (f '' U)}
  have hcompl_dim : Metric.packingDim (f '' A₀ᶜ) ≤ ENNReal.ofReal t := by
    let cylIdx : (Σ k : ℕ, Fin k → ℕ) → Set (ℕ → ℕ) := fun c ↦ {τ | ∀ i : Fin c.1, τ i = c.2 i}
    let Bad : Set (Σ k : ℕ, Fin k → ℕ) :=
      {c | Metric.packingDim (f '' cylIdx c) ≤ ENNReal.ofReal t}
    have hcov : f '' A₀ᶜ ⊆ ⋃ c : Bad, f '' cylIdx c.1 := by
      rintro _ ⟨σ, hσ, rfl⟩
      simp only [Set.mem_compl_iff, A₀, Set.mem_ofPred_eq, not_forall, not_lt] at hσ
      obtain ⟨U, hU, hdimU⟩ := hσ
      obtain ⟨k, hk⟩ := exists_baireCylinder_subset_of_mem_nhds hU
      let c : Σ k : ℕ, Fin k → ℕ := ⟨k, fun i ↦ σ i⟩
      have hc_eq : cylIdx c = baireCylinder k σ := rfl
      have hcBad : c ∈ Bad := by
        change Metric.packingDim (f '' cylIdx c) ≤ ENNReal.ofReal t
        rw [hc_eq]
        exact (Metric.packingDim_mono (Set.image_mono hk)).trans hdimU
      exact Set.mem_iUnion.mpr ⟨⟨c, hcBad⟩, σ, mem_baireCylinder_self k σ, rfl⟩
    calc Metric.packingDim (f '' A₀ᶜ)
        ≤ Metric.packingDim (⋃ c : Bad, f '' cylIdx c.1) := Metric.packingDim_mono hcov
      _ = ⨆ c : Bad, Metric.packingDim (f '' cylIdx c.1) := Metric.packingDim_iUnion _
      _ ≤ ENNReal.ofReal t := iSup_le fun c ↦ c.2
  have hA₀_dim : ENNReal.ofReal t < Metric.packingDim (f '' A₀) := by
    have hE_eq : E = f '' A₀ ∪ f '' A₀ᶜ := by
      rw [← Set.image_union, Set.union_compl_self, Set.image_univ, hf_range]
    rw [hE_eq, Metric.packingDim_union] at ht
    rcases lt_max_iff.mp ht with h1 | h2
    · exact h1
    · exact absurd h2 (not_lt_of_ge hcompl_dim)
  have hA₀_ne : A₀.Nonempty := by
    rcases A₀.eq_empty_or_nonempty with h | h
    · rw [h, Set.image_empty, Metric.packingDim_empty] at hA₀_dim
      exact absurd hA₀_dim (not_lt_of_ge zero_le)
    · exact h
  have hA₀_local : ∀ σ ∈ A₀, ∀ k : ℕ,
      ENNReal.ofReal t < Metric.upperBoxDim (f '' (A₀ ∩ baireCylinder k σ)) := by
    intro σ hσ k
    have hcyl : ENNReal.ofReal t < Metric.packingDim (f '' baireCylinder k σ) :=
      hσ _ (baireCylinder_mem_nhds k σ)
    have hsub : f '' baireCylinder k σ ⊆ f '' (A₀ ∩ baireCylinder k σ) ∪ f '' A₀ᶜ := by
      rintro _ ⟨τ, hτ, rfl⟩
      by_cases hτA : τ ∈ A₀
      · exact Or.inl ⟨τ, ⟨hτA, hτ⟩, rfl⟩
      · exact Or.inr ⟨τ, hτA, rfl⟩
    have hlt := hcyl.trans_le ((Metric.packingDim_mono hsub).trans_eq (Metric.packingDim_union _ _))
    rcases lt_max_iff.mp hlt with h1 | h2
    · exact h1.trans_le (Metric.packingDim_le_upperBoxDim _)
    · exact absurd h2 (not_lt_of_ge hcompl_dim)
  obtain ⟨σ₀, hσ₀⟩ := hA₀_ne
  have hpre : f ⁻¹' Metric.ball (f σ₀) (1 / 4) ∈ 𝓝 σ₀ :=
    hf_cont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (by norm_num))
  obtain ⟨k₀, hk₀⟩ := exists_baireCylinder_subset_of_mem_nhds hpre
  let u₀ : BallTreeNode := ⟨σ₀, k₀, 1, 1⟩
  have hu₀_valid : BallTreeValid f A₀ 0 u₀ :=
    ⟨hσ₀, Nat.zero_le _, zero_lt_one, zero_lt_one, Set.image_subset_iff.mpr hk₀⟩
  classical
  let children : ℕ → BallTreeNode → List BallTreeNode := fun m u ↦
    if h : BallTreeValid f A₀ m u then
      Classical.choose (exists_ballTree_branch hf_cont ht0 hA₀_local m u h)
    else []
  have hchildren_spec : ∀ {m u} (hu : BallTreeValid f A₀ m u),
      children m u ≠ [] ∧
      (∀ c ∈ children m u, BallTreeValid f A₀ (m + 1) c) ∧
      (∀ c ∈ children m u, c.rad < (2 : ℝ)⁻¹ ^ (m + 1) ∧ c.mass ≤ (c.rad / 2) ^ t) ∧
      (∀ c ∈ children m u, u.depth < c.depth ∧
        baireCylinder c.depth c.seq ⊆ baireCylinder u.depth u.seq) ∧
      (∀ c ∈ children m u, Metric.closedBall (f c.seq) (3 * c.rad / 2) ⊆
        Metric.closedBall (f u.seq) (u.rad / 2)) ∧
      ((children m u).map BallTreeNode.mass).sum = u.mass ∧
      (children m u).Pairwise (fun c₁ c₂ ↦
        Disjoint (Metric.closedBall (f c₁.seq) (3 * c₁.rad / 2))
          (Metric.closedBall (f c₂.seq) (3 * c₂.rad / 2))) := by
    intro m u hu
    have hch : children m u =
        Classical.choose (exists_ballTree_branch hf_cont ht0 hA₀_local m u hu) := by
      simp [children, hu]
    rw [hch]
    exact Classical.choose_spec (exists_ballTree_branch hf_cont ht0 hA₀_local m u hu)
  simpa [hf_range] using
    ballTree_compact_and_measure hf_cont u₀ hu₀_valid rfl children hchildren_spec

end BallTreeConstruction

/-! ### 2. Analytic Approximation and Packing Frostman Lemmas (Cutler) -/

section PackingFrostmanLemmas

private lemma ofReal_le_upperPointwiseDim_of_frequently_closedBall {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {x : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (h : ∀ δ > 0, ∃ r ∈ Set.Ioo 0 δ, μ (Metric.closedBall x r) ≤ ENNReal.ofReal (r ^ s)) :
    ENNReal.ofReal s ≤ upperPointwiseDim μ x := by
  refine (ofReal_le_upperPointwiseDim_iff ⟨1, zero_lt_one, measure_lt_top μ _⟩ s).mpr fun t ht ↦ ?_
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhdsWithin_iff.mp hU
  obtain ⟨r, ⟨hr0, hr_lt⟩, hμr⟩ := h (min δ 1) (lt_min hδ zero_lt_one)
  have hr1 : r < 1 := hr_lt.trans_le (min_le_right _ _)
  have hrδ : r < δ := hr_lt.trans_le (min_le_left _ _)
  have hrU : r ∈ U := hδU ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hr0] using hrδ, hr0⟩
  refine ⟨r, hrU, ?_⟩
  calc μ (Metric.ball x r)
      ≤ μ (Metric.closedBall x r) := measure_mono Metric.ball_subset_closedBall
    _ ≤ ENNReal.ofReal (r ^ s) := hμr
    _ ≤ ENNReal.ofReal (r ^ t) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le ht.le)

/-- Analytic approximation for packing dimension: every analytic subset $E \subseteq \mathbb{R}^d$
with $\mathrm{ofReal}(s) < \dim_{\mathrm{P}} E$ contains a compact subset $K \subseteq E$ with
$\mathrm{ofReal}(s) < \dim_{\mathrm{P}} K$. -/
theorem exists_isCompact_subset_packingDim_gt_of_analyticSet {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : AnalyticSet E)
    {s : ℝ} (hs : ENNReal.ofReal s < Metric.packingDim E) :
    ∃ K ⊆ E, IsCompact K ∧ ENNReal.ofReal s < Metric.packingDim K := by
  have hex_t : ∃ t : ℝ, max 0 s < t ∧ ENNReal.ofReal t < Metric.packingDim E := by
    have hmax_lt : ENNReal.ofReal (max 0 s) < Metric.packingDim E := by
      rcases le_total 0 s with h | h
      · rwa [max_eq_right h]
      · rw [max_eq_left h, ENNReal.ofReal_zero]
        exact (ENNReal.ofReal_eq_zero.mpr h) ▸ hs
    by_cases htop : Metric.packingDim E = ⊤
    · exact ⟨max 0 s + 1, lt_add_one _, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
    · set p : ℝ := (Metric.packingDim E).toReal
      have hp_eq : ENNReal.ofReal p = Metric.packingDim E := ENNReal.ofReal_toReal htop
      have hp_gt : max 0 s < p :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_left 0 s)).mp (hp_eq ▸ hmax_lt)
      refine ⟨(max 0 s + p) / 2, by linarith, ?_⟩
      rw [← hp_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [le_max_left 0 s])).mpr (by linarith)
  obtain ⟨t, ht_gt, ht_lt⟩ := hex_t
  have ht0 : 0 ≤ t := (le_max_left 0 s).trans ht_gt.le
  obtain ⟨K, hKE, hKcomp, μ, hμK, hμball⟩ :=
    exists_isCompact_and_packing_frostman_of_analyticSet hE ht0 ht_lt
  have : IsProbabilityMeasure μ := hμK.1
  have hμK_pos : 0 < μ K := by
    rw [measure_eq_one_of_mem_probMeasuresOn hμK]; exact zero_lt_one
  have ht_le_dim : ENNReal.ofReal t ≤ Metric.packingDim K :=
    ofReal_le_packingDim_of_forall_le_upperPointwiseDim hμK_pos fun x _ ↦
      ofReal_le_upperPointwiseDim_of_frequently_closedBall (hμball x)
  have hs_lt_t : ENNReal.ofReal s < ENNReal.ofReal t :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (le_max_left 0 s) ht_gt)).mpr
      ((le_max_right 0 s).trans_lt ht_gt)
  exact ⟨K, hKE, hKcomp, hs_lt_t.trans_le ht_le_dim⟩

/-- Analytic packing Frostman lemma: for any analytic set $E \subseteq \mathbb{R}^d$ and
$0 \le s < \dim_{\mathrm{P}} E$, there exists $\mu \in \mathcal{P}(E)$ such that for every
$x \in \mathbb{R}^d$ and $\delta > 0$, there is $r \in (0, \delta)$ with
$\mu(\overline{B}(x, r)) \le r^s$. -/
theorem exists_probMeasuresOn_packing_frostman_of_analyticSet {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : AnalyticSet E)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : ENNReal.ofReal s < Metric.packingDim E) :
    ∃ μ ∈ probMeasuresOn E,
      ∀ x : EuclideanSpace ℝ (Fin d), ∀ δ > 0,
        ∃ r ∈ Set.Ioo 0 δ, μ (Metric.closedBall x r) ≤ ENNReal.ofReal (r ^ s) := by
  obtain ⟨K, hKE, _, μ, hμK, hμball⟩ :=
    exists_isCompact_and_packing_frostman_of_analyticSet hE hs0 hs
  exact ⟨μ, probMeasuresOn_mono hKE hμK, hμball⟩

/-- Compact packing Frostman lemma: for any compact set $E \subseteq \mathbb{R}^d$ and
$0 \le s < \dim_{\mathrm{P}} E$, there exists $\mu \in \mathcal{P}(E)$ such that for every
$x \in \mathbb{R}^d$ and $\delta > 0$, there is $r \in (0, \delta)$ with
$\mu(\overline{B}(x, r)) \le r^s$. -/
theorem exists_probMeasuresOn_packing_frostman_of_isCompact {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : ENNReal.ofReal s < Metric.packingDim E) :
    ∃ μ ∈ probMeasuresOn E,
      ∀ x : EuclideanSpace ℝ (Fin d), ∀ δ > 0,
        ∃ r ∈ Set.Ioo 0 δ, μ (Metric.closedBall x r) ≤ ENNReal.ofReal (r ^ s) :=
  exists_probMeasuresOn_packing_frostman_of_analyticSet hE.isClosed.analyticSet hs0 hs

/-- **Borel packing Frostman lemma**: for any Borel measurable set $E \subseteq \mathbb{R}^d$ and
$0 \le s < \dim_{\mathrm{P}} E$, there exists $\mu \in \mathcal{P}(E)$ such that for every
$x \in \mathbb{R}^d$ and $\delta > 0$, there is $r \in (0, \delta)$ with
$\mu(\overline{B}(x, r)) \le r^s$. -/
theorem exists_probMeasuresOn_packing_frostman {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : ENNReal.ofReal s < Metric.packingDim E) :
    ∃ μ ∈ probMeasuresOn E,
      ∀ x : EuclideanSpace ℝ (Fin d), ∀ δ > 0,
        ∃ r ∈ Set.Ioo 0 δ, μ (Metric.closedBall x r) ≤ ENNReal.ofReal (r ^ s) :=
  exists_probMeasuresOn_packing_frostman_of_analyticSet hE.analyticSet hs0 hs

/-- **Dyadic analytic packing Frostman lemma**: for any analytic set $E \subseteq \mathbb{R}^d$ and
$0 \le s < \dim_{\mathrm{P}} E$, there exists $\mu \in \mathcal{P}(E)$ such that for every
$x \in \mathbb{R}^d$, $\mu(C_n(x)) \le 2^{-ns}$ for infinitely many $n \in \mathbb{N}$. -/
theorem exists_probMeasuresOn_packing_frostman_dyadic_of_analyticSet {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : AnalyticSet E)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : ENNReal.ofReal s < Metric.packingDim E) :
    ∃ μ ∈ probMeasuresOn E, ∀ x : EuclideanSpace ℝ (Fin d),
      ∃ᶠ n : ℕ in atTop,
        μ (euclideanDyadicCubeOf n x) ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ s) := by
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd : d = 0 := by omega
    subst hd
    have hsub : E.Subsingleton := Set.subsingleton_of_subsingleton
    rw [hsub.packingDim_eq_zero] at hs
    exact not_lt_of_ge zero_le hs
  have hex_t : ∃ t : ℝ, s < t ∧ ENNReal.ofReal t < Metric.packingDim E := by
    by_cases htop : Metric.packingDim E = ⊤
    · exact ⟨s + 1, lt_add_one s, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
    · set p : ℝ := (Metric.packingDim E).toReal
      have hp_eq : ENNReal.ofReal p = Metric.packingDim E := ENNReal.ofReal_toReal htop
      have hp_gt : s < p := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0).mp (hp_eq ▸ hs)
      refine ⟨(s + p) / 2, by linarith, ?_⟩
      rw [← hp_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  obtain ⟨t, hst, ht_lt⟩ := hex_t
  obtain ⟨μ, hμE, hμball⟩ :=
    exists_probMeasuresOn_packing_frostman_of_analyticSet hE (hs0.trans hst.le) ht_lt
  refine ⟨μ, hμE, fun x ↦ Filter.frequently_atTop.mpr fun N ↦ ?_⟩
  set C : ℝ := Real.sqrt d
  have hC_ge : (1 : ℝ) ≤ C := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd_pos)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge
  set M : ℝ := (2 * C) ^ t
  have hM_pos : 0 < M := Real.rpow_pos_of_pos (by positivity) t
  have hts_pos : 0 < t - s := sub_pos.mpr hst
  set δ : ℝ := min (C * (2 : ℝ)⁻¹ ^ N) (C * min 1 (M⁻¹ ^ (t - s)⁻¹) / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity)
    (div_pos (mul_pos hC_pos (lt_min zero_lt_one (Real.rpow_pos_of_pos (inv_pos.mpr hM_pos) _)))
      two_pos)
  obtain ⟨r, ⟨hr0, hr_lt⟩, hμr⟩ := hμball x δ hδ_pos
  have hr_lt_N : r < C * (2 : ℝ)⁻¹ ^ N := hr_lt.trans_le (min_le_left _ _)
  have hr_lt_M : r < C * min 1 (M⁻¹ ^ (t - s)⁻¹) :=
    (hr_lt.trans_le (min_le_right _ _)).trans
      (half_lt_self (mul_pos hC_pos (lt_min zero_lt_one
        (Real.rpow_pos_of_pos (inv_pos.mpr hM_pos) _))))
  have hr_lt_C : r < C := by
    have h1 : C * min 1 (M⁻¹ ^ (t - s)⁻¹) ≤ C * 1 :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hC_pos.le
    linarith
  have hCr_gt_one : 1 < C / r := (one_lt_div hr0).mpr hr_lt_C
  have hlog_pos : 0 < Real.log (C / r) / Real.log 2 :=
    div_pos (Real.log_pos hCr_gt_one) (Real.log_pos one_lt_two)
  set n : ℕ := ⌈Real.log (C / r) / Real.log 2⌉₊
  have hn_pos : 0 < n := Nat.ceil_pos.mpr hlog_pos
  have hN_le_n : N ≤ n := by
    have hpow_lt : (2 : ℝ) ^ N < C / r := by
      rw [lt_div_iff₀ hr0]
      have h1 : (2 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ N = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
      calc (2 : ℝ) ^ N * r < (2 : ℝ) ^ N * (C * (2 : ℝ)⁻¹ ^ N) :=
            mul_lt_mul_of_pos_left hr_lt_N (by positivity)
        _ = C * ((2 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ N) := by ring
        _ = C := by rw [h1, mul_one]
    have hlogN : (N : ℝ) < Real.log (C / r) / Real.log 2 := by
      rw [lt_div_iff₀ (Real.log_pos one_lt_two), ← Real.log_pow]
      exact Real.log_lt_log (by positivity) hpow_lt
    have hN_real : (N : ℝ) < (n : ℝ) := hlogN.trans_le (Nat.le_ceil _)
    exact (Nat.cast_lt.mp hN_real).le
  have hCn_le_r : C * (2 : ℝ)⁻¹ ^ n ≤ r := by
    have hlog_le : Real.log (C / r) ≤ Real.log ((2 : ℝ) ^ n) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ (Real.log_pos one_lt_two)).mp (Nat.le_ceil _)
    have hdiv_le : C / r ≤ (2 : ℝ) ^ n :=
      (Real.log_le_log_iff (div_pos hC_pos hr0) (by positivity)).mp hlog_le
    have hmul : C ≤ (2 : ℝ) ^ n * r := (div_le_iff₀ hr0).mp hdiv_le
    calc C * (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ) ^ n * r * (2 : ℝ)⁻¹ ^ n :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = r * ((2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n) := by ring
      _ = r := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
  have hr_le_2Cn : r ≤ 2 * C * (2 : ℝ)⁻¹ ^ n := by
    have hceil_lt : (n : ℝ) - 1 < Real.log (C / r) / Real.log 2 := by
      have h1 := Nat.ceil_lt_add_one hlog_pos.le
      change (n : ℝ) < Real.log (C / r) / Real.log 2 + 1 at h1
      linarith
    have hlog_lt : Real.log ((2 : ℝ) ^ n / 2) < Real.log (C / r) := by
      rw [Real.log_div (by positivity) two_ne_zero, Real.log_pow]
      have h1 := (lt_div_iff₀ (Real.log_pos one_lt_two)).mp hceil_lt
      linarith
    have hlt_div : (2 : ℝ) ^ n / 2 < C / r :=
      (Real.log_lt_log_iff (by positivity) (div_pos hC_pos hr0)).mp hlog_lt
    have hmul : (2 : ℝ) ^ n / 2 * r < C := (lt_div_iff₀ hr0).mp hlt_div
    have hmul2 : (2 : ℝ) ^ n * r < 2 * C := by linarith
    calc r = (2 : ℝ) ^ n * r * (2 : ℝ)⁻¹ ^ n := by
          rw [mul_right_comm, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
      _ ≤ 2 * C * (2 : ℝ)⁻¹ ^ n := mul_le_mul_of_nonneg_right hmul2.le (by positivity)
  have hcube_sub : euclideanDyadicCubeOf n x ⊆ Metric.closedBall x r := by
    intro y hy
    rw [Metric.mem_closedBall]
    have hdiam : dist y x ≤ Metric.diam (euclideanDyadicCubeOf n x) :=
      Metric.dist_le_diam_of_mem (isBounded_euclideanDyadicCube n _) hy
        (mem_euclideanDyadicCubeOf_self n x)
    exact (hdiam.trans (diam_euclideanDyadicCube_le n _)).trans hCn_le_r
  have hpow_le : (2 * C * (2 : ℝ)⁻¹ ^ n) ^ t ≤ ((2 : ℝ)⁻¹ ^ n) ^ s := by
    have h2n_le : (2 : ℝ)⁻¹ ^ n ≤ M⁻¹ ^ (t - s)⁻¹ := by
      have h1 : (2 : ℝ)⁻¹ ^ n ≤ r / C := (le_div_iff₀ hC_pos).mpr (by linarith)
      have h2 : r / C ≤ min 1 (M⁻¹ ^ (t - s)⁻¹) := (div_le_iff₀ hC_pos).mpr (by linarith)
      exact (h1.trans h2).trans (min_le_right _ _)
    have h2n_pow : ((2 : ℝ)⁻¹ ^ n) ^ (t - s) ≤ M⁻¹ := by
      calc ((2 : ℝ)⁻¹ ^ n) ^ (t - s)
          ≤ (M⁻¹ ^ (t - s)⁻¹) ^ (t - s) := Real.rpow_le_rpow (by positivity) h2n_le hts_pos.le
        _ = M⁻¹ := by
            rw [← Real.rpow_mul (inv_nonneg.mpr hM_pos.le), inv_mul_cancel₀ hts_pos.ne',
              Real.rpow_one]
    have hfactor : M * ((2 : ℝ)⁻¹ ^ n) ^ (t - s) ≤ 1 := by
      calc M * ((2 : ℝ)⁻¹ ^ n) ^ (t - s) ≤ M * M⁻¹ := mul_le_mul_of_nonneg_left h2n_pow hM_pos.le
        _ = 1 := mul_inv_cancel₀ hM_pos.ne'
    calc (2 * C * (2 : ℝ)⁻¹ ^ n) ^ t
        = M * ((2 : ℝ)⁻¹ ^ n) ^ t := Real.mul_rpow (by positivity) (by positivity)
      _ = M * (((2 : ℝ)⁻¹ ^ n) ^ (t - s) * ((2 : ℝ)⁻¹ ^ n) ^ s) := by
            rw [← Real.rpow_add (by positivity), sub_add_cancel]
      _ = (M * ((2 : ℝ)⁻¹ ^ n) ^ (t - s)) * ((2 : ℝ)⁻¹ ^ n) ^ s := by ring
      _ ≤ 1 * ((2 : ℝ)⁻¹ ^ n) ^ s := mul_le_mul_of_nonneg_right hfactor (by positivity)
      _ = ((2 : ℝ)⁻¹ ^ n) ^ s := one_mul _
  refine ⟨n, hN_le_n, ?_⟩
  calc μ (euclideanDyadicCubeOf n x)
      ≤ μ (Metric.closedBall x r) := measure_mono hcube_sub
    _ ≤ ENNReal.ofReal (r ^ t) := hμr
    _ ≤ ENNReal.ofReal ((2 * C * (2 : ℝ)⁻¹ ^ n) ^ t) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr0.le hr_le_2Cn (hs0.trans hst.le))
    _ ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ s) := ENNReal.ofReal_le_ofReal hpow_le

/-- Dyadic compact packing Frostman lemma. -/
theorem exists_probMeasuresOn_packing_frostman_dyadic_of_isCompact {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : ENNReal.ofReal s < Metric.packingDim E) :
    ∃ μ ∈ probMeasuresOn E, ∀ x : EuclideanSpace ℝ (Fin d),
      ∃ᶠ n : ℕ in atTop,
        μ (euclideanDyadicCubeOf n x) ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ s) :=
  exists_probMeasuresOn_packing_frostman_dyadic_of_analyticSet hE.isClosed.analyticSet hs0 hs

/-- **Dyadic Borel packing Frostman lemma**. -/
theorem exists_probMeasuresOn_packing_frostman_dyadic {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : ENNReal.ofReal s < Metric.packingDim E) :
    ∃ μ ∈ probMeasuresOn E, ∀ x : EuclideanSpace ℝ (Fin d),
      ∃ᶠ n : ℕ in atTop,
        μ (euclideanDyadicCubeOf n x) ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ s) :=
  exists_probMeasuresOn_packing_frostman_dyadic_of_analyticSet hE.analyticSet hs0 hs

end PackingFrostmanLemmas

/-! ### 3. Equivalent Extremal-Measure Characterizations of Packing Dimension -/

section PackingDimensionCharacterizations

private lemma ennreal_le_of_forall_ofReal_lt {a b : ℝ≥0∞}
    (h : ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < a → ENNReal.ofReal s ≤ b) : a ≤ b := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  have hc_eq : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal (ne_top_of_lt hc)
  exact hc_eq ▸ h c.toReal ENNReal.toReal_nonneg (hc_eq.symm ▸ hc)

/-- Extremal-measure closed-ball upper local dimension characterization of packing dimension for
analytic sets in $\mathbb{R}^d$. -/
theorem packingDim_eq_iSup_iInf_limsup_scaleLogRatio_of_analyticSet {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : AnalyticSet E) :
    Metric.packingDim E =
      ⨆ μ ∈ probMeasuresOn E, ⨅ x ∈ E,
        Filter.limsup (fun r : ℝ ↦ scaleLogRatio (μ (Metric.closedBall x r)) r) (𝓝[>] 0) := by
  refine le_antisymm (ennreal_le_of_forall_ofReal_lt fun s hs0 hs ↦ ?_) ?_
  · obtain ⟨μ, hμE, hμball⟩ := exists_probMeasuresOn_packing_frostman_of_analyticSet hE hs0 hs
    have : IsProbabilityMeasure μ := hμE.1
    refine le_iSup₂_of_le μ hμE (le_iInf₂ fun x _ ↦ ?_)
    rw [limsup_scaleLogRatio_closedBall_eq_upperPointwiseDim]
    exact ofReal_le_upperPointwiseDim_of_frequently_closedBall (hμball x)
  · refine iSup₂_le fun μ hμE ↦ ?_
    have : IsProbabilityMeasure μ := hμE.1
    have hμE_pos : 0 < μ E := by
      rw [measure_eq_one_of_mem_probMeasuresOn hμE]; exact zero_lt_one
    exact le_packingDim_of_forall_le_limsup_scaleLogRatio_ennreal hμE_pos fun x hx ↦
      iInf₂_le x hx

/-- Extremal-measure closed-ball upper local dimension characterization of packing dimension for
Borel sets in $\mathbb{R}^d$. -/
theorem packingDim_eq_iSup_iInf_limsup_scaleLogRatio {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    Metric.packingDim E =
      ⨆ μ ∈ probMeasuresOn E, ⨅ x ∈ E,
        Filter.limsup (fun r : ℝ ↦ scaleLogRatio (μ (Metric.closedBall x r)) r) (𝓝[>] 0) :=
  packingDim_eq_iSup_iInf_limsup_scaleLogRatio_of_analyticSet hE.analyticSet

/-- Extremal-measure dyadic upper local dimension characterization of packing dimension for
analytic sets in $\mathbb{R}^d$. -/
theorem packingDim_eq_iSup_iInf_limsup_dyadicLogRatio_of_analyticSet {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : AnalyticSet E) :
    Metric.packingDim E =
      ⨆ μ ∈ probMeasuresOn E, ⨅ x ∈ E,
        Filter.limsup (fun n : ℕ ↦ dyadicLogRatio (μ (euclideanDyadicCubeOf n x)) n) atTop := by
  refine le_antisymm (ennreal_le_of_forall_ofReal_lt fun s hs0 hs ↦ ?_) ?_
  · obtain ⟨μ, hμE, hμdy⟩ := exists_probMeasuresOn_packing_frostman_dyadic_of_analyticSet hE hs0 hs
    refine le_iSup₂_of_le μ hμE (le_iInf₂ fun x _ ↦ ?_)
    have hfreq : ∃ᶠ n : ℕ in atTop,
        ENNReal.ofReal s ≤ dyadicLogRatio (μ (euclideanDyadicCubeOf n x)) n := by
      refine ((Filter.eventually_ge_atTop 1).and_frequently (hμdy x)).mono fun n ⟨hn1, hnle⟩ ↦ ?_
      exact ofReal_le_dyadicLogRatio_of_le_rpow hn1 hnle
    exact Filter.le_limsup_of_frequently_le hfreq (by isBoundedDefault)
  · refine iSup₂_le fun μ hμE ↦ ?_
    have hμE_pos : 0 < μ E := by
      rw [measure_eq_one_of_mem_probMeasuresOn hμE]; exact zero_lt_one
    exact le_packingDim_of_forall_le_limsup_dyadicLogRatio_ennreal hμE_pos fun x hx ↦
      iInf₂_le x hx

/-- Extremal-measure dyadic upper local dimension characterization of packing dimension for Borel
sets in $\mathbb{R}^d$. -/
theorem packingDim_eq_iSup_iInf_limsup_dyadicLogRatio {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    Metric.packingDim E =
      ⨆ μ ∈ probMeasuresOn E, ⨅ x ∈ E,
        Filter.limsup (fun n : ℕ ↦ dyadicLogRatio (μ (euclideanDyadicCubeOf n x)) n) atTop :=
  packingDim_eq_iSup_iInf_limsup_dyadicLogRatio_of_analyticSet hE.analyticSet

private lemma exists_strictAnti_seq_of_forall_Ioo {P : ℝ → Prop}
    (h : ∀ δ > 0, ∃ r ∈ Set.Ioo 0 δ, P r) :
    ∃ r : ℕ → ℝ, StrictAnti r ∧ (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧ ∀ n, P (r n) := by
  let R : ℕ → {r : ℝ // 0 < r ∧ P r} := fun n ↦
    Nat.rec
      (⟨Classical.choose (h 1 zero_lt_one),
        (Classical.choose_spec (h 1 zero_lt_one)).1.1,
        (Classical.choose_spec (h 1 zero_lt_one)).2⟩)
      (fun k prev ↦
        let δ := min prev.1 (1 / ((k : ℝ) + 2))
        have hδ : 0 < δ := lt_min prev.2.1 (by positivity)
        ⟨Classical.choose (h δ hδ),
          (Classical.choose_spec (h δ hδ)).1.1,
          (Classical.choose_spec (h δ hδ)).2⟩)
      n
  let r : ℕ → ℝ := fun n ↦ (R n).1
  have hr_pos : ∀ n, 0 < r n := fun n ↦ (R n).2.1
  have hr_P : ∀ n, P (r n) := fun n ↦ (R n).2.2
  have hr_step : ∀ k, r (k + 1) < min (r k) (1 / ((k : ℝ) + 2)) := fun k ↦ by
    have hδ : 0 < min (r k) (1 / ((k : ℝ) + 2)) := lt_min (hr_pos k) (by positivity)
    exact (Classical.choose_spec (h (min (r k) (1 / ((k : ℝ) + 2))) hδ)).1.2
  have hr_anti : StrictAnti r :=
    strictAnti_nat_of_succ_lt fun k ↦ (hr_step k).trans_le (min_le_left _ _)
  have hr_zero : Tendsto r atTop (𝓝 0) := by
    have hbound : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine squeeze_zero_norm' (a := fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) ?_ hbound
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Real.norm_eq_abs, abs_of_pos (hr_pos (k + 1))]
    have h1 : r (k + 1) < 1 / ((k : ℝ) + 2) := (hr_step k).trans_le (min_le_right _ _)
    have h2 : (1 : ℝ) / ((k : ℝ) + 2) = 1 / (((k + 1 : ℕ) : ℝ) + 1) := by push_cast; ring
    linarith
  exact ⟨r, hr_anti, hr_pos, hr_zero, hr_P⟩

/-- Frostman ball-sequence characterization of packing dimension for analytic sets in
$\mathbb{R}^d$. -/
theorem packingDim_eq_iSup_exists_const_ball_seq_of_analyticSet {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : AnalyticSet E) :
    Metric.packingDim E =
      ⨆ (s : ℝ) (_ : 0 ≤ s)
        (_ : ∃ μ ∈ probMeasuresOn E, ∃ c > (0 : ℝ),
          ∀ x : EuclideanSpace ℝ (Fin d),
            ∃ r : ℕ → ℝ, StrictAnti r ∧ (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
              ∀ n, μ (Metric.closedBall x (r n)) ≤ ENNReal.ofReal (c * (r n) ^ s)),
        ENNReal.ofReal s := by
  refine le_antisymm (ennreal_le_of_forall_ofReal_lt fun s hs0 hs ↦ ?_) ?_
  · obtain ⟨μ, hμE, hμball⟩ := exists_probMeasuresOn_packing_frostman_of_analyticSet hE hs0 hs
    have hhex : ∃ μ ∈ probMeasuresOn E, ∃ c > (0 : ℝ),
        ∀ x : EuclideanSpace ℝ (Fin d),
          ∃ r : ℕ → ℝ, StrictAnti r ∧ (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
            ∀ n, μ (Metric.closedBall x (r n)) ≤ ENNReal.ofReal (c * (r n) ^ s) := by
      refine ⟨μ, hμE, 1, zero_lt_one, fun x ↦ ?_⟩
      simpa only [one_mul] using exists_strictAnti_seq_of_forall_Ioo (hμball x)
    exact le_iSup_of_le s (le_iSup_of_le hs0 (le_iSup_of_le hhex le_rfl))
  · refine iSup_le fun s ↦ iSup_le fun _ ↦ iSup_le fun ⟨μ, hμE, c, hc, hseq⟩ ↦ ?_
    have : IsProbabilityMeasure μ := hμE.1
    have hμE_pos : 0 < μ E := by
      rw [measure_eq_one_of_mem_probMeasuresOn hμE]; exact zero_lt_one
    refine ofReal_le_packingDim_of_forall_le_upperPointwiseDim hμE_pos fun x _ ↦ ?_
    obtain ⟨r, _, hr_pos, hr_zero, hr_le⟩ := hseq x
    refine (ofReal_le_upperPointwiseDim_iff ⟨1, zero_lt_one, measure_lt_top μ _⟩ s).mpr
      fun t ht ↦ ?_
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhdsWithin_iff.mp hU
    have hst_pos : 0 < s - t := sub_pos.mpr ht
    have hlim : Tendsto (fun n : ℕ ↦ c * (r n) ^ (s - t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (r n) ^ (s - t)) atTop (𝓝 0) := by
        have hc := ((Real.continuous_rpow_const hst_pos.le).tendsto 0).comp hr_zero
        rw [Real.zero_rpow hst_pos.ne'] at hc
        exact hc
      simpa using h1.const_mul c
    obtain ⟨n, hnδ, hn1⟩ := ((hr_zero.eventually (gt_mem_nhds hδ)).and
      (hlim.eventually (gt_mem_nhds zero_lt_one))).exists
    have hrnU : r n ∈ U :=
      hδU ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos (hr_pos n)] using hnδ, hr_pos n⟩
    refine ⟨r n, hrnU, ?_⟩
    have hcr : c * (r n) ^ s ≤ (r n) ^ t := by
      calc c * (r n) ^ s
          = (c * (r n) ^ (s - t)) * (r n) ^ t := by
              rw [mul_assoc, ← Real.rpow_add (hr_pos n), sub_add_cancel]
        _ ≤ 1 * (r n) ^ t :=
            mul_le_mul_of_nonneg_right hn1.le (Real.rpow_pos_of_pos (hr_pos n) t).le
        _ = (r n) ^ t := one_mul _
    exact (measure_mono Metric.ball_subset_closedBall).trans
      ((hr_le n).trans (ENNReal.ofReal_le_ofReal hcr))

/-- Frostman ball-sequence characterization of packing dimension for Borel sets in
$\mathbb{R}^d$. -/
theorem packingDim_eq_iSup_exists_const_ball_seq {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    Metric.packingDim E =
      ⨆ (s : ℝ) (_ : 0 ≤ s)
        (_ : ∃ μ ∈ probMeasuresOn E, ∃ c > (0 : ℝ),
          ∀ x : EuclideanSpace ℝ (Fin d),
            ∃ r : ℕ → ℝ, StrictAnti r ∧ (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
              ∀ n, μ (Metric.closedBall x (r n)) ≤ ENNReal.ofReal (c * (r n) ^ s)),
        ENNReal.ofReal s :=
  packingDim_eq_iSup_exists_const_ball_seq_of_analyticSet hE.analyticSet

/-- Dyadic Frostman characterization of packing dimension for analytic sets in $\mathbb{R}^d$. -/
theorem packingDim_eq_iSup_exists_frequently_dyadicCube_of_analyticSet {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : AnalyticSet E) :
    Metric.packingDim E =
      ⨆ (s : ℝ) (_ : 0 ≤ s)
        (_ : ∃ μ ∈ probMeasuresOn E, ∀ x : EuclideanSpace ℝ (Fin d),
          ∃ᶠ n : ℕ in atTop,
            μ (euclideanDyadicCubeOf n x) ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ s)),
        ENNReal.ofReal s := by
  refine le_antisymm (ennreal_le_of_forall_ofReal_lt fun s hs0 hs ↦ ?_) ?_
  · have hhex := exists_probMeasuresOn_packing_frostman_dyadic_of_analyticSet hE hs0 hs
    exact le_iSup_of_le s (le_iSup_of_le hs0 (le_iSup_of_le hhex le_rfl))
  · refine iSup_le fun s ↦ iSup_le fun _ ↦ iSup_le fun ⟨μ, hμE, hdy⟩ ↦ ?_
    have hμE_pos : 0 < μ E := by
      rw [measure_eq_one_of_mem_probMeasuresOn hμE]; exact zero_lt_one
    refine le_packingDim_of_forall_le_limsup_dyadicLogRatio hμE_pos fun x _ ↦ ?_
    have hfreq : ∃ᶠ n : ℕ in atTop,
        ENNReal.ofReal s ≤ dyadicLogRatio (μ (euclideanDyadicCubeOf n x)) n := by
      refine ((Filter.eventually_ge_atTop 1).and_frequently (hdy x)).mono fun n ⟨hn1, hnle⟩ ↦ ?_
      exact ofReal_le_dyadicLogRatio_of_le_rpow hn1 hnle
    exact Filter.le_limsup_of_frequently_le hfreq (by isBoundedDefault)

/-- Dyadic Frostman characterization of packing dimension for Borel sets in $\mathbb{R}^d$. -/
theorem packingDim_eq_iSup_exists_frequently_dyadicCube {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    Metric.packingDim E =
      ⨆ (s : ℝ) (_ : 0 ≤ s)
        (_ : ∃ μ ∈ probMeasuresOn E, ∀ x : EuclideanSpace ℝ (Fin d),
          ∃ᶠ n : ℕ in atTop,
            μ (euclideanDyadicCubeOf n x) ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ s)),
        ENNReal.ofReal s :=
  packingDim_eq_iSup_exists_frequently_dyadicCube_of_analyticSet hE.analyticSet

end PackingDimensionCharacterizations

end Papers.arxiv_2505_21217
