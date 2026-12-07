module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, "A Novel Interpretation of
   the Radon Transform's Ray- and Pixel-Driven Discretizations under Balanced Resolutions",
   arXiv:2501.11451 (v1), https://arxiv.org/abs/2501.11451, DOI:
   https://doi.org/10.1007/978-3-031-92366-1_11. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11451.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Grid Geometry, Measure Partitions, and Convergence Lemmas

This module proves geometric, topological, and measure-theoretic properties of the spatial,
angular, and detector pixel partitions for `Discretization` from `Defs.lean`, together with
unimodal midpoint Riemann sum estimates and a strong-operator convergence criterion on dense
subsets, using only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2501_11451

open MeasureTheory Set Filter
open scoped Real ENNReal InnerProductSpace BigOperators Topology

namespace Discretization

/-! ### Spatial pixels -/

theorem pixelSquare_eq_preimage_prod (d : Discretization) (i j : Fin d.Nx) :
    d.pixelSquare i j =
      planarEuclideanEquiv.symm ⁻¹'
        (Icc ((i : ℝ) * d.δx - 1) (((i : ℝ) + 1) * d.δx - 1) ×ˢ
          Icc ((j : ℝ) * d.δx - 1) (((j : ℝ) + 1) * d.δx - 1)) := by
  ext x
  simp only [mem_pixelSquare_iff, mem_preimage, mem_prod, mem_Icc,
    planarEuclideanEquiv_symm_apply, pixelCenter_ofLp_zero, pixelCenter_ofLp_one,
    abs_sub_le_iff]
  constructor <;> rintro ⟨⟨h0l, h0r⟩, ⟨h1l, h1r⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem pixelOpenSquare_eq_preimage_prod (d : Discretization) (i j : Fin d.Nx) :
    d.pixelOpenSquare i j =
      planarEuclideanEquiv.symm ⁻¹'
        (Ioo ((i : ℝ) * d.δx - 1) (((i : ℝ) + 1) * d.δx - 1) ×ˢ
          Ioo ((j : ℝ) * d.δx - 1) (((j : ℝ) + 1) * d.δx - 1)) := by
  ext x
  simp only [mem_pixelOpenSquare_iff, mem_preimage, mem_prod, mem_Ioo,
    planarEuclideanEquiv_symm_apply, pixelCenter_ofLp_zero, pixelCenter_ofLp_one,
    abs_sub_lt_iff]
  constructor <;> rintro ⟨⟨h0l, h0r⟩, ⟨h1l, h1r⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem isClosed_pixelSquare (d : Discretization) (i j : Fin d.Nx) :
    IsClosed (d.pixelSquare i j) := by
  rw [d.pixelSquare_eq_preimage_prod]
  exact (isClosed_Icc.prod isClosed_Icc).preimage planarEuclideanEquiv.symm.continuous

theorem measurableSet_pixelSquare (d : Discretization) (i j : Fin d.Nx) :
    MeasurableSet (d.pixelSquare i j) :=
  (d.isClosed_pixelSquare i j).measurableSet

theorem isOpen_pixelOpenSquare (d : Discretization) (i j : Fin d.Nx) :
    IsOpen (d.pixelOpenSquare i j) := by
  rw [d.pixelOpenSquare_eq_preimage_prod]
  exact (isOpen_Ioo.prod isOpen_Ioo).preimage planarEuclideanEquiv.symm.continuous

theorem measurableSet_pixelOpenSquare (d : Discretization) (i j : Fin d.Nx) :
    MeasurableSet (d.pixelOpenSquare i j) :=
  (d.isOpen_pixelOpenSquare i j).measurableSet

theorem interior_pixelSquare_eq_pixelOpenSquare (d : Discretization) (i j : Fin d.Nx) :
    interior (d.pixelSquare i j) = d.pixelOpenSquare i j := by
  rw [d.pixelSquare_eq_preimage_prod, d.pixelOpenSquare_eq_preimage_prod,
    show (⇑planarEuclideanEquiv.symm : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) =
      ⇑planarEuclideanEquiv.symm.toHomeomorph from rfl,
    ← planarEuclideanEquiv.symm.toHomeomorph.preimage_interior,
    interior_prod_eq, interior_Icc, interior_Icc]

theorem frontier_pixelSquare_eq_diff (d : Discretization) (i j : Fin d.Nx) :
    frontier (d.pixelSquare i j) = d.pixelSquare i j \ d.pixelOpenSquare i j := by
  rw [(d.isClosed_pixelSquare i j).frontier_eq, d.interior_pixelSquare_eq_pixelOpenSquare]

private lemma pixelOpenSquare_subset_pixelSquare (d : Discretization) (i j : Fin d.Nx) :
    d.pixelOpenSquare i j ⊆ d.pixelSquare i j := fun _ hx ↦ by
  rw [mem_pixelOpenSquare_iff] at hx
  rw [mem_pixelSquare_iff]
  exact ⟨le_of_lt hx.1, le_of_lt hx.2⟩

theorem pixelBasis_eq_half_add (d : Discretization) (i j : Fin d.Nx)
    (x : EuclideanSpace ℝ (Fin 2)) :
    d.pixelBasis i j x =
      (1 / 2 : ℝ) * ((d.pixelSquare i j).indicator (fun _ ↦ (1 : ℝ)) x +
        (d.pixelOpenSquare i j).indicator (fun _ ↦ (1 : ℝ)) x) := by
  rw [pixelBasis_apply, frontier_pixelSquare_eq_diff]
  by_cases hx1 : x ∈ d.pixelSquare i j
  · by_cases hx2 : x ∈ d.pixelOpenSquare i j
    · have hfr : x ∉ d.pixelSquare i j \ d.pixelOpenSquare i j := fun h ↦ h.2 hx2
      rw [indicator_of_mem hx1, indicator_of_mem hx2, indicator_of_notMem hfr]; ring
    · have hfr : x ∈ d.pixelSquare i j \ d.pixelOpenSquare i j := ⟨hx1, hx2⟩
      rw [indicator_of_mem hx1, indicator_of_notMem hx2, indicator_of_mem hfr]; ring
  · have hx2 : x ∉ d.pixelOpenSquare i j := fun h ↦
      hx1 (d.pixelOpenSquare_subset_pixelSquare i j h)
    have hfr : x ∉ d.pixelSquare i j \ d.pixelOpenSquare i j := fun h ↦ hx1 h.1
    rw [indicator_of_notMem hx1, indicator_of_notMem hx2, indicator_of_notMem hfr]; ring

theorem volume_pixelSquare (d : Discretization) (i j : Fin d.Nx) :
    volume (d.pixelSquare i j) = ENNReal.ofReal (d.δx ^ 2) := by
  rw [pixelSquare_eq_preimage_prod,
    measurePreserving_planarEuclideanEquiv_symm.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  have hlen : ∀ k : ℕ, ((k : ℝ) + 1) * d.δx - 1 - ((k : ℝ) * d.δx - 1) = d.δx :=
    fun k ↦ by ring
  rw [hlen i, hlen j, ← ENNReal.ofReal_mul d.δx_pos.le, sq]

theorem volume_pixelOpenSquare (d : Discretization) (i j : Fin d.Nx) :
    volume (d.pixelOpenSquare i j) = ENNReal.ofReal (d.δx ^ 2) := by
  rw [pixelOpenSquare_eq_preimage_prod,
    measurePreserving_planarEuclideanEquiv_symm.measure_preimage
      (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  have hlen : ∀ k : ℕ, ((k : ℝ) + 1) * d.δx - 1 - ((k : ℝ) * d.δx - 1) = d.δx :=
    fun k ↦ by ring
  rw [hlen i, hlen j, ← ENNReal.ofReal_mul d.δx_pos.le, sq]

theorem volume_frontier_pixelSquare (d : Discretization) (i j : Fin d.Nx) :
    volume (frontier (d.pixelSquare i j)) = 0 := by
  rw [frontier_pixelSquare_eq_diff,
    measure_sdiff (d.pixelOpenSquare_subset_pixelSquare i j)
      (d.measurableSet_pixelOpenSquare i j).nullMeasurableSet
      (by rw [d.volume_pixelOpenSquare i j]; exact ENNReal.ofReal_ne_top),
    d.volume_pixelSquare i j, d.volume_pixelOpenSquare i j, tsub_self]

theorem diskMeasure_pixelSquare_le (d : Discretization) (i j : Fin d.Nx) :
    diskMeasure (d.pixelSquare i j) ≤ ENNReal.ofReal (d.δx ^ 2) := by
  rw [diskMeasure_def]
  exact (Measure.restrict_apply_le _ _).trans_eq (d.volume_pixelSquare i j)

theorem diskMeasure_pixelSquare_of_subset_closedBall (d : Discretization) {i j : Fin d.Nx}
    (h : d.pixelSquare i j ⊆ Metric.closedBall 0 1) :
    diskMeasure (d.pixelSquare i j) = ENNReal.ofReal (d.δx ^ 2) := by
  refine le_antisymm (d.diskMeasure_pixelSquare_le i j) ?_
  rw [← d.volume_pixelSquare i j, diskMeasure_def,
    Measure.restrict_apply (d.measurableSet_pixelSquare i j)]
  have hsub : d.pixelSquare i j ⊆
      (d.pixelSquare i j ∩ Metric.ball 0 1) ∪
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun x hx ↦ by
    rcases lt_or_eq_of_le (by simpa using h hx : ‖x‖ ≤ 1) with hlt | heq
    · exact Or.inl ⟨hx, by simpa using hlt⟩
    · exact Or.inr (by simpa using heq)
  calc volume (d.pixelSquare i j)
      ≤ volume ((d.pixelSquare i j ∩ Metric.ball 0 1) ∪
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := measure_mono hsub
    _ ≤ volume (d.pixelSquare i j ∩ Metric.ball 0 1) +
          volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := measure_union_le _ _
    _ = volume (d.pixelSquare i j ∩ Metric.ball 0 1) := by rw [volume_sphere_zero, add_zero]

theorem pixelCenter_mem_pixelOpenSquare (d : Discretization) (i j : Fin d.Nx) :
    d.pixelCenter i j ∈ d.pixelOpenSquare i j := by
  simp only [mem_pixelOpenSquare_iff, sub_self, abs_zero]
  exact ⟨half_pos d.δx_pos, half_pos d.δx_pos⟩

theorem pixelCenter_mem_pixelSquare (d : Discretization) (i j : Fin d.Nx) :
    d.pixelCenter i j ∈ d.pixelSquare i j :=
  d.pixelOpenSquare_subset_pixelSquare i j (d.pixelCenter_mem_pixelOpenSquare i j)

private lemma disjoint_Ioo_Icc_of_ne (d : Discretization) {a b : ℕ} (hab : a ≠ b) :
    Disjoint
      (Ioo ((a : ℝ) * d.δx - 1) (((a : ℝ) + 1) * d.δx - 1))
      (Icc ((b : ℝ) * d.δx - 1) (((b : ℝ) + 1) * d.δx - 1)) := by
  rw [Set.disjoint_left]
  rintro x ⟨_, hax2⟩ ⟨hbx1, _⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · linarith [mul_le_mul_of_nonneg_right
      (by exact_mod_cast hlt : ((a : ℝ) + 1) ≤ b) d.δx_pos.le]
  · linarith [mul_le_mul_of_nonneg_right
      (by exact_mod_cast hgt : ((b : ℝ) + 1) ≤ a) d.δx_pos.le]

private lemma disjoint_pixelOpenSquare_pixelSquare (d : Discretization)
    {i₁ j₁ i₂ j₂ : Fin d.Nx} (h : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint (d.pixelOpenSquare i₁ j₁) (d.pixelSquare i₂ j₂) := by
  rw [pixelOpenSquare_eq_preimage_prod, pixelSquare_eq_preimage_prod]
  refine Disjoint.preimage planarEuclideanEquiv.symm ?_
  by_cases hi : i₁ = i₂
  · exact (d.disjoint_Ioo_Icc_of_ne fun hv ↦ h (Prod.ext hi (Fin.ext hv))).set_prod_right _ _
  · exact (d.disjoint_Ioo_Icc_of_ne fun hv ↦ hi (Fin.ext hv)).set_prod_left _ _

theorem pixelOpenSquare_disjoint {d : Discretization} {i₁ j₁ i₂ j₂ : Fin d.Nx}
    (h : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint (d.pixelOpenSquare i₁ j₁) (d.pixelOpenSquare i₂ j₂) :=
  (d.disjoint_pixelOpenSquare_pixelSquare h).mono_right
    (d.pixelOpenSquare_subset_pixelSquare i₂ j₂)

theorem pixelSquare_ae_disjoint {d : Discretization} {i₁ j₁ i₂ j₂ : Fin d.Nx}
    (h : (i₁, j₁) ≠ (i₂, j₂)) :
    AEDisjoint diskMeasure (d.pixelSquare i₁ j₁) (d.pixelSquare i₂ j₂) := by
  change diskMeasure (d.pixelSquare i₁ j₁ ∩ d.pixelSquare i₂ j₂) = 0
  have hsub : d.pixelSquare i₁ j₁ ∩ d.pixelSquare i₂ j₂ ⊆ frontier (d.pixelSquare i₁ j₁) := by
    rintro x ⟨hx1, hx2⟩
    rw [frontier_pixelSquare_eq_diff]
    exact ⟨hx1, fun ho ↦ (Set.disjoint_left.mp (d.disjoint_pixelOpenSquare_pixelSquare h)) ho hx2⟩
  rw [← le_zero_iff]
  calc diskMeasure (d.pixelSquare i₁ j₁ ∩ d.pixelSquare i₂ j₂)
      ≤ diskMeasure (frontier (d.pixelSquare i₁ j₁)) := measure_mono hsub
    _ ≤ volume (frontier (d.pixelSquare i₁ j₁)) :=
          diskMeasure_def ▸ Measure.restrict_apply_le _ _
    _ = 0 := d.volume_frontier_pixelSquare i₁ j₁

private lemma exists_fin_mem_Ico_pixel (d : Discretization) {u : ℝ} (hu : u ∈ Ico (-1 : ℝ) 1) :
    ∃ i : Fin d.Nx, u ∈ Ico ((i : ℝ) * d.δx - 1) (((i : ℝ) + 1) * d.δx - 1) := by
  have hu0 : 0 ≤ (u + 1) / d.δx := div_nonneg (by linarith [hu.1]) d.δx_pos.le
  have huN : (u + 1) / d.δx < (d.Nx : ℝ) := by
    rw [div_lt_iff₀ d.δx_pos, d.Nx_mul_δx]; linarith [hu.2]
  refine ⟨⟨Nat.floor ((u + 1) / d.δx), (Nat.floor_lt hu0).mpr huN⟩, ?_, ?_⟩
  · have h1 : ((Nat.floor ((u + 1) / d.δx) : ℕ) : ℝ) ≤ (u + 1) / d.δx := Nat.floor_le hu0
    linarith [(le_div_iff₀ d.δx_pos).mp h1]
  · have h1 : (u + 1) / d.δx < ((Nat.floor ((u + 1) / d.δx) : ℕ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ d.δx_pos).mp h1]

theorem unitDiskSet_subset_iUnion_pixelSquare (d : Discretization) :
    unitDiskSet ⊆ ⋃ i : Fin d.Nx, ⋃ j : Fin d.Nx, d.pixelSquare i j := by
  intro x hx
  rw [mem_unitDiskSet_iff] at hx
  obtain ⟨i, hi⟩ := d.exists_fin_mem_Ico_pixel
    (Ioo_subset_Ico_self (abs_lt.mp (lt_of_le_of_lt (PiLp.norm_apply_le x 0) hx)))
  obtain ⟨j, hj⟩ := d.exists_fin_mem_Ico_pixel
    (Ioo_subset_Ico_self (abs_lt.mp (lt_of_le_of_lt (PiLp.norm_apply_le x 1) hx)))
  refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, ?_⟩⟩
  rw [pixelSquare_eq_preimage_prod]
  exact ⟨Ico_subset_Icc_self hi, Ico_subset_Icc_self hj⟩

theorem norm_sub_pixelCenter_le {d : Discretization} {i j : Fin d.Nx}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ d.pixelSquare i j) :
    ‖x - d.pixelCenter i j‖ ≤ Real.sqrt 2 / 2 * d.δx := by
  rw [mem_pixelSquare_iff] at hx
  have hsq : ‖x - d.pixelCenter i j‖ ^ 2 ≤ (Real.sqrt 2 / 2 * d.δx) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have h0 := sq_le_sq'
      (by linarith [abs_nonneg (x.ofLp 0 - (d.pixelCenter i j).ofLp 0)]) hx.1
    have h1 := sq_le_sq'
      (by linarith [abs_nonneg (x.ofLp 1 - (d.pixelCenter i j).ofLp 1)]) hx.2
    rw [sq_abs] at h0 h1
    calc (x.ofLp 0 - (d.pixelCenter i j).ofLp 0) ^ 2 +
          (x.ofLp 1 - (d.pixelCenter i j).ofLp 1) ^ 2
        ≤ (d.δx / 2) ^ 2 + (d.δx / 2) ^ 2 := add_le_add h0 h1
      _ = Real.sqrt 2 ^ 2 / 4 * d.δx ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
      _ = (Real.sqrt 2 / 2 * d.δx) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (by positivity) d.δx_pos.le)).2

theorem diskMeasure_sum_integral_pixelSquare (d : Discretization)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Integrable f diskMeasure) :
    ∑ i : Fin d.Nx, ∑ j : Fin d.Nx, ∫ x in d.pixelSquare i j, f x ∂diskMeasure =
      ∫ x, f x ∂diskMeasure := by
  have hae_sq : ∀ i j : Fin d.Nx,
      (d.pixelOpenSquare i j : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[diskMeasure]
        d.pixelSquare i j := by
    intro i j
    rw [ae_eq_set]
    refine ⟨by rw [sdiff_eq_empty.mpr (d.pixelOpenSquare_subset_pixelSquare i j), measure_empty],
      ?_⟩
    rw [← frontier_pixelSquare_eq_diff, ← le_zero_iff]
    exact (diskMeasure_def ▸ Measure.restrict_apply_le _ _).trans_eq
      (d.volume_frontier_pixelSquare i j)
  have huniv : (⋃ ij : Fin d.Nx × Fin d.Nx, d.pixelOpenSquare ij.1 ij.2) =ᵐ[diskMeasure]
      univ := by
    rw [ae_eq_set]
    refine ⟨by simp, ?_⟩
    have hsub : (univ \ ⋃ ij : Fin d.Nx × Fin d.Nx, d.pixelOpenSquare ij.1 ij.2) ∩
        unitDiskSet ⊆ ⋃ ij : Fin d.Nx × Fin d.Nx, frontier (d.pixelSquare ij.1 ij.2) := by
      rintro x ⟨⟨_, hxnot⟩, hxdisk⟩
      obtain ⟨i, j, hij⟩ := by simpa only [mem_iUnion] using
        d.unitDiskSet_subset_iUnion_pixelSquare hxdisk
      exact mem_iUnion.mpr ⟨(i, j), (frontier_pixelSquare_eq_diff d i j).symm ▸
        ⟨hij, fun ho ↦ hxnot (mem_iUnion.mpr ⟨(i, j), ho⟩)⟩⟩
    rw [unitDiskSet_def] at hsub
    rw [diskMeasure_def, Measure.restrict_apply' measurableSet_ball, ← le_zero_iff]
    exact (measure_mono hsub).trans_eq
      (measure_iUnion_null fun ij ↦ d.volume_frontier_pixelSquare ij.1 ij.2)
  have hsum_open :
      ∑ ij : Fin d.Nx × Fin d.Nx, ∫ x in d.pixelOpenSquare ij.1 ij.2, f x ∂diskMeasure =
        ∫ x, f x ∂diskMeasure := by
    rw [← setIntegral_univ, ← setIntegral_congr_set huniv,
      show (⋃ ij : Fin d.Nx × Fin d.Nx, d.pixelOpenSquare ij.1 ij.2) =
        ⋃ ij ∈ (Finset.univ : Finset (Fin d.Nx × Fin d.Nx)), d.pixelOpenSquare ij.1 ij.2 from
        by ext x; simp]
    exact (integral_biUnion_finset Finset.univ
      (fun ij _ ↦ d.measurableSet_pixelOpenSquare ij.1 ij.2)
      (fun _ _ _ _ hij ↦ pixelOpenSquare_disjoint hij) (fun _ _ ↦ hf.integrableOn)).symm
  rw [← hsum_open, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    setIntegral_congr_set (hae_sq i j).symm

/-! ### Angular pixels -/

theorem angleLeft_lt_phi (d : Discretization) (q : Fin d.Nphi) :
    d.angleLeft q < d.phi q := by
  rw [angleLeft_def]
  split_ifs with h
  · linarith [d.hphi_lt_pi ⟨d.Nphi - 1, Nat.sub_lt d.hNphi Nat.one_pos⟩, d.hphi_nonneg q]
  · have hlt : (⟨q.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos) q.2⟩ :
        Fin d.Nphi) < q := Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos
    linarith [d.hphi_strictMono hlt]

theorem phi_lt_angleRight (d : Discretization) (q : Fin d.Nphi) :
    d.phi q < d.angleRight q := by
  rw [angleRight_def]
  split_ifs with h
  · have hlt : q < ⟨q.1 + 1, h⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self q.1)
    linarith [d.hphi_strictMono hlt]
  · linarith [d.hphi_nonneg ⟨0, d.hNphi⟩, d.hphi_lt_pi q, Real.pi_pos]

theorem angleLeft_lt_angleRight (d : Discretization) (q : Fin d.Nphi) :
    d.angleLeft q < d.angleRight q :=
  lt_trans (d.angleLeft_lt_phi q) (d.phi_lt_angleRight q)

theorem angleWidth_pos (d : Discretization) (q : Fin d.Nphi) :
    0 < d.angleWidth q := by
  rw [angleWidth_def]
  exact sub_pos.mpr (d.angleLeft_lt_angleRight q)

theorem δphi_pos (d : Discretization) : 0 < d.δphi :=
  lt_of_lt_of_le (d.angleWidth_pos ⟨0, d.hNphi⟩) (d.angleWidth_le_δphi ⟨0, d.hNphi⟩)

theorem angleRight_eq_angleLeft_succ (d : Discretization) (q : Fin d.Nphi) (hq : q.1 + 1 < d.Nphi) :
    d.angleRight q = d.angleLeft ⟨q.1 + 1, hq⟩ := by
  rw [angleRight_def, angleLeft_def]
  rw [dite_eq_left hq, dite_eq_right (Nat.succ_ne_zero q.1)]
  have hfin : (⟨q.1 + 1 - 1, Nat.lt_trans
      (Nat.sub_lt (Nat.pos_of_ne_zero (Nat.succ_ne_zero q.1)) Nat.one_pos) hq⟩ :
      Fin d.Nphi) = q := by ext; simp
  rw [hfin]; ring

theorem angleRight_last_eq_angleLeft_zero_add_pi (d : Discretization) :
    d.angleRight ⟨d.Nphi - 1, Nat.sub_lt d.hNphi Nat.one_pos⟩ =
      d.angleLeft ⟨0, d.hNphi⟩ + Real.pi := by
  rw [angleRight_def, angleLeft_def]
  have hnot : ¬ (d.Nphi - 1 + 1 < d.Nphi) := by have := d.hNphi; omega
  rw [dite_eq_right hnot, dite_eq_left rfl]
  ring

private noncomputable def angleKnot (d : Discretization) (k : ℕ) : ℝ :=
  if hk : k < d.Nphi then d.angleLeft ⟨k, hk⟩ else d.angleLeft ⟨0, d.hNphi⟩ + Real.pi

private lemma angleKnot_zero (d : Discretization) :
    d.angleKnot 0 = d.angleLeft ⟨0, d.hNphi⟩ := by simp [angleKnot, d.hNphi]

private lemma angleKnot_Nphi (d : Discretization) :
    d.angleKnot d.Nphi = d.angleLeft ⟨0, d.hNphi⟩ + Real.pi := by simp [angleKnot]

private lemma angleKnot_succ_of_lt (d : Discretization) {k : ℕ} (hk : k < d.Nphi) :
    d.angleKnot (k + 1) = d.angleRight ⟨k, hk⟩ := by
  unfold angleKnot
  split_ifs with hk1
  · exact (d.angleRight_eq_angleLeft_succ ⟨k, hk⟩ hk1).symm
  · obtain rfl : k = d.Nphi - 1 := by omega
    exact d.angleRight_last_eq_angleLeft_zero_add_pi.symm

private lemma angleKnot_strictMonoOn (d : Discretization) :
    StrictMonoOn d.angleKnot (Iic d.Nphi) := by
  intro a ha b hb hab
  rw [mem_Iic] at ha hb
  induction b with
  | zero => omega
  | succ b ih =>
    have hb' : b < d.Nphi := Nat.lt_of_succ_le hb
    have hstep : d.angleKnot b < d.angleKnot (b + 1) := by
      rw [d.angleKnot_succ_of_lt hb', angleKnot, dite_eq_left hb']
      exact d.angleLeft_lt_angleRight _
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
    · exact lt_trans (ih (Nat.le_of_succ_le hb) hlt) hstep
    · exact hstep

private lemma ico_disjoint_ico_of_le {a₁ a₂ b₁ b₂ : ℝ} (h : a₂ ≤ b₁) :
    Disjoint (Ico a₁ a₂) (Ico b₁ b₂) :=
  Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]

private lemma biUnion_range_Ico_eq {f : ℕ → ℝ} {n : ℕ}
    (hf : StrictMonoOn f (Iic n)) (hn : 0 < n) :
    (⋃ k ∈ Finset.range n, Ico (f k) (f (k + 1))) = Ico (f 0) (f n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn'
    · simp
    · rw [Finset.range_add_one, Finset.set_biUnion_insert,
        ih (hf.mono (Iic_subset_Iic.mpr (Nat.le_succ n))) hn', Set.union_comm]
      exact Ico_union_Ico_eq_Ico
        (hf.monotoneOn (mem_Iic.mpr (Nat.zero_le _)) (mem_Iic.mpr (Nat.le_succ n)) (Nat.zero_le n))
        (hf (mem_Iic.mpr (Nat.le_succ n)) (mem_Iic.mpr le_rfl) (Nat.lt_succ_self n)).le

theorem sum_angleWidth (d : Discretization) :
    ∑ q : Fin d.Nphi, d.angleWidth q = Real.pi := by
  have h1 : ∑ q : Fin d.Nphi, d.angleWidth q =
      ∑ k ∈ Finset.range d.Nphi, (d.angleKnot (k + 1) - d.angleKnot k) := by
    have hknot : ∀ q : Fin d.Nphi,
        d.angleWidth q = d.angleKnot (q.1 + 1) - d.angleKnot q.1 := fun q ↦ by
      rw [angleWidth_def, d.angleKnot_succ_of_lt q.2, angleKnot, dite_eq_left q.2]
    simp_rw [hknot]
    exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ d.angleKnot (k + 1) - d.angleKnot k) d.Nphi
  rw [h1, Finset.sum_range_sub, d.angleKnot_Nphi, d.angleKnot_zero]; ring

theorem rawAnglePixel_pairwiseDisjoint (d : Discretization) :
    Pairwise (Function.onFun Disjoint d.rawAnglePixel) := by
  intro q₁ q₂ hne
  have hknot : ∀ q : Fin d.Nphi,
      d.rawAnglePixel q = Ico (d.angleKnot q.1) (d.angleKnot (q.1 + 1)) := fun q ↦ by
    rw [rawAnglePixel_def, d.angleKnot_succ_of_lt q.2, angleKnot, dite_eq_left q.2]
  rw [Function.onFun, hknot q₁, hknot q₂]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact ico_disjoint_ico_of_le (d.angleKnot_strictMonoOn.monotoneOn
      (mem_Iic.mpr (Nat.succ_le_of_lt q₁.2)) (mem_Iic.mpr q₂.2.le) (Nat.succ_le_of_lt hlt))
  · exact (ico_disjoint_ico_of_le (d.angleKnot_strictMonoOn.monotoneOn
      (mem_Iic.mpr (Nat.succ_le_of_lt q₂.2)) (mem_Iic.mpr q₁.2.le) (Nat.succ_le_of_lt hgt))).symm

theorem iUnion_rawAnglePixel (d : Discretization) :
    ⋃ q : Fin d.Nphi, d.rawAnglePixel q =
      Ico (d.angleLeft ⟨0, d.hNphi⟩) (d.angleLeft ⟨0, d.hNphi⟩ + Real.pi) := by
  have hknot : ∀ k (hk : k < d.Nphi),
      d.rawAnglePixel ⟨k, hk⟩ = Ico (d.angleKnot k) (d.angleKnot (k + 1)) := fun k hk ↦ by
    rw [rawAnglePixel_def, d.angleKnot_succ_of_lt hk, angleKnot, dite_eq_left hk]
  have hunion : (⋃ q : Fin d.Nphi, d.rawAnglePixel q) =
      ⋃ k ∈ Finset.range d.Nphi, Ico (d.angleKnot k) (d.angleKnot (k + 1)) := by
    ext θ; simp only [mem_iUnion, Finset.mem_range, exists_prop]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨q.1, q.2, hknot q.1 q.2 ▸ hq⟩,
      fun ⟨k, hk, hθ⟩ ↦ ⟨⟨k, hk⟩, (hknot k hk).symm ▸ hθ⟩⟩
  rw [hunion, biUnion_range_Ico_eq d.angleKnot_strictMonoOn d.hNphi,
    d.angleKnot_zero, d.angleKnot_Nphi]

theorem neg_pi_div_two_le_angleLeft_zero (d : Discretization) :
    -Real.pi / 2 ≤ d.angleLeft ⟨0, d.hNphi⟩ := by
  rw [angleLeft_def, dite_eq_left rfl]
  linarith [d.hphi_nonneg ⟨0, d.hNphi⟩,
    d.hphi_nonneg ⟨d.Nphi - 1, Nat.sub_lt d.hNphi Nat.one_pos⟩]

theorem neg_pi_lt_angleLeft_zero (d : Discretization) :
    -Real.pi < d.angleLeft ⟨0, d.hNphi⟩ := by
  linarith [d.neg_pi_div_two_le_angleLeft_zero, Real.pi_pos]

theorem neg_pi_div_two_lt_angleLeft_zero (d : Discretization) (hNphi : 1 < d.Nphi) :
    -Real.pi / 2 < d.angleLeft ⟨0, d.hNphi⟩ := by
  rw [angleLeft_def, dite_eq_left rfl]
  have hlt : (⟨0, d.hNphi⟩ : Fin d.Nphi) <
      ⟨d.Nphi - 1, Nat.sub_lt d.hNphi Nat.one_pos⟩ := Fin.mk_lt_mk.mpr (by omega)
  linarith [d.hphi_nonneg ⟨0, d.hNphi⟩, d.hphi_strictMono hlt]

theorem angleLeft_zero_lt_pi_div_two (d : Discretization) :
    d.angleLeft ⟨0, d.hNphi⟩ < Real.pi / 2 := by
  rw [angleLeft_def, dite_eq_left rfl]
  linarith [d.hphi_lt_pi ⟨0, d.hNphi⟩,
    d.hphi_lt_pi ⟨d.Nphi - 1, Nat.sub_lt d.hNphi Nat.one_pos⟩]

theorem rawAnglePixel_subset_Ioo (d : Discretization) (q : Fin d.Nphi) :
    d.rawAnglePixel q ⊆ Ioo (-Real.pi) (2 * Real.pi) := by
  have hsub : d.rawAnglePixel q ⊆
      Ico (d.angleLeft ⟨0, d.hNphi⟩) (d.angleLeft ⟨0, d.hNphi⟩ + Real.pi) :=
    d.iUnion_rawAnglePixel ▸ subset_iUnion _ q
  intro θ hθ
  have h1 := hsub hθ
  exact ⟨lt_of_lt_of_le d.neg_pi_lt_angleLeft_zero h1.1,
    by linarith [h1.2, d.angleLeft_zero_lt_pi_div_two, Real.pi_pos]⟩

private lemma wrapPi_injOn_Ico_add_pi (a : ℝ) :
    InjOn wrapPi (Ico a (a + Real.pi)) := by
  intro x hx y hy hxy
  rw [wrapPi_def, wrapPi_def] at hxy
  split_ifs at hxy <;> linarith [hx.1, hx.2, hy.1, hy.2]

private lemma wrapPi_image_Ico_of_nonpos {l r : ℝ} (_hl : -Real.pi ≤ l) (hr : r ≤ 0) :
    wrapPi '' Ico l r = Ico (l + Real.pi) (r + Real.pi) := by
  ext y; simp only [mem_image, mem_Ico]
  constructor
  · rintro ⟨x, ⟨hxl, hxr⟩, rfl⟩
    rw [wrapPi_def]; split_ifs
    · exact ⟨by linarith, by linarith⟩
    · linarith
    · linarith
  · rintro ⟨hyl, hyr⟩
    refine ⟨y - Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
    rw [wrapPi_def]; split_ifs <;> linarith

private lemma wrapPi_image_Ico_of_subset_Icc {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ Real.pi) :
    wrapPi '' Ico l r = Ico l r := by
  ext y; simp only [mem_image, mem_Ico]
  constructor
  · rintro ⟨x, ⟨hxl, hxr⟩, rfl⟩
    rw [wrapPi_def]; split_ifs
    · linarith
    · linarith
    · exact ⟨hxl, hxr⟩
  · rintro ⟨hyl, hyr⟩
    refine ⟨y, ⟨hyl, hyr⟩, ?_⟩
    rw [wrapPi_def]; split_ifs <;> linarith

private lemma wrapPi_image_Ico_of_pi_le {l r : ℝ} (hl : Real.pi ≤ l) (hr : r ≤ 2 * Real.pi) :
    wrapPi '' Ico l r = Ico (l - Real.pi) (r - Real.pi) := by
  ext y; simp only [mem_image, mem_Ico]
  constructor
  · rintro ⟨x, ⟨hxl, hxr⟩, rfl⟩
    rw [wrapPi_def]; split_ifs
    · linarith [Real.pi_pos]
    · exact ⟨by linarith, by linarith⟩
    · linarith
  · rintro ⟨hyl, hyr⟩
    refine ⟨y + Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
    rw [wrapPi_def]; split_ifs <;> linarith [Real.pi_pos]

private lemma anglePixel_cases (d : Discretization) (q : Fin d.Nphi) :
    (∃ u v : ℝ, 0 ≤ u ∧ u ≤ v ∧ v ≤ Real.pi ∧ v - u = d.angleWidth q ∧
      d.anglePixel q = Ico u v) ∨
    (∃ u₁ v₁ u₂ v₂ : ℝ, 0 ≤ u₁ ∧ u₁ ≤ v₁ ∧ v₁ ≤ Real.pi ∧
      0 ≤ u₂ ∧ u₂ ≤ v₂ ∧ v₂ ≤ Real.pi ∧
      Disjoint (Ico u₁ v₁) (Ico u₂ v₂) ∧
      (v₁ - u₁) + (v₂ - u₂) = d.angleWidth q ∧
      d.anglePixel q = Ico u₁ v₁ ∪ Ico u₂ v₂) := by
  have hsub : d.rawAnglePixel q ⊆
      Ico (d.angleLeft ⟨0, d.hNphi⟩) (d.angleLeft ⟨0, d.hNphi⟩ + Real.pi) :=
    d.iUnion_rawAnglePixel ▸ subset_iUnion _ q
  rw [rawAnglePixel_def] at hsub
  have hbounds := (Ico_subset_Ico_iff (d.angleLeft_lt_angleRight q)).mp hsub
  set l := d.angleLeft q
  set r := d.angleRight q
  have hlr : l < r := d.angleLeft_lt_angleRight q
  have ha_lo := d.neg_pi_div_two_le_angleLeft_zero
  have ha_hi := d.angleLeft_zero_lt_pi_div_two
  rcases lt_or_ge (d.angleLeft ⟨0, d.hNphi⟩) 0 with ha | ha
  · have hl_pi : -Real.pi ≤ l := by linarith [hbounds.1, Real.pi_pos]
    have hr_pi : r ≤ Real.pi := by linarith [hbounds.2]
    rcases le_or_gt r 0 with hr0 | hr0
    · left; refine ⟨l + Real.pi, r + Real.pi, by linarith, by linarith, by linarith,
        by rw [angleWidth_def]; ring, ?_⟩
      rw [anglePixel_def, rawAnglePixel_def]; exact wrapPi_image_Ico_of_nonpos hl_pi hr0
    · rcases le_or_gt 0 l with hl0 | hl0
      · left; refine ⟨l, r, hl0, hlr.le, hr_pi, (d.angleWidth_def q).symm, ?_⟩
        rw [anglePixel_def, rawAnglePixel_def]; exact wrapPi_image_Ico_of_subset_Icc hl0 hr_pi
      · right; refine ⟨l + Real.pi, Real.pi, 0, r, by linarith, by linarith, le_rfl,
          le_rfl, hr0.le, hr_pi, (ico_disjoint_ico_of_le (by linarith)).symm,
          by rw [angleWidth_def]; ring, ?_⟩
        rw [anglePixel_def, rawAnglePixel_def, ← Ico_union_Ico_eq_Ico hl0.le hr0.le,
          image_union, wrapPi_image_Ico_of_nonpos hl_pi le_rfl,
          wrapPi_image_Ico_of_subset_Icc le_rfl hr_pi, zero_add]
  · have hl_0 : 0 ≤ l := le_trans ha hbounds.1
    have hr_2pi : r ≤ 2 * Real.pi := by linarith [hbounds.2, Real.pi_pos]
    rcases le_or_gt r Real.pi with hrpi | hrpi
    · left; refine ⟨l, r, hl_0, hlr.le, hrpi, (d.angleWidth_def q).symm, ?_⟩
      rw [anglePixel_def, rawAnglePixel_def]; exact wrapPi_image_Ico_of_subset_Icc hl_0 hrpi
    · rcases le_or_gt Real.pi l with hlpi | hlpi
      · left; refine ⟨l - Real.pi, r - Real.pi, by linarith, by linarith, by linarith [hbounds.2],
          by rw [angleWidth_def]; ring, ?_⟩
        rw [anglePixel_def, rawAnglePixel_def]; exact wrapPi_image_Ico_of_pi_le hlpi hr_2pi
      · right; refine ⟨l, Real.pi, 0, r - Real.pi, hl_0, hlpi.le, le_rfl,
          le_rfl, by linarith, by linarith [hbounds.2],
          (ico_disjoint_ico_of_le (by linarith [hbounds.2])).symm,
          by rw [angleWidth_def]; ring, ?_⟩
        rw [anglePixel_def, rawAnglePixel_def, ← Ico_union_Ico_eq_Ico hlpi.le hrpi.le,
          image_union, wrapPi_image_Ico_of_subset_Icc hl_0 le_rfl,
          wrapPi_image_Ico_of_pi_le le_rfl hr_2pi, sub_self]

theorem measurableSet_anglePixel (d : Discretization) (q : Fin d.Nphi) :
    MeasurableSet (d.anglePixel q) := by
  rcases d.anglePixel_cases q with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩
  · rw [h]; exact measurableSet_Ico
  · rw [h]; exact measurableSet_Ico.union measurableSet_Ico

theorem anglePixel_subset_Ico (d : Discretization) (q : Fin d.Nphi) :
    d.anglePixel q ⊆ Ico 0 Real.pi := by
  rcases d.anglePixel_cases q with
    ⟨_, _, hu, _, hv, _, h⟩ | ⟨_, _, _, _, hu₁, _, hv₁, hu₂, _, hv₂, _, _, h⟩
  · rw [h]; exact Ico_subset_Ico hu hv
  · rw [h]; exact union_subset (Ico_subset_Ico hu₁ hv₁) (Ico_subset_Ico hu₂ hv₂)

theorem anglePixel_pairwiseDisjoint (d : Discretization) :
    Pairwise (Function.onFun Disjoint d.anglePixel) := by
  intro q₁ q₂ hne
  have hsub : ∀ q : Fin d.Nphi, d.rawAnglePixel q ⊆
      Ico (d.angleLeft ⟨0, d.hNphi⟩) (d.angleLeft ⟨0, d.hNphi⟩ + Real.pi) :=
    fun q ↦ d.iUnion_rawAnglePixel ▸ subset_iUnion _ q
  rw [Function.onFun, anglePixel_def, anglePixel_def, Set.disjoint_left]
  rintro _ ⟨θ₁, hθ₁, rfl⟩ ⟨θ₂, hθ₂, heq⟩
  obtain rfl : θ₁ = θ₂ :=
    wrapPi_injOn_Ico_add_pi (d.angleLeft ⟨0, d.hNphi⟩) (hsub q₁ hθ₁) (hsub q₂ hθ₂) heq.symm
  exact Set.disjoint_left.mp (d.rawAnglePixel_pairwiseDisjoint hne) hθ₁ hθ₂

theorem iUnion_anglePixel (d : Discretization) :
    ⋃ q : Fin d.Nphi, d.anglePixel q = Ico 0 Real.pi := by
  have hunion : (⋃ q : Fin d.Nphi, d.anglePixel q) =
      wrapPi '' Ico (d.angleLeft ⟨0, d.hNphi⟩) (d.angleLeft ⟨0, d.hNphi⟩ + Real.pi) := by
    simp_rw [anglePixel_def, ← image_iUnion, d.iUnion_rawAnglePixel]
  rw [hunion]
  set a := d.angleLeft ⟨0, d.hNphi⟩
  have ha_lo : -Real.pi ≤ a := d.neg_pi_lt_angleLeft_zero.le
  have ha_hi : a ≤ Real.pi := by linarith [d.angleLeft_zero_lt_pi_div_two, Real.pi_pos]
  rcases lt_or_ge a 0 with ha0 | ha0
  · have hapos : 0 ≤ a + Real.pi := by linarith [d.neg_pi_div_two_le_angleLeft_zero, Real.pi_pos]
    rw [← Ico_union_Ico_eq_Ico ha0.le hapos, image_union,
      wrapPi_image_Ico_of_nonpos ha_lo le_rfl,
      wrapPi_image_Ico_of_subset_Icc le_rfl (by linarith), zero_add, Set.union_comm]
    exact Ico_union_Ico_eq_Ico hapos (by linarith)
  · rw [← Ico_union_Ico_eq_Ico ha_hi (by linarith [Real.pi_pos]), image_union,
      wrapPi_image_Ico_of_subset_Icc ha0 le_rfl,
      wrapPi_image_Ico_of_pi_le le_rfl (by linarith), sub_self, add_sub_cancel_right,
      Set.union_comm]
    exact Ico_union_Ico_eq_Ico ha0 ha_hi

theorem volume_anglePixel (d : Discretization) (q : Fin d.Nphi) :
    volume (d.anglePixel q) = ENNReal.ofReal (d.angleWidth q) := by
  rcases d.anglePixel_cases q with
    ⟨_, _, _, _, _, hlen, h⟩ | ⟨_, _, _, _, _, huv₁, _, _, huv₂, _, hdisj, hlen, h⟩
  · rw [h, Real.volume_Ico, hlen]
  · rw [h, measure_union hdisj measurableSet_Ico, Real.volume_Ico, Real.volume_Ico,
      ← ENNReal.ofReal_add (sub_nonneg.mpr huv₁) (sub_nonneg.mpr huv₂), hlen]

theorem phi_mem_rawAnglePixel (d : Discretization) (q : Fin d.Nphi) :
    d.phi q ∈ d.rawAnglePixel q := by
  rw [rawAnglePixel_def, mem_Ico]; exact ⟨(d.angleLeft_lt_phi q).le, d.phi_lt_angleRight q⟩

theorem phi_mem_anglePixel (d : Discretization) (q : Fin d.Nphi) :
    d.phi q ∈ d.anglePixel q := by
  rw [anglePixel_def]
  refine ⟨d.phi q, d.phi_mem_rawAnglePixel q, ?_⟩
  rw [wrapPi_def]; split_ifs <;> linarith [d.hphi_nonneg q, d.hphi_lt_pi q]

theorem anglePixel_eq_rawAnglePixel_of_subset {d : Discretization} {q : Fin d.Nphi}
    (h0 : 0 ≤ d.angleLeft q) (hpi : d.angleRight q ≤ Real.pi) :
    d.anglePixel q = d.rawAnglePixel q := by
  rw [anglePixel_def, rawAnglePixel_def]; exact wrapPi_image_Ico_of_subset_Icc h0 hpi

theorem abs_sub_phi_lt_angleWidth_of_mem_rawAnglePixel {d : Discretization} {q : Fin d.Nphi}
    {θ : ℝ} (hθ : θ ∈ d.rawAnglePixel q) :
    |θ - d.phi q| < d.angleWidth q := by
  rw [rawAnglePixel_def, mem_Ico] at hθ
  rw [angleWidth_def, abs_lt]
  exact ⟨by linarith [d.phi_lt_angleRight q], by linarith [d.angleLeft_lt_phi q]⟩

theorem anglePixel_subset_Ioo_of_dist {d : Discretization} {q : Fin d.Nphi} {η : ℝ}
    (_hη : 0 < η) (hδ : d.δphi < η) (hmem : ∃ θ ∈ d.anglePixel q, θ ∈ Icc η (Real.pi - η)) :
    0 ≤ d.angleLeft q ∧ d.angleRight q ≤ Real.pi ∧ d.anglePixel q = d.rawAnglePixel q := by
  rcases hmem with ⟨θ, hθ_mem, hθ_lo, hθ_hi⟩
  rw [anglePixel_def, rawAnglePixel_def] at hθ_mem
  rcases hθ_mem with ⟨θ₀, ⟨hθ₀_l, hθ₀_r⟩, hwrap⟩
  have hw : d.angleRight q - d.angleLeft q < η :=
    (d.angleWidth_def q ▸ d.angleWidth_le_δphi q).trans_lt hδ
  have hphi0 := d.hphi_nonneg q
  have hphipi := d.hphi_lt_pi q
  have hphi_l := d.angleLeft_lt_phi q
  have hphi_r := d.phi_lt_angleRight q
  rw [wrapPi_def] at hwrap
  split_ifs at hwrap
  · linarith
  · linarith
  · have h0 : 0 ≤ d.angleLeft q := by linarith
    have hpi : d.angleRight q ≤ Real.pi := by linarith
    exact ⟨h0, hpi, anglePixel_eq_rawAnglePixel_of_subset h0 hpi⟩

/-! ### Detector pixels and sinogram partition -/

theorem detCenter_mem_Ioo (d : Discretization) (p : Fin d.Ns) :
    d.detCenter p ∈ Ioo (-1 : ℝ) 1 := by
  rw [detCenter_def, mem_Ioo]
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p.1
  have hpos : 0 < ((p : ℝ) + 1 / 2) * d.δs := mul_pos (by linarith) d.δs_pos
  have hp_le : ((p : ℝ) + 1) ≤ (d.Ns : ℝ) := by exact_mod_cast Nat.succ_le_of_lt p.2
  have hmul : ((p : ℝ) + 1) * d.δs ≤ (d.Ns : ℝ) * d.δs :=
    mul_le_mul_of_nonneg_right hp_le d.δs_pos.le
  rw [d.Ns_mul_δs] at hmul
  exact ⟨by linarith, by linarith [d.δs_pos]⟩

theorem detCenter_succ_sub (d : Discretization) (p : Fin d.Ns) (hp : p.1 + 1 < d.Ns) :
    d.detCenter ⟨p.1 + 1, hp⟩ - d.detCenter p = d.δs := by
  simp only [detCenter_def d, Nat.cast_add, Nat.cast_one]; ring

theorem detCenter_zero (d : Discretization) :
    d.detCenter ⟨0, d.hNs⟩ = -1 + d.δs / 2 := by
  simp only [detCenter_def d, Nat.cast_zero]; ring

theorem detCenter_last (d : Discretization) :
    d.detCenter ⟨d.Ns - 1, Nat.sub_lt d.hNs Nat.one_pos⟩ = 1 - d.δs / 2 := by
  rw [detCenter_def, Nat.cast_sub (Nat.succ_le_of_lt d.hNs), Nat.cast_one]
  calc (((d.Ns : ℝ) - 1) + 1 / 2) * d.δs - 1
      = (d.Ns : ℝ) * d.δs - d.δs / 2 - 1 := by ring
    _ = 1 - d.δs / 2 := by rw [d.Ns_mul_δs]; ring

theorem detPixel_eq_Ico (d : Discretization) (p : Fin d.Ns) :
    d.detPixel p = Ico ((p : ℝ) * d.δs - 1) (((p : ℝ) + 1) * d.δs - 1) := by
  rw [detPixel_def d, detCenter_def d]; congr 1 <;> ring

theorem detCenter_mem_detPixel (d : Discretization) (p : Fin d.Ns) :
    d.detCenter p ∈ d.detPixel p := by
  rw [detPixel_def, mem_Ico]; exact ⟨by linarith [d.δs_pos], by linarith [d.δs_pos]⟩

theorem measurableSet_detPixel (d : Discretization) (p : Fin d.Ns) :
    MeasurableSet (d.detPixel p) :=
  detPixel_def d p ▸ measurableSet_Ico

theorem detPixel_pairwiseDisjoint (d : Discretization) :
    Pairwise (Function.onFun Disjoint d.detPixel) := by
  intro p₁ p₂ hne
  rw [Function.onFun, detPixel_eq_Ico, detPixel_eq_Ico]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : ((p₁ : ℝ) + 1) ≤ (p₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    exact ico_disjoint_ico_of_le
      (by linarith [mul_le_mul_of_nonneg_right hle d.δs_pos.le])
  · have hle : ((p₂ : ℝ) + 1) ≤ (p₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    exact (ico_disjoint_ico_of_le
      (by linarith [mul_le_mul_of_nonneg_right hle d.δs_pos.le])).symm

theorem iUnion_detPixel (d : Discretization) :
    ⋃ p : Fin d.Ns, d.detPixel p = Ico (-1 : ℝ) 1 := by
  let g : ℕ → ℝ := fun k ↦ (k : ℝ) * d.δs - 1
  have hg_mono : StrictMonoOn g (Iic d.Ns) := fun a _ b _ hab ↦
    sub_lt_sub_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) d.δs_pos) 1
  have hunion : (⋃ p : Fin d.Ns, d.detPixel p) =
      ⋃ k ∈ Finset.range d.Ns, Ico (g k) (g (k + 1)) := by
    ext s; simp only [mem_iUnion, Finset.mem_range, exists_prop]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, p.2, by simpa [g, detPixel_eq_Ico] using hp⟩,
      fun ⟨k, hk, hs⟩ ↦ ⟨⟨k, hk⟩, by simpa [g, detPixel_eq_Ico] using hs⟩⟩
  rw [hunion, biUnion_range_Ico_eq hg_mono d.hNs]
  simp only [g, Nat.cast_zero, zero_mul, zero_sub, d.Ns_mul_δs]; norm_num

theorem abs_sub_detCenter_le_of_mem_detPixel {d : Discretization} {p : Fin d.Ns}
    {s : ℝ} (hs : s ∈ d.detPixel p) :
    |s - d.detCenter p| ≤ d.δs / 2 := by
  rw [detPixel_def, mem_Ico] at hs; exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem sinoMeasure_prod_anglePixel_detPixel (d : Discretization)
    (q : Fin d.Nphi) (p : Fin d.Ns) :
    sinoMeasure (d.anglePixel q ×ˢ d.detPixel p) =
      ENNReal.ofReal (d.angleWidth q * d.δs) := by
  have hdet_sub : d.detPixel p ⊆ Ico (-1 : ℝ) 1 := d.iUnion_detPixel ▸ subset_iUnion _ p
  have hae : (d.detPixel p ∩ Ioo (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume] d.detPixel p := by
    rw [ae_eq_set]
    refine ⟨by rw [Set.sdiff_eq_empty.mpr Set.inter_subset_left, measure_empty],
      measure_mono_null (t := {(-1 : ℝ)}) (fun x ⟨hx1, hx2⟩ ↦ ?_) Real.volume_singleton⟩
    have hx_ico := hdet_sub hx1
    rw [mem_singleton_iff]
    by_contra hne
    exact hx2 ⟨hx1, lt_of_le_of_ne hx_ico.1 (Ne.symm hne), hx_ico.2⟩
  rw [sinoMeasure_def, Measure.restrict_apply
    ((d.measurableSet_anglePixel q).prod (d.measurableSet_detPixel p)),
    sinoDomain_def, Set.prod_inter_prod, Set.inter_eq_left.mpr (d.anglePixel_subset_Ico q),
    Measure.volume_eq_prod, Measure.prod_prod, d.volume_anglePixel q,
    measure_congr hae, detPixel_def, Real.volume_Ico]
  have hlen : (d.detCenter p + d.δs / 2) - (d.detCenter p - d.δs / 2) = d.δs := by ring
  rw [hlen, ← ENNReal.ofReal_mul (d.angleWidth_pos q).le]

theorem sinoDomain_subset_iUnion_prod (d : Discretization) :
    sinoDomain ⊆ ⋃ q : Fin d.Nphi, ⋃ p : Fin d.Ns, d.anglePixel q ×ˢ d.detPixel p := by
  rintro ⟨θ, s⟩ hps
  rw [mem_sinoDomain_iff] at hps
  have hθ : θ ∈ ⋃ q : Fin d.Nphi, d.anglePixel q := d.iUnion_anglePixel.symm ▸ hps.1
  have hs : s ∈ ⋃ p : Fin d.Ns, d.detPixel p :=
    d.iUnion_detPixel.symm ▸ Ioo_subset_Ico_self hps.2
  obtain ⟨q, hq⟩ := mem_iUnion.mp hθ
  obtain ⟨p, hp⟩ := mem_iUnion.mp hs
  exact mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨p, ⟨hq, hp⟩⟩⟩

theorem sinoMeasure_sum_integral_prod (d : Discretization)
    {g : ℝ × ℝ → ℝ} (hg : Integrable g sinoMeasure) :
    ∑ q : Fin d.Nphi, ∑ p : Fin d.Ns,
      ∫ ps in d.anglePixel q ×ˢ d.detPixel p, g ps ∂sinoMeasure =
      ∫ ps, g ps ∂sinoMeasure := by
  have hdisj : Pairwise (Function.onFun Disjoint fun qp : Fin d.Nphi × Fin d.Ns ↦
      d.anglePixel qp.1 ×ˢ d.detPixel qp.2) := fun qp₁ qp₂ hne ↦ by
    by_cases hq : qp₁.1 = qp₂.1
    · exact (d.detPixel_pairwiseDisjoint fun hp ↦ hne (Prod.ext hq hp)).set_prod_right _ _
    · exact (d.anglePixel_pairwiseDisjoint hq).set_prod_left _ _
  have huniv : (⋃ qp : Fin d.Nphi × Fin d.Ns, d.anglePixel qp.1 ×ˢ d.detPixel qp.2) =ᵐ[sinoMeasure]
      univ := by
    rw [ae_eq_set]
    refine ⟨by simp, ?_⟩
    rw [sinoMeasure_def, Measure.restrict_apply' measurableSet_sinoDomain, ← le_zero_iff]
    have hemp : (univ \ ⋃ qp : Fin d.Nphi × Fin d.Ns,
        d.anglePixel qp.1 ×ˢ d.detPixel qp.2) ∩ sinoDomain = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro ps ⟨⟨_, hnot⟩, hsino⟩
      obtain ⟨q, p, hqp⟩ := by simpa only [mem_iUnion] using
        d.sinoDomain_subset_iUnion_prod hsino
      exact hnot (mem_iUnion.mpr ⟨(q, p), hqp⟩)
    rw [hemp, measure_empty]
  have hsum : ∑ qp : Fin d.Nphi × Fin d.Ns,
      ∫ ps in d.anglePixel qp.1 ×ˢ d.detPixel qp.2, g ps ∂sinoMeasure =
      ∫ ps, g ps ∂sinoMeasure := by
    rw [← setIntegral_univ, ← setIntegral_congr_set huniv,
      show (⋃ qp : Fin d.Nphi × Fin d.Ns, d.anglePixel qp.1 ×ˢ d.detPixel qp.2) =
        ⋃ qp ∈ (Finset.univ : Finset (Fin d.Nphi × Fin d.Ns)),
          d.anglePixel qp.1 ×ˢ d.detPixel qp.2 from by ext ps; simp]
    exact (integral_biUnion_finset Finset.univ
      (fun qp _ ↦ (d.measurableSet_anglePixel qp.1).prod (d.measurableSet_detPixel qp.2))
      (fun _ _ _ _ hij ↦ hdisj hij) (fun _ _ ↦ hg.integrableOn)).symm
  rw [← hsum, Fintype.sum_prod_type]

end Discretization

/-! ### Unimodal Riemann sum bounds and strong-operator convergence -/

private lemma even_antitone_le_of_abs_le {w : ℝ → ℝ}
    (heven : ∀ t, w (-t) = w t) (hanti : AntitoneOn w (Ici 0)) {a b : ℝ} (hab : |a| ≤ |b|) :
    w b ≤ w a := by
  have hw_abs : ∀ t : ℝ, w |t| = w t := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, heven]
  rw [← hw_abs a, ← hw_abs b]
  exact hanti (abs_nonneg a) (abs_nonneg b) hab

private lemma sum_detCenter_eq_range (d : Discretization) (w : ℝ → ℝ)
    (heven : ∀ t, w (-t) = w t) (t₀ : ℝ) :
    ∑ p : Fin d.Ns, d.δs * w (t₀ - d.detCenter p) =
      ∑ k ∈ Finset.range d.Ns, d.δs * w (((k : ℝ) + 1 / 2) * d.δs - 1 - t₀) := by
  have hrew : ∀ p : Fin d.Ns, d.δs * w (t₀ - d.detCenter p) =
      d.δs * w (((p.1 : ℝ) + 1 / 2) * d.δs - 1 - t₀) := fun p ↦ by
    rw [← heven (t₀ - d.detCenter p), neg_sub, Discretization.detCenter_def]
  simp_rw [hrew]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ d.δs * w (((k : ℝ) + 1 / 2) * d.δs - 1 - t₀)) d.Ns

private lemma integral_le_const_mul_right {w : ℝ → ℝ}
    (heven : ∀ t, w (-t) = w t) (hanti : AntitoneOn w (Ici 0))
    (hint : Integrable w volume) {x y : ℝ} (hxy : x ≤ y) (hy0 : y ≤ 0) :
    ∫ u in x..y, w u ≤ (y - x) * w y := by
  have hmono : ∀ u ∈ Icc x y, w u ≤ w y := fun u hu ↦ even_antitone_le_of_abs_le heven hanti
    (by rw [abs_of_nonpos hy0, abs_of_nonpos (le_trans hu.2 hy0)]; linarith [hu.2])
  calc ∫ u in x..y, w u
      ≤ ∫ _ in x..y, w y :=
        intervalIntegral.integral_mono_on hxy hint.intervalIntegrable intervalIntegrable_const hmono
    _ = (y - x) * w y := by rw [intervalIntegral.integral_const, smul_eq_mul]

private lemma integral_le_const_mul_left {w : ℝ → ℝ}
    (heven : ∀ t, w (-t) = w t) (hanti : AntitoneOn w (Ici 0))
    (hint : Integrable w volume) {x y : ℝ} (hxy : x ≤ y) (hx0 : 0 ≤ x) :
    ∫ u in x..y, w u ≤ (y - x) * w x := by
  have hmono : ∀ u ∈ Icc x y, w u ≤ w x := fun u hu ↦ even_antitone_le_of_abs_le heven hanti
    (by rw [abs_of_nonneg hx0, abs_of_nonneg (le_trans hx0 hu.1)]; exact hu.1)
  calc ∫ u in x..y, w u
      ≤ ∫ _ in x..y, w x :=
        intervalIntegral.integral_mono_on hxy hint.intervalIntegrable intervalIntegrable_const hmono
    _ = (y - x) * w x := by rw [intervalIntegral.integral_const, smul_eq_mul]

private lemma const_mul_le_integral_right {w : ℝ → ℝ}
    (heven : ∀ t, w (-t) = w t) (hanti : AntitoneOn w (Ici 0))
    (hint : Integrable w volume) {x y : ℝ} (hxy : x ≤ y) (hy0 : y ≤ 0) :
    (y - x) * w x ≤ ∫ u in x..y, w u := by
  have hmono : ∀ u ∈ Icc x y, w x ≤ w u := fun u hu ↦ even_antitone_le_of_abs_le heven hanti
    (by rw [abs_of_nonpos (le_trans hu.2 hy0), abs_of_nonpos (le_trans hxy hy0)]; linarith [hu.1])
  calc (y - x) * w x
      = ∫ _ in x..y, w x := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ ∫ u in x..y, w u :=
        intervalIntegral.integral_mono_on hxy intervalIntegrable_const hint.intervalIntegrable hmono

private lemma const_mul_le_integral_left {w : ℝ → ℝ}
    (heven : ∀ t, w (-t) = w t) (hanti : AntitoneOn w (Ici 0))
    (hint : Integrable w volume) {x y : ℝ} (hxy : x ≤ y) (hx0 : 0 ≤ x) :
    (y - x) * w y ≤ ∫ u in x..y, w u := by
  have hmono : ∀ u ∈ Icc x y, w y ≤ w u := fun u hu ↦ even_antitone_le_of_abs_le heven hanti
    (by rw [abs_of_nonneg (le_trans hx0 hu.1), abs_of_nonneg (le_trans hx0 hxy)]; exact hu.2)
  calc (y - x) * w y
      = ∫ _ in x..y, w y := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ ∫ u in x..y, w u :=
        intervalIntegral.integral_mono_on hxy intervalIntegrable_const hint.intervalIntegrable hmono

theorem unimodal_riemann_sum_le {w : ℝ → ℝ} {M : ℝ}
    (heven : ∀ t, w (-t) = w t) (hnonneg : ∀ t, 0 ≤ w t)
    (hanti : AntitoneOn w (Ici 0)) (hbdd : ∀ t, w t ≤ M)
    (hint : Integrable w volume) (hone : ∫ t, w t = 1)
    (d : Discretization) (t₀ : ℝ) :
    ∑ p : Fin d.Ns, d.δs * w (t₀ - d.detCenter p) ≤ 1 + d.δs * M := by
  set δ := d.δs
  have hδ : 0 < δ := d.δs_pos
  have hM : 0 ≤ M := le_trans (hnonneg 0) (hbdd 0)
  let v : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1 / 2) * δ - 1 - t₀
  let vp : ℕ → ℝ := fun k ↦ ((k : ℝ) - 1 / 2) * δ - 1 - t₀
  have hv_succ : ∀ k : ℕ, v (k + 1) = v k + δ := fun k ↦ by
    simp only [v, Nat.cast_add, Nat.cast_one]; ring
  have hvp_succ : ∀ k : ℕ, vp (k + 1) = v k := fun k ↦ by
    simp only [v, vp, Nat.cast_add, Nat.cast_one]; ring
  have hvp_eq : ∀ k : ℕ, vp k = v k - δ := fun k ↦ by simp only [v, vp]; ring
  have hmin_add : ∀ y : ℝ, min y 0 + max y 0 = y := fun y ↦ by simp [min_add_max]
  let a : ℕ → ℝ := fun k ↦ min (v (k + 1)) 0 - min (v k) 0
  let b : ℕ → ℝ := fun k ↦ max (vp (k + 1)) 0 - max (vp k) 0
  let rem : ℕ → ℝ := fun k ↦ δ - a k - b k
  have ha_int : ∀ k : ℕ, a k * w (v k) ≤ ∫ u in (min (v k) 0)..(min (v (k + 1)) 0), w u := by
    intro k
    rcases le_or_gt (v k) 0 with hvk | hvk
    · calc a k * w (v k)
          = (min (v (k + 1)) 0 - v k) * w (v k) := by simp [a, min_eq_left hvk]
        _ ≤ ∫ u in (v k)..(min (v (k + 1)) 0), w u :=
            const_mul_le_integral_right heven hanti hint
              (le_min (by linarith [hv_succ k]) hvk) (min_le_right _ _)
        _ = ∫ u in (min (v k) 0)..(min (v (k + 1)) 0), w u := by rw [min_eq_left hvk]
    · have hvk1 : 0 < v (k + 1) := by linarith [hv_succ k]
      simp [a, min_eq_right hvk.le, min_eq_right hvk1.le]
  have hb_int : ∀ k : ℕ, b k * w (v k) ≤ ∫ u in (max (vp k) 0)..(max (vp (k + 1)) 0), w u := by
    intro k
    rcases le_or_gt 0 (v k) with hvk | hvk
    · calc b k * w (v k)
          = (v k - max (vp k) 0) * w (v k) := by simp [b, hvp_succ k, max_eq_left hvk]
        _ ≤ ∫ u in (max (vp k) 0)..(v k), w u :=
            const_mul_le_integral_left heven hanti hint
              (max_le (by rw [hvp_eq k]; linarith) hvk) (le_max_right _ _)
        _ = ∫ u in (max (vp k) 0)..(max (vp (k + 1)) 0), w u := by
            rw [hvp_succ k, max_eq_left hvk]
    · have hvpk : vp k ≤ 0 := by rw [hvp_eq k]; linarith
      have hvpk1 : vp (k + 1) ≤ 0 := by rw [hvp_succ k]; exact hvk.le
      simp [b, max_eq_right hvpk, max_eq_right hvpk1]
  have hrem_nonneg : ∀ k : ℕ, 0 ≤ rem k := by
    intro k
    have hrem_eq : rem k = (max (v (k + 1)) 0 - max (v k) 0) -
        (max (v k) 0 - max (vp k) 0) := by
      simp only [rem, a, b, hvp_succ k]
      linarith [hmin_add (v (k + 1)), hmin_add (v k), hv_succ k]
    rw [hrem_eq]
    rcases le_or_gt (v k) 0 with hvk | hvk
    · rw [max_eq_right hvk, max_eq_right (by rw [hvp_eq k]; linarith : vp k ≤ 0)]
      linarith [le_max_right (v (k + 1)) 0]
    · rw [max_eq_left hvk.le, max_eq_left (by rw [hv_succ k]; linarith : 0 ≤ v (k + 1))]
      linarith [hv_succ k, (by rw [hvp_eq k]; exact le_max_left _ _ : v k - δ ≤ max (vp k) 0)]
  have hsum_a : ∑ k ∈ Finset.range d.Ns, a k * w (v k) ≤ ∫ u in Iic 0, w u :=
    calc ∑ k ∈ Finset.range d.Ns, a k * w (v k)
        ≤ ∑ k ∈ Finset.range d.Ns, ∫ u in (min (v k) 0)..(min (v (k + 1)) 0), w u :=
          Finset.sum_le_sum fun k _ ↦ ha_int k
      _ = ∫ u in (min (v 0) 0)..(min (v d.Ns) 0), w u :=
          intervalIntegral.sum_integral_adjacent_intervals fun _ _ ↦ hint.intervalIntegrable
      _ = ∫ u in Ioc (min (v 0) 0) (min (v d.Ns) 0), w u := by
          rw [intervalIntegral.integral_of_le (min_le_min_right 0 (by
            have : (0 : ℝ) ≤ (d.Ns : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
            simp only [v, Nat.cast_zero, zero_add]; linarith))]
      _ ≤ ∫ u in Iic 0, w u :=
          setIntegral_mono_set hint.integrableOn (ae_of_all _ fun u ↦ hnonneg u)
            (Eventually.of_forall fun _ hu ↦ le_trans hu.2 (min_le_right _ _))
  have hsum_b : ∑ k ∈ Finset.range d.Ns, b k * w (v k) ≤ ∫ u in Ici 0, w u :=
    calc ∑ k ∈ Finset.range d.Ns, b k * w (v k)
        ≤ ∑ k ∈ Finset.range d.Ns, ∫ u in (max (vp k) 0)..(max (vp (k + 1)) 0), w u :=
          Finset.sum_le_sum fun k _ ↦ hb_int k
      _ = ∫ u in (max (vp 0) 0)..(max (vp d.Ns) 0), w u :=
          intervalIntegral.sum_integral_adjacent_intervals fun _ _ ↦ hint.intervalIntegrable
      _ = ∫ u in Ioc (max (vp 0) 0) (max (vp d.Ns) 0), w u := by
          rw [intervalIntegral.integral_of_le (max_le_max_right 0 (by
            have : (0 : ℝ) ≤ (d.Ns : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
            simp only [vp, Nat.cast_zero, zero_sub]; linarith))]
      _ ≤ ∫ u in Ici 0, w u :=
          setIntegral_mono_set hint.integrableOn (ae_of_all _ fun u ↦ hnonneg u)
            (Eventually.of_forall fun _ hu ↦ le_trans (le_max_right _ _) hu.1.le)
  have hsum_rem : ∑ k ∈ Finset.range d.Ns, rem k * w (v k) ≤ δ * M := by
    have htele : ∑ k ∈ Finset.range d.Ns, rem k ≤ δ := by
      have hterm : ∀ k ∈ Finset.range d.Ns, rem k = b (k + 1) - b k := fun k _ ↦ by
        simp only [rem, a, b, hvp_succ k, hvp_succ (k + 1)]
        linarith [hmin_add (v (k + 1)), hmin_add (v k), hv_succ k]
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub]
      have hb0 : 0 ≤ b 0 := by
        simp only [b, hvp_succ 0, hvp_eq 0]; exact sub_nonneg.mpr (max_le_max_right 0 (by linarith))
      have hbN : b d.Ns ≤ δ := by
        simp only [b, hvp_succ d.Ns, hvp_eq d.Ns]
        rcases le_or_gt (v d.Ns) 0 with h1 | h1
        · rw [max_eq_right h1]; linarith [le_max_right (v d.Ns - δ) 0]
        · rw [max_eq_left h1.le]; linarith [le_max_left (v d.Ns - δ) 0]
      linarith
    calc ∑ k ∈ Finset.range d.Ns, rem k * w (v k)
        ≤ ∑ k ∈ Finset.range d.Ns, rem k * M :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hbdd (v k)) (hrem_nonneg k)
      _ = (∑ k ∈ Finset.range d.Ns, rem k) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ δ * M := mul_le_mul_of_nonneg_right htele hM
  have hint_split : (∫ u in Iic 0, w u) + (∫ u in Ici 0, w u) = 1 := by
    have h := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hint
    rw [compl_Iic, setIntegral_congr_set Ioi_ae_eq_Ici, hone] at h; exact h
  rw [sum_detCenter_eq_range d w heven t₀]
  have hdecomp : ∀ k ∈ Finset.range d.Ns,
      δ * w (v k) = a k * w (v k) + b k * w (v k) + rem k * w (v k) :=
    fun k _ ↦ by simp only [rem]; ring
  rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith

theorem abs_unimodal_riemann_sum_sub_one_le {w : ℝ → ℝ} {M R : ℝ}
    (heven : ∀ t, w (-t) = w t) (hnonneg : ∀ t, 0 ≤ w t)
    (hanti : AntitoneOn w (Ici 0)) (hbdd : ∀ t, w t ≤ M)
    (hint : Integrable w volume) (hone : ∫ t, w t = 1)
    (hR : 0 ≤ R) (hsupp : ∀ t, R < |t| → w t = 0)
    (d : Discretization) (t₀ : ℝ) (ht₀ : |t₀| + R + d.δs ≤ 1) :
    |∑ p : Fin d.Ns, d.δs * w (t₀ - d.detCenter p) - 1| ≤ d.δs * M := by
  rw [abs_sub_le_iff]
  refine ⟨by linarith [unimodal_riemann_sum_le heven hnonneg hanti hbdd hint hone d t₀], ?_⟩
  set δ := d.δs
  have hδ : 0 < δ := d.δs_pos
  have hM : 0 ≤ M := le_trans (hnonneg 0) (hbdd 0)
  let v : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1 / 2) * δ - 1 - t₀
  have hv_succ : ∀ k : ℕ, v (k + 1) = v k + δ := fun k ↦ by
    simp only [v, Nat.cast_add, Nat.cast_one]; ring
  have hv_mono : StrictMono v := by
    intro a b hab
    dsimp only [v]
    have hab' : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
    nlinarith
  let n : ℕ := d.Ns - 1
  have hn_succ : n + 1 = d.Ns := Nat.sub_add_cancel (Nat.succ_le_of_lt d.hNs)
  have hv0_lt : v 0 < -R := by
    simp only [v, Nat.cast_zero, zero_add]; linarith [neg_le_abs t₀]
  have hvn_ge : R ≤ v n := by
    have hcast : ((n : ℝ) + 1) * δ = 2 := by
      have : (n : ℝ) + 1 = (d.Ns : ℝ) := by exact_mod_cast hn_succ
      rw [this, d.Ns_mul_δs]
    simp only [v]; linarith [le_abs_self t₀]
  have h1_le_int : 1 ≤ ∫ u in (v 0)..(v n), w u := by
    have hsupp_eq : ∫ u in Icc (-R) R, w u = ∫ u, w u :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦
        hsupp u (not_le.mp fun habs ↦ hu (abs_le.mp habs))
    rw [← hone, ← hsupp_eq, intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set hint.integrableOn (ae_of_all _ fun u ↦ hnonneg u)
      (Eventually.of_forall fun u hu ↦ ⟨lt_of_lt_of_le hv0_lt hu.1, le_trans hu.2 hvn_ge⟩)
  let S₁ := (Finset.range n).filter (fun k ↦ v (k + 1) ≤ 0)
  let S₂ := (Finset.range n).filter (fun k ↦ 0 < v k)
  let S₃ := (Finset.range n).filter (fun k ↦ v k ≤ 0 ∧ 0 < v (k + 1))
  have hpart : (Finset.range n) = S₁ ∪ S₂ ∪ S₃ := by
    ext k; simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    rcases le_or_gt (v (k + 1)) 0 with h1 | h1 <;> rcases le_or_gt (v k) 0 with h2 | h2 <;> tauto
  have hdisj₁₂ : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun k hk1 hk2 ↦
    by linarith [(Finset.mem_filter.mp hk1).2, (Finset.mem_filter.mp hk2).2, hv_succ k]
  have hdisj₁₂₃ : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun k hk12 hk3 ↦ by
    rcases Finset.mem_union.mp hk12 with hk1 | hk2
    · linarith [(Finset.mem_filter.mp hk1).2, (Finset.mem_filter.mp hk3).2.2]
    · linarith [(Finset.mem_filter.mp hk2).2, (Finset.mem_filter.mp hk3).2.1]
  have hS₁ : ∑ k ∈ S₁, ∫ u in (v k)..(v (k + 1)), w u ≤
      ∑ j ∈ S₁.image (· + 1), δ * w (v j) := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ Nat.succ.inj hab)]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    calc ∫ u in (v k)..(v (k + 1)), w u
        ≤ (v (k + 1) - v k) * w (v (k + 1)) :=
          integral_le_const_mul_right heven hanti hint
            (by linarith [hv_succ k]) (Finset.mem_filter.mp hk).2
      _ = δ * w (v (k + 1)) := by rw [hv_succ k]; ring
  have hS₂ : ∑ k ∈ S₂, ∫ u in (v k)..(v (k + 1)), w u ≤ ∑ j ∈ S₂, δ * w (v j) :=
    Finset.sum_le_sum fun k hk ↦
      calc ∫ u in (v k)..(v (k + 1)), w u
          ≤ (v (k + 1) - v k) * w (v k) :=
            integral_le_const_mul_left heven hanti hint
              (by linarith [hv_succ k]) (Finset.mem_filter.mp hk).2.le
        _ = δ * w (v k) := by rw [hv_succ k]; ring
  have hS₁₂ : (∑ j ∈ S₁.image (· + 1), δ * w (v j)) + (∑ j ∈ S₂, δ * w (v j)) ≤
      ∑ j ∈ Finset.range d.Ns, δ * w (v j) := by
    have hdisj_img : Disjoint (S₁.image (· + 1)) S₂ := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      rcases Finset.mem_image.mp hj1 with ⟨k, hk, rfl⟩
      linarith [(Finset.mem_filter.mp hk).2, (Finset.mem_filter.mp hj2).2]
    rw [← Finset.sum_union hdisj_img (f := fun j ↦ δ * w (v j))]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ mul_nonneg hδ.le (hnonneg (v j)))
    intro j hj
    rw [Finset.mem_range, ← hn_succ]
    rcases Finset.mem_union.mp hj with hj1 | hj2
    · rcases Finset.mem_image.mp hj1 with ⟨k, hk, rfl⟩
      exact Nat.succ_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    · exact Nat.lt_succ_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hj2).1)
  have hS₃ : ∑ k ∈ S₃, ∫ u in (v k)..(v (k + 1)), w u ≤ δ * M := by
    have hcard : S₃.card ≤ 1 := by
      by_contra h
      obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp (not_le.mp h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hv_mono.monotone (Nat.succ_le_of_lt hlt),
          (Finset.mem_filter.mp hk₁).2.2, (Finset.mem_filter.mp hk₂).2.1]
      · linarith [hv_mono.monotone (Nat.succ_le_of_lt hgt),
          (Finset.mem_filter.mp hk₂).2.2, (Finset.mem_filter.mp hk₁).2.1]
    have hterm : ∀ k ∈ S₃, ∫ u in (v k)..(v (k + 1)), w u ≤ δ * M := fun k _ ↦
      calc ∫ u in (v k)..(v (k + 1)), w u
          ≤ ∫ _ in (v k)..(v (k + 1)), M :=
            intervalIntegral.integral_mono_on (by linarith [hv_succ k]) hint.intervalIntegrable
              intervalIntegrable_const (fun u _ ↦ hbdd u)
        _ = δ * M := by rw [intervalIntegral.integral_const, smul_eq_mul, hv_succ k]; ring
    calc ∑ k ∈ S₃, ∫ u in (v k)..(v (k + 1)), w u
        ≤ ∑ _ ∈ S₃, (δ * M) := Finset.sum_le_sum hterm
      _ = (S₃.card : ℝ) * (δ * M) := by simp
      _ ≤ 1 * (δ * M) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hδ.le hM)
      _ = δ * M := one_mul _
  have hint_sum : ∫ u in (v 0)..(v n), w u =
      (∑ k ∈ S₁, ∫ u in (v k)..(v (k + 1)), w u) +
      (∑ k ∈ S₂, ∫ u in (v k)..(v (k + 1)), w u) +
      (∑ k ∈ S₃, ∫ u in (v k)..(v (k + 1)), w u) := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals fun _ _ ↦ hint.intervalIntegrable,
      hpart, Finset.sum_union hdisj₁₂₃, Finset.sum_union hdisj₁₂]
  rw [sum_detCenter_eq_range d w heven t₀]
  linarith

theorem tendsto_norm_sub_of_uniform_bound_of_dense
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (Tseq : ℕ → E →L[ℝ] F) {M : ℝ}
    (hM : ∀ᶠ n in atTop, ‖Tseq n‖ ≤ M)
    {D : Set E} (hDense : Dense D)
    (hD : ∀ x ∈ D, Tendsto (fun n ↦ ‖T x - Tseq n x‖) atTop (𝓝 0)) :
    ∀ x : E, Tendsto (fun n ↦ ‖T x - Tseq n x‖) atTop (𝓝 0) := by
  intro x
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  have hM'_ev : ∀ᶠ n in atTop, ‖Tseq n‖ ≤ M' := hM.mono fun n hn ↦ le_trans hn (le_max_left M 0)
  let C : ℝ := ‖T‖ + M' + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨y, hyD, hxy⟩ := Metric.mem_closure_iff.mp (hDense x) (ε / (3 * C)) (by positivity)
  rw [dist_eq_norm] at hxy
  have hy_ev : ∀ᶠ n in atTop, ‖T y - Tseq n y‖ < ε / 3 := by
    refine (Metric.tendsto_nhds.mp (hD y hyD) (ε / 3) (by positivity)).mono fun n hn ↦ ?_
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn
  refine (hM'_ev.and hy_ev).mono fun n ⟨hnM, hny⟩ ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hdecomp : T x - Tseq n x = T (x - y) + (T y - Tseq n y) + Tseq n (y - x) := by
    rw [map_sub, map_sub]; abel
  have h1 : ‖T (x - y)‖ ≤ ‖T‖ * ‖x - y‖ := T.le_opNorm (x - y)
  have h2 : ‖Tseq n (y - x)‖ ≤ M' * ‖x - y‖ :=
    calc ‖Tseq n (y - x)‖
        ≤ ‖Tseq n‖ * ‖y - x‖ := (Tseq n).le_opNorm (y - x)
      _ = ‖Tseq n‖ * ‖x - y‖ := by rw [norm_sub_rev]
      _ ≤ M' * ‖x - y‖ := mul_le_mul_of_nonneg_right hnM (norm_nonneg _)
  have h3 : (‖T‖ + M') * ‖x - y‖ ≤ C * (ε / (3 * C)) :=
    calc (‖T‖ + M') * ‖x - y‖
        ≤ C * ‖x - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ C * (ε / (3 * C)) := mul_le_mul_of_nonneg_left hxy.le hC_pos.le
  have hC_cancel : C * (ε / (3 * C)) = ε / 3 := by field_simp [hC_pos.ne']
  calc ‖T x - Tseq n x‖
      = ‖T (x - y) + (T y - Tseq n y) + Tseq n (y - x)‖ := by rw [hdecomp]
    _ ≤ ‖T (x - y) + (T y - Tseq n y)‖ + ‖Tseq n (y - x)‖ := norm_add_le _ _
    _ ≤ ‖T (x - y)‖ + ‖T y - Tseq n y‖ + ‖Tseq n (y - x)‖ := by
          linarith [norm_add_le (T (x - y)) (T y - Tseq n y)]
    _ ≤ ‖T‖ * ‖x - y‖ + ‖T y - Tseq n y‖ + M' * ‖x - y‖ := by linarith
    _ = (‖T‖ + M') * ‖x - y‖ + ‖T y - Tseq n y‖ := by ring
    _ < ε / 3 + ε / 3 := by linarith
    _ < ε := by linarith

end Papers.arxiv_2501_11451
