module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kreider, Peter J. Thomas, Yao Li,
   "Artificial neural network solver for Fokker-Planck and Koopman eigenfunctions",
   arXiv:2508.20339 (v1), https://arxiv.org/abs/2508.20339. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2508_20339.Operators

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rectangular Computational Domains, Mesh Partition, and Formal $L^2$-Adjointness

Formalizes the compact rectangular computational domain, equal-dimension collocation box partition,
and formal $L^2$-adjointness of the Fokker–Planck forward operator $\mathcal{L}$ and backward
stochastic Koopman generator $\mathcal{L}^\dagger$ (`arXiv:2508.20339v1`,
`sub1.tex`, Section 2 lines 145–183 and Section 3.1 Step 1
lines 194–223) under standard Lean axioms:

1. **Rectangular domains and centered collocation cells** (`rectBox`, `gridCell`):
   compactness, Borel measurability, nonemptiness, interior characterization, and exact Lebesgue
   volumes (`volume_rectBox`, `volume_gridCell`, `volume_gridCell_const`).
2. **Equal-dimension mesh partition and sparse collocation storage** (`meshStep`, `meshCenter`,
   `meshBox`): cell containment (`meshCenter_mem_meshBox`, `meshBox_subset_rectBox`), full domain
   covering (`iUnion_meshBox_eq_rectBox`), pairwise interior disjointness and null-measure boundary
   overlap (`disjoint_interior_meshBox`, `volume_inter_meshBox_eq_zero`), uniform cell volume
   (`volume_meshBox`), and sparse bin-index cardinality bound (`card_collocation_le_pow`).
3. **Formal $L^2$-adjointness on rectangular boxes** (`integral_forwardOpC_mul_eq_of_contDiffOn`,
   `integral_forwardOpC_mul_eq`, `integral_forwardOp_mul_eq_of_contDiffOn`,
   `integral_forwardOp_mul_eq`): Fubini and integration-by-parts duality under vanishing boundary
   face conditions, together with a non-vacuous one-dimensional witness on $[0, \pi]$
   (`formal_adjoint_witness_finOne`) and a boundary-condition sharpness counterexample on $[0, 1]$
   (`formal_adjoint_boundary_sharpness_finOne`).

## Formalization Notes

None for the rectangular domain discretization or formal $L^2$-adjointness (`sub1.tex`,
lines 145–183 and 194–223).
-/

public section

namespace Papers.arxiv_2508_20339

open MeasureTheory Matrix Set Filter Topology
open scoped ContDiff Interval

section RectangularDomainsAndCells

/-- Compact rectangular computational domain $\prod_{i=0}^{n-1} [a_i, b_i]$ in
`EuclideanSpace ℝ (Fin n)`. -/
def rectBox {n : ℕ} (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, a i ≤ x i ∧ x i ≤ b i}

/-- Definitional expansion of `rectBox`. -/
lemma rectBox_def {n : ℕ} (a b : Fin n → ℝ) :
    rectBox a b = {x | ∀ i, a i ≤ x i ∧ x i ≤ b i} := by rfl

/-- Coordinatewise membership characterization for `rectBox`. -/
@[simp, grind =] theorem mem_rectBox_iff {n : ℕ} {a b : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ rectBox a b ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i := by rfl

private lemma preimage_ofLp_pi_Icc {n : ℕ} (a b : Fin n → ℝ) :
    (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
        (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) = rectBox a b := by
  ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, mem_rectBox_iff]

/-- Compactness of `rectBox a b` in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_rectBox {n : ℕ} (a b : Fin n → ℝ) : IsCompact (rectBox a b) := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  have hpre : rectBox a b = e ⁻¹' (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)) := by
    ext x; simp [e, mem_rectBox_iff, Pi.le_def, forall_and]
  rw [hpre, e.isCompact_preimage]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Borel measurability of `rectBox a b`. -/
theorem measurableSet_rectBox {n : ℕ} (a b : Fin n → ℝ) : MeasurableSet (rectBox a b) :=
  (isCompact_rectBox a b).isClosed.measurableSet

/-- `rectBox a b` is nonempty if and only if `a i ≤ b i` for every coordinate `i`. -/
theorem nonempty_rectBox {n : ℕ} {a b : Fin n → ℝ} :
    (rectBox a b).Nonempty ↔ ∀ i, a i ≤ b i := by
  refine ⟨fun ⟨x, hx⟩ i ↦ ?_, fun hab ↦ ⟨WithLp.toLp 2 a, mem_rectBox_iff.mpr fun i ↦
    ⟨le_rfl, hab i⟩⟩⟩
  rw [mem_rectBox_iff] at hx; exact (hx i).1.trans (hx i).2

/-- Intersection of two rectangular boxes is a rectangular box with `max` lower and `min` upper
bounds. -/
theorem inter_rectBox {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n → ℝ) :
    rectBox a₁ b₁ ∩ rectBox a₂ b₂ =
      rectBox (fun i ↦ max (a₁ i) (a₂ i)) (fun i ↦ min (b₁ i) (b₂ i)) := by
  ext x; simp only [Set.mem_inter_iff, mem_rectBox_iff, max_le_iff, le_min_iff]
  exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨⟨(h1 i).1, (h2 i).1⟩, ⟨(h1 i).2, (h2 i).2⟩⟩,
    fun h ↦ ⟨fun i ↦ ⟨(h i).1.1, (h i).2.1⟩, fun i ↦ ⟨(h i).1.2, (h i).2.2⟩⟩⟩

/-- Topological interior of `rectBox a b` equals the coordinatewise open box
$\{x : \forall i, a_i < x_i < b_i\}$. -/
theorem interior_rectBox {n : ℕ} (a b : Fin n → ℝ) :
    interior (rectBox a b) = {x | ∀ i, a i < x i ∧ x i < b i} := by
  apply Set.Subset.antisymm
  · intro x hx i
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hnorm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
    let y₁ : EuclideanSpace ℝ (Fin n) := x - (ε / 2) • EuclideanSpace.single i 1
    let y₂ : EuclideanSpace ℝ (Fin n) := x + (ε / 2) • EuclideanSpace.single i 1
    have hy₁ : y₁ ∈ rectBox a b := by
      apply hball; rw [Metric.mem_ball, dist_eq_norm]
      have hd : y₁ - x = -((ε / 2) • EuclideanSpace.single i (1 : ℝ)) := by dsimp [y₁]; abel
      rw [hd, norm_neg, norm_smul, hnorm, mul_one, Real.norm_of_nonneg (by linarith)]; linarith
    have hy₂ : y₂ ∈ rectBox a b := by
      apply hball; rw [Metric.mem_ball, dist_eq_norm]
      have hd : y₂ - x = (ε / 2) • EuclideanSpace.single i (1 : ℝ) := by dsimp [y₂]; abel
      rw [hd, norm_smul, hnorm, mul_one, Real.norm_of_nonneg (by linarith)]; linarith
    have h1 := ((mem_rectBox_iff.mp hy₁) i).1
    have h2 := ((mem_rectBox_iff.mp hy₂) i).2
    simp only [y₁, y₂, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, mul_one] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · refine interior_maximal (fun x hx ↦ mem_rectBox_iff.mpr fun i ↦ ⟨(hx i).1.le, (hx i).2.le⟩) ?_
    have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i, a i < x i ∧ x i < b i} =
        ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Set.Ioo (a i) (b i) := by
      ext x; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

/-- Exact Lebesgue volume of `rectBox a b` when `a i ≤ b i` for all `i`. -/
theorem volume_rectBox {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i) :
    volume (rectBox a b) = ENNReal.ofReal (∏ i : Fin n, (b i - a i)) := by
  rw [← preimage_ofLp_pi_Icc a b,
    (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  have hprod : (∏ i : Fin n, volume (Set.Icc (a i) (b i))) =
      ∏ i : Fin n, ENNReal.ofReal (b i - a i) :=
    Finset.prod_congr rfl fun _ _ ↦ Real.volume_Icc
  rw [hprod, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ sub_nonneg.mpr (hab i)]

/-- Centered collocation cell $\prod_{i=0}^{n-1} [\mathrm{center}_i - r_i / 2,
\mathrm{center}_i + r_i / 2]$ in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def gridCell {n : ℕ} (center : EuclideanSpace ℝ (Fin n)) (r : Fin n → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, center i - r i / 2 ≤ x i ∧ x i ≤ center i + r i / 2}

/-- Definitional expansion of `gridCell`. -/
lemma gridCell_def {n : ℕ} (center : EuclideanSpace ℝ (Fin n)) (r : Fin n → ℝ) :
    gridCell center r =
      {x : EuclideanSpace ℝ (Fin n) |
        ∀ i, center i - r i / 2 ≤ x i ∧ x i ≤ center i + r i / 2} := by rfl

/-- Coordinatewise membership characterization for `gridCell`. -/
@[simp, grind =] theorem mem_gridCell_iff {n : ℕ} {center x : EuclideanSpace ℝ (Fin n)}
    {r : Fin n → ℝ} :
    x ∈ gridCell center r ↔ ∀ i, center i - r i / 2 ≤ x i ∧ x i ≤ center i + r i / 2 := by rfl

/-- Expresses `gridCell center r` as a `rectBox`. -/
theorem gridCell_eq_rectBox {n : ℕ} (center : EuclideanSpace ℝ (Fin n)) (r : Fin n → ℝ) :
    gridCell center r =
      rectBox (fun i ↦ center i - r i / 2) (fun i ↦ center i + r i / 2) := by rfl

/-- Compactness of `gridCell center r`. -/
theorem isCompact_gridCell {n : ℕ} (center : EuclideanSpace ℝ (Fin n)) (r : Fin n → ℝ) :
    IsCompact (gridCell center r) :=
  gridCell_eq_rectBox center r ▸ isCompact_rectBox _ _

/-- Borel measurability of `gridCell center r`. -/
theorem measurableSet_gridCell {n : ℕ} (center : EuclideanSpace ℝ (Fin n)) (r : Fin n → ℝ) :
    MeasurableSet (gridCell center r) :=
  (isCompact_gridCell center r).isClosed.measurableSet

/-- A collocation cell `gridCell center r` with nonnegative side lengths contains `center`. -/
theorem center_mem_gridCell {n : ℕ} (center : EuclideanSpace ℝ (Fin n)) {r : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) : center ∈ gridCell center r := by
  rw [mem_gridCell_iff]; intro i; have hi := hr i; exact ⟨by linarith, by linarith⟩

/-- Exact Lebesgue volume of `gridCell center r` for nonnegative side lengths `r`. -/
theorem volume_gridCell {n : ℕ} (center : EuclideanSpace ℝ (Fin n)) {r : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) :
    volume (gridCell center r) = ENNReal.ofReal (∏ i : Fin n, r i) := by
  have hle : ∀ i, center i - r i / 2 ≤ center i + r i / 2 := fun i ↦ by linarith [hr i]
  rw [gridCell_eq_rectBox, volume_rectBox hle]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ by ring

/-- Exact Lebesgue volume of a hypercubic collocation cell of uniform side length `r ≥ 0`. -/
theorem volume_gridCell_const {n : ℕ} (center : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    volume (gridCell center (fun _ ↦ r)) = ENNReal.ofReal (r ^ n) := by
  rw [volume_gridCell center (fun _ ↦ hr)]; simp [Finset.prod_const]

end RectangularDomainsAndCells

section MeshPartitionAndCollocationBinning

/-- Coordinate mesh width $(b_i - a_i) / M$ when discretizing `rectBox a b` into `M` equal
subintervals per coordinate. -/
noncomputable def meshStep {n : ℕ} (a b : Fin n → ℝ) (M : ℕ) (i : Fin n) : ℝ :=
  (b i - a i) / (M : ℝ)

/-- Function-level definitional equation for `meshStep`. -/
lemma meshStep_def {n : ℕ} (a b : Fin n → ℝ) (M : ℕ) :
    meshStep a b M = fun i ↦ (b i - a i) / (M : ℝ) := by rfl

/-- Pointwise evaluation of `meshStep`. -/
@[simp, grind =] lemma meshStep_apply {n : ℕ} (a b : Fin n → ℝ) (M : ℕ) (i : Fin n) :
    meshStep a b M i = (b i - a i) / (M : ℝ) := by rfl

/-- Nonnegativity of `meshStep a b M i` when `a i ≤ b i`. -/
lemma meshStep_nonneg {n : ℕ} {a b : Fin n → ℝ} {M : ℕ} (hab : ∀ i, a i ≤ b i) (i : Fin n) :
    0 ≤ meshStep a b M i := by
  rw [meshStep_apply]; exact div_nonneg (sub_nonneg.mpr (hab i)) (Nat.cast_nonneg M)

/-- Center of the mesh cell indexed by `idx : Fin n → Fin M` in `rectBox a b`. -/
noncomputable def meshCenter {n : ℕ} (a b : Fin n → ℝ) (M : ℕ) (idx : Fin n → Fin M) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ a i + (((idx i : ℕ) : ℝ) + 1 / 2) * meshStep a b M i)

/-- Definitional expansion of `meshCenter`. -/
lemma meshCenter_def {n : ℕ} (a b : Fin n → ℝ) (M : ℕ) (idx : Fin n → Fin M) :
    meshCenter a b M idx =
      WithLp.toLp 2 (fun i ↦ a i + (((idx i : ℕ) : ℝ) + 1 / 2) * meshStep a b M i) := by rfl

/-- Coordinatewise evaluation of `meshCenter`. -/
@[simp, grind =] lemma meshCenter_apply {n : ℕ} (a b : Fin n → ℝ) (M : ℕ) (idx : Fin n → Fin M)
    (i : Fin n) :
    meshCenter a b M idx i = a i + (((idx i : ℕ) : ℝ) + 1 / 2) * meshStep a b M i := by rfl

/-- Equal-dimension collocation box indexed by `idx : Fin n → Fin M`, represented by its center
`meshCenter a b M idx` and coordinate side lengths `meshStep a b M`. -/
noncomputable def meshBox {n : ℕ} (a b : Fin n → ℝ) (M : ℕ) (idx : Fin n → Fin M) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  gridCell (meshCenter a b M idx) (meshStep a b M)

/-- Definitional expansion of `meshBox`. -/
lemma meshBox_def {n : ℕ} (a b : Fin n → ℝ) (M : ℕ) (idx : Fin n → Fin M) :
    meshBox a b M idx = gridCell (meshCenter a b M idx) (meshStep a b M) := by rfl

/-- Explicit rectangular-box representation of `meshBox a b M idx`. -/
theorem meshBox_eq_rectBox {n : ℕ} (a b : Fin n → ℝ) (M : ℕ) (idx : Fin n → Fin M) :
    meshBox a b M idx =
      rectBox (fun i ↦ a i + ((idx i : ℕ) : ℝ) * meshStep a b M i)
        (fun i ↦ a i + (((idx i : ℕ) : ℝ) + 1) * meshStep a b M i) := by
  ext x; simp only [meshBox_def, gridCell_eq_rectBox, mem_rectBox_iff, meshCenter_apply]
  refine forall_congr' fun i ↦ ?_
  have h1 : a i + (((idx i : ℕ) : ℝ) + 1 / 2) * meshStep a b M i - meshStep a b M i / 2 =
      a i + ((idx i : ℕ) : ℝ) * meshStep a b M i := by ring
  have h2 : a i + (((idx i : ℕ) : ℝ) + 1 / 2) * meshStep a b M i + meshStep a b M i / 2 =
      a i + (((idx i : ℕ) : ℝ) + 1) * meshStep a b M i := by ring
  rw [h1, h2]

/-- Coordinatewise membership characterization for `meshBox a b M idx`. -/
@[simp, grind =] theorem mem_meshBox_iff {n : ℕ} {a b : Fin n → ℝ} {M : ℕ}
    {idx : Fin n → Fin M} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ meshBox a b M idx ↔
      ∀ i, a i + ((idx i : ℕ) : ℝ) * meshStep a b M i ≤ x i ∧
        x i ≤ a i + (((idx i : ℕ) : ℝ) + 1) * meshStep a b M i := by
  rw [meshBox_eq_rectBox, mem_rectBox_iff]

/-- Every mesh box `meshBox a b M idx` contains its center `meshCenter a b M idx`. -/
theorem meshCenter_mem_meshBox {n : ℕ} {a b : Fin n → ℝ} {M : ℕ} (hab : ∀ i, a i ≤ b i)
    (idx : Fin n → Fin M) : meshCenter a b M idx ∈ meshBox a b M idx := by
  rw [meshBox_def]; exact center_mem_gridCell (meshCenter a b M idx) (meshStep_nonneg hab)

/-- Every mesh box `meshBox a b M idx` is contained in the computational domain `rectBox a b`. -/
theorem meshBox_subset_rectBox {n : ℕ} {a b : Fin n → ℝ} {M : ℕ} (hab : ∀ i, a i ≤ b i)
    (idx : Fin n → Fin M) : meshBox a b M idx ⊆ rectBox a b := by
  intro x hx; rw [mem_meshBox_iff] at hx; rw [mem_rectBox_iff]; intro i
  have hstep : 0 ≤ meshStep a b M i := meshStep_nonneg hab i
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Fin.pos (idx i))
  have hlow : a i ≤ x i := by
    linarith [(hx i).1, mul_nonneg (Nat.cast_nonneg (idx i : ℕ)) hstep]
  have hk : ((idx i : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (idx i).isLt
  have hmul : (((idx i : ℕ) : ℝ) + 1) * meshStep a b M i ≤ b i - a i :=
    (mul_le_mul_of_nonneg_right hk hstep).trans_eq
      (by rw [meshStep_apply, mul_div_cancel₀ _ hM_pos.ne'])
  exact ⟨hlow, by linarith [(hx i).2]⟩

/-- The `M ^ n` equal-dimension mesh boxes cover `rectBox a b` whenever `0 < M` and
`∀ i, a i ≤ b i`. -/
theorem iUnion_meshBox_eq_rectBox {n : ℕ} {a b : Fin n → ℝ} {M : ℕ} (hM : 0 < M)
    (hab : ∀ i, a i ≤ b i) :
    (⋃ idx : Fin n → Fin M, meshBox a b M idx) = rectBox a b := by
  apply Set.Subset.antisymm (Set.iUnion_subset fun idx ↦ meshBox_subset_rectBox hab idx)
  intro x hx; rw [mem_rectBox_iff] at hx
  let idx : Fin n → Fin M := fun i ↦
    ⟨min ⌊(x i - a i) / meshStep a b M i⌋₊ (M - 1),
      lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hM zero_lt_one)⟩
  refine Set.mem_iUnion.mpr ⟨idx, mem_meshBox_iff.mpr fun i ↦ ?_⟩
  rcases eq_or_lt_of_le (hab i) with heq | hlt
  · have hxi : x i = a i := le_antisymm ((hx i).2.trans_eq heq.symm) (hx i).1
    simp [heq, hxi]
  · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hs : 0 < meshStep a b M i := by
      rw [meshStep_apply]; exact div_pos (sub_pos.mpr hlt) hM_pos
    set t : ℝ := (x i - a i) / meshStep a b M i
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hx i).1) hs.le
    have htM : t ≤ (M : ℝ) := by
      dsimp [t]; rw [div_le_iff₀ hs, meshStep_apply, mul_div_cancel₀ _ hM_pos.ne']
      linarith [(hx i).2]
    have hkl : ((idx i : ℕ) : ℝ) ≤ t :=
      (Nat.cast_le.mpr (Nat.min_le_left _ _)).trans (Nat.floor_le ht0)
    have hku : t ≤ ((idx i : ℕ) : ℝ) + 1 := by
      rcases le_total ⌊t⌋₊ (M - 1) with hle | hge
      · rw [show (idx i : ℕ) = ⌊t⌋₊ from Nat.min_eq_left hle]; exact (Nat.lt_floor_add_one t).le
      · have hM1 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM
        rw [show (idx i : ℕ) = M - 1 from Nat.min_eq_right hge, hM1]; exact htM
    exact ⟨by linarith [(le_div_iff₀ hs).mp hkl], by linarith [(div_le_iff₀ hs).mp hku]⟩

private lemma meshBox_coord_sep {n : ℕ} {a b : Fin n → ℝ} {M : ℕ} (hab : ∀ i, a i ≤ b i)
    {idx₁ idx₂ : Fin n → Fin M} {i : Fin n} (hi : idx₁ i ≠ idx₂ i) :
    a i + (((idx₁ i : ℕ) : ℝ) + 1) * meshStep a b M i ≤
        a i + ((idx₂ i : ℕ) : ℝ) * meshStep a b M i ∨
      a i + (((idx₂ i : ℕ) : ℝ) + 1) * meshStep a b M i ≤
        a i + ((idx₁ i : ℕ) : ℝ) * meshStep a b M i := by
  have hstep : 0 ≤ meshStep a b M i := meshStep_nonneg hab i
  rcases lt_or_gt_of_ne (Fin.val_ne_iff.mpr hi) with hlt | hgt
  · left
    have hk : (((idx₁ i : ℕ) : ℝ) + 1) ≤ ((idx₂ i : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [mul_le_mul_of_nonneg_right hk hstep]
  · right
    have hk : (((idx₂ i : ℕ) : ℝ) + 1) ≤ ((idx₁ i : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [mul_le_mul_of_nonneg_right hk hstep]

/-- Distinct mesh cells have disjoint topological interiors whenever `∀ i, a i ≤ b i`. -/
theorem disjoint_interior_meshBox {n : ℕ} {a b : Fin n → ℝ} {M : ℕ} (hab : ∀ i, a i ≤ b i)
    {idx₁ idx₂ : Fin n → Fin M} (hne : idx₁ ≠ idx₂) :
    Disjoint (interior (meshBox a b M idx₁)) (interior (meshBox a b M idx₂)) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  rw [meshBox_eq_rectBox, interior_rectBox] at hx₁ hx₂
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  rcases meshBox_coord_sep hab hi with hsep | hsep <;>
    linarith [(hx₁ i).1, (hx₁ i).2, (hx₂ i).1, (hx₂ i).2]

/-- Distinct mesh cells intersect in a set of Lebesgue volume zero whenever `∀ i, a i ≤ b i`. -/
theorem volume_inter_meshBox_eq_zero {n : ℕ} {a b : Fin n → ℝ} {M : ℕ} (hab : ∀ i, a i ≤ b i)
    {idx₁ idx₂ : Fin n → Fin M} (hne : idx₁ ≠ idx₂) :
    volume (meshBox a b M idx₁ ∩ meshBox a b M idx₂) = 0 := by
  rw [meshBox_eq_rectBox, meshBox_eq_rectBox, inter_rectBox]
  set L : Fin n → ℝ := fun j ↦ max (a j + ((idx₁ j : ℕ) : ℝ) * meshStep a b M j)
    (a j + ((idx₂ j : ℕ) : ℝ) * meshStep a b M j)
  set U : Fin n → ℝ := fun j ↦ min (a j + (((idx₁ j : ℕ) : ℝ) + 1) * meshStep a b M j)
    (a j + (((idx₂ j : ℕ) : ℝ) + 1) * meshStep a b M j)
  by_cases hLU : ∀ j, L j ≤ U j
  · rw [volume_rectBox hLU]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hUiLi : U i ≤ L i := by
      rcases meshBox_coord_sep hab hi with hsep | hsep
      · exact (min_le_left _ _).trans (hsep.trans (le_max_right _ _))
      · exact (min_le_right _ _).trans (hsep.trans (le_max_left _ _))
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr (le_antisymm hUiLi (hLU i))),
      ENNReal.ofReal_zero]
  · rw [Set.not_nonempty_iff_eq_empty.mp (mt nonempty_rectBox.mp hLU), measure_empty]

/-- Every mesh box `meshBox a b M idx` has uniform Lebesgue volume
`ENNReal.ofReal ((∏ i, (b i - a i)) / (M : ℝ) ^ n)` when `∀ i, a i ≤ b i`. -/
theorem volume_meshBox {n : ℕ} {a b : Fin n → ℝ} {M : ℕ} (hab : ∀ i, a i ≤ b i)
    (idx : Fin n → Fin M) :
    volume (meshBox a b M idx) = ENNReal.ofReal ((∏ i : Fin n, (b i - a i)) / (M : ℝ) ^ n) := by
  rw [meshBox_def, volume_gridCell (meshCenter a b M idx) (meshStep_nonneg hab)]; congr 1
  simp only [meshStep_apply, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Sparse collocation storage bound: any collection of `N_x` distinct mesh-box indices
`idx : Fin N_x ↪ (Fin n → Fin M)` satisfies `N_x ≤ M ^ n`. -/
theorem card_collocation_le_pow {n M N_x : ℕ} (idx : Fin N_x ↪ (Fin n → Fin M)) :
    N_x ≤ M ^ n := by
  simpa [Fintype.card_pi, Fintype.card_fin] using Fintype.card_le_of_embedding idx

end MeshPartitionAndCollocationBinning

section FormalAdjointOnRectBox

private lemma integral_rectBox_coordDerivC_mul_eq_neg {k : ℕ} (i : Fin (k + 1))
    {a b : Fin (k + 1) → ℝ} (hab : ∀ l, a l ≤ b l) {U V : EuclideanSpace ℝ (Fin (k + 1)) → ℂ}
    (hU_diff : ∀ x ∈ rectBox a b, DifferentiableAt ℝ U x)
    (hV_diff : ∀ x ∈ rectBox a b, DifferentiableAt ℝ V x)
    (hU_cont : ContinuousOn U (rectBox a b)) (hV_cont : ContinuousOn V (rectBox a b))
    (hdU_cont : ContinuousOn (coordDerivC i U) (rectBox a b))
    (hdV_cont : ContinuousOn (coordDerivC i V) (rectBox a b))
    (hbc : ∀ x ∈ rectBox a b, x i = a i ∨ x i = b i → U x * V x = 0) :
    ∫ x in rectBox a b, coordDerivC i U x * V x =
      -∫ x in rectBox a b, U x * coordDerivC i V x := by
  let e₀ := MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)
  have he₀ : MeasurePreserving e₀ volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (k + 1))).symm
  let e₁ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i).symm
  have he₁ : MeasurePreserving e₁ (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i).symm
  let B' : Set (Fin k → ℝ) :=
    Set.univ.pi fun j ↦ Set.Icc (a (i.succAbove j)) (b (i.succAbove j))
  let S : Set (Fin (k + 1) → ℝ) := Set.univ.pi fun l ↦ Set.Icc (a l) (b l)
  have hpre₀ : e₀ ⁻¹' rectBox a b = S := by
    ext y; simp [e₀, S, mem_rectBox_iff, Pi.le_def, forall_and]
  have hpre₁ : e₁ ⁻¹' S = Set.Icc (a i) (b i) ×ˢ B' := by
    ext ⟨t, z⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, S, B', Set.mem_prod,
      Set.mem_Icc, e₁, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.forall_iff_succAbove i, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  let γ : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin (k + 1)) := fun z t ↦ e₀ (e₁ (t, z))
  have hγ_mem : ∀ z ∈ B', ∀ t ∈ Set.Icc (a i) (b i), γ z t ∈ rectBox a b := fun z hz t ht ↦ by
    change e₁ (t, z) ∈ e₀ ⁻¹' rectBox a b; rw [hpre₀, ← Set.mem_preimage, hpre₁]; exact ⟨ht, hz⟩
  have hγ_deriv : ∀ z t, HasDerivAt (γ z) (EuclideanSpace.single i 1) t := fun z t ↦ by
    have hline : γ z = fun s ↦ γ z 0 + s • EuclideanSpace.single i 1 := by
      ext s l
      simp only [γ, e₀, e₁, MeasurableEquiv.coe_toLp, MeasurableEquiv.piFinSuccAbove_symm_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      by_cases hl : l = i
      · subst hl; simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hl; simp [Fin.succAbove_ne]
    rw [hline]; simpa only [one_smul, id] using
      ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add (γ z 0)
  have hstep : ∀ (F : EuclideanSpace ℝ (Fin (k + 1)) → ℂ), ContinuousOn F (rectBox a b) →
      ∫ x in rectBox a b, F x = ∫ z in B', ∫ t in a i..b i, F (γ z t) := fun F hFc ↦ by
    have hInt0 : IntegrableOn F (rectBox a b) volume :=
      hFc.integrableOn_compact (isCompact_rectBox a b)
    have hIntS : IntegrableOn (fun y ↦ F (e₀ y)) S volume := by
      rw [← hpre₀]; exact (he₀.integrableOn_comp_preimage e₀.measurableEmbedding).mpr hInt0
    have hIntP : Integrable (fun p : ℝ × (Fin k → ℝ) ↦ F (γ p.2 p.1))
        ((volume.restrict (Set.Icc (a i) (b i))).prod (volume.restrict B')) := by
      rw [Measure.prod_restrict, ← IntegrableOn, ← hpre₁]
      exact (he₁.integrableOn_comp_preimage e₁.measurableEmbedding).mpr hIntS
    calc ∫ x in rectBox a b, F x = ∫ y in S, F (e₀ y) :=
          hpre₀ ▸ (he₀.setIntegral_preimage_emb e₀.measurableEmbedding F (rectBox a b)).symm
      _ = ∫ p in e₁ ⁻¹' S, F (γ p.2 p.1) ∂(volume.prod volume) :=
          (he₁.setIntegral_preimage_emb e₁.measurableEmbedding (fun y ↦ F (e₀ y)) S).symm
      _ = ∫ z in B', ∫ t in Set.Icc (a i) (b i), F (γ z t) := by
          rw [hpre₁, ← Measure.prod_restrict]; exact integral_prod_symm _ hIntP
      _ = ∫ z in B', ∫ t in a i..b i, F (γ z t) := by
          refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
            fun _ _ ↦ ?_
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hab i)]
  rw [hstep (fun x ↦ coordDerivC i U x * V x) (hdU_cont.mul hV_cont),
    hstep (fun x ↦ U x * coordDerivC i V x) (hU_cont.mul hdV_cont), ← integral_neg]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun z hz ↦ ?_
  have hγ_cont : Continuous (γ z) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hγ_deriv z t).continuousAt
  have hmaps : MapsTo (γ z) [[a i, b i]] (rectBox a b) := fun t ht ↦ by
    rw [Set.uIcc_of_le (hab i)] at ht; exact hγ_mem z hz t ht
  have hdU_line : ∀ t ∈ [[a i, b i]],
      HasDerivAt (fun s ↦ U (γ z s)) (coordDerivC i U (γ z t)) t := fun t ht ↦ by
    have hdu := hU_diff (γ z t) (hmaps ht)
    rw [coordDerivC_eq_fderiv i hdu]; exact hdu.hasFDerivAt.comp_hasDerivAt t (hγ_deriv z t)
  have hdV_line : ∀ t ∈ [[a i, b i]],
      HasDerivAt (fun s ↦ V (γ z s)) (coordDerivC i V (γ z t)) t := fun t ht ↦ by
    have hdv := hV_diff (γ z t) (hmaps ht)
    rw [coordDerivC_eq_fderiv i hdv]; exact hdv.hasFDerivAt.comp_hasDerivAt t (hγ_deriv z t)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hdU_line hdV_line
    (hdU_cont.comp hγ_cont.continuousOn hmaps).intervalIntegrable
    (hdV_cont.comp hγ_cont.continuousOn hmaps).intervalIntegrable
  have hb_zero : U (γ z (b i)) * V (γ z (b i)) = 0 :=
    hbc _ (hγ_mem z hz (b i) (Set.right_mem_Icc.mpr (hab i))) (Or.inr (by simp [γ, e₀, e₁]))
  have ha_zero : U (γ z (a i)) * V (γ z (a i)) = 0 :=
    hbc _ (hγ_mem z hz (a i) (Set.left_mem_Icc.mpr (hab i))) (Or.inl (by simp [γ, e₀, e₁]))
  rw [hb_zero, ha_zero, sub_self, zero_sub] at hibp; rw [hibp, neg_neg]

private lemma setIntegral_sum_add_half_doubleSum {n : ℕ}
    (B : Set (EuclideanSpace ℝ (Fin n))) (A : Fin n → EuclideanSpace ℝ (Fin n) → ℂ)
    (C : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℂ)
    (hA : ∀ i, IntegrableOn (A i) B volume) (hC : ∀ i j, IntegrableOn (C i j) B volume) :
    ∫ x in B, (∑ i, A i x) + (1 / 2 : ℂ) * ∑ i, ∑ j, C i j x =
      (∑ i, ∫ x in B, A i x) + (1 / 2 : ℂ) * ∑ i, ∑ j, ∫ x in B, C i j x := by
  have hi1 : Integrable (fun x ↦ ∑ i, A i x) (volume.restrict B) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hA i
  have hi2 : Integrable (fun x ↦ (1 / 2 : ℂ) * ∑ i, ∑ j, C i j x) (volume.restrict B) :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hC i j).const_mul _
  rw [integral_add hi1 hi2, integral_finsetSum Finset.univ fun i _ ↦ hA i, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hC i j]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hC i j

/-- Formal $L^2$-adjointness on `rectBox a b` for functions smooth on an open neighborhood
$\Omega \supseteq \mathrm{rectBox}\,a\,b$ under vanishing boundary face values. -/
theorem integral_forwardOpC_mul_eq_of_contDiffOn {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i) (hbox : rectBox a b ⊆ Ω)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p q : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ∀ i j, ContDiffOn ℝ 2 (fun y ↦ g y i j) Ω)
    (hp : ContDiffOn ℝ 2 p Ω) (hq : ContDiffOn ℝ 2 q Ω)
    (hbc : ∀ i, ∀ x ∈ rectBox a b, x i = a i ∨ x i = b i → p x = 0 ∧ q x = 0) :
    ∫ x in rectBox a b, forwardOpC f g p x * q x =
      ∫ x in rectBox a b, p x * backwardOpC f g q x := by
  cases n with
  | zero =>
    have hL : (fun x ↦ forwardOpC f g p x * q x) = 0 := funext fun _ ↦ by simp [forwardOpC_apply]
    have hR : (fun x ↦ p x * backwardOpC f g q x) = 0 := funext fun _ ↦ by simp [backwardOpC_apply]
    rw [hL, hR]
  | succ k =>
    have hbox_meas : MeasurableSet (rectBox a b) := measurableSet_rectBox a b
    have hbox_cmp : IsCompact (rectBox a b) := isCompact_rectBox a b
    have hp_c1 : ContDiffOn ℝ 1 p Ω := hp.of_le (by decide)
    have hq_c1 : ContDiffOn ℝ 1 q Ω := hq.of_le (by decide)
    have hfi_c1 : ∀ i, ContDiffOn ℝ 1 (fun y ↦ (f y i : ℂ)) Ω := fun i ↦
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hf)
    have hcov_c2 : ∀ i j, ContDiffOn ℝ 2 (fun y ↦ (diffusionCov g y i j : ℂ)) Ω := fun i j ↦
      Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_diffusionCov_entry hg i j)
    have hfp_c1 : ∀ i, ContDiffOn ℝ 1 (fun y ↦ (f y i : ℂ) * p y) Ω := fun i ↦ (hfi_c1 i).mul hp_c1
    have hap_c2 : ∀ i j, ContDiffOn ℝ 2 (fun y ↦ (diffusionCov g y i j : ℂ) * p y) Ω :=
      fun i j ↦ (hcov_c2 i j).mul hp
    have hdap_c1 : ∀ i j,
        ContDiffOn ℝ 1 (coordDerivC j (fun y ↦ (diffusionCov g y i j : ℂ) * p y)) Ω :=
      fun i j ↦ contDiffOn_coordDerivC (k := 1) j hΩ (hap_c2 i j)
    have hdq_c1 : ∀ i, ContDiffOn ℝ 1 (coordDerivC i q) Ω := fun i ↦
      contDiffOn_coordDerivC (k := 1) i hΩ hq
    have hdiff_on : ∀ {F : EuclideanSpace ℝ (Fin (k + 1)) → ℂ}, ContDiffOn ℝ 1 F Ω →
        ∀ x ∈ rectBox a b, DifferentiableAt ℝ F x := fun hF x hx ↦
      (hF.contDiffAt (hΩ.mem_nhds (hbox hx))).differentiableAt one_ne_zero
    have hcont_on : ∀ {F : EuclideanSpace ℝ (Fin (k + 1)) → ℂ}, ContDiffOn ℝ 1 F Ω →
        ContinuousOn F (rectBox a b) := fun hF ↦ (hF.mono hbox).continuousOn
    have hcd_cont : ∀ {F : EuclideanSpace ℝ (Fin (k + 1)) → ℂ}, ContDiffOn ℝ 1 F Ω →
        ∀ l, ContinuousOn (coordDerivC l F) (rectBox a b) := fun hF l ↦
      ((contDiffOn_coordDerivC (k := 0) l hΩ hF).mono hbox).continuousOn
    have h_drift : ∀ i,
        ∫ x in rectBox a b, -(coordDerivC i (fun y ↦ (f y i : ℂ) * p y) x * q x) =
          ∫ x in rectBox a b, p x * ((f x i : ℂ) * coordDerivC i q x) := fun i ↦ by
      have hibp := integral_rectBox_coordDerivC_mul_eq_neg i hab
        (hdiff_on (hfp_c1 i)) (hdiff_on hq_c1) (hcont_on (hfp_c1 i)) (hcont_on hq_c1)
        (hcd_cont (hfp_c1 i) i) (hcd_cont hq_c1 i) fun x hx hxface ↦ by
          simp [(hbc i x hx hxface).1, (hbc i x hx hxface).2]
      rw [integral_neg, hibp, neg_neg]; exact setIntegral_congr_fun hbox_meas fun _ _ ↦ by ring
    have h_diff : ∀ i j,
        ∫ x in rectBox a b,
            coordDerivC i (coordDerivC j (fun y ↦ (diffusionCov g y i j : ℂ) * p y)) x * q x =
          ∫ x in rectBox a b,
            p x * ((diffusionCov g x j i : ℂ) * coordDerivC j (coordDerivC i q) x) := fun i j ↦ by
      have h1 := integral_rectBox_coordDerivC_mul_eq_neg i hab
        (hdiff_on (hdap_c1 i j)) (hdiff_on hq_c1) (hcont_on (hdap_c1 i j)) (hcont_on hq_c1)
        (hcd_cont (hdap_c1 i j) i) (hcd_cont hq_c1 i) fun x hx hxface ↦ by
          simp [(hbc i x hx hxface).2]
      have h2 := integral_rectBox_coordDerivC_mul_eq_neg j hab
        (hdiff_on ((hap_c2 i j).of_le (by decide))) (hdiff_on (hdq_c1 i))
        (hcont_on ((hap_c2 i j).of_le (by decide))) (hcont_on (hdq_c1 i))
        (hcd_cont ((hap_c2 i j).of_le (by decide)) j) (hcd_cont (hdq_c1 i) j)
        fun x hx hxface ↦ by simp [(hbc j x hx hxface).1]
      rw [h1, h2, neg_neg]; refine setIntegral_congr_fun hbox_meas fun x _ ↦ ?_
      rw [(isSymm_diffusionCov g x).apply i j]; ring
    have hL_rew : ∀ x, forwardOpC f g p x * q x =
        (∑ i, -(coordDerivC i (fun y ↦ (f y i : ℂ) * p y) x * q x)) + (1 / 2 : ℂ) * ∑ i, ∑ j,
          coordDerivC i (coordDerivC j (fun y ↦ (diffusionCov g y i j : ℂ) * p y)) x * q x :=
      fun _ ↦ by simp only [forwardOpC_apply, add_mul, neg_mul, Finset.sum_mul, mul_assoc,
        Finset.sum_neg_distrib]
    have hR_rew : ∀ x, p x * backwardOpC f g q x =
        (∑ i, p x * ((f x i : ℂ) * coordDerivC i q x)) + (1 / 2 : ℂ) * ∑ i, ∑ j,
          p x * ((diffusionCov g x i j : ℂ) * coordDerivC i (coordDerivC j q) x) := fun x ↦ by
      simp only [backwardOpC_apply, mul_add, Finset.mul_sum, mul_left_comm (p x) (1 / 2 : ℂ)]
    have hsplitL := setIntegral_sum_add_half_doubleSum (rectBox a b)
      (fun i x ↦ -(coordDerivC i (fun y ↦ (f y i : ℂ) * p y) x * q x))
      (fun i j x ↦
        coordDerivC i (coordDerivC j (fun y ↦ (diffusionCov g y i j : ℂ) * p y)) x * q x)
      (fun i ↦ ((hcd_cont (hfp_c1 i) i).mul (hcont_on hq_c1)).neg.integrableOn_compact hbox_cmp)
      (fun i j ↦ ((hcd_cont (hdap_c1 i j) i).mul (hcont_on hq_c1)).integrableOn_compact hbox_cmp)
    have hsplitR := setIntegral_sum_add_half_doubleSum (rectBox a b)
      (fun i x ↦ p x * ((f x i : ℂ) * coordDerivC i q x))
      (fun i j x ↦ p x * ((diffusionCov g x i j : ℂ) * coordDerivC i (coordDerivC j q) x))
      (fun i ↦ ((hcont_on hp_c1).mul
        ((hcont_on (hfi_c1 i)).mul (hcd_cont hq_c1 i))).integrableOn_compact hbox_cmp)
      (fun i j ↦ ((hcont_on hp_c1).mul ((hcont_on ((hcov_c2 i j).of_le (by decide))).mul
        (hcd_cont (hdq_c1 j) i))).integrableOn_compact hbox_cmp)
    rw [setIntegral_congr_fun hbox_meas fun x _ ↦ hL_rew x,
      setIntegral_congr_fun hbox_meas fun x _ ↦ hR_rew x, hsplitL, hsplitR]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ h_drift i
    · congr 1; simp_rw [h_diff]; exact Finset.sum_comm

/-- Global-$C^2$ specialization of formal $L^2$-adjointness of `forwardOpC` and `backwardOpC` on
`rectBox a b`. -/
theorem integral_forwardOpC_mul_eq {n m : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p q : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ∀ i j, ContDiff ℝ 2 (fun y ↦ g y i j))
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q)
    (hbc : ∀ i, ∀ x ∈ rectBox a b, x i = a i ∨ x i = b i → p x = 0 ∧ q x = 0) :
    ∫ x in rectBox a b, forwardOpC f g p x * q x =
      ∫ x in rectBox a b, p x * backwardOpC f g q x :=
  integral_forwardOpC_mul_eq_of_contDiffOn isOpen_univ hab (subset_univ _)
    hf.contDiffOn (fun i j ↦ (hg i j).contDiffOn) hp.contDiffOn hq.contDiffOn hbc

/-- Real-valued formal $L^2$-adjointness of `forwardOp` and `backwardOp` on `rectBox a b` for
functions smooth on an open neighborhood $\Omega \supseteq \mathrm{rectBox}\,a\,b$. -/
theorem integral_forwardOp_mul_eq_of_contDiffOn {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i) (hbox : rectBox a b ⊆ Ω)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ∀ i j, ContDiffOn ℝ 2 (fun y ↦ g y i j) Ω)
    (hp : ContDiffOn ℝ 2 p Ω) (hq : ContDiffOn ℝ 2 q Ω)
    (hbc : ∀ i, ∀ x ∈ rectBox a b, x i = a i ∨ x i = b i → p x = 0 ∧ q x = 0) :
    ∫ x in rectBox a b, forwardOp f g p x * q x =
      ∫ x in rectBox a b, p x * backwardOp f g q x := by
  have hc := integral_forwardOpC_mul_eq_of_contDiffOn hΩ hab hbox hf hg
    (p := fun x ↦ (p x : ℂ)) (q := fun x ↦ (q x : ℂ))
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hp)
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hq)
    fun i x hx hface ↦ ⟨by simp [(hbc i x hx hface).1], by simp [(hbc i x hx hface).2]⟩
  have hL : ∫ x in rectBox a b, forwardOpC f g (fun y ↦ (p y : ℂ)) x * (q x : ℂ) =
      ((∫ x in rectBox a b, forwardOp f g p x * q x : ℝ) : ℂ) := by
    simp_rw [forwardOpC_ofReal, ← Complex.ofReal_mul]; exact integral_ofReal
  have hR : ∫ x in rectBox a b, (p x : ℂ) * backwardOpC f g (fun y ↦ (q y : ℂ)) x =
      ((∫ x in rectBox a b, p x * backwardOp f g q x : ℝ) : ℂ) := by
    simp_rw [backwardOpC_ofReal, ← Complex.ofReal_mul]; exact integral_ofReal
  rw [hL, hR] at hc; exact Complex.ofReal_injective hc

/-- Real-valued global-$C^2$ specialization of formal $L^2$-adjointness of `forwardOp` and
`backwardOp` on `rectBox a b`. -/
theorem integral_forwardOp_mul_eq {n m : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ∀ i j, ContDiff ℝ 2 (fun y ↦ g y i j))
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q)
    (hbc : ∀ i, ∀ x ∈ rectBox a b, x i = a i ∨ x i = b i → p x = 0 ∧ q x = 0) :
    ∫ x in rectBox a b, forwardOp f g p x * q x =
      ∫ x in rectBox a b, p x * backwardOp f g q x :=
  integral_forwardOp_mul_eq_of_contDiffOn isOpen_univ hab (subset_univ _)
    hf.contDiffOn (fun i j ↦ (hg i j).contDiffOn) hp.contDiffOn hq.contDiffOn hbc

private lemma coordDeriv_sin_sq (x : EuclideanSpace ℝ (Fin 1)) :
    coordDeriv 0 (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (y 0) ^ 2) x =
      2 * Real.sin (x 0) * Real.cos (x 0) := by
  have hφ : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2)
      (2 * Real.sin (x 0) * Real.cos (x 0)) (x 0) := by
    convert (Real.hasDerivAt_sin (x 0)).fun_pow 2 using 1; ring
  have hfd : HasFDerivAt ((fun t : ℝ ↦ Real.sin t ^ 2) ∘ (EuclideanSpace.proj (𝕜 := ℝ) 0))
      ((ContinuousLinearMap.toSpanSingleton ℝ (2 * Real.sin (x 0) * Real.cos (x 0))).comp
        (EuclideanSpace.proj (𝕜 := ℝ) 0)) x :=
    hφ.hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  rw [coordDeriv_apply]
  change (fderiv ℝ ((fun t : ℝ ↦ Real.sin t ^ 2) ∘ (EuclideanSpace.proj (𝕜 := ℝ) 0)) x)
      (EuclideanSpace.single 0 1) = _
  rw [hfd.fderiv]; simp

private lemma coordDeriv_two_sin_cos (x : EuclideanSpace ℝ (Fin 1)) :
    coordDeriv 0 (fun y : EuclideanSpace ℝ (Fin 1) ↦ 2 * Real.sin (y 0) * Real.cos (y 0)) x =
      2 * (Real.cos (x 0) ^ 2 - Real.sin (x 0) ^ 2) := by
  have hψ : HasDerivAt (fun t : ℝ ↦ 2 * Real.sin t * Real.cos t)
      (2 * (Real.cos (x 0) ^ 2 - Real.sin (x 0) ^ 2)) (x 0) := by
    convert ((Real.hasDerivAt_sin (x 0)).const_mul 2).mul (Real.hasDerivAt_cos (x 0)) using 1; ring
  have hfd : HasFDerivAt
      ((fun t : ℝ ↦ 2 * Real.sin t * Real.cos t) ∘ (EuclideanSpace.proj (𝕜 := ℝ) 0))
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (2 * (Real.cos (x 0) ^ 2 - Real.sin (x 0) ^ 2))).comp
        (EuclideanSpace.proj (𝕜 := ℝ) 0)) x :=
    hψ.hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  rw [coordDeriv_apply]
  change (fderiv ℝ ((fun t : ℝ ↦ 2 * Real.sin t * Real.cos t) ∘
      (EuclideanSpace.proj (𝕜 := ℝ) 0)) x) (EuclideanSpace.single 0 1) = _
  rw [hfd.fderiv]; simp

private lemma witness_integral_neg :
    ∫ x in rectBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ Real.pi), Real.sin (x 0) ^ 2 *
      backwardOp (fun _ ↦ EuclideanSpace.single 0 1) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun y ↦ Real.sin (y 0) ^ 2) x < 0 := by
  let a : Fin 1 → ℝ := fun _ ↦ 0; let b : Fin 1 → ℝ := fun _ ↦ Real.pi
  let e₀ := MeasurableEquiv.toLp 2 (Fin 1 → ℝ)
  have he₀ : MeasurePreserving e₀ volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm
  let e₁ := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have he₁ : MeasurePreserving e₁ volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
  have hpre : (e₀ ∘ e₁) ⁻¹' rectBox a b = Set.Icc 0 Real.pi := by
    ext t; simp [e₀, e₁, a, b, mem_rectBox_iff]
  have h2u : ∀ x : EuclideanSpace ℝ (Fin 1),
      coordDeriv 0 (coordDeriv 0 (fun y ↦ Real.sin (y 0) ^ 2)) x =
        2 * (Real.cos (x 0) ^ 2 - Real.sin (x 0) ^ 2) := fun x ↦ by
    rw [show coordDeriv 0 (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (y 0) ^ 2) =
      fun y ↦ 2 * Real.sin (y 0) * Real.cos (y 0) from funext coordDeriv_sin_sq]
    exact coordDeriv_two_sin_cos x
  have hbox_u : ∫ x in rectBox a b, Real.sin (x 0) ^ 2 *
        backwardOp (fun _ ↦ EuclideanSpace.single 0 1) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun y ↦ Real.sin (y 0) ^ 2) x =
      ∫ t in Set.Icc 0 Real.pi, Real.sin ((e₀ (e₁ t)) 0) ^ 2 *
        backwardOp (fun _ ↦ EuclideanSpace.single 0 1) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun y ↦ Real.sin (y 0) ^ 2) (e₀ (e₁ t)) := by
    rw [← hpre]; exact ((he₀.comp he₁).setIntegral_preimage_emb
      (e₀.measurableEmbedding.comp e₁.measurableEmbedding) _ (rectBox a b)).symm
  have hstep_real : ∫ x in rectBox a b, Real.sin (x 0) ^ 2 *
        backwardOp (fun _ ↦ EuclideanSpace.single 0 1) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun y ↦ Real.sin (y 0) ^ 2) x =
      ∫ t in (0 : ℝ)..Real.pi,
        Real.sin t ^ 2 * (2 * Real.sin t * Real.cos t + (Real.cos t ^ 2 - Real.sin t ^ 2)) := by
    rw [hbox_u, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hcov1 : diffusionCov (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (e₀ (e₁ t)) 0 0 = 1 := by
      simp [diffusionCov_apply, Matrix.mul_apply]
    simp only [backwardOp_apply, Fin.sum_univ_one, coordDeriv_sin_sq, h2u, hcov1,
      show (e₀ (e₁ t)) 0 = t from rfl, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte,
      one_mul]; ring
  have hcont_d : Continuous fun t : ℝ ↦ (2 * Real.sin t * Real.cos t) ^ 2 :=
    ((continuous_const.mul Real.continuous_sin).mul Real.continuous_cos).pow 2
  have hcont_1 : Continuous fun t : ℝ ↦ Real.sin t ^ 2 *
      (2 * Real.sin t * Real.cos t + (Real.cos t ^ 2 - Real.sin t ^ 2)) :=
    (Real.continuous_sin.pow 2).mul (((continuous_const.mul Real.continuous_sin).mul
      Real.continuous_cos).add ((Real.continuous_cos.pow 2).sub (Real.continuous_sin.pow 2)))
  have hcont_2 : Continuous fun t : ℝ ↦ (1 / 2 : ℝ) * (2 * Real.sin t * Real.cos t) ^ 2 :=
    continuous_const.mul hcont_d
  have hderiv_tot : ∀ t ∈ [[(0 : ℝ), Real.pi]],
      HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.sin s ^ 4 + Real.sin s ^ 3 * Real.cos s)
        (Real.sin t ^ 2 * (2 * Real.sin t * Real.cos t + (Real.cos t ^ 2 - Real.sin t ^ 2)) +
          (1 / 2 : ℝ) * (2 * Real.sin t * Real.cos t) ^ 2) t := fun t _ ↦
    ((((Real.hasDerivAt_sin t).fun_pow 4).const_mul (1 / 2 : ℝ)).add
      (((Real.hasDerivAt_sin t).fun_pow 3).mul (Real.hasDerivAt_cos t))).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_tot
    ((hcont_1.add hcont_2).intervalIntegrable 0 Real.pi)
  simp only [Real.sin_zero, Real.sin_pi] at hftc
  have hftc0 : ∫ y in (0 : ℝ)..Real.pi,
      (Real.sin y ^ 2 * (2 * Real.sin y * Real.cos y + (Real.cos y ^ 2 - Real.sin y ^ 2)) +
        (1 / 2 : ℝ) * (2 * Real.sin y * Real.cos y) ^ 2) = 0 := by rw [hftc]; norm_num
  have hadd := intervalIntegral.integral_add (hcont_1.intervalIntegrable (μ := volume) 0 Real.pi)
    (hcont_2.intervalIntegrable (μ := volume) 0 Real.pi)
  have hcmul : ∫ t in (0 : ℝ)..Real.pi, (1 / 2 : ℝ) * (2 * Real.sin t * Real.cos t) ^ 2 =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..Real.pi, (2 * Real.sin t * Real.cos t) ^ 2 :=
    intervalIntegral.integral_const_mul _ _
  have hpos : 0 < ∫ t in (0 : ℝ)..Real.pi, (2 * Real.sin t * Real.cos t) ^ 2 := by
    refine intervalIntegral.integral_pos Real.pi_pos hcont_d.continuousOn
      (fun t _ ↦ sq_nonneg _) ⟨Real.pi / 4, ⟨by linarith [Real.pi_pos],
        by linarith [Real.pi_pos]⟩, ?_⟩
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four,
      show (2 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)) = Real.sqrt 2 ^ 2 / 2 by ring,
      Real.sq_sqrt (by norm_num)]; norm_num
  rw [hstep_real]; linarith [hftc0, hadd, hcmul, hpos]

/-- Non-vacuous one-dimensional formal adjointness witness on `[0, Real.pi]` with unit drift,
unit diffusion, and $p(x) = q(x) = \sin^2(x_0)$: all smoothness and vanishing boundary hypotheses
hold simultaneously, and the shared bilinear pairing integral is strictly nonzero. -/
theorem formal_adjoint_witness_finOne :
    let a : Fin 1 → ℝ := fun _ ↦ 0; let b : Fin 1 → ℝ := fun _ ↦ Real.pi
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ EuclideanSpace.single 0 1
    let g : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let p : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦ ((Real.sin (x 0) ^ 2 : ℝ) : ℂ)
    IsSmoothItoSystem Set.univ f g ∧ ContDiff ℝ 2 p ∧
    (∀ x ∈ rectBox a b, x 0 = 0 ∨ x 0 = Real.pi → p x = 0 ∧ coordDerivC 0 p x = 0) ∧
    (∫ x in rectBox a b, forwardOpC f g p x * p x =
      ∫ x in rectBox a b, p x * backwardOpC f g p x) ∧
    (∫ x in rectBox a b, p x * backwardOpC f g p x ≠ 0) := by
  intro a b f g p
  have hito : IsSmoothItoSystem Set.univ f g := by
    rw [isSmoothItoSystem_iff]; exact ⟨contDiff_const.contDiffOn,
      fun _ _ ↦ contDiff_const.contDiffOn, fun x _ ↦ by simp [g, diffusionCov_apply]⟩
  have hp_c2 : ContDiff ℝ 2 p := Complex.ofRealCLM.contDiff.comp
    ((Real.contDiff_sin.comp (EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0).contDiff).pow 2)
  have hbc_p : ∀ x ∈ rectBox a b, x 0 = 0 ∨ x 0 = Real.pi →
      p x = 0 ∧ coordDerivC 0 p x = 0 := fun x _ hx ↦ by
    have hsin : Real.sin (x 0) = 0 := by rcases hx with h0 | hpi <;> simp [*]
    refine ⟨by dsimp [p]; rw [hsin]; norm_num, ?_⟩
    change coordDerivC 0 (fun y ↦ ((Real.sin (y 0) ^ 2 : ℝ) : ℂ)) x = 0
    rw [coordDerivC_ofReal, coordDeriv_sin_sq x, hsin]; simp
  have hadj : ∫ x in rectBox a b, forwardOpC f g p x * p x =
      ∫ x in rectBox a b, p x * backwardOpC f g p x :=
    integral_forwardOpC_mul_eq (fun _ ↦ Real.pi_pos.le) contDiff_const
      (fun _ _ ↦ contDiff_const) hp_c2 hp_c2 fun i x hx hface ↦ by
        fin_cases i; exact ⟨(hbc_p x hx hface).1, (hbc_p x hx hface).1⟩
  have hback_re : ∀ x : EuclideanSpace ℝ (Fin 1), p x * backwardOpC f g p x =
      ((Real.sin (x 0) ^ 2 * backwardOp f g (fun y ↦ Real.sin (y 0) ^ 2) x : ℝ) : ℂ) := fun x ↦ by
    rw [show backwardOpC f g p x = (backwardOp f g (fun y ↦ Real.sin (y 0) ^ 2) x : ℂ) from
      backwardOpC_ofReal f g (fun y ↦ Real.sin (y 0) ^ 2) x]; simp [p]
  have hne : ∫ x in rectBox a b, p x * backwardOpC f g p x ≠ 0 := by
    intro hz
    have hre_eq : (∫ x in rectBox a b, p x * backwardOpC f g p x).re =
        ∫ x in rectBox a b, Real.sin (x 0) ^ 2 * backwardOp f g (fun y ↦ Real.sin (y 0) ^ 2) x := by
      rw [show ∫ x in rectBox a b, p x * backwardOpC f g p x =
        ((∫ x in rectBox a b, Real.sin (x 0) ^ 2 *
          backwardOp f g (fun y ↦ Real.sin (y 0) ^ 2) x : ℝ) : ℂ) by
        simp_rw [hback_re]; exact integral_ofReal, Complex.ofReal_re]
    rw [hz, Complex.zero_re] at hre_eq; linarith [witness_integral_neg]
  exact ⟨hito, hp_c2, hbc_p, hadj, hne⟩

/-- Boundary-condition sharpness witness on `[0, 1]` (`Fin 1`): for constant unit drift, unit
diffusion, $p(x) = 1$, and $q(x) = x_0$, all smoothness and ellipticity hypotheses hold, yet
omitting the vanishing boundary condition breaks formal $L^2$-adjointness (`0 ≠ 1`). -/
theorem formal_adjoint_boundary_sharpness_finOne :
    let a : Fin 1 → ℝ := fun _ ↦ 0; let b : Fin 1 → ℝ := fun _ ↦ 1
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ EuclideanSpace.single 0 1
    let g : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let p : EuclideanSpace ℝ (Fin 1) → ℂ := fun _ ↦ 1
    let q : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦ (x 0 : ℂ)
    IsSmoothItoSystem Set.univ f g ∧ ContDiff ℝ 2 p ∧ ContDiff ℝ 2 q ∧
    (∫ x in rectBox a b, forwardOpC f g p x * q x = 0) ∧
    (∫ x in rectBox a b, p x * backwardOpC f g q x = 1) ∧
    (∫ x in rectBox a b, forwardOpC f g p x * q x ≠
      ∫ x in rectBox a b, p x * backwardOpC f g q x) := by
  intro a b f g p q
  have hito : IsSmoothItoSystem Set.univ f g := by
    rw [isSmoothItoSystem_iff]; exact ⟨contDiff_const.contDiffOn,
      fun _ _ ↦ contDiff_const.contDiffOn, fun x _ ↦ by simp [g, diffusionCov_apply]⟩
  have hcd_const : ∀ c : ℂ, coordDerivC (0 : Fin 1) (fun _ ↦ c) = fun _ ↦ 0 :=
    fun _ ↦ funext fun _ ↦ by simp [coordDerivC_apply, coordDeriv_apply]
  have hforw : ∀ x : EuclideanSpace ℝ (Fin 1), forwardOpC f g p x = 0 := fun x ↦ by
    have hcov1 : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (diffusionCov g y 0 0 : ℂ) * p y) =
        fun _ ↦ 1 := by ext y; simp [g, p, diffusionCov_apply, Matrix.mul_apply]
    have hdr1 : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (f y 0 : ℂ) * p y) = fun _ ↦ 1 := by
      ext y; simp [f, p, EuclideanSpace.single]
    rw [forwardOpC_apply]; simp only [Fin.sum_univ_one]
    rw [hdr1, hcov1, hcd_const, hcd_const]; simp
  have hcd_proj : coordDeriv (0 : Fin 1) (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) =
      fun _ ↦ 1 := by
    ext x; rw [coordDeriv_apply]
    change fderiv ℝ (EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0) x (EuclideanSpace.single 0 1) = 1
    rw [(EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0).fderiv]; simp
  have hback : ∀ x : EuclideanSpace ℝ (Fin 1), backwardOpC f g q x = 1 := fun x ↦ by
    have hcd_q : coordDerivC 0 q = fun _ ↦ 1 := by
      ext y; change coordDerivC 0 (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0 : ℂ)) y = 1
      rw [coordDerivC_ofReal, hcd_proj]; simp
    have hcov1 : diffusionCov g x 0 0 = 1 := by simp [g, diffusionCov_apply, Matrix.mul_apply]
    rw [backwardOpC_apply]; simp only [Fin.sum_univ_one]
    rw [hcd_q, hcd_const, hcov1]; simp [f, EuclideanSpace.single]
  have hIntL : ∫ x in rectBox a b, forwardOpC f g p x * q x = 0 := by
    simp_rw [hforw, zero_mul, integral_zero]
  have hvol : volume (rectBox a b) = 1 := by rw [volume_rectBox (fun _ ↦ zero_le_one)]; simp
  have hIntR : ∫ x in rectBox a b, p x * backwardOpC f g q x = 1 := by
    simp_rw [p, hback, one_mul]
    rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, hvol, ENNReal.toReal_one,
      one_smul]
  refine ⟨hito, contDiff_const,
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (ι := Fin 1) (𝕜 := ℝ) 0).contDiff,
    hIntL, hIntR, ?_⟩
  rw [hIntL, hIntR]; exact zero_ne_one

end FormalAdjointOnRectBox

end Papers.arxiv_2508_20339
