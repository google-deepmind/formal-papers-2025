module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swantje Mahncke, Malte Ott, Lars C.
   Reining, Thomas S. A. Wallis, "Ideal Observer for Segmentation of Dead Leaves Images",
   arXiv:2512.05539 (v3), https://arxiv.org/abs/2512.05539. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import PaperLib.Geometry.Euclidean.DiskUnionEuler
public import Papers.arxiv_2512_05539.DeadLeavesModel

/-!
# Areas of Possible Leaf Positions and Boundary Parametrization

Formalization of the position-region geometry from Section 3.1.2 (`prior.tex`) and the 2×2
checkerboard impossibility remark from Section 3.4 (`ideal_observer.tex`) of Mahncke, Ott,
Reining, and Wallis, *"Ideal Observer for Segmentation of Dead Leaves Images"*
(`arXiv:2512.05539v3`).

## Main declarations

* `discreteDisk`, `possiblePos`, `nonEmptyPos`: finite disk pixels `L_a(r, p)`, exact position
  region `p_{r, v} = {p | L_a(r, p) = v}`, and non-empty leaf region `\bar{p}_{r, ∅}` (matching
  `∃ x ∈ a` in `arXiv:2512.05539v3`; repaired from v1's `\forall x ∈ a`), realized on
  `EuclideanGeometry.diskUnion`.
* `possiblePos_eq_inter_sdiff`, `nonEmptyPos_eq_exists_dist_le`, `isCompact_nonEmptyPos`,
  `measurableSet_possiblePos`, `isBounded_possiblePos`, `possiblePos_subset_boundedSquare`,
  `nonEmptyPos_subset_boundedSquare`: topological, measure-theoretic, and bounded-square
  properties (Lemma 1).
* `checkerboardPixels`, `checkerboard_dist_sq_sum_eq`,
  `possiblePos_checkerboard_diag_main_eq_empty`, `possiblePos_checkerboard_diag_anti_eq_empty`:
  impossibility of 2×2 checkerboard pixel configurations under circular leaves.
* `frontier_possiblePos_subset`, `frontier_nonEmptyPos_subset`, `arcPoint`, `outwardNormalSign`,
  `arcNormal`, `arcPoint_normal_step_spec`, `arcPoint_nonEmptyPos_normal_step_spec`: boundary
  containment in the union of spheres, circular-arc parametrization, and rigorous outward unit
  normal verification (Lemma 2).

## Source correspondence

* Section 3.1.2 (`prior.tex`): Lemma 1 (`prior.tex:450-462`),
  Lemma 2 (`prior.tex:514-531`).
* Section 3.4 (`ideal_observer.tex`): 2×2 checkerboard zero-prior remark.

## Results

Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_05539

open MeasureTheory Metric Set
open scoped EuclideanGeometry

/-! ### Area of possible positions (`lem:area of possible positions`) -/

section AreaOfPossiblePositions

/-- The finite set of pixels `L_a(r, p) = {x ∈ a | dist p x ≤ r}` covered by a disk of radius
`r` centered at `p`. -/
noncomputable def discreteDisk (a : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact a.filter (fun x ↦ dist p x ≤ r)

/-- Definitional characterization of `discreteDisk`. -/
lemma discreteDisk_def (a : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ∀ x, x ∈ discreteDisk a r p ↔ x ∈ a ∧ dist p x ≤ r := by
  classical
  intro x
  simp [discreteDisk]

/-- Membership characterization for `discreteDisk`. -/
@[simp, grind =]
lemma mem_discreteDisk_iff {a : Finset (EuclideanSpace ℝ (Fin 2))} {r : ℝ}
    {p x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ discreteDisk a r p ↔ x ∈ a ∧ dist p x ≤ r :=
  discreteDisk_def a r p x

/-- Area of possible leaf positions `p_{r, v}` (Lemma 1): all
planar centers `p` within distance `r` of every pixel in `v` and strictly beyond distance `r`
from every pixel in `a \ v`. -/
def possiblePos (a v : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (∀ x ∈ v, dist p x ≤ r) ∧ (∀ x ∈ a \ v, r < dist p x)}

/-- Definitional unfolding of `possiblePos`. -/
lemma possiblePos_def (a v : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    possiblePos a v r = {p | (∀ x ∈ v, dist p x ≤ r) ∧ (∀ x ∈ a \ v, r < dist p x)} := by
  rfl

/-- Membership characterization for `possiblePos`. -/
@[simp, grind =]
lemma mem_possiblePos_iff {a v : Finset (EuclideanSpace ℝ (Fin 2))} {r : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ possiblePos a v r ↔ (∀ x ∈ v, dist p x ≤ r) ∧ (∀ x ∈ a \ v, r < dist p x) :=
  Iff.rfl

/-- Area of non-empty leaf positions `\bar{p}_{r, ∅}` (Lemma 1; matching `∃ x ∈ a` in
`arXiv:2512.05539v3`, repaired from v1's `\forall x ∈ a`), realized on
`EuclideanGeometry.diskUnion r a`. -/
noncomputable def nonEmptyPos (a : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanGeometry.diskUnion r a

/-- Definitional unfolding of `nonEmptyPos`. -/
lemma nonEmptyPos_def (a : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    nonEmptyPos a r = EuclideanGeometry.diskUnion r a := by
  rfl

/-- Membership characterization for `nonEmptyPos`. -/
@[simp, grind =]
lemma mem_nonEmptyPos_iff {a : Finset (EuclideanSpace ℝ (Fin 2))} {r : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ nonEmptyPos a r ↔ ∃ x ∈ a, dist p x ≤ r := by
  rw [nonEmptyPos_def, EuclideanGeometry.mem_diskUnion]

/-- For `v ⊆ a`, `possiblePos a v r` equals `{p | discreteDisk a r p = v}`. -/
theorem possiblePos_eq_discreteDisk_eq {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hva : v ⊆ a)
    (r : ℝ) :
    possiblePos a v r = {p | discreteDisk a r p = v} := by
  ext p
  rw [mem_possiblePos_iff, Set.mem_ofPred_eq, Finset.ext_iff]
  constructor
  · rintro ⟨hv, hav⟩ x
    rw [mem_discreteDisk_iff]
    constructor
    · rintro ⟨hxa, hdx⟩
      by_contra hxv
      exact absurd hdx (not_le.mpr (hav x (Finset.mem_sdiff.mpr ⟨hxa, hxv⟩)))
    · intro hxv
      exact ⟨hva hxv, hv x hxv⟩
  · intro heq
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · exact (mem_discreteDisk_iff.mp ((heq x).mpr hx)).2
    · rcases Finset.mem_sdiff.mp hx with ⟨hxa, hxv⟩
      by_contra hle
      push Not at hle
      exact hxv ((heq x).mp (mem_discreteDisk_iff.mpr ⟨hxa, hle⟩))

/-- `nonEmptyPos a r` equals the set of centers `p` covering at least one pixel of `a`. -/
theorem nonEmptyPos_eq_discreteDisk_nonempty (a : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    nonEmptyPos a r = {p | (discreteDisk a r p).Nonempty} := by
  ext p
  rw [mem_nonEmptyPos_iff, Set.mem_ofPred_eq, Finset.Nonempty]
  simp only [mem_discreteDisk_iff]

/-- Set-theoretic intersection-difference form of `possiblePos a v r`. -/
theorem possiblePos_eq_inter_sdiff (a v : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    possiblePos a v r =
      (⋂ x ∈ v, Metric.closedBall x r) \ (⋃ x ∈ a \ v, Metric.closedBall x r) := by
  ext p
  simp only [mem_possiblePos_iff, Set.mem_sdiff, Set.mem_iInter, Set.mem_iUnion,
    Metric.mem_closedBall, not_exists, not_le]

/-- Union-of-disks form of `nonEmptyPos a r`. -/
theorem nonEmptyPos_eq_biUnion_closedBall (a : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    nonEmptyPos a r = ⋃ x ∈ a, Metric.closedBall x r := by
  rw [nonEmptyPos_def, EuclideanGeometry.diskUnion_def]

/-- Norm-based characterization `{p | ∃ x ∈ a, ‖p - x‖ ≤ r}` of `nonEmptyPos a r`. -/
theorem nonEmptyPos_eq_exists_dist_le (a : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    nonEmptyPos a r = {p | ∃ x ∈ a, ‖p - x‖ ≤ r} := by
  ext p
  simp only [mem_nonEmptyPos_iff, Set.mem_ofPred_eq, dist_eq_norm]

/-- `possiblePos a ∅ r` is the complement of `nonEmptyPos a r`. -/
theorem possiblePos_empty_eq_compl_nonEmptyPos (a : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    possiblePos a ∅ r = (nonEmptyPos a r)ᶜ := by
  ext p
  simp only [mem_possiblePos_iff, Finset.notMem_empty, false_implies, implies_true,
    Finset.sdiff_empty, true_and, Set.mem_compl_iff, mem_nonEmptyPos_iff, not_exists, not_and,
    not_le]

/-- `nonEmptyPos a r` is closed in `ℝ²`. -/
lemma isClosed_nonEmptyPos (a : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    IsClosed (nonEmptyPos a r) := by
  rw [nonEmptyPos_def]
  exact EuclideanGeometry.isClosed_diskUnion r a

/-- `nonEmptyPos a r` is compact in `ℝ²`. -/
theorem isCompact_nonEmptyPos (a : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    IsCompact (nonEmptyPos a r) := by
  rw [nonEmptyPos_def]
  exact EuclideanGeometry.isCompact_diskUnion r a

/-- `nonEmptyPos a r` is Borel measurable. -/
lemma measurableSet_nonEmptyPos (a : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    MeasurableSet (nonEmptyPos a r) :=
  (isClosed_nonEmptyPos a r).measurableSet

/-- `possiblePos a v r` is Borel measurable. -/
theorem measurableSet_possiblePos (a v : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    MeasurableSet (possiblePos a v r) := by
  rw [possiblePos_eq_inter_sdiff]
  refine MeasurableSet.diff ?_ ?_
  · exact Finset.measurableSet_biInter v fun x _ ↦ Metric.isClosed_closedBall.measurableSet
  · exact Finset.measurableSet_biUnion (a \ v) fun x _ ↦ Metric.isClosed_closedBall.measurableSet

/-- For non-empty `v`, `possiblePos a v r` is bounded in `ℝ²`. -/
theorem isBounded_possiblePos {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hv : v.Nonempty) (r : ℝ) :
    Bornology.IsBounded (possiblePos a v r) := by
  rcases hv with ⟨x, hx⟩
  exact Metric.isBounded_closedBall.subset fun p hp ↦ (mem_possiblePos_iff.mp hp).1 x hx

/-- For non-empty `v ⊆ a`, `r ≤ rMax`, and `(a : Set _) ⊆ [0, s]^2`, `possiblePos a v r` is
contained in the padded sampling square `boundedSquare s rMax`. -/
theorem possiblePos_subset_boundedSquare {a v : Finset (EuclideanSpace ℝ (Fin 2))}
    {s rMax r : ℝ} (hv : v.Nonempty) (hva : v ⊆ a) (hr : r ≤ rMax)
    (ha : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {x | x 0 ∈ Set.Icc 0 s ∧ x 1 ∈ Set.Icc 0 s}) :
    possiblePos a v r ⊆ boundedSquare s rMax := by
  intro p hp
  rcases hv with ⟨x, hxv⟩
  have hxa : x ∈ (a : Set (EuclideanSpace ℝ (Fin 2))) := hva hxv
  have hsq : x 0 ∈ Set.Icc 0 s ∧ x 1 ∈ Set.Icc 0 s := ha hxa
  exact mem_boundedSquare_of_exists_dist_le hr
    ⟨x, hsq.1, hsq.2, (mem_possiblePos_iff.mp hp).1 x hxv⟩

/-- For `r ≤ rMax` and `(a : Set _) ⊆ [0, s]^2`, `nonEmptyPos a r` is contained in the padded
sampling square `boundedSquare s rMax`. -/
theorem nonEmptyPos_subset_boundedSquare {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {s rMax r : ℝ} (hr : r ≤ rMax)
    (ha : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {x | x 0 ∈ Set.Icc 0 s ∧ x 1 ∈ Set.Icc 0 s}) :
    nonEmptyPos a r ⊆ boundedSquare s rMax := by
  intro p hp
  rcases mem_nonEmptyPos_iff.mp hp with ⟨x, hxa, hdx⟩
  have hsq : x 0 ∈ Set.Icc 0 s ∧ x 1 ∈ Set.Icc 0 s := ha hxa
  exact mem_boundedSquare_of_exists_dist_le hr ⟨x, hsq.1, hsq.2, hdx⟩

end AreaOfPossiblePositions

/-! ### 2×2 Checkerboard impossibility (`ideal_observer.tex:102`) -/

section CheckerboardImpossibility

/-- The 2×2 pixel grid `{(0, 0), (0, 1), (1, 0), (1, 1)}` in `ℝ²`. -/
noncomputable def checkerboardPixels : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact { EuclideanGeometry.planarPoint 0 0,
    EuclideanGeometry.planarPoint 0 1,
    EuclideanGeometry.planarPoint 1 0,
    EuclideanGeometry.planarPoint 1 1 }

/-- Membership characterization for `checkerboardPixels`. -/
@[simp, grind =]
lemma mem_checkerboardPixels_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ checkerboardPixels ↔
      p = EuclideanGeometry.planarPoint 0 0 ∨
      p = EuclideanGeometry.planarPoint 0 1 ∨
      p = EuclideanGeometry.planarPoint 1 0 ∨
      p = EuclideanGeometry.planarPoint 1 1 := by
  classical
  simp [checkerboardPixels]

/-- Squared-distance balance on the 2×2 unit square: the sum of squared distances from any point
`p : EuclideanSpace ℝ (Fin 2)` to opposite diagonal pairs is equal. -/
theorem checkerboard_dist_sq_sum_eq (p : EuclideanSpace ℝ (Fin 2)) :
    dist p (EuclideanGeometry.planarPoint 0 1) ^ 2 +
        dist p (EuclideanGeometry.planarPoint 1 0) ^ 2 =
      dist p (EuclideanGeometry.planarPoint 0 0) ^ 2 +
        dist p (EuclideanGeometry.planarPoint 1 1) ^ 2 := by
  simp only [EuclideanGeometry.dist_sq_eq, EuclideanGeometry.planarPoint_apply_zero,
    EuclideanGeometry.planarPoint_apply_one]
  ring

private lemma possiblePos_checkerboard_empty_aux {a v : Finset (EuclideanSpace ℝ (Fin 2))} {r : ℝ}
    (hv0 : EuclideanGeometry.planarPoint 0 0 ∈ v)
    (hv1 : EuclideanGeometry.planarPoint 1 1 ∈ v)
    (ha0 : EuclideanGeometry.planarPoint 0 1 ∈ a \ v)
    (ha1 : EuclideanGeometry.planarPoint 1 0 ∈ a \ v) :
    possiblePos a v r = ∅ := by
  ext p
  simp only [mem_possiblePos_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hv hav
  have hr : 0 ≤ r := dist_nonneg.trans (hv _ hv0)
  have hle00 : dist p (EuclideanGeometry.planarPoint 0 0) ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (hv _ hv0) 2
  have hle11 : dist p (EuclideanGeometry.planarPoint 1 1) ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (hv _ hv1) 2
  have hlt01 : r ^ 2 < dist p (EuclideanGeometry.planarPoint 0 1) ^ 2 :=
    pow_lt_pow_left₀ (hav _ ha0) hr (by norm_num)
  have hlt10 : r ^ 2 < dist p (EuclideanGeometry.planarPoint 1 0) ^ 2 :=
    pow_lt_pow_left₀ (hav _ ha1) hr (by norm_num)
  linarith [checkerboard_dist_sq_sum_eq p]

private lemma possiblePos_checkerboard_anti_aux {a v : Finset (EuclideanSpace ℝ (Fin 2))} {r : ℝ}
    (hv0 : EuclideanGeometry.planarPoint 0 1 ∈ v)
    (hv1 : EuclideanGeometry.planarPoint 1 0 ∈ v)
    (ha0 : EuclideanGeometry.planarPoint 0 0 ∈ a \ v)
    (ha1 : EuclideanGeometry.planarPoint 1 1 ∈ a \ v) :
    possiblePos a v r = ∅ := by
  ext p
  simp only [mem_possiblePos_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hv hav
  have hr : 0 ≤ r := dist_nonneg.trans (hv _ hv0)
  have hle01 : dist p (EuclideanGeometry.planarPoint 0 1) ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (hv _ hv0) 2
  have hle10 : dist p (EuclideanGeometry.planarPoint 1 0) ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (hv _ hv1) 2
  have hlt00 : r ^ 2 < dist p (EuclideanGeometry.planarPoint 0 0) ^ 2 :=
    pow_lt_pow_left₀ (hav _ ha0) hr (by norm_num)
  have hlt11 : r ^ 2 < dist p (EuclideanGeometry.planarPoint 1 1) ^ 2 :=
    pow_lt_pow_left₀ (hav _ ha1) hr (by norm_num)
  linarith [checkerboard_dist_sq_sum_eq p]

/-- No circular disk of any radius `r` can cover `{(0, 0), (1, 1)}` while excluding `{(0, 1),
(1, 0)}` (`ideal_observer.tex:102`). -/
theorem possiblePos_checkerboard_diag_main_eq_empty (r : ℝ) :
    possiblePos checkerboardPixels
      ({EuclideanGeometry.planarPoint 0 0, EuclideanGeometry.planarPoint 1 1} :
        Finset (EuclideanSpace ℝ (Fin 2))) r = ∅ := by
  refine possiblePos_checkerboard_empty_aux ?_ ?_ ?_ ?_
  · simp
  · simp
  · refine Finset.mem_sdiff.mpr ⟨by simp, fun h ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, EuclideanGeometry.planarPoint_inj] at h
    norm_num at h
  · refine Finset.mem_sdiff.mpr ⟨by simp, fun h ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, EuclideanGeometry.planarPoint_inj] at h
    norm_num at h

/-- No circular disk of any radius `r` can cover `{(0, 1), (1, 0)}` while excluding `{(0, 0),
(1, 1)}` (`ideal_observer.tex:102`). -/
theorem possiblePos_checkerboard_diag_anti_eq_empty (r : ℝ) :
    possiblePos checkerboardPixels
      ({EuclideanGeometry.planarPoint 0 1, EuclideanGeometry.planarPoint 1 0} :
        Finset (EuclideanSpace ℝ (Fin 2))) r = ∅ := by
  refine possiblePos_checkerboard_anti_aux ?_ ?_ ?_ ?_
  · simp
  · simp
  · refine Finset.mem_sdiff.mpr ⟨by simp, fun h ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, EuclideanGeometry.planarPoint_inj] at h
    norm_num at h
  · refine Finset.mem_sdiff.mpr ⟨by simp, fun h ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, EuclideanGeometry.planarPoint_inj] at h
    norm_num at h

/-- Any pixel grid `a` containing `checkerboardPixels` has empty `possiblePos a v r` whenever `v`
meets `checkerboardPixels` in either diagonal pair. -/
theorem possiblePos_eq_empty_of_checkerboard_diag {a v : Finset (EuclideanSpace ℝ (Fin 2))}
    (ha : checkerboardPixels ⊆ a) (r : ℝ)
    (hdiag :
      (EuclideanGeometry.planarPoint 0 0 ∈ v ∧ EuclideanGeometry.planarPoint 1 1 ∈ v ∧
        EuclideanGeometry.planarPoint 0 1 ∉ v ∧ EuclideanGeometry.planarPoint 1 0 ∉ v) ∨
      (EuclideanGeometry.planarPoint 0 1 ∈ v ∧ EuclideanGeometry.planarPoint 1 0 ∈ v ∧
        EuclideanGeometry.planarPoint 0 0 ∉ v ∧ EuclideanGeometry.planarPoint 1 1 ∉ v)) :
    possiblePos a v r = ∅ := by
  rcases hdiag with ⟨h00, h11, h01, h10⟩ | ⟨h01, h10, h00, h11⟩
  · exact possiblePos_checkerboard_empty_aux h00 h11
      (Finset.mem_sdiff.mpr ⟨ha (by simp), h01⟩)
      (Finset.mem_sdiff.mpr ⟨ha (by simp), h10⟩)
  · exact possiblePos_checkerboard_anti_aux h01 h10
      (Finset.mem_sdiff.mpr ⟨ha (by simp), h00⟩)
      (Finset.mem_sdiff.mpr ⟨ha (by simp), h11⟩)

end CheckerboardImpossibility

/-! ### Boundary containment and outward normals (`lem:boundary parametrization`) -/

section BoundaryParametrization

private def openPossibleCore (a v : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (∀ x ∈ v, dist p x < r) ∧ (∀ x ∈ a \ v, r < dist p x)}

private lemma isOpen_openPossibleCore (a v : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    IsOpen (openPossibleCore a v r) := by
  have h1 : IsOpen (⋂ x ∈ v, Metric.ball x r) :=
    v.finite_toSet.isOpen_biInter fun _ _ ↦ Metric.isOpen_ball
  have h2 : IsOpen (⋂ x ∈ a \ v, (Metric.closedBall x r)ᶜ) :=
    (a \ v).finite_toSet.isOpen_biInter fun _ _ ↦ Metric.isClosed_closedBall.isOpen_compl
  have heq : openPossibleCore a v r =
      (⋂ x ∈ v, Metric.ball x r) ∩ (⋂ x ∈ a \ v, (Metric.closedBall x r)ᶜ) := by
    ext p
    simp [openPossibleCore, Metric.mem_ball, Metric.mem_closedBall, not_le]
  rw [heq]
  exact h1.inter h2

private lemma openPossibleCore_subset_possiblePos (a v : Finset (EuclideanSpace ℝ (Fin 2)))
    (r : ℝ) :
    openPossibleCore a v r ⊆ possiblePos a v r := fun _ hp ↦
  ⟨fun x hx ↦ (hp.1 x hx).le, hp.2⟩

private lemma notMem_closure_of_open_disjoint {E : Type*} [TopologicalSpace E]
    {U S : Set E} {p : E} (hU : IsOpen U) (hpU : p ∈ U) (hdisj : Disjoint U S) :
    p ∉ closure S := by
  intro hcl
  rcases mem_closure_iff.mp hcl U hU hpU with ⟨q, hqU, hqS⟩
  exact Set.disjoint_left.mp hdisj hqU hqS

/-- For `v ⊆ a`, the topological boundary of `possiblePos a v r` is contained in the union of the
circle spheres `Metric.sphere x r` over `x ∈ a` (Lemma 2). -/
theorem frontier_possiblePos_subset {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hva : v ⊆ a)
    (r : ℝ) :
    frontier (possiblePos a v r) ⊆ ⋃ x ∈ a, Metric.sphere x r := by
  intro p hp
  by_contra hnot
  simp only [Set.mem_iUnion, Metric.mem_sphere, not_exists] at hnot
  by_cases hcore : p ∈ openPossibleCore a v r
  · exact hp.2 (interior_maximal (openPossibleCore_subset_possiblePos a v r)
      (isOpen_openPossibleCore a v r) hcore)
  · simp only [openPossibleCore, Set.mem_ofPred_eq, not_and, not_forall, not_lt] at hcore
    by_cases hv : ∀ x ∈ v, dist p x < r
    · rcases hcore hv with ⟨x, hxav, hdx⟩
      have hxne : dist p x ≠ r := hnot x (Finset.mem_sdiff.mp hxav).1
      have hlt : dist p x < r := lt_of_le_of_ne hdx hxne
      have hdisj : Disjoint (Metric.ball x r) (possiblePos a v r) :=
        Set.disjoint_left.mpr fun q hqb hqp ↦
          not_lt.mpr (Metric.mem_ball.mp hqb).le ((mem_possiblePos_iff.mp hqp).2 x hxav)
      exact notMem_closure_of_open_disjoint Metric.isOpen_ball (Metric.mem_ball.mpr hlt) hdisj
        hp.1
    · push Not at hv
      rcases hv with ⟨x, hxv, hdx⟩
      have hxne : dist p x ≠ r := hnot x (hva hxv)
      have hgt : r < dist p x := lt_of_le_of_ne hdx hxne.symm
      have hdisj : Disjoint ((Metric.closedBall x r)ᶜ) (possiblePos a v r) :=
        Set.disjoint_left.mpr fun q hqc hqp ↦
          hqc (Metric.mem_closedBall.mpr ((mem_possiblePos_iff.mp hqp).1 x hxv))
      have hmem : p ∈ (Metric.closedBall x r)ᶜ := by
        simpa [Metric.mem_closedBall] using hgt
      exact notMem_closure_of_open_disjoint Metric.isClosed_closedBall.isOpen_compl hmem hdisj
        hp.1

/-- The topological boundary of `nonEmptyPos a r` is contained in the union of the circle spheres
`Metric.sphere x r` over `x ∈ a` (Lemma 2). -/
theorem frontier_nonEmptyPos_subset (a : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    frontier (nonEmptyPos a r) ⊆ ⋃ x ∈ a, Metric.sphere x r := by
  intro p hp
  by_contra hnot
  simp only [Set.mem_iUnion, Metric.mem_sphere, not_exists] at hnot
  by_cases hex : ∃ x ∈ a, dist p x < r
  · rcases hex with ⟨x, hxa, hlt⟩
    have hsub : Metric.ball x r ⊆ nonEmptyPos a r := fun q hq ↦
      mem_nonEmptyPos_iff.mpr ⟨x, hxa, (Metric.mem_ball.mp hq).le⟩
    exact hp.2 (interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball.mpr hlt))
  · push Not at hex
    have hnot_mem : p ∉ nonEmptyPos a r := by
      rw [mem_nonEmptyPos_iff]
      rintro ⟨x, hxa, hle⟩
      exact (hnot x hxa) (le_antisymm hle (hex x hxa))
    have hcl : p ∈ nonEmptyPos a r := by
      have h1 := hp.1
      rwa [(isClosed_nonEmptyPos a r).closure_eq] at h1
    exact hnot_mem hcl

/-- Polar parametrization `x + r • unitDir t` of a point on the circle of radius `r` around `x`. -/
noncomputable def arcPoint (x : EuclideanSpace ℝ (Fin 2)) (r t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  x + r • EuclideanGeometry.unitDir t

/-- Definitional unfolding of `arcPoint`. -/
lemma arcPoint_def (x : EuclideanSpace ℝ (Fin 2)) (r t : ℝ) :
    arcPoint x r t = x + r • EuclideanGeometry.unitDir t := by
  rfl

/-- Distance from `arcPoint x r t` to the center `x` equals `|r|`. -/
@[simp, grind =]
lemma dist_arcPoint (x : EuclideanSpace ℝ (Fin 2)) (r t : ℝ) :
    dist (arcPoint x r t) x = |r| := by
  rw [arcPoint_def, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    EuclideanGeometry.norm_unitDir, mul_one]

/-- For `0 ≤ r`, `arcPoint x r t` lies on `Metric.sphere x r`. -/
lemma arcPoint_mem_sphere (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    arcPoint x r t ∈ Metric.sphere x r := by
  rw [Metric.mem_sphere, dist_arcPoint, abs_of_nonneg hr]

/-- For `0 ≤ r`, a point `p` lies on `Metric.sphere x r` iff `p = arcPoint x r t` for some
`t ∈ (-π, π]`. -/
theorem mem_sphere_iff_exists_arcPoint {x p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.sphere x r ↔ ∃ t ∈ Set.Ioc (-Real.pi) Real.pi, p = arcPoint x r t := by
  constructor
  · intro hp
    rw [Metric.mem_sphere] at hp
    refine ⟨Real.arctan2 (p 1 - x 1) (p 0 - x 0), Real.arctan2_mem_Ioc _ _, ?_⟩
    have hnorm : r = Real.sqrt ((p 0 - x 0) ^ 2 + (p 1 - x 1) ^ 2) := by
      rw [← hp, ← Real.sqrt_sq dist_nonneg, EuclideanGeometry.dist_sq_eq]
    rw [arcPoint_def]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanGeometry.unitDir_apply_zero, hnorm, Real.norm_mul_cos_arctan2]
      ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanGeometry.unitDir_apply_one, hnorm, Real.norm_mul_sin_arctan2]
      ring
  · rintro ⟨t, _, rfl⟩
    exact arcPoint_mem_sphere x hr t

/-- Outward unit normal orientation sign `c_v(x)`: `+1` when `x ∈ v` and `-1` otherwise
(Lemma 2). -/
noncomputable def outwardNormalSign (v : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x ∈ v then 1 else -1

/-- Definitional unfolding of `outwardNormalSign`. -/
lemma outwardNormalSign_def (v : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    outwardNormalSign v x = if x ∈ v then 1 else -1 := by
  rfl

/-- Evaluation of `outwardNormalSign` when `x ∈ v`. -/
@[simp, grind =]
lemma outwardNormalSign_of_mem {v : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ v) :
    outwardNormalSign v x = 1 :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)

/-- Evaluation of `outwardNormalSign` when `x ∉ v`. -/
@[simp, grind =]
lemma outwardNormalSign_of_notMem {v : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ v) :
    outwardNormalSign v x = -1 :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)

/-- `outwardNormalSign v x ^ 2 = 1`. -/
@[simp]
lemma outwardNormalSign_sq (v : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    outwardNormalSign v x ^ 2 = 1 := by
  by_cases hx : x ∈ v <;> simp [hx]

/-- `|outwardNormalSign v x| = 1`. -/
@[simp]
lemma abs_outwardNormalSign (v : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    |outwardNormalSign v x| = 1 := by
  by_cases hx : x ∈ v <;> simp [hx]

/-- Outward unit normal vector `c_v(x) • unitDir t` along the circle around `x`
(Lemma 2). -/
noncomputable def arcNormal (v : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  outwardNormalSign v x • EuclideanGeometry.unitDir t

/-- Definitional unfolding of `arcNormal`. -/
lemma arcNormal_def (v : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    arcNormal v x t = outwardNormalSign v x • EuclideanGeometry.unitDir t := by
  rfl

/-- `arcNormal v x t` is a unit vector in `ℝ²`. -/
@[simp, grind =]
lemma norm_arcNormal (v : Finset (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ‖arcNormal v x t‖ = 1 := by
  rw [arcNormal_def, norm_smul, Real.norm_eq_abs, abs_outwardNormalSign,
    EuclideanGeometry.norm_unitDir, mul_one]

/-- Simplification of `arcNormal` when `x ∈ v`. -/
lemma arcNormal_of_mem {v : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ v) (t : ℝ) :
    arcNormal v x t = EuclideanGeometry.unitDir t := by
  rw [arcNormal_def, outwardNormalSign_of_mem hx, one_smul]

/-- Simplification of `arcNormal` when `x ∉ v`. -/
lemma arcNormal_of_notMem {v : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ v) (t : ℝ) :
    arcNormal v x t = -EuclideanGeometry.unitDir t := by
  rw [arcNormal_def, outwardNormalSign_of_notMem hx, neg_one_smul]

private lemma exists_margin_possiblePos {a v : Finset (EuclideanSpace ℝ (Fin 2))}
    {x p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (hv_lt : ∀ y ∈ v, y ≠ x → dist p y < r)
    (hav_gt : ∀ y ∈ a \ v, y ≠ x → r < dist p y) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ r ∧
      (∀ y ∈ v, y ≠ x → dist p y + ε₀ ≤ r) ∧
      (∀ y ∈ a \ v, y ≠ x → r + ε₀ ≤ dist p y) := by
  classical
  let s₁ := v.erase x
  let s₂ := (a \ v).erase x
  obtain ⟨δ₁, hδ₁, hδ₁_le⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ y ∈ s₁, dist p y + δ₁ ≤ r := by
    by_cases hs₁ : s₁.Nonempty
    · refine ⟨s₁.inf' hs₁ (fun y ↦ r - dist p y), (Finset.lt_inf'_iff hs₁).mpr ?_, fun y hy ↦ ?_⟩
      · intro y hy
        rcases Finset.mem_erase.mp hy with ⟨hyne, hy⟩
        exact sub_pos.mpr (hv_lt y hy hyne)
      · linarith [Finset.inf'_le (fun z ↦ r - dist p z) hy]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs₁
      exact ⟨r, hr, fun y hy ↦ False.elim (Finset.notMem_empty _ (hs₁ ▸ hy))⟩
  obtain ⟨δ₂, hδ₂, hδ₂_le⟩ : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ y ∈ s₂, r + δ₂ ≤ dist p y := by
    by_cases hs₂ : s₂.Nonempty
    · refine ⟨s₂.inf' hs₂ (fun y ↦ dist p y - r), (Finset.lt_inf'_iff hs₂).mpr ?_, fun y hy ↦ ?_⟩
      · intro y hy
        rcases Finset.mem_erase.mp hy with ⟨hyne, hy⟩
        exact sub_pos.mpr (hav_gt y hy hyne)
      · linarith [Finset.inf'_le (fun z ↦ dist p z - r) hy]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs₂
      exact ⟨r, hr, fun y hy ↦ False.elim (Finset.notMem_empty _ (hs₂ ▸ hy))⟩
  refine ⟨min r (min δ₁ δ₂), lt_min hr (lt_min hδ₁ hδ₂), min_le_left _ _, ?_, ?_⟩
  · intro y hy hyne
    have h1 := hδ₁_le y (Finset.mem_erase.mpr ⟨hyne, hy⟩)
    linarith [min_le_right r (min δ₁ δ₂), min_le_left δ₁ δ₂]
  · intro y hy hyne
    have h2 := hδ₂_le y (Finset.mem_erase.mpr ⟨hyne, hy⟩)
    linarith [min_le_right r (min δ₁ δ₂), min_le_right δ₁ δ₂]

private lemma dist_add_smul_arcPoint {x : EuclideanSpace ℝ (Fin 2)} {r t s : ℝ} :
    dist (arcPoint x r t + s • EuclideanGeometry.unitDir t) x = |r + s| := by
  rw [arcPoint_def, add_assoc, ← add_smul, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, EuclideanGeometry.norm_unitDir, mul_one]

/-- Rigorous outward unit normal verification (Lemma 2): at any
regular boundary point `p = arcPoint x r t` (`x ∈ a`, `0 < r`, strict interior/exterior gaps at
all `y ≠ x`), moving inward by `-ε • arcNormal v x t` enters `interior (possiblePos a v r)`, while
moving outward by `+ε • arcNormal v x t` leaves `closure (possiblePos a v r)` for all
sufficiently small `ε > 0`. -/
theorem arcPoint_normal_step_spec {a v : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} {r t : ℝ} (hxa : x ∈ a) (hr : 0 < r)
    (hv_lt : ∀ y ∈ v, y ≠ x → dist (arcPoint x r t) y < r)
    (hav_gt : ∀ y ∈ a \ v, y ≠ x → r < dist (arcPoint x r t) y) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀,
      arcPoint x r t - ε • arcNormal v x t ∈ interior (possiblePos a v r) ∧
      arcPoint x r t + ε • arcNormal v x t ∉ closure (possiblePos a v r) := by
  let p := arcPoint x r t
  obtain ⟨ε₀, hε₀, hε₀_le, hmv, hmav⟩ := exists_margin_possiblePos hr hv_lt hav_gt
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  have hdist_other_in : ∀ y ∈ v, y ≠ x → dist (p - ε • arcNormal v x t) y < r := by
    intro y hy hyne
    have hstep : dist (p - ε • arcNormal v x t) p = ε := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hε.1.le,
        norm_arcNormal, mul_one]
    have htri := dist_triangle (p - ε • arcNormal v x t) p y
    linarith [hstep, hε.2, hmv y hy hyne]
  have hdist_other_out : ∀ y ∈ a \ v, y ≠ x → r < dist (p - ε • arcNormal v x t) y := by
    intro y hy hyne
    have hstep : dist p (p - ε • arcNormal v x t) = ε := by
      rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hε.1.le,
        norm_arcNormal, mul_one]
    have htri := dist_triangle p (p - ε • arcNormal v x t) y
    linarith [hstep, hε.2, hmav y hy hyne]
  by_cases hxv : x ∈ v
  · have hpin : p - ε • arcNormal v x t ∈ openPossibleCore a v r := by
      refine ⟨fun y hy ↦ ?_, fun y hy ↦
        hdist_other_out y hy (fun h ↦ (Finset.mem_sdiff.mp hy).2 (h ▸ hxv))⟩
      rcases eq_or_ne y x with rfl | hyx
      · rw [arcNormal_of_mem hxv, show p - ε • EuclideanGeometry.unitDir t =
          arcPoint y r t + (-ε) • EuclideanGeometry.unitDir t by
            dsimp only [p]; rw [neg_smul]; abel,
          dist_add_smul_arcPoint, abs_of_pos (by linarith [hε.2, hε₀_le])]
        linarith [hε.1]
      · exact hdist_other_in y hy hyx
    have hpout_dist : r < dist (p + ε • arcNormal v x t) x := by
      rw [arcNormal_of_mem hxv]
      change r < dist (arcPoint x r t + ε • EuclideanGeometry.unitDir t) x
      rw [dist_add_smul_arcPoint, abs_of_pos (by linarith [hε.1])]
      linarith [hε.1]
    have hdisj : Disjoint ((Metric.closedBall x r)ᶜ) (possiblePos a v r) :=
      Set.disjoint_left.mpr fun q hqc hqp ↦
        hqc (Metric.mem_closedBall.mpr ((mem_possiblePos_iff.mp hqp).1 x hxv))
    refine ⟨interior_maximal (openPossibleCore_subset_possiblePos a v r)
      (isOpen_openPossibleCore a v r) hpin, ?_⟩
    exact notMem_closure_of_open_disjoint Metric.isClosed_closedBall.isOpen_compl
      (by simpa [Metric.mem_closedBall] using hpout_dist) hdisj
  · have hxav : x ∈ a \ v := Finset.mem_sdiff.mpr ⟨hxa, hxv⟩
    have hpin : p - ε • arcNormal v x t ∈ openPossibleCore a v r := by
      refine ⟨fun y hy ↦ hdist_other_in y hy (fun h ↦ hxv (h ▸ hy)), fun y hy ↦ ?_⟩
      rcases eq_or_ne y x with rfl | hyx
      · rw [arcNormal_of_notMem hxv, smul_neg, sub_neg_eq_add]
        change r < dist (arcPoint y r t + ε • EuclideanGeometry.unitDir t) y
        rw [dist_add_smul_arcPoint, abs_of_pos (by linarith [hε.1])]
        linarith [hε.1]
      · exact hdist_other_out y hy hyx
    have hpout_dist : dist (p + ε • arcNormal v x t) x < r := by
      rw [arcNormal_of_notMem hxv, smul_neg, ← sub_eq_add_neg]
      rw [show p - ε • EuclideanGeometry.unitDir t =
        arcPoint x r t + (-ε) • EuclideanGeometry.unitDir t by
          dsimp only [p]; rw [neg_smul]; abel,
        dist_add_smul_arcPoint, abs_of_pos (by linarith [hε.2, hε₀_le])]
      linarith [hε.1]
    have hdisj : Disjoint (Metric.ball x r) (possiblePos a v r) :=
      Set.disjoint_left.mpr fun q hqb hqp ↦
        not_lt.mpr (Metric.mem_ball.mp hqb).le ((mem_possiblePos_iff.mp hqp).2 x hxav)
    refine ⟨interior_maximal (openPossibleCore_subset_possiblePos a v r)
      (isOpen_openPossibleCore a v r) hpin, ?_⟩
    exact notMem_closure_of_open_disjoint Metric.isOpen_ball (Metric.mem_ball.mpr hpout_dist) hdisj

private lemma mem_frontier_of_normal_step {S : Set (EuclideanSpace ℝ (Fin 2))}
    {p n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hspec : ∀ ε ∈ Set.Ioo 0 ε₀, p - ε • n ∈ interior S ∧ p + ε • n ∉ closure S) :
    p ∈ frontier S := by
  have hcl : p ∈ closure S := Metric.mem_closure_iff.mpr fun δ hδ ↦ by
    let ε := min δ ε₀ / 2
    have hε : ε ∈ Set.Ioo 0 ε₀ :=
      ⟨by dsimp only [ε]; positivity, by dsimp only [ε]; linarith [min_le_right δ ε₀]⟩
    refine ⟨p - ε • n, interior_subset (hspec ε hε).1, ?_⟩
    rw [dist_eq_norm, show p - (p - ε • n) = ε • n by abel, norm_smul,
      Real.norm_of_nonneg hε.1.le, hn, mul_one]
    dsimp only [ε]; linarith [min_le_left δ ε₀]
  have hnint : p ∉ interior S := fun hint ↦ by
    rcases Metric.isOpen_iff.mp isOpen_interior p hint with ⟨δ, hδ, hball⟩
    let ε := min δ ε₀ / 2
    have hε : ε ∈ Set.Ioo 0 ε₀ :=
      ⟨by dsimp only [ε]; positivity, by dsimp only [ε]; linarith [min_le_right δ ε₀]⟩
    have hmem : p + ε • n ∈ Metric.ball p δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hε.1.le, hn, mul_one]
      dsimp only [ε]; linarith [min_le_left δ ε₀]
    exact (hspec ε hε).2 (subset_closure (interior_subset (hball hmem)))
  exact ⟨hcl, hnint⟩

/-- Every regular boundary point `arcPoint x r t` lies in `frontier (possiblePos a v r)`. -/
theorem arcPoint_mem_frontier_possiblePos {a v : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} {r t : ℝ} (hxa : x ∈ a) (hr : 0 < r)
    (hv_lt : ∀ y ∈ v, y ≠ x → dist (arcPoint x r t) y < r)
    (hav_gt : ∀ y ∈ a \ v, y ≠ x → r < dist (arcPoint x r t) y) :
    arcPoint x r t ∈ frontier (possiblePos a v r) := by
  obtain ⟨ε₀, hε₀, hspec⟩ := arcPoint_normal_step_spec hxa hr hv_lt hav_gt
  exact mem_frontier_of_normal_step (norm_arcNormal v x t) hε₀ hspec

private lemma exists_margin_nonEmptyPos {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {x p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (ha_gt : ∀ y ∈ a, y ≠ x → r < dist p y) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ r ∧ ∀ y ∈ a, y ≠ x → r + ε₀ ≤ dist p y := by
  classical
  let s := a.erase x
  by_cases hs : s.Nonempty
  · refine ⟨min r (s.inf' hs (fun y ↦ dist p y - r)), lt_min hr ((Finset.lt_inf'_iff hs).mpr ?_),
      min_le_left _ _, fun y hy hyne ↦ ?_⟩
    · intro y hy
      rcases Finset.mem_erase.mp hy with ⟨hyne, hya⟩
      exact sub_pos.mpr (ha_gt y hya hyne)
    · have hle := Finset.inf'_le (fun z ↦ dist p z - r) (Finset.mem_erase.mpr ⟨hyne, hy⟩)
      linarith [min_le_right r (s.inf' hs (fun z ↦ dist p z - r))]
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    refine ⟨r, hr, le_rfl, fun y hy hyne ↦ ?_⟩
    have hy_s : y ∈ s := Finset.mem_erase.mpr ⟨hyne, hy⟩
    rw [hs] at hy_s
    exact False.elim (Finset.notMem_empty _ hy_s)

/-- Rigorous outward unit normal verification for `nonEmptyPos`
(Lemma 2): at any regular boundary point `p = arcPoint x r t`
(`x ∈ a`, `0 < r`, `r < dist p y` for all `y ∈ a \ {x}`), the outward sign is `c_∅(x) = 1`, so
moving inward by `-ε • unitDir t` enters `interior (nonEmptyPos a r)` and moving outward by
`+ε • unitDir t` leaves `closure (nonEmptyPos a r)` for all sufficiently small `ε > 0`. -/
theorem arcPoint_nonEmptyPos_normal_step_spec {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} {r t : ℝ} (hxa : x ∈ a) (hr : 0 < r)
    (ha_gt : ∀ y ∈ a, y ≠ x → r < dist (arcPoint x r t) y) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ r ∧ ∀ ε ∈ Set.Ioo 0 ε₀,
      arcPoint x r t - ε • EuclideanGeometry.unitDir t ∈ interior (nonEmptyPos a r) ∧
      arcPoint x r t + ε • EuclideanGeometry.unitDir t ∉ closure (nonEmptyPos a r) := by
  let p := arcPoint x r t
  obtain ⟨ε₀, hε₀, hε₀_le, hma⟩ := exists_margin_nonEmptyPos hr ha_gt
  refine ⟨ε₀, hε₀, hε₀_le, fun ε hε ↦ ⟨?_, ?_⟩⟩
  · have hsub : Metric.ball x r ⊆ nonEmptyPos a r := fun q hq ↦
      mem_nonEmptyPos_iff.mpr ⟨x, hxa, (Metric.mem_ball.mp hq).le⟩
    refine interior_maximal hsub Metric.isOpen_ball ?_
    rw [Metric.mem_ball]
    rw [show p - ε • EuclideanGeometry.unitDir t =
      arcPoint x r t + (-ε) • EuclideanGeometry.unitDir t by
        dsimp only [p]; rw [neg_smul]; abel,
      dist_add_smul_arcPoint, abs_of_pos (by linarith [hε.2, hε₀_le])]
    linarith [hε.1]
  · rw [(isClosed_nonEmptyPos a r).closure_eq, mem_nonEmptyPos_iff]
    rintro ⟨y, hya, hdy⟩
    rcases eq_or_ne y x with rfl | hyx
    · change dist (arcPoint y r t + ε • EuclideanGeometry.unitDir t) y ≤ r at hdy
      rw [dist_add_smul_arcPoint, abs_of_pos (by linarith [hε.1])] at hdy
      linarith [hε.1]
    · have hstep : dist p (p + ε • EuclideanGeometry.unitDir t) = ε := by
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hε.1.le,
          EuclideanGeometry.norm_unitDir, mul_one]
      have htri := dist_triangle p (p + ε • EuclideanGeometry.unitDir t) y
      linarith [hstep, hdy, hma y hya hyx, hε.2]

/-- Every regular boundary point `arcPoint x r t` for `nonEmptyPos` lies in
`frontier (nonEmptyPos a r)`. -/
theorem arcPoint_mem_frontier_nonEmptyPos {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} {r t : ℝ} (hxa : x ∈ a) (hr : 0 < r)
    (ha_gt : ∀ y ∈ a, y ≠ x → r < dist (arcPoint x r t) y) :
    arcPoint x r t ∈ frontier (nonEmptyPos a r) := by
  obtain ⟨ε₀, hε₀, _, hspec⟩ := arcPoint_nonEmptyPos_normal_step_spec hxa hr ha_gt
  exact mem_frontier_of_normal_step (EuclideanGeometry.norm_unitDir t) hε₀ hspec

end BoundaryParametrization

end Papers.arxiv_2512_05539
