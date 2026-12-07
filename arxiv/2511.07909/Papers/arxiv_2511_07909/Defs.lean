module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hengjun Xu, Takashi Goda, "Constructive
   quasi-uniform sequences over triangles", arXiv:2511.07909 (v2),
   https://arxiv.org/abs/2511.07909v2, DOI: https://doi.org/10.1090/mcom/4259.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.Barycentric
public import PaperLib.Geometry.Euclidean.EquilateralTriangle
public import PaperLib.Geometry.Euclidean.TriangleSteiner
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.NumericalAnalysis.Approximation.Shepard.MeshPacking
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Geometry.Euclidean.Triangle

/-!
# Core Definitions and Preliminaries for `arXiv:2511.07909v2`

This module formalizes the foundational definitions and Section 2 preliminaries of
Hengjun Xu and Takashi Goda, *"Constructive quasi-uniform sequences over triangles"*
(`arXiv:2511.07909v2`):

* **Sequence prefixes & quasi-uniformity (Section 2.1, Definitions 2.1 and 2.2)**:
  `seqPrefixFinset`, `seqPrefixSet`, `IsQuasiUniformSeq` (Definition 2.1),
  `IsQuasiUniformSetSeq` (Definition 2.2), and `one_le_meshRatio`.
* **Empty radius & largest empty disk characterization (Section 2.2, Definition 2.3 and
  Lemma 2.4)**:
  `emptyRadius`, `maxEmptyRadius`, `IsLargestEmptyDiskCenter`, `fillDistance_eq_maxEmptyRadius`
  (Lemma 2.4), and `exists_isLargestEmptyDiskCenter`.
* **Restricted Voronoi cells (Section 2.2, Definition 2.5)**:
  `voronoiCellIn`, membership/closedness/covering lemmas.
* **Planar triangle geometry & RBF kernels (Sections 2.2, 3.1, 4.1, 4.3)**:
  `triangleVertices`, `triangleVertexSet`, `minAngle`,
  `dist_eq_two_mul_circumradius_mul_sin_angle`, `isoperimetricQuotient`, `gaussianKernel`,
  `matern52Kernel`, and `wendlandC2Kernel`.
-/

public section

open EuclideanGeometry Metric Set Topology
open scoped EuclideanGeometry InnerProductSpace

namespace Papers.arxiv_2511_07909

/-! ### Sequence prefixes and quasi-uniformity (Definitions 2.1 and 2.2) -/

section QuasiUniform

/-- The finite set `{x 0, ..., x (n - 1)}` of the first `n` points of a sequence `x : ℕ → X`. -/
noncomputable def seqPrefixFinset {X : Type*} [DecidableEq X] (x : ℕ → X) (n : ℕ) : Finset X :=
  (Finset.range n).image x

/-- Definitional unfolding of `seqPrefixFinset`. -/
theorem seqPrefixFinset_def {X : Type*} [DecidableEq X] (x : ℕ → X) (n : ℕ) :
    seqPrefixFinset x n = (Finset.range n).image x := by rfl

/-- Membership characterization for `seqPrefixFinset`. -/
@[simp] theorem mem_seqPrefixFinset_iff {X : Type*} [DecidableEq X] {x : ℕ → X} {n : ℕ} {y : X} :
    y ∈ seqPrefixFinset x n ↔ ∃ i < n, x i = y := by
  simp [seqPrefixFinset]

/-- The `0`-point prefix finset is empty. -/
@[simp] theorem seqPrefixFinset_zero {X : Type*} [DecidableEq X] (x : ℕ → X) :
    seqPrefixFinset x 0 = ∅ := by
  simp [seqPrefixFinset]

/-- Inserting the `n`-th element extends `seqPrefixFinset x n` to `seqPrefixFinset x (n + 1)`. -/
@[simp] theorem seqPrefixFinset_succ {X : Type*} [DecidableEq X] (x : ℕ → X) (n : ℕ) :
    seqPrefixFinset x (n + 1) = insert (x n) (seqPrefixFinset x n) := by
  simp [seqPrefixFinset, Finset.range_add_one]

/-- Monotonicity of `seqPrefixFinset` in the prefix length. -/
theorem seqPrefixFinset_mono {X : Type*} [DecidableEq X] (x : ℕ → X) {m n : ℕ} (hmn : m ≤ n) :
    seqPrefixFinset x m ⊆ seqPrefixFinset x n :=
  Finset.image_subset_image (Finset.range_mono hmn)

/-- Cardinality of `seqPrefixFinset x n` is at most `n`. -/
theorem card_seqPrefixFinset_le {X : Type*} [DecidableEq X] (x : ℕ → X) (n : ℕ) :
    (seqPrefixFinset x n).card ≤ n :=
  (Finset.card_image_le).trans (by simp)

/-- Cardinality of `seqPrefixFinset x n` equals `n` when the first `n` points are distinct. -/
theorem card_seqPrefixFinset_eq {X : Type*} [DecidableEq X] {x : ℕ → X} {n : ℕ}
    (hinj : Set.InjOn x (Finset.range n : Set ℕ)) :
    (seqPrefixFinset x n).card = n := by
  rw [seqPrefixFinset, Finset.card_image_of_injOn hinj, Finset.card_range]

/-- The set `{x 0, ..., x (n - 1)}` of the first `n` points of a sequence `x : ℕ → X`. -/
def seqPrefixSet {X : Type*} (x : ℕ → X) (n : ℕ) : Set X :=
  x '' Set.Iio n

/-- Definitional unfolding of `seqPrefixSet`. -/
theorem seqPrefixSet_def {X : Type*} (x : ℕ → X) (n : ℕ) :
    seqPrefixSet x n = x '' Set.Iio n := by rfl

/-- Membership characterization for `seqPrefixSet`. -/
@[simp] theorem mem_seqPrefixSet_iff {X : Type*} {x : ℕ → X} {n : ℕ} {y : X} :
    y ∈ seqPrefixSet x n ↔ ∃ i < n, x i = y := by
  simp [seqPrefixSet]

/-- Coercion of `seqPrefixFinset x n` to `Set X` equals `seqPrefixSet x n`. -/
@[simp] theorem coe_seqPrefixFinset {X : Type*} [DecidableEq X] (x : ℕ → X) (n : ℕ) :
    (seqPrefixFinset x n : Set X) = seqPrefixSet x n := by
  ext y
  simp

/-- The `0`-point prefix set is empty. -/
@[simp] theorem seqPrefixSet_zero {X : Type*} (x : ℕ → X) :
    seqPrefixSet x 0 = ∅ := by
  simp [seqPrefixSet]

/-- Extending the prefix by one element inserts `x n`. -/
@[simp] theorem seqPrefixSet_succ {X : Type*} (x : ℕ → X) (n : ℕ) :
    seqPrefixSet x (n + 1) = insert (x n) (seqPrefixSet x n) := by
  ext y
  simp only [mem_seqPrefixSet_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact Or.inr ⟨i, hlt, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨n, Nat.lt_succ_self n, rfl⟩
    · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩

/-- Monotonicity of `seqPrefixSet` in the prefix length. -/
theorem seqPrefixSet_mono {X : Type*} (x : ℕ → X) {m n : ℕ} (hmn : m ≤ n) :
    seqPrefixSet x m ⊆ seqPrefixSet x n :=
  Set.image_mono (Set.Iio_subset_Iio hmn)

/-- Every finite prefix set `seqPrefixSet x n` is finite. -/
theorem finite_seqPrefixSet {X : Type*} (x : ℕ → X) (n : ℕ) :
    (seqPrefixSet x n).Finite :=
  (Set.finite_Iio n).image x

/-- For `n > 0`, `seqPrefixSet x n` is nonempty. -/
theorem seqPrefixSet_nonempty {X : Type*} (x : ℕ → X) {n : ℕ} (hn : 0 < n) :
    (seqPrefixSet x n).Nonempty :=
  ⟨x 0, 0, hn, rfl⟩

/-- For `n ≥ 2` and pairwise distinct first `n` points, `seqPrefixSet x n` is nontrivial. -/
theorem seqPrefixSet_nontrivial {X : Type*} {x : ℕ → X} {n : ℕ} (hn : 2 ≤ n)
    (hinj : Set.InjOn x (Set.Iio n)) :
    (seqPrefixSet x n).Nontrivial := by
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  refine ⟨x 0, ⟨0, h0, rfl⟩, x 1, ⟨1, h1, rfl⟩, ?_⟩
  intro h
  exact absurd (hinj h0 h1 h) (by decide)

/-- If every term of `x` lies in `Ω`, then every prefix set `seqPrefixSet x n` is a subset of
`Ω`. -/
theorem seqPrefixSet_subset_of_mem {X : Type*} {Ω : Set X} {x : ℕ → X}
    (hx : ∀ i, x i ∈ Ω) (n : ℕ) :
    seqPrefixSet x n ⊆ Ω := by
  rintro _ ⟨i, -, rfl⟩
  exact hx i

/-- **Definition 2.1 (quasi-uniform infinite sequence)**: an infinite sequence `x : ℕ → E` of
distinct points in `Ω` is *quasi-uniform* over `Ω` if there exists `C > 0` such that
`Metric.meshRatio (seqPrefixSet x n) Ω ≤ C` for all `n ≥ 2`. -/
def IsQuasiUniformSeq {E : Type*} [PseudoMetricSpace E] (x : ℕ → E) (Ω : Set E) : Prop :=
  (∀ i : ℕ, x i ∈ Ω) ∧ Function.Injective x ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → Metric.meshRatio (seqPrefixSet x n) Ω ≤ C

/-- Definitional unfolding of `IsQuasiUniformSeq`. -/
theorem isQuasiUniformSeq_def {E : Type*} [PseudoMetricSpace E] (x : ℕ → E) (Ω : Set E) :
    IsQuasiUniformSeq x Ω =
      ((∀ i : ℕ, x i ∈ Ω) ∧ Function.Injective x ∧
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → Metric.meshRatio (seqPrefixSet x n) Ω ≤ C) := by rfl

/-- Characterization of `IsQuasiUniformSeq`. -/
@[simp] theorem isQuasiUniformSeq_iff {E : Type*} [PseudoMetricSpace E] {x : ℕ → E} {Ω : Set E} :
    IsQuasiUniformSeq x Ω ↔
      (∀ i : ℕ, x i ∈ Ω) ∧ Function.Injective x ∧
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → Metric.meshRatio (seqPrefixSet x n) Ω ≤ C :=
  Iff.rfl

/-- **Definition 2.2 (quasi-uniform sequence of point sets)**: a sequence `(P_i)_{i ≥ 0}` of finite
point sets in `Ω` whose cardinalities satisfy `1 < |P_i| < |P_{i+1}| ≤ c |P_i|` for some `c > 1`
is *quasi-uniform* over `Ω` if there exists `C > 0` such that `Metric.meshRatio (P i) Ω ≤ C` for
all `i`. -/
def IsQuasiUniformSetSeq {E : Type*} [PseudoMetricSpace E] (P : ℕ → Finset E) (Ω : Set E) : Prop :=
  (∀ i : ℕ, (P i : Set E) ⊆ Ω) ∧
    (∃ c : ℝ, 1 < c ∧
      ∀ i : ℕ, 1 < (P i).card ∧ (P i).card < (P (i + 1)).card ∧
        ((P (i + 1)).card : ℝ) ≤ c * ((P i).card : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, Metric.meshRatio (P i : Set E) Ω ≤ C)

/-- Definitional unfolding of `IsQuasiUniformSetSeq`. -/
theorem isQuasiUniformSetSeq_def {E : Type*} [PseudoMetricSpace E] (P : ℕ → Finset E) (Ω : Set E) :
    IsQuasiUniformSetSeq P Ω =
      ((∀ i : ℕ, (P i : Set E) ⊆ Ω) ∧
        (∃ c : ℝ, 1 < c ∧
          ∀ i : ℕ, 1 < (P i).card ∧ (P i).card < (P (i + 1)).card ∧
            ((P (i + 1)).card : ℝ) ≤ c * ((P i).card : ℝ)) ∧
        (∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, Metric.meshRatio (P i : Set E) Ω ≤ C)) := by rfl

/-- Characterization of `IsQuasiUniformSetSeq`. -/
@[simp] theorem isQuasiUniformSetSeq_iff {E : Type*} [PseudoMetricSpace E]
    {P : ℕ → Finset E} {Ω : Set E} :
    IsQuasiUniformSetSeq P Ω ↔
      (∀ i : ℕ, (P i : Set E) ⊆ Ω) ∧
        (∃ c : ℝ, 1 < c ∧
          ∀ i : ℕ, 1 < (P i).card ∧ (P i).card < (P (i + 1)).card ∧
            ((P (i + 1)).card : ℝ) ≤ c * ((P i).card : ℝ)) ∧
        (∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, Metric.meshRatio (P i : Set E) Ω ≤ C) :=
  Iff.rfl

/-- For any finite nontrivial subset `P` of a connected compact domain `Ω` in a metric space, the
mesh ratio satisfies `1 ≤ Metric.meshRatio P Ω` (Section 2.1). -/
theorem one_le_meshRatio {E : Type*} [MetricSpace E] {P Ω : Set E}
    (hΩ_conn : IsPreconnected Ω) (hΩ_comp : IsCompact Ω)
    (hP_fin : P.Finite) (hP_nt : P.Nontrivial) (hP_sub : P ⊆ Ω) :
    1 ≤ Metric.meshRatio P Ω := by
  have hq_pos : 0 < Metric.separationRadius P := Metric.separationRadius_pos hP_fin hP_nt
  have hle : Metric.separationRadius P ≤ Metric.fillDistance P Ω :=
    Metric.separationRadius_le_fillDistance hΩ_conn hΩ_comp.isBounded
      (hP_sub.trans subset_closure) hP_nt
  rw [Metric.meshRatio_def]
  exact (one_le_div hq_pos).mpr hle

end QuasiUniform

/-! ### Empty radius, largest empty disk, and restricted Voronoi cells (Section 2.2) -/

section EmptyDiskAndVoronoi

/-- **Definition 2.3 (empty radius)**: `r^*(x; P) := sup { r > 0 | closedBall x r ∩ P = ∅ }`. -/
noncomputable def emptyRadius {E : Type*} [PseudoMetricSpace E] (P : Set E) (x : E) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ Disjoint (Metric.closedBall x r) P}

/-- Definitional unfolding of `emptyRadius`. -/
theorem emptyRadius_def {E : Type*} [PseudoMetricSpace E] (P : Set E) (x : E) :
    emptyRadius P x = sSup {r : ℝ | 0 < r ∧ Disjoint (Metric.closedBall x r) P} := by rfl

/-- On any nonempty closed subset `P` of a metric space, `emptyRadius P x` coincides with
`Metric.infDist x P` (proof of Lemma 2.4). -/
theorem emptyRadius_eq_infDist {E : Type*} [MetricSpace E] {P : Set E}
    (hP_closed : IsClosed P) (hP_ne : P.Nonempty) (x : E) :
    emptyRadius P x = Metric.infDist x P := by
  by_cases hx : x ∈ P
  · have hemp : {r : ℝ | 0 < r ∧ Disjoint (Metric.closedBall x r) P} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hr hdisj
      exact Set.disjoint_left.mp hdisj (Metric.mem_closedBall_self hr.le) hx
    rw [emptyRadius_def, hemp, Real.sSup_empty, Metric.infDist_zero_of_mem hx]
  · set d : ℝ := Metric.infDist x P
    have hd_pos : 0 < d := (hP_closed.notMem_iff_infDist_pos hP_ne).mp hx
    let S : Set ℝ := {r : ℝ | 0 < r ∧ Disjoint (Metric.closedBall x r) P}
    have hS_ne : S.Nonempty := by
      refine ⟨d / 2, half_pos hd_pos, Set.disjoint_left.mpr ?_⟩
      intro y hyB hyP
      have h1 : dist x y ≤ d / 2 := by simpa [dist_comm] using Metric.mem_closedBall.mp hyB
      have h2 : d ≤ dist x y := Metric.infDist_le_dist_of_mem hyP
      linarith
    have hS_bdd : BddAbove S := by
      refine ⟨d, ?_⟩
      rintro r ⟨-, hdisj⟩
      refine (Metric.le_infDist hP_ne).mpr fun y hy ↦ ?_
      by_contra! hlt
      exact Set.disjoint_left.mp hdisj
        (Metric.mem_closedBall.mpr (by simpa [dist_comm] using hlt.le)) hy
    refine le_antisymm (csSup_le hS_ne fun r ⟨_, hdisj⟩ ↦ ?_) ?_
    · refine (Metric.le_infDist hP_ne).mpr fun y hy ↦ ?_
      by_contra! hlt
      exact Set.disjoint_left.mp hdisj
        (Metric.mem_closedBall.mpr (by simpa [dist_comm] using hlt.le)) hy
    · by_contra! hlt
      have hd2 : d / 2 ∈ S := by
        refine ⟨half_pos hd_pos, Set.disjoint_left.mpr ?_⟩
        intro y hyB hyP
        have h1 : dist x y ≤ d / 2 := by simpa [dist_comm] using Metric.mem_closedBall.mp hyB
        have h2 : d ≤ dist x y := Metric.infDist_le_dist_of_mem hyP
        linarith
      have h0 : 0 ≤ emptyRadius P x := (half_pos hd_pos).le.trans (le_csSup hS_bdd hd2)
      let r := (emptyRadius P x + d) / 2
      have hr : r ∈ S := by
        refine ⟨by dsimp only [r]; linarith, Set.disjoint_left.mpr ?_⟩
        intro y hyB hyP
        have h1 : dist x y ≤ r := by simpa [dist_comm] using Metric.mem_closedBall.mp hyB
        have h2 : d ≤ dist x y := Metric.infDist_le_dist_of_mem hyP
        dsimp only [r] at h1
        linarith
      have hle : r ≤ emptyRadius P x := le_csSup hS_bdd hr
      dsimp only [r] at hle
      linarith

/-- **Definition 2.3 (maximum empty radius)**: `r_{\max}(P; Ω) := \sup_{x \in Ω} r^*(x; P)`. -/
noncomputable def maxEmptyRadius {E : Type*} [PseudoMetricSpace E] (P Ω : Set E) : ℝ :=
  sSup (emptyRadius P '' Ω)

/-- Definitional unfolding of `maxEmptyRadius`. -/
theorem maxEmptyRadius_def {E : Type*} [PseudoMetricSpace E] (P Ω : Set E) :
    maxEmptyRadius P Ω = sSup (emptyRadius P '' Ω) := by rfl

/-- **Definition 2.3 (center of a largest empty disk)**: `x ∈ Ω` attains `maxEmptyRadius P Ω`. -/
def IsLargestEmptyDiskCenter {E : Type*} [PseudoMetricSpace E] (P Ω : Set E) (x : E) : Prop :=
  x ∈ Ω ∧ emptyRadius P x = maxEmptyRadius P Ω

/-- Definitional unfolding of `IsLargestEmptyDiskCenter`. -/
theorem isLargestEmptyDiskCenter_def {E : Type*} [PseudoMetricSpace E] (P Ω : Set E) (x : E) :
    IsLargestEmptyDiskCenter P Ω x = (x ∈ Ω ∧ emptyRadius P x = maxEmptyRadius P Ω) := by rfl

/-- Characterization of `IsLargestEmptyDiskCenter`. -/
@[simp] theorem isLargestEmptyDiskCenter_iff {E : Type*} [PseudoMetricSpace E]
    {P Ω : Set E} {x : E} :
    IsLargestEmptyDiskCenter P Ω x ↔ x ∈ Ω ∧ emptyRadius P x = maxEmptyRadius P Ω :=
  Iff.rfl

/-- **Lemma 2.4 (`lem:cv_radius`)**: for any nonempty closed point set `P` and domain `Ω`, the
covering radius `Metric.fillDistance P Ω` equals the maximum empty radius `maxEmptyRadius P Ω`. -/
theorem fillDistance_eq_maxEmptyRadius {E : Type*} [MetricSpace E] {P : Set E}
    (hP_closed : IsClosed P) (hP_ne : P.Nonempty) (Ω : Set E) :
    Metric.fillDistance P Ω = maxEmptyRadius P Ω := by
  rw [Metric.fillDistance_def, maxEmptyRadius_def]
  congr 1
  ext r
  simp only [Set.mem_image, emptyRadius_eq_infDist hP_closed hP_ne]

/-- On any nonempty compact domain `Ω` with a nonempty closed point set `P`, there exists at least
one center of a largest empty disk in `Ω` (Section 2.2). -/
theorem exists_isLargestEmptyDiskCenter {E : Type*} [MetricSpace E] {P Ω : Set E}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hP_closed : IsClosed P) (hP_ne : P.Nonempty) :
    ∃ x ∈ Ω, IsLargestEmptyDiskCenter P Ω x := by
  have hcont : ContinuousOn (fun y : E ↦ Metric.infDist y P) Ω :=
    (Metric.continuous_infDist_pt P).continuousOn
  obtain ⟨x, hxΩ, hmax⟩ := hΩ_comp.exists_isMaxOn hΩ_ne hcont
  refine ⟨x, hxΩ, hxΩ, ?_⟩
  rw [emptyRadius_eq_infDist hP_closed hP_ne, ← fillDistance_eq_maxEmptyRadius hP_closed hP_ne Ω,
    Metric.fillDistance_def]
  have hbdd : BddAbove ((fun y : E ↦ Metric.infDist y P) '' Ω) :=
    ⟨Metric.infDist x P, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
  refine le_antisymm (le_csSup hbdd (Set.mem_image_of_mem _ hxΩ)) ?_
  exact csSup_le (hΩ_ne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy)

/-- **Definition 2.5 (Voronoi cell in `Ω`)**:
`Vor(x_i; P, Ω) = { y ∈ Ω | dist y x_i ≤ dist y z for all z ∈ P }`. -/
def voronoiCellIn {X : Type*} [PseudoMetricSpace X] (P Ω : Set X) (x : X) : Set X :=
  Ω ∩ Metric.voronoiCell P x

/-- Definitional unfolding of `voronoiCellIn`. -/
theorem voronoiCellIn_def {X : Type*} [PseudoMetricSpace X] (P Ω : Set X) (x : X) :
    voronoiCellIn P Ω x = Ω ∩ Metric.voronoiCell P x := by rfl

/-- Membership characterization for `voronoiCellIn`. -/
@[simp] theorem mem_voronoiCellIn_iff {X : Type*} [PseudoMetricSpace X]
    {P Ω : Set X} {x y : X} :
    y ∈ voronoiCellIn P Ω x ↔ y ∈ Ω ∧ ∀ z ∈ P, dist y x ≤ dist y z := by
  simp [voronoiCellIn, Metric.mem_voronoiCell_iff]

/-- If `Ω` is closed, then `voronoiCellIn P Ω x` is closed. -/
theorem isClosed_voronoiCellIn {X : Type*} [PseudoMetricSpace X] {P Ω : Set X}
    (hΩ : IsClosed Ω) (x : X) :
    IsClosed (voronoiCellIn P Ω x) :=
  hΩ.inter (Metric.isClosed_voronoiCell P x)

/-- The union of `voronoiCellIn P Ω x` over all sites `x ∈ P` covers `Ω` whenever `P` is finite
and nonempty (Remark 2.6). -/
theorem iUnion_voronoiCellIn_of_finite {X : Type*} [PseudoMetricSpace X] {P : Set X}
    (hfin : P.Finite) (hne : P.Nonempty) (Ω : Set X) :
    (⋃ x ∈ P, voronoiCellIn P Ω x) = Ω := by
  ext y
  simp only [Set.mem_iUnion, mem_voronoiCellIn_iff]
  constructor
  · rintro ⟨x, -, hyΩ, -⟩
    exact hyΩ
  · intro hyΩ
    have huniv : y ∈ (⋃ x ∈ P, Metric.voronoiCell P x) := by
      rw [Metric.iUnion_voronoiCell_of_finite hfin hne]
      exact Set.mem_univ y
    simp only [Set.mem_iUnion, Metric.mem_voronoiCell_iff] at huniv
    obtain ⟨x, hxP, hx⟩ := huniv
    exact ⟨x, hxP, hyΩ, hx⟩

end EmptyDiskAndVoronoi

/-! ### Triangle geometry helpers and RBF kernels -/

section TriangleHelpers

section AffineTriangle

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- The three-element finset `{t.points 0, t.points 1, t.points 2}` of vertices of a
triangle `t`. -/
def triangleVertices [DecidableEq P] (t : Affine.Triangle ℝ P) : Finset P :=
  {t.points 0, t.points 1, t.points 2}

/-- Definitional unfolding of `triangleVertices`. -/
theorem triangleVertices_def [DecidableEq P] (t : Affine.Triangle ℝ P) :
    triangleVertices t = {t.points 0, t.points 1, t.points 2} := by rfl

/-- The set `Set.range t.points` of vertices of an affine triangle `t`. -/
def triangleVertexSet (t : Affine.Triangle ℝ P) : Set P :=
  Set.range t.points

/-- Definitional unfolding of `triangleVertexSet`. -/
theorem triangleVertexSet_def (t : Affine.Triangle ℝ P) :
    triangleVertexSet t = Set.range t.points := by rfl

/-- Coercion of `triangleVertices t` to `Set P` equals `triangleVertexSet t`. -/
@[simp] theorem coe_triangleVertices [DecidableEq P] (t : Affine.Triangle ℝ P) :
    (triangleVertices t : Set P) = triangleVertexSet t := by
  ext x
  simp only [triangleVertices_def, triangleVertexSet_def, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp

/-- Membership characterization for `triangleVertexSet`. -/
@[simp] theorem mem_triangleVertexSet_iff {t : Affine.Triangle ℝ P} {x : P} :
    x ∈ triangleVertexSet t ↔ ∃ i : Fin 3, t.points i = x :=
  Iff.rfl

/-- `triangleVertexSet t` is finite. -/
theorem triangleVertexSet_finite (t : Affine.Triangle ℝ P) :
    (triangleVertexSet t).Finite :=
  Set.finite_range t.points

/-- `triangleVertexSet t` is nonempty. -/
theorem triangleVertexSet_nonempty (t : Affine.Triangle ℝ P) :
    (triangleVertexSet t).Nonempty :=
  ⟨t.points 0, 0, rfl⟩

/-- `triangleVertexSet t` is nontrivial (contains distinct vertices). -/
theorem triangleVertexSet_nontrivial (t : Affine.Triangle ℝ P) :
    (triangleVertexSet t).Nontrivial :=
  ⟨t.points 0, ⟨0, rfl⟩, t.points 1, ⟨1, rfl⟩,
    t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1)⟩

/-- `triangleVertices t` has cardinality `3`. -/
theorem card_triangleVertices [DecidableEq P] (t : Affine.Triangle ℝ P) :
    (triangleVertices t).card = 3 := by
  have h01 : t.points 0 ≠ t.points 1 := t.independent.injective.ne (by decide)
  have h02 : t.points 0 ≠ t.points 2 := t.independent.injective.ne (by decide)
  have h12 : t.points 1 ≠ t.points 2 := t.independent.injective.ne (by decide)
  simp [triangleVertices_def, h01, h02, h12]

/-- Every vertex of `t` lies in `t.closedInterior`. -/
theorem triangleVertexSet_subset_closedInterior (t : Affine.Triangle ℝ P) :
    triangleVertexSet t ⊆ t.closedInterior := by
  rintro _ ⟨i, rfl⟩
  rw [Affine.Simplex.closedInterior, Affine.Simplex.setInterior, Set.mem_ofPred_eq]
  have hsum : ∑ j : Fin 3, Pi.single i (1 : ℝ) j = 1 := by
    simp [Finset.sum_pi_single']
  refine ⟨Pi.single i (1 : ℝ), hsum, fun j ↦ ?_, ?_⟩
  · by_cases hji : j = i <;> simp [hji]
  · rw [Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
      (Pi.single i (1 : ℝ)) t.points hsum (t.points i), Finset.weightedVSubOfPoint_apply]
    simp

end AffineTriangle

section MetricTriangle

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The smallest interior angle `θ_{\min}` of an affine triangle `t` (Corollary 2.10). -/
noncomputable def minAngle (t : Affine.Triangle ℝ P) : ℝ :=
  min (∠ (t.points 1) (t.points 0) (t.points 2))
    (min (∠ (t.points 2) (t.points 1) (t.points 0))
      (∠ (t.points 0) (t.points 2) (t.points 1)))

/-- Definitional unfolding of `minAngle`. -/
theorem minAngle_def (t : Affine.Triangle ℝ P) :
    minAngle t =
      min (∠ (t.points 1) (t.points 0) (t.points 2))
        (min (∠ (t.points 2) (t.points 1) (t.points 0))
          (∠ (t.points 0) (t.points 2) (t.points 1))) := by rfl

/-- `minAngle t` is at most every interior angle `∠ (t.points i) (t.points j) (t.points k)`. -/
theorem minAngle_le_angle (t : Affine.Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    minAngle t ≤ ∠ (t.points i) (t.points j) (t.points k) := by
  rw [minAngle_def]
  simp only [min_le_iff]
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals try exact (hij rfl).elim
  all_goals try exact (hjk rfl).elim
  all_goals try exact (hik rfl).elim
  all_goals first
    | exact Or.inl le_rfl
    | exact Or.inl (angle_comm _ _ _).le
    | exact Or.inr (Or.inl le_rfl)
    | exact Or.inr (Or.inl (angle_comm _ _ _).le)
    | exact Or.inr (Or.inr le_rfl)
    | exact Or.inr (Or.inr (angle_comm _ _ _).le)

private lemma not_collinear_triangle_points (t : Affine.Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ¬ Collinear ℝ ({t.points i, t.points j, t.points k} : Set P) := by
  intro hcol
  have hind : AffineIndependent ℝ ![t.points i, t.points j, t.points k] := by
    have hinj : Function.Injective ![i, j, k] := by
      intro a b hab
      fin_cases a <;> fin_cases b
      all_goals dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hab ⊢
      all_goals first | exact (hij hab).elim | exact (hij hab.symm).elim |
        exact (hjk hab).elim | exact (hjk hab.symm).elim |
        exact (hik hab).elim | exact (hik hab.symm).elim
    have hcomp : t.points ∘ ![i, j, k] = ![t.points i, t.points j, t.points k] := by
      ext m; fin_cases m <;> rfl
    rw [← hcomp]
    exact t.independent.comp_embedding ⟨![i, j, k], hinj⟩
  have hli := affineIndependent_fin_three_iff_linearIndependent_vsub.mp hind
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : t.points i ∈ _)).mp hcol
  obtain ⟨r₁, hr₁⟩ := hv (t.points j) (by simp)
  obtain ⟨r₂, hr₂⟩ := hv (t.points k) (by simp)
  have hjv : t.points j -ᵥ t.points i = r₁ • v := by rw [hr₁, vadd_vsub]
  have hkv : t.points k -ᵥ t.points i = r₂ • v := by rw [hr₂, vadd_vsub]
  have hr₁_ne : r₁ ≠ 0 := by
    intro h0; rw [h0, zero_smul, vsub_eq_zero_iff_eq] at hjv
    exact t.independent.injective.ne hij.symm hjv
  have hsum :
      (∑ m : Fin 2, ![r₂, -r₁] m • ![t.points j -ᵥ t.points i, t.points k -ᵥ t.points i] m) =
        0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hjv, hkv]
    module
  have h0 := Fintype.linearIndependent_iff.mp hli ![r₂, -r₁] hsum 1
  simp [hr₁_ne] at h0

private lemma angle_points_pos (t : Affine.Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    0 < ∠ (t.points i) (t.points j) (t.points k) :=
  EuclideanGeometry.angle_pos_of_not_collinear (not_collinear_triangle_points t hij hjk hik)

private lemma angle_points_lt_pi (t : Affine.Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∠ (t.points i) (t.points j) (t.points k) < Real.pi :=
  EuclideanGeometry.angle_lt_pi_of_not_collinear (not_collinear_triangle_points t hij hjk hik)

/-- The smallest interior angle of any nondegenerate triangle is strictly positive. -/
theorem minAngle_pos (t : Affine.Triangle ℝ P) : 0 < minAngle t :=
  lt_min (angle_points_pos t (by decide) (by decide) (by decide))
    (lt_min (angle_points_pos t (by decide) (by decide) (by decide))
      (angle_points_pos t (by decide) (by decide) (by decide)))

/-- The smallest interior angle of any nondegenerate triangle is at most `π / 3`. -/
theorem minAngle_le_pi_div_three (t : Affine.Triangle ℝ P) : minAngle t ≤ Real.pi / 3 := by
  have h01 : t.points 0 ≠ t.points 1 := t.independent.injective.ne (by decide)
  have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (t.points 2) h01
  have hm0 := minAngle_le_angle t (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
  have hm1 := minAngle_le_angle t (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)
  have hm2 := minAngle_le_angle t (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide)
  linarith

/-- `Real.sin (minAngle t)` is strictly positive for any nondegenerate triangle `t`. -/
theorem sin_minAngle_pos (t : Affine.Triangle ℝ P) : 0 < Real.sin (minAngle t) :=
  Real.sin_pos_of_pos_of_lt_pi (minAngle_pos t)
    ((minAngle_le_pi_div_three t).trans_lt (by linarith [Real.pi_pos]))

/-- **Circumradius law of sines**: for any three distinct vertex indices `i, j, k` of a
nondegenerate triangle `t`, `dist (t.points i) (t.points j) = 2 * t.circumradius * sin ∠_k(t)`. -/
theorem dist_eq_two_mul_circumradius_mul_sin_angle (t : Affine.Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    dist (t.points i) (t.points j) =
      2 * t.circumradius * Real.sin (∠ (t.points i) (t.points k) (t.points j)) := by
  have hbase : dist (t.points 1) (t.points 2) =
      2 * t.circumradius * Real.sin (∠ (t.points 1) (t.points 0) (t.points 2)) := by
    set A := t.points 0
    set B := t.points 1
    set C := t.points 2
    have hABC : AffineIndependent ℝ ![A, B, C] := triangle_affineIndependent t
    set x : V := B -ᵥ A
    set y : V := C -ᵥ A
    set u := ‖B -ᵥ C‖ ^ 2 * innerFactorA A B C
    set v := ‖C -ᵥ A‖ ^ 2 * innerFactorB A B C
    set w := ‖A -ᵥ B‖ ^ 2 * innerFactorC A B C
    have hdet_pos : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2 := gram_det_pos hABC
    have hsum_pos : 0 < u + v + w := circumcenter_weight_sum_pos hABC
    have hsB : innerFactorB A B C = ‖x‖ ^ 2 - ⟪x, y⟫_ℝ := by
      rw [innerFactorB_apply, show C -ᵥ B = y - x from (vsub_sub_vsub_cancel_right C B A).symm,
        show A -ᵥ B = -x from (neg_vsub_eq_vsub_rev B A).symm, inner_sub_left, inner_neg_right,
        inner_neg_right, real_inner_self_eq_norm_sq, real_inner_comm x y]; ring
    have hsC : innerFactorC A B C = ‖y‖ ^ 2 - ⟪x, y⟫_ℝ := by
      rw [innerFactorC_apply, show A -ᵥ C = -y from (neg_vsub_eq_vsub_rev C A).symm,
        show B -ᵥ C = x - y from (vsub_sub_vsub_cancel_right B C A).symm, inner_neg_left,
        inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm x y]; ring
    have hsum_eq : u + v + w = 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2) := by
      dsimp only [u, v, w]
      rw [innerFactorA_apply, hsB, hsC,
        show B -ᵥ C = x - y from (vsub_sub_vsub_cancel_right B C A).symm,
        norm_sub_sq_real, show A -ᵥ B = -x from (neg_vsub_eq_vsub_rev B A).symm, norm_neg]
      ring
    have hv : v = ‖y‖ ^ 2 * (‖x‖ ^ 2 - ⟪x, y⟫_ℝ) := by
      dsimp only [v]; rw [hsB]
    have hw : w = ‖x‖ ^ 2 * (‖y‖ ^ 2 - ⟪x, y⟫_ℝ) := by
      dsimp only [w]
      rw [hsC, show A -ᵥ B = -x from (neg_vsub_eq_vsub_rev B A).symm, norm_neg]
    have hO : t.circumcenter = baryPoint A B C u v w := by
      rw [← baryCircumcenter_eq_circumcenter t, baryCircumcenter_def]
    have hvsubA : t.circumcenter -ᵥ A = ((u + v + w)⁻¹ * v) • x + ((u + v + w)⁻¹ * w) • y := by
      rw [hO, baryPoint_vsub_right A B C A hsum_pos.ne', vsub_self, smul_zero, zero_add]
    have hix : 2 * ⟪x, t.circumcenter -ᵥ A⟫_ℝ = ‖x‖ ^ 2 := by
      rw [hvsubA, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hsum_eq, hv, hw]
      field_simp [hdet_pos.ne']; ring
    have hiy : 2 * ⟪y, t.circumcenter -ᵥ A⟫_ℝ = ‖y‖ ^ 2 := by
      rw [hvsubA, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm x y, hsum_eq, hv, hw]
      field_simp [hdet_pos.ne']; ring
    have hR_sq : 4 * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2) * t.circumradius ^ 2 =
        ‖x‖ ^ 2 * ‖y‖ ^ 2 * ‖x - y‖ ^ 2 := by
      have hR : t.circumradius ^ 2 = ⟪t.circumcenter -ᵥ A, t.circumcenter -ᵥ A⟫_ℝ := by
        rw [← t.dist_circumcenter_eq_circumradius' 0, dist_eq_norm_vsub V,
          real_inner_self_eq_norm_sq]
      rw [hR]
      nth_rw 1 [hvsubA]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hix' : ⟪x, t.circumcenter -ᵥ A⟫_ℝ = ‖x‖ ^ 2 / 2 := by linarith
      have hiy' : ⟪y, t.circumcenter -ᵥ A⟫_ℝ = ‖y‖ ^ 2 / 2 := by linarith
      rw [hix', hiy', norm_sub_sq_real, hsum_eq, hv, hw]
      field_simp [hdet_pos.ne']; ring
    have hcos : ⟪x, y⟫_ℝ = ‖x‖ * ‖y‖ * Real.cos (∠ B A C) := by
      rw [EuclideanGeometry.angle, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm]
      ring
    have hsin_sq : ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2 =
        ‖x‖ ^ 2 * ‖y‖ ^ 2 * Real.sin (∠ B A C) ^ 2 := by
      rw [hcos]
      have hsc : Real.sin (∠ B A C) ^ 2 = 1 - Real.cos (∠ B A C) ^ 2 :=
        Real.sin_sq (∠ B A C)
      rw [hsc]
      ring
    have hBA : B ≠ A := t.independent.injective.ne (by decide)
    have hCA : C ≠ A := t.independent.injective.ne (by decide)
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hBA)
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hCA)
    have hxy_ne : ‖x‖ ^ 2 * ‖y‖ ^ 2 ≠ 0 := by positivity
    have hsq_eq : dist B C ^ 2 = (2 * t.circumradius * Real.sin (∠ B A C)) ^ 2 := by
      have hBC : dist B C = ‖x - y‖ := by
        rw [dist_eq_norm_vsub V B C]
        exact congrArg norm (vsub_sub_vsub_cancel_right B C A).symm
      rw [hBC]
      rw [hsin_sq] at hR_sq
      have hcancel : 4 * Real.sin (∠ B A C) ^ 2 * t.circumradius ^ 2 = ‖x - y‖ ^ 2 := by
        apply mul_left_cancel₀ hxy_ne
        linarith
      linarith
    have hsin_nonneg : 0 ≤ Real.sin (∠ B A C) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _ _) (angle_le_pi _ _ _)
    have hR_nonneg : 0 ≤ t.circumradius := t.circumradius_nonneg
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq_eq
  have hsin0 : 0 < Real.sin (∠ (t.points 1) (t.points 0) (t.points 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (angle_points_pos t (by decide) (by decide) (by decide))
      (angle_points_lt_pi t (by decide) (by decide) (by decide))
  have hlaw1 : dist (t.points 2) (t.points 0) =
      2 * t.circumradius * Real.sin (∠ (t.points 2) (t.points 1) (t.points 0)) := by
    have h := EuclideanGeometry.law_sin (t.points 0) (t.points 1) (t.points 2)
    rw [angle_comm (t.points 0) (t.points 1) (t.points 2),
      angle_comm (t.points 2) (t.points 0) (t.points 1), hbase] at h
    have h' : Real.sin (∠ (t.points 1) (t.points 0) (t.points 2)) * dist (t.points 2) (t.points 0) =
        Real.sin (∠ (t.points 1) (t.points 0) (t.points 2)) *
          (2 * t.circumradius * Real.sin (∠ (t.points 2) (t.points 1) (t.points 0))) := by
      linarith
    exact mul_left_cancel₀ hsin0.ne' h'
  have hlaw2 : dist (t.points 0) (t.points 1) =
      2 * t.circumradius * Real.sin (∠ (t.points 0) (t.points 2) (t.points 1)) := by
    have h := EuclideanGeometry.law_sin (t.points 1) (t.points 2) (t.points 0)
    rw [angle_comm (t.points 1) (t.points 2) (t.points 0),
      angle_comm (t.points 0) (t.points 1) (t.points 2), hlaw1] at h
    have hsin1 : 0 < Real.sin (∠ (t.points 2) (t.points 1) (t.points 0)) :=
      Real.sin_pos_of_pos_of_lt_pi (angle_points_pos t (by decide) (by decide) (by decide))
        (angle_points_lt_pi t (by decide) (by decide) (by decide))
    have h' : Real.sin (∠ (t.points 2) (t.points 1) (t.points 0)) * dist (t.points 0) (t.points 1) =
        Real.sin (∠ (t.points 2) (t.points 1) (t.points 0)) *
          (2 * t.circumradius * Real.sin (∠ (t.points 0) (t.points 2) (t.points 1))) := by
      linarith
    exact mul_left_cancel₀ hsin1.ne' h'
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals try exact (hij rfl).elim
  all_goals try exact (hjk rfl).elim
  all_goals try exact (hik rfl).elim
  · exact hlaw2
  · rw [dist_comm, angle_comm]; exact hlaw1
  · rw [dist_comm, angle_comm]; exact hlaw2
  · exact hbase
  · exact hlaw1
  · rw [dist_comm, angle_comm]; exact hbase

/-- The isoperimetric quotient `J = 12 * sqrt 3 * area / perimeter ^ 2` of a triangle `t`
(Section 4.1). -/
noncomputable def isoperimetricQuotient (t : Affine.Triangle ℝ P) : ℝ :=
  12 * Real.sqrt 3 * t.area / t.perimeter ^ 2

/-- Definitional unfolding of `isoperimetricQuotient`. -/
theorem isoperimetricQuotient_def (t : Affine.Triangle ℝ P) :
    isoperimetricQuotient t = 12 * Real.sqrt 3 * t.area / t.perimeter ^ 2 := by rfl

/-- The isoperimetric quotient of any nondegenerate triangle is strictly positive. -/
theorem isoperimetricQuotient_pos (t : Affine.Triangle ℝ P) :
    0 < isoperimetricQuotient t := by
  rw [isoperimetricQuotient_def]
  have h1 : 0 < 12 * Real.sqrt 3 * t.area := by
    have := t.area_pos
    positivity
  have h2 : 0 < t.perimeter ^ 2 := sq_pos_of_pos t.perimeter_pos
  exact div_pos h1 h2

/-- An equilateral triangle in `ℝ²` has isoperimetric quotient `J = 1` (Section 4.1). -/
theorem isoperimetricQuotient_equilateral
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (ht : t.Equilateral) :
    isoperimetricQuotient t = 1 := by
  obtain ⟨a, ha, hdist⟩ := ht.exists_pos_dist_eq
  have h01 : dist (t.points 0) (t.points 1) = a := hdist 0 1 (by decide)
  have h12 : dist (t.points 1) (t.points 2) = a := hdist 1 2 (by decide)
  have h20 : dist (t.points 2) (t.points 0) = a := hdist 2 0 (by decide)
  have hperim : t.perimeter = 3 * a := by
    rw [t.perimeter_eq_sum, h01, h12, h20]; ring
  have hsemi : t.toPolygon.semiperimeter = (3 / 2) * a := by
    rw [Polygon.semiperimeter_def, ← t.perimeter_def, hperim]; ring
  have he0 : t.toPolygon.edgeLength 0 = a := by
    rw [Polygon.edgeLength_def]; exact h01
  have he1 : t.toPolygon.edgeLength 1 = a := by
    rw [Polygon.edgeLength_def]; exact h12
  have he2 : t.toPolygon.edgeLength 2 = a := by
    rw [Polygon.edgeLength_def]; exact h20
  have hheron := t.heron_sq_eq
  rw [Fin.prod_univ_three, hsemi, he0, he1, he2] at hheron
  have harea_sq : t.area ^ 2 = (Real.sqrt 3 / 4 * a ^ 2) ^ 2 := by
    calc t.area ^ 2 = (3 / 2 * a) * ((3 / 2 * a - a) * (3 / 2 * a - a) * (3 / 2 * a - a)) := hheron
      _ = 3 / 16 * a ^ 4 := by ring
      _ = (Real.sqrt 3 ^ 2 / 16) * a ^ 4 := by rw [Real.sq_sqrt (by norm_num)]
      _ = (Real.sqrt 3 / 4 * a ^ 2) ^ 2 := by ring
  have harea : t.area = Real.sqrt 3 / 4 * a ^ 2 :=
    (sq_eq_sq₀ t.area_pos.le (by positivity)).mp harea_sq
  rw [isoperimetricQuotient_def, harea, hperim]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have ha2 : a ^ 2 ≠ 0 := (sq_pos_of_pos ha).ne'
  calc 12 * Real.sqrt 3 * (Real.sqrt 3 / 4 * a ^ 2) / (3 * a) ^ 2
      = (3 * (Real.sqrt 3 * Real.sqrt 3) * a ^ 2) / (9 * a ^ 2) := by ring
    _ = (9 * a ^ 2) / (9 * a ^ 2) := by rw [hsq3]; ring
    _ = 1 := div_self (by positivity)

end MetricTriangle

end TriangleHelpers

/-! ### Radial basis function kernels (Section 4.3) -/

section RBFKernels

/-- Gaussian radial kernel `φ(r) = exp(-(r / ℓ)^2)` with shape scale `ℓ` (Section 4.3). -/
noncomputable def gaussianKernel (ℓ r : ℝ) : ℝ :=
  Real.exp (-(r / ℓ) ^ 2)

/-- Definitional unfolding of `gaussianKernel`. -/
theorem gaussianKernel_def :
    gaussianKernel = fun ℓ r : ℝ ↦ Real.exp (-(r / ℓ) ^ 2) := by rfl

/-- Pointwise evaluation of `gaussianKernel`. -/
@[simp] theorem gaussianKernel_apply (ℓ r : ℝ) :
    gaussianKernel ℓ r = Real.exp (-(r / ℓ) ^ 2) := by rfl

/-- Matérn-5/2 radial kernel
`φ(r) = (1 + sqrt 5 * (r / ℓ) + (5 / 3) * (r / ℓ)^2) * exp(-sqrt 5 * r / ℓ)` (Section 4.3). -/
noncomputable def matern52Kernel (ℓ r : ℝ) : ℝ :=
  (1 + Real.sqrt 5 * (r / ℓ) + (5 / 3) * (r / ℓ) ^ 2) * Real.exp (-Real.sqrt 5 * r / ℓ)

/-- Definitional unfolding of `matern52Kernel`. -/
theorem matern52Kernel_def :
    matern52Kernel =
      fun ℓ r : ℝ ↦
        (1 + Real.sqrt 5 * (r / ℓ) + (5 / 3) * (r / ℓ) ^ 2) *
          Real.exp (-Real.sqrt 5 * r / ℓ) := by rfl

/-- Pointwise evaluation of `matern52Kernel`. -/
@[simp] theorem matern52Kernel_apply (ℓ r : ℝ) :
    matern52Kernel ℓ r =
      (1 + Real.sqrt 5 * (r / ℓ) + (5 / 3) * (r / ℓ) ^ 2) *
        Real.exp (-Real.sqrt 5 * r / ℓ) := by rfl

/-- Wendland-C² radial kernel `φ(r) = max(1 - r / ℓ, 0)^4 * (4 * (r / ℓ) + 1)` defined via the
canonical `Wendland.wendlandPhi31` kernel (Section 4.3). -/
noncomputable def wendlandC2Kernel (ℓ r : ℝ) : ℝ :=
  20 * Wendland.wendlandPhi31 (r / ℓ)

/-- Definitional unfolding of `wendlandC2Kernel`. -/
theorem wendlandC2Kernel_def :
    wendlandC2Kernel = fun ℓ r : ℝ ↦ 20 * Wendland.wendlandPhi31 (r / ℓ) := by rfl

/-- Pointwise evaluation of `wendlandC2Kernel`. -/
@[simp] theorem wendlandC2Kernel_apply (ℓ r : ℝ) :
    wendlandC2Kernel ℓ r = 20 * Wendland.wendlandPhi31 (r / ℓ) := by rfl

/-- Explicit polynomial-cutoff formula for `wendlandC2Kernel` (Section 4.3). -/
theorem wendlandC2Kernel_eq (ℓ r : ℝ) :
    wendlandC2Kernel ℓ r = max (1 - r / ℓ) 0 ^ 4 * (4 * (r / ℓ) + 1) := by
  rw [wendlandC2Kernel_apply, Wendland.wendlandPhi31_eq]
  ring

end RBFKernels

end Papers.arxiv_2511_07909
