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

public import PaperLib.MeasureTheory.Geometric.PointwiseDimension
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Extremal Measure Criteria and Fractal Dimension Definitions

Foundational carriers, dyadic cube geometry, guarded logarithmic scale ratios, correlation and
Riesz-energy functionals, correlation/Frostman/lower-Minkowski measure and set dimensions, and
modified lower and upper box-counting dimensions for Falconer and Zhang's study of Frostman-type
characterizations of fractal dimensions.

## Main declarations

- **Probability measures supported on a set (`MeasureTheory`)**:
  `probMeasuresOn`, `probMeasuresOn_def`,
  `mem_probMeasuresOn_iff`, `measure_eq_one_of_mem_probMeasuresOn`,
  `mem_probMeasuresOn_iff_measure_eq_one`,
  `mem_probMeasuresOn_iff_support_subset`, `probMeasuresOn_mono`,
  `probMeasuresOn_empty`, `dirac_mem_probMeasuresOn`,
  `nonempty_probMeasuresOn_iff`.
- **Full-lattice half-open Euclidean dyadic cubes (`Metric`)**:
  `euclideanDyadicCube`, `euclideanDyadicCubes`, `euclideanDyadicIndexOf`,
  `euclideanDyadicCubeOf`, `measurableSet_euclideanDyadicCube`,
  `nonempty_euclideanDyadicCube`, `isBounded_euclideanDyadicCube`,
  `closure_euclideanDyadicCube`, `interior_euclideanDyadicCube`,
  `mem_euclideanDyadicCube_iff_eq_indexOf`, `mem_euclideanDyadicCubeOf_self`,
  `eq_of_mem_euclideanDyadicCube`, `eq_euclideanDyadicCubeOf_of_mem`,
  `pairwiseDisjoint_euclideanDyadicCube`, `iUnion_euclideanDyadicCube_eq_univ`,
  `subset_or_disjoint_euclideanDyadicCube`, `diam_euclideanDyadicCube_le`,
  `volume_euclideanDyadicCube`, `adjacentDyadicEmb`, `adjacentDyadicIndices`,
  `card_adjacentDyadicIndices`,
  `closedBall_subset_interior_biUnion_adjacentDyadicIndices`,
  `mem_interior_biUnion_adjacentDyadicIndices`,
  `exists_finset_card_eq_two_pow_closedBall_subset_interior_biUnion`.
- **Guarded logarithmic scale ratios (`MeasureTheory`)**:
  `scaleLogRatio`, `dyadicLogRatio`,
  `scaleLogRatio_of_ne`, `scaleLogRatio_anti_left`,
  `ofReal_le_scaleLogRatio_of_le_rpow`,
  `lt_rpow_of_ofReal_lt_scaleLogRatio`,
  `scaleLogRatio_le_ofReal_of_rpow_le`,
  `rpow_lt_of_scaleLogRatio_lt_ofReal`, `dyadicLogRatio_of_ne`,
  `dyadicLogRatio_anti_left`, `ofReal_le_dyadicLogRatio_of_le_rpow`,
  `lt_rpow_of_ofReal_lt_dyadicLogRatio`,
  `scaleLogRatio_measure_ball_eq_pointwiseDimRatio`.
- **Correlation integrals, Riesz energy, and correlation/Frostman dimensions
  (`MeasureTheory`, `Metric`)**:
  `ballCorrelation`, `ballCorrelation_mono_radius`,
  `ballCorrelation_le_one`, `upperSemicontinuous_measure_closedBall`,
  `measurable_measure_closedBall`, `ballCorrelation_toReal`,
  `ballCorrelation_eq_prod`, `rieszEnergy`,
  `lowerCorrelationDim`, `upperCorrelationDim`,
  `HasCorrelationDim`, `lowerCorrelationDim_le_upperCorrelationDim`,
  `frostmanDim`, `lowerMinkowskiDimMeasure`,
  `lowerCorrelationDimSet`, `upperCorrelationDimSet`,
  `HasCorrelationDimSet`, `lowerCorrelationDimSet_le_upperCorrelationDimSet`,
  `lowerCorrelationDimSet_mono`, `upperCorrelationDimSet_mono`,
  `lowerCorrelationDimSet_empty`, `upperCorrelationDimSet_empty`.
- **Modified upper and lower box-counting dimensions (`Metric`)**:
  `modifiedUpperBoxDim`, `modifiedLowerBoxDim`,
  `modifiedLowerBoxDim_le_modifiedUpperBoxDim`, `modifiedLowerBoxDim_mono`,
  `modifiedUpperBoxDim_mono`, `modifiedLowerBoxDim_iUnion`,
  `modifiedLowerBoxDim_union`, `modifiedUpperBoxDim_iUnion`,
  `modifiedUpperBoxDim_union`, `modifiedLowerBoxDim_eq_zero_of_countable`,
  `modifiedUpperBoxDim_eq_zero_of_countable`, `modifiedUpperBoxDim_eq_iInf_cover`,
  `modifiedLowerBoxDim_eq_iInf_cover`, `modifiedLowerBoxDim_le_lowerBoxDim`,
  `modifiedUpperBoxDim_le_upperBoxDim`, `dimH_le_modifiedLowerBoxDim`.
- **Domain-authentic witnesses on `EuclideanSpace ℝ (Fin 1)`**:
  `ballCorrelation_dirac`, `lowerCorrelationDim_dirac`,
  `upperCorrelationDim_dirac`, `hasCorrelationDim_dirac`,
  `exists_hasCorrelationDim_euclideanOne`,
  `exists_not_hasCorrelationDim_euclideanOne`,
  `lowerCorrelationDimSet_singleton`, `upperCorrelationDimSet_singleton`,
  `hasCorrelationDimSet_singleton`, `exists_hasCorrelationDimSet_euclideanOne`,
  `exists_not_hasCorrelationDimSet_euclideanOne`,
  `modifiedLowerBoxDim_closure_unitCube_euclideanOne`,
  `modifiedUpperBoxDim_closure_unitCube_euclideanOne`,
  `modifiedLowerBoxDim_singleton_ne_unitCube_euclideanOne`.

## Source correspondence

Corresponds to `FalconerZhang-MZ-05-01-26.tex`:
- Section 1.1 (`\label{frostdim}`, `\label{intballs}`, lines 176–185): `probMeasuresOn`,
  `ballCorrelation`, `ballCorrelation_eq_prod`.
- Section 1.2 (lines 195–196), Section 2.4 (`\label{rknk}`, line 604), Section 3.2 (line 773):
  `euclideanDyadicCube`, `euclideanDyadicCubes`, `euclideanDyadicIndexOf`, `euclideanDyadicCubeOf`,
  `subset_or_disjoint_euclideanDyadicCube`, `adjacentDyadicIndices`,
  `closedBall_subset_interior_biUnion_adjacentDyadicIndices`,
  `exists_finset_card_eq_two_pow_closedBall_subset_interior_biUnion`.
- Section 2.1 (`\label{lcdm}`, `\label{ucdm}`, `\label{lcds}`, `\label{ucds}`, `\label{energy}`,
  lines 211–318): `rieszEnergy`, `lowerCorrelationDim`, `upperCorrelationDim`, `HasCorrelationDim`,
  `lowerCorrelationDimSet`, `upperCorrelationDimSet`, `HasCorrelationDimSet`, `frostmanDim`,
  `lowerMinkowskiDimMeasure`.
- Section 2.3.1 (`\label{mpddef}`, line 426) & Section 2.4 (lines 462–464):
  `modifiedUpperBoxDim`, `modifiedLowerBoxDim`, `modifiedUpperBoxDim_eq_iInf_cover`,
  `modifiedLowerBoxDim_eq_iInf_cover`, `dimH_le_modifiedLowerBoxDim`,
  `modifiedLowerBoxDim_le_lowerBoxDim`.

## Formalization notes

- Section 2.1 (line 317): the displayed formula for $\underline{\dim}_{\mathrm{M}} \mu$ writes
  $\sup_{x \in \mathbb{R}^d}$ instead of $\sup_{x \in \mathrm{spt}\,\mu}$ (cf. Falconer, Fraser,
  and Käenmäki 2023); for every finite Borel measure $\mu$ on $\mathbb{R}^d$ ($d \ge 1$) and every
  $r > 0$, $\inf_{x \in \mathbb{R}^d} \mu(\overline{B}(x, r)) = 0$ so the literal supremum over
  $x \in \mathbb{R}^d$ is identically $\infty$. `lowerMinkowskiDimMeasure` restricts
  the supremum to $x \in \mu.\mathrm{support}$; see `README.md#formalization-notes` and
  `ErrataCounterexamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2505_21217

open Bornology Filter Function MeasureTheory Metric Set
open scoped ENNReal MeasureTheory NNReal Topology

/-! ### 1. Probability Measures Supported on a Set -/


section ProbMeasuresOn

variable {X : Type*} [MeasurableSpace X]

/-- The set $\mathcal{P}(E)$ of probability measures on $X$ supported on $E \subseteq X$ in the
sense that $\mu(E^c) = 0$. -/
def probMeasuresOn (E : Set X) : Set (Measure X) := {μ | IsProbabilityMeasure μ ∧ μ Eᶜ = 0}

theorem probMeasuresOn_def (E : Set X) :
    probMeasuresOn E = {μ | IsProbabilityMeasure μ ∧ μ Eᶜ = 0} := rfl

@[simp, grind =] theorem mem_probMeasuresOn_iff {E : Set X} {μ : Measure X} :
    μ ∈ probMeasuresOn E ↔ IsProbabilityMeasure μ ∧ μ Eᶜ = 0 := Iff.rfl

/-- Every measure in `probMeasuresOn E` assigns full measure $1$ to $E$. -/
theorem measure_eq_one_of_mem_probMeasuresOn {E : Set X} {μ : Measure X}
    (hμ : μ ∈ probMeasuresOn E) : μ E = 1 := by
  rcases hμ with ⟨hprob, hcompl⟩
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
    _ = μ (E ∪ Eᶜ) := by rw [Set.union_compl_self]
    _ ≤ μ E + μ Eᶜ := measure_union_le E Eᶜ
    _ = μ E := by rw [hcompl, add_zero]

/-- For a measurable set $E$, $\mu \in \mathcal{P}(E)$ holds iff $\mu$ is a probability measure
with $\mu(E) = 1$. -/
theorem mem_probMeasuresOn_iff_measure_eq_one {E : Set X} (hE : MeasurableSet E) {μ : Measure X} :
    μ ∈ probMeasuresOn E ↔ IsProbabilityMeasure μ ∧ μ E = 1 := by
  refine ⟨fun h ↦ ⟨h.1, measure_eq_one_of_mem_probMeasuresOn h⟩, fun ⟨hprob, hE1⟩ ↦ ⟨hprob, ?_⟩⟩
  rw [measure_compl hE (measure_ne_top μ E), measure_univ, hE1, tsub_self]

/-- Subset monotonicity of `probMeasuresOn`. -/
@[gcongr] theorem probMeasuresOn_mono {E F : Set X} (hEF : E ⊆ F) :
    probMeasuresOn E ⊆ probMeasuresOn F :=
  fun _ ⟨hprob, hE⟩ ↦ ⟨hprob, measure_mono_null (Set.compl_subset_compl.mpr hEF) hE⟩

@[simp] theorem probMeasuresOn_empty : probMeasuresOn (∅ : Set X) = ∅ := by
  ext μ
  simp only [mem_probMeasuresOn_iff, Set.compl_empty, Set.mem_empty_iff_false, iff_false, not_and]
  intro _; rw [measure_univ]; exact one_ne_zero

/-- On a measurable singleton space, $\delta_x \in \mathcal{P}(E)$ whenever $x \in E$. -/
theorem dirac_mem_probMeasuresOn [MeasurableSingletonClass X] {E : Set X} {x : X} (hx : x ∈ E) :
    Measure.dirac x ∈ probMeasuresOn E := by
  refine ⟨inferInstance, ?_⟩; rw [Measure.dirac_apply]; simp [hx]

/-- On a measurable singleton space, $\mathcal{P}(E)$ is nonempty iff $E$ is nonempty. -/
@[simp] theorem nonempty_probMeasuresOn_iff [MeasurableSingletonClass X] {E : Set X} :
    (probMeasuresOn E).Nonempty ↔ E.Nonempty := by
  refine ⟨fun ⟨μ, hμ⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨Measure.dirac x, dirac_mem_probMeasuresOn hx⟩⟩
  by_contra hE; rw [Set.not_nonempty_iff_eq_empty.mp hE, probMeasuresOn_empty] at hμ; exact hμ

end ProbMeasuresOn

/-- On a second-countable topological measurable space, $\mu \in \mathcal{P}(E)$ for closed $E$ iff
$\mu$ is a probability measure whose topological support is contained in $E$. -/
theorem mem_probMeasuresOn_iff_support_subset {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] {E : Set X} (hE : IsClosed E)
    {μ : Measure X} :
    μ ∈ probMeasuresOn E ↔ IsProbabilityMeasure μ ∧ μ.support ⊆ E :=
  ⟨fun ⟨hprob, hcompl⟩ ↦ ⟨hprob, Measure.support_subset_of_isClosed hE hcompl⟩,
    fun ⟨hprob, hsub⟩ ↦
      ⟨hprob, measure_mono_null (Set.compl_subset_compl.mpr hsub) Measure.measure_compl_support⟩⟩


/-! ### 2. Full-Lattice Half-Open Dyadic Cubes in Euclidean Space -/


section EuclideanDyadicCubes

variable {d : ℕ}

/-- The $n$-th level half-open dyadic cube $\prod_{i=1}^d (j_i 2^{-n}, (j_i + 1) 2^{-n}]$ in
`EuclideanSpace ℝ (Fin d)`. -/
def euclideanDyadicCube (n : ℕ) (j : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Ioc ((j i : ℝ) * (2 : ℝ)⁻¹ ^ n) (((j i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n)}

theorem euclideanDyadicCube_def (n : ℕ) (j : Fin d → ℤ) :
    euclideanDyadicCube n j =
      {x | ∀ i : Fin d,
        x i ∈ Set.Ioc ((j i : ℝ) * (2 : ℝ)⁻¹ ^ n) (((j i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n)} := rfl

@[simp, grind =] theorem mem_euclideanDyadicCube_iff {n : ℕ} {j : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanDyadicCube n j ↔
      ∀ i : Fin d,
        x i ∈ Set.Ioc ((j i : ℝ) * (2 : ℝ)⁻¹ ^ n) (((j i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n) := Iff.rfl

/-- The family $\mathcal{D}_n$ of all $n$-th level half-open dyadic cubes in $\mathbb{R}^d$. -/
def euclideanDyadicCubes (d n : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  Set.range (euclideanDyadicCube (d := d) n)

theorem euclideanDyadicCubes_def (d n : ℕ) :
    euclideanDyadicCubes d n = Set.range (euclideanDyadicCube (d := d) n) := rfl

@[simp, grind =] theorem mem_euclideanDyadicCubes_iff {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin d))} :
    C ∈ euclideanDyadicCubes d n ↔ ∃ j : Fin d → ℤ, euclideanDyadicCube n j = C := Iff.rfl

theorem euclideanDyadicCube_mem_euclideanDyadicCubes (n : ℕ) (j : Fin d → ℤ) :
    euclideanDyadicCube n j ∈ euclideanDyadicCubes d n := ⟨j, rfl⟩

theorem countable_euclideanDyadicCubes (d n : ℕ) : (euclideanDyadicCubes d n).Countable :=
  Set.countable_range _

/-- Coordinate index tuple $j_i = \lceil x_i 2^n \rceil - 1$ of the unique $n$-th level dyadic cube
containing $x \in \mathbb{R}^d$. -/
noncomputable def euclideanDyadicIndexOf (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun i ↦ ⌈x i * (2 : ℝ) ^ n⌉ - 1

theorem euclideanDyadicIndexOf_def (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDyadicIndexOf n x = fun i ↦ ⌈x i * (2 : ℝ) ^ n⌉ - 1 := rfl

@[simp, grind =] theorem euclideanDyadicIndexOf_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : euclideanDyadicIndexOf n x i = ⌈x i * (2 : ℝ) ^ n⌉ - 1 := rfl

/-- The unique $n$-th level half-open dyadic cube $C_n(x)$ containing $x \in \mathbb{R}^d$. -/
noncomputable def euclideanDyadicCubeOf (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  euclideanDyadicCube n (euclideanDyadicIndexOf n x)

theorem euclideanDyadicCubeOf_def (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDyadicCubeOf n x = euclideanDyadicCube n (euclideanDyadicIndexOf n x) := rfl

theorem euclideanDyadicCubeOf_mem_euclideanDyadicCubes (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDyadicCubeOf n x ∈ euclideanDyadicCubes d n := ⟨euclideanDyadicIndexOf n x, rfl⟩

private lemma euclideanDyadicCube_eq_preimage_pi (n : ℕ) (j : Fin d → ℤ) :
    euclideanDyadicCube n j =
      (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹'
        (Set.univ.pi fun i : Fin d ↦
          Set.Ioc ((j i : ℝ) * (2 : ℝ)⁻¹ ^ n) (((j i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n)) := by
  ext x; simp [euclideanDyadicCube_def]

private lemma mem_Ioc_mul_two_inv_pow_iff {a b y : ℝ} {n : ℕ} :
    y ∈ Set.Ioc (a * (2 : ℝ)⁻¹ ^ n) (b * (2 : ℝ)⁻¹ ^ n) ↔
      a < y * (2 : ℝ) ^ n ∧ y * (2 : ℝ) ^ n ≤ b := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hinv : (2 : ℝ)⁻¹ ^ n = ((2 : ℝ) ^ n)⁻¹ := inv_pow 2 n
  rw [Set.mem_Ioc, hinv]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by simpa [inv_mul_cancel_right₀ hpow.ne'] using
      mul_lt_mul_of_pos_right h1 hpow,
    by simpa [inv_mul_cancel_right₀ hpow.ne'] using mul_le_mul_of_nonneg_right h2 hpow.le⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by simpa [mul_inv_cancel_right₀ hpow.ne'] using
      mul_lt_mul_of_pos_right h1 (inv_pos.mpr hpow),
    by simpa [mul_inv_cancel_right₀ hpow.ne'] using
      mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hpow.le)⟩⟩

/-- Every half-open dyadic cube in `EuclideanSpace ℝ (Fin d)` is Borel measurable. -/
theorem measurableSet_euclideanDyadicCube (n : ℕ) (j : Fin d → ℤ) :
    MeasurableSet (euclideanDyadicCube n j) := by
  have heq : euclideanDyadicCube n j = ⋂ i : Fin d, (EuclideanSpace.proj i) ⁻¹'
      Set.Ioc ((j i : ℝ) * (2 : ℝ)⁻¹ ^ n) (((j i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n) := by
    ext x; simp [euclideanDyadicCube_def]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ioc.preimage (EuclideanSpace.proj i).continuous.measurable

/-- Every half-open dyadic cube in `EuclideanSpace ℝ (Fin d)` is nonempty. -/
theorem nonempty_euclideanDyadicCube (n : ℕ) (j : Fin d → ℤ) :
    (euclideanDyadicCube n j).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun i : Fin d ↦ ((j i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n), fun _ ↦ ?_⟩
  have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  exact ⟨by nlinarith, le_rfl⟩

private lemma dist_le_of_mem_euclideanDyadicCube {n : ℕ} {j : Fin d → ℤ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ euclideanDyadicCube n j)
    (hy : y ∈ euclideanDyadicCube n j) :
    dist x y ≤ Real.sqrt d * (2 : ℝ)⁻¹ ^ n := by
  have hcoord : ∀ i : Fin d, ‖(x - y) i‖ ^ 2 ≤ ((2 : ℝ)⁻¹ ^ n) ^ 2 := fun i ↦ by
    have hxi := (hx i).1; have hxi' := (hx i).2; have hyi := (hy i).1; have hyi' := (hy i).2
    have habs : |x i - y i| ≤ (2 : ℝ)⁻¹ ^ n := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [dist_eq_norm]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin d, ‖(x - y) i‖ ^ 2
      ≤ ∑ _i : Fin d, ((2 : ℝ)⁻¹ ^ n) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (Real.sqrt d * (2 : ℝ)⁻¹ ^ n) ^ 2 := by
        simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]

/-- Every half-open dyadic cube in `EuclideanSpace ℝ (Fin d)` is metrically bounded. -/
theorem isBounded_euclideanDyadicCube (n : ℕ) (j : Fin d → ℤ) :
    Bornology.IsBounded (euclideanDyadicCube n j) :=
  Metric.isBounded_iff.mpr
    ⟨Real.sqrt d * (2 : ℝ)⁻¹ ^ n, fun _ hx _ hy ↦ dist_le_of_mem_euclideanDyadicCube hx hy⟩

/-- The diameter of an $n$-th level dyadic cube in $\mathbb{R}^d$ is $\le \sqrt{d} \, 2^{-n}$. -/
theorem diam_euclideanDyadicCube_le (n : ℕ) (j : Fin d → ℤ) :
    Metric.diam (euclideanDyadicCube (d := d) n j) ≤ Real.sqrt d * (2 : ℝ)⁻¹ ^ n :=
  Metric.diam_le_of_forall_dist_le (by positivity) fun _ hx _ hy ↦
    dist_le_of_mem_euclideanDyadicCube hx hy

/-- The closure of `euclideanDyadicCube n j` is $\prod_{i=1}^d [j_i 2^{-n}, (j_i + 1) 2^{-n}]$. -/
theorem closure_euclideanDyadicCube (n : ℕ) (j : Fin d → ℤ) :
    closure (euclideanDyadicCube n j) =
      {x | ∀ i : Fin d,
        x i ∈ Set.Icc ((j i : ℝ) * (2 : ℝ)⁻¹ ^ n) (((j i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n)} := by
  have hlt : ∀ i : Fin d, (j i : ℝ) * (2 : ℝ)⁻¹ ^ n < ((j i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n := fun i ↦ by
    have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
    nlinarith
  rw [euclideanDyadicCube_eq_preimage_pi, ← Homeomorph.preimage_closure, closure_pi_set]
  ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq]
  exact forall_congr' fun i ↦ by rw [closure_Ioc (hlt i).ne]; rfl

/-- The interior of `euclideanDyadicCube n j` is $\prod_{i=1}^d (j_i 2^{-n}, (j_i + 1) 2^{-n})$. -/
theorem interior_euclideanDyadicCube (n : ℕ) (j : Fin d → ℤ) :
    interior (euclideanDyadicCube n j) =
      {x | ∀ i : Fin d,
        x i ∈ Set.Ioo ((j i : ℝ) * (2 : ℝ)⁻¹ ^ n) (((j i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n)} := by
  rw [euclideanDyadicCube_eq_preimage_pi, ← Homeomorph.preimage_interior,
    interior_pi_set Set.finite_univ]
  ext x; simp [interior_Ioc]

/-- Characterization `x ∈ euclideanDyadicCube n j ↔ j = euclideanDyadicIndexOf n x`. -/
theorem mem_euclideanDyadicCube_iff_eq_indexOf {n : ℕ} {j : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanDyadicCube n j ↔ j = euclideanDyadicIndexOf n x := by
  rw [mem_euclideanDyadicCube_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [mem_Ioc_mul_two_inv_pow_iff, euclideanDyadicIndexOf_apply]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hj ↦ ⟨Int.lt_ceil.mp (by omega), ?_⟩⟩
  · have hc1 : j i < ⌈x i * (2 : ℝ) ^ n⌉ := Int.lt_ceil.mpr h1
    have hc2 : ⌈x i * (2 : ℝ) ^ n⌉ ≤ j i + 1 := Int.ceil_le.mpr (by exact_mod_cast h2)
    omega
  · exact_mod_cast Int.ceil_le.mp (show ⌈x i * (2 : ℝ) ^ n⌉ ≤ j i + 1 by omega)

@[simp] theorem mem_euclideanDyadicCubeOf_self (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ euclideanDyadicCubeOf n x := mem_euclideanDyadicCube_iff_eq_indexOf.mpr rfl

/-- Uniqueness of the dyadic index containing $x$. -/
theorem eq_of_mem_euclideanDyadicCube {n : ℕ} {j₁ j₂ : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} (h₁ : x ∈ euclideanDyadicCube n j₁)
    (h₂ : x ∈ euclideanDyadicCube n j₂) : j₁ = j₂ :=
  (mem_euclideanDyadicCube_iff_eq_indexOf.mp h₁).trans
    (mem_euclideanDyadicCube_iff_eq_indexOf.mp h₂).symm

/-- Uniqueness of the $n$-th level dyadic cube in $\mathcal{D}_n$ containing $x$. -/
theorem eq_euclideanDyadicCubeOf_of_mem {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : C ∈ euclideanDyadicCubes d n) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ C) :
    C = euclideanDyadicCubeOf n x := by
  rcases hC with ⟨j, rfl⟩
  rw [euclideanDyadicCubeOf_def, mem_euclideanDyadicCube_iff_eq_indexOf.mp hx]

/-- Distinct $n$-th level dyadic cubes are pairwise disjoint. -/
theorem pairwiseDisjoint_euclideanDyadicCube (n : ℕ) :
    (Set.univ : Set (Fin d → ℤ)).PairwiseDisjoint (euclideanDyadicCube (d := d) n) :=
  fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    hne (eq_of_mem_euclideanDyadicCube hx₁ hx₂)

/-- The $n$-th level half-open dyadic cubes partition `EuclideanSpace ℝ (Fin d)`. -/
@[simp] theorem iUnion_euclideanDyadicCube_eq_univ (n : ℕ) :
    (⋃ j : Fin d → ℤ, euclideanDyadicCube (d := d) n j) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x ↦
    Set.mem_iUnion.mpr ⟨euclideanDyadicIndexOf n x, mem_euclideanDyadicCubeOf_self n x⟩

/-- Nesting dichotomy: for $m \le n$, any $n$-th level cube is contained in or disjoint from any
$m$-th level cube. -/
theorem subset_or_disjoint_euclideanDyadicCube {m n : ℕ} (hmn : m ≤ n)
    (j' : Fin d → ℤ) (j : Fin d → ℤ) :
    euclideanDyadicCube n j' ⊆ euclideanDyadicCube m j ∨
      Disjoint (euclideanDyadicCube n j') (euclideanDyadicCube m j) := by
  by_cases hdisj : Disjoint (euclideanDyadicCube n j') (euclideanDyadicCube m j)
  · exact Or.inr hdisj
  refine Or.inl fun x hx i ↦ ?_
  obtain ⟨z, hz_n, hz_m⟩ := Set.not_disjoint_iff.mp hdisj
  set k := n - m
  have hpow_k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hscale : (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  have hz_ni := mem_Ioc_mul_two_inv_pow_iff.mp (hz_n i)
  have hz_mi := mem_Ioc_mul_two_inv_pow_iff.mp (hz_m i)
  have hxi := mem_Ioc_mul_two_inv_pow_iff.mp (hx i)
  rw [mem_Ioc_mul_two_inv_pow_iff]
  have hz_m_lo : ((j i * (2 : ℤ) ^ k : ℤ) : ℝ) < z i * (2 : ℝ) ^ n := by
    simpa [hscale, mul_assoc] using mul_lt_mul_of_pos_right hz_mi.1 hpow_k
  have hz_m_hi : z i * (2 : ℝ) ^ n ≤ (((j i + 1) * (2 : ℤ) ^ k : ℤ) : ℝ) := by
    simpa [hscale, mul_assoc] using mul_le_mul_of_nonneg_right hz_mi.2 hpow_k.le
  have hint_lo : j i * (2 : ℤ) ^ k ≤ j' i := by
    have : j i * (2 : ℤ) ^ k < j' i + 1 :=
      Int.cast_lt.mp ((hz_m_lo.trans_le hz_ni.2).trans_eq (by push_cast; rfl))
    omega
  have hint_hi : j' i + 1 ≤ (j i + 1) * (2 : ℤ) ^ k := by
    have : j' i < (j i + 1) * (2 : ℤ) ^ k := Int.cast_lt.mp (hz_ni.1.trans_le hz_m_hi)
    omega
  have hle_lo : (j i : ℝ) * (2 : ℝ) ^ k ≤ (j' i : ℝ) := by exact_mod_cast hint_lo
  have hle_hi : (j' i : ℝ) + 1 ≤ ((j i : ℝ) + 1) * (2 : ℝ) ^ k := by exact_mod_cast hint_hi
  exact ⟨lt_of_mul_lt_mul_right
      (by simpa [hscale, mul_assoc] using hle_lo.trans_lt hxi.1) hpow_k.le,
    le_of_mul_le_mul_right (by simpa [hscale, mul_assoc] using hxi.2.trans hle_hi) hpow_k⟩

/-- The $d$-dimensional Lebesgue volume of an $n$-th level dyadic cube is $(2^{-n})^d$. -/
theorem volume_euclideanDyadicCube (n : ℕ) (j : Fin d → ℤ) :
    MeasureTheory.volume (euclideanDyadicCube (d := d) n j) =
      ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ d) := by
  let S : Set (Fin d → ℝ) := Set.univ.pi fun i : Fin d ↦
    Set.Ioc ((j i : ℝ) * (2 : ℝ)⁻¹ ^ n) (((j i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n)
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hpre : euclideanDyadicCube n j = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' S := by
    ext x; simp [S, euclideanDyadicCube_def]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hS.nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  have hlen : ∀ i : Fin d, MeasureTheory.volume
      (Set.Ioc ((j i : ℝ) * (2 : ℝ)⁻¹ ^ n) (((j i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n)) =
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := fun _ ↦ by rw [Real.volume_Ioc]; congr 1; ring
  simp_rw [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n)]

/-- Coordinate embedding of `{false, true}^d` into the $2^d$ dyadic indices adjacent to $x$ at
generation $n$. -/
noncomputable def adjacentDyadicEmb (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (Fin d → Bool) ↪ (Fin d → ℤ) where
  toFun b i := if b i then ⌊x i * (2 : ℝ) ^ n + 1 / 2⌋ else ⌊x i * (2 : ℝ) ^ n + 1 / 2⌋ - 1
  inj' b₁ b₂ h := funext fun i ↦ by
    have hi := congr_fun h i; dsimp only at hi; revert hi
    generalize ⌊x i * (2 : ℝ) ^ n + 1 / 2⌋ = m
    cases b₁ i <;> cases b₂ i <;> grind

/-- The finset of $2^d$ dyadic index tuples $\prod_{i=1}^d \{k_i - 1, k_i\}$ with
$k_i = \lfloor x_i 2^n + 1 / 2 \rfloor$ surrounding $x$ by at least $2^{-(n + 1)}$. -/
noncomputable def adjacentDyadicIndices (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Finset (Fin d → ℤ) :=
  Finset.univ.map (adjacentDyadicEmb n x)

@[simp] theorem card_adjacentDyadicIndices (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (adjacentDyadicIndices n x).card = 2 ^ d := by simp [adjacentDyadicIndices]

/-- Any closed ball $\overline{B}(x, r)$ of radius $r < 2^{-(n + 1)}$ lies in the interior of the
union of the $2^d$ cubes indexed by `adjacentDyadicIndices n x`. -/
theorem closedBall_subset_interior_biUnion_adjacentDyadicIndices {n : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : r < (2 : ℝ)⁻¹ ^ (n + 1)) :
    Metric.closedBall x r ⊆
      interior (⋃ j ∈ adjacentDyadicIndices n x, euclideanDyadicCube n j) := by
  by_cases hr0 : r < 0
  · rw [Metric.closedBall_eq_empty.mpr hr0]; exact Set.empty_subset _
  push Not at hr0
  let k : Fin d → ℤ := fun i ↦ ⌊x i * (2 : ℝ) ^ n + 1 / 2⌋
  let U : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ i : Fin d,
    y i ∈ Set.Ioo (((k i : ℝ) - 1) * (2 : ℝ)⁻¹ ^ n) (((k i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n)}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ i : Fin d, (EuclideanSpace.proj i) ⁻¹'
        Set.Ioo (((k i : ℝ) - 1) * (2 : ℝ)⁻¹ ^ n) (((k i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n) := by
      ext y; simp [U]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
  have hU_sub : U ⊆ ⋃ j ∈ adjacentDyadicIndices n x, euclideanDyadicCube n j := fun y hy ↦ by
    classical
    let b : Fin d → Bool := fun i ↦ decide ((k i : ℝ) * (2 : ℝ)⁻¹ ^ n < y i)
    refine Set.mem_iUnion₂.mpr
      ⟨adjacentDyadicEmb n x b, Finset.mem_map_of_mem _ (Finset.mem_univ b), fun i ↦ ?_⟩
    have hyi := hy i; rw [Set.mem_Ioo] at hyi
    by_cases hcmp : (k i : ℝ) * (2 : ℝ)⁻¹ ^ n < y i
    · have htrue : b i = true := decide_eq_true hcmp
      have hj₀i : adjacentDyadicEmb n x b i = k i := by simp [adjacentDyadicEmb, htrue, k]
      change y i ∈ Set.Ioc ((adjacentDyadicEmb n x b i : ℝ) * (2 : ℝ)⁻¹ ^ n)
        (((adjacentDyadicEmb n x b i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n)
      rw [hj₀i]; exact ⟨hcmp, hyi.2.le⟩
    · push Not at hcmp
      have hfalse : b i = false := decide_eq_false (not_lt.mpr hcmp)
      have hj₀i : adjacentDyadicEmb n x b i = k i - 1 := by simp [adjacentDyadicEmb, hfalse, k]
      change y i ∈ Set.Ioc ((adjacentDyadicEmb n x b i : ℝ) * (2 : ℝ)⁻¹ ^ n)
        (((adjacentDyadicEmb n x b i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n)
      rw [hj₀i]; push_cast; rw [sub_add_cancel]; exact ⟨hyi.1, hcmp⟩
  refine Set.Subset.trans (fun y hy ↦ ?_) (interior_maximal hU_sub hU_open)
  intro i
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hinv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  have hinv_cancel : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by rw [inv_pow, mul_inv_cancel₀ hpow.ne']
  have hdist : |y i - x i| ≤ r := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using (PiLp.norm_apply_le (x := y - x) i).trans hy
  have hhalf : (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ (n + 1) := by
    rw [pow_succ, mul_comm]; norm_num
  have hx_lo : ((k i : ℝ) - 1) * (2 : ℝ)⁻¹ ^ n + (2 : ℝ)⁻¹ ^ (n + 1) ≤ x i := by
    have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (x i * (2 : ℝ) ^ n + 1 / 2)) hinv_pos.le
    calc ((k i : ℝ) - 1) * (2 : ℝ)⁻¹ ^ n + (2 : ℝ)⁻¹ ^ (n + 1)
        = ((k i : ℝ) - 1 / 2) * (2 : ℝ)⁻¹ ^ n := by linarith [hhalf]
      _ ≤ (x i * (2 : ℝ) ^ n + 1 / 2 - 1 / 2) * (2 : ℝ)⁻¹ ^ n := by nlinarith
      _ = x i := by rw [add_sub_cancel_right, mul_assoc, hinv_cancel, mul_one]
  have hx_hi : x i < ((k i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n - (2 : ℝ)⁻¹ ^ (n + 1) := by
    have h1 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x i * (2 : ℝ) ^ n + 1 / 2)) hinv_pos
    calc x i = (x i * (2 : ℝ) ^ n + 1 / 2 - 1 / 2) * (2 : ℝ)⁻¹ ^ n := by
          rw [add_sub_cancel_right, mul_assoc, hinv_cancel, mul_one]
      _ < ((k i : ℝ) + 1 - 1 / 2) * (2 : ℝ)⁻¹ ^ n := by nlinarith
      _ = ((k i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n - (2 : ℝ)⁻¹ ^ (n + 1) := by linarith [hhalf]
  exact Set.mem_Ioo.mpr
    ⟨by linarith [(abs_sub_le_iff.mp hdist).2], by linarith [(abs_sub_le_iff.mp hdist).1]⟩

/-- Every point $x \in \mathbb{R}^d$ lies in the interior of the union of the $2^d$ cubes indexed
by `adjacentDyadicIndices n x`. -/
theorem mem_interior_biUnion_adjacentDyadicIndices (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ interior (⋃ j ∈ adjacentDyadicIndices n x, euclideanDyadicCube n j) :=
  closedBall_subset_interior_biUnion_adjacentDyadicIndices (r := 0) (by positivity)
    (Metric.mem_closedBall_self le_rfl)

/-- $2^d$-adjacent-cube ball-covering lemma: for $r < 2^{-(n + 1)}$, $\overline{B}(x, r)$ lies in
the interior of a union of $2^d$ $n$-th level dyadic cubes. -/
theorem exists_finset_card_eq_two_pow_closedBall_subset_interior_biUnion {n : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : r < (2 : ℝ)⁻¹ ^ (n + 1)) :
    ∃ S : Finset (Fin d → ℤ),
      S.card = 2 ^ d ∧ Metric.closedBall x r ⊆ interior (⋃ j ∈ S, euclideanDyadicCube n j) :=
  ⟨adjacentDyadicIndices n x, card_adjacentDyadicIndices n x,
    closedBall_subset_interior_biUnion_adjacentDyadicIndices hr⟩

end EuclideanDyadicCubes


/-! ### 3. Guarded Logarithmic Scale Ratios -/


section ScaleLogRatio

/-- Guarded logarithmic scale ratio $\log m / \log r \in [0, \infty]$ mapping $m = 0$ to `⊤` and
$m = \infty$ to `0`. -/
noncomputable def scaleLogRatio (m : ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  if m = 0 then ⊤ else if m = ⊤ then 0 else ENNReal.ofReal (Real.log m.toReal / Real.log r)

theorem scaleLogRatio_def (m : ℝ≥0∞) (r : ℝ) :
    scaleLogRatio m r =
      if m = 0 then ⊤ else if m = ⊤ then 0
      else ENNReal.ofReal (Real.log m.toReal / Real.log r) := rfl

@[simp, grind =] theorem scaleLogRatio_zero (r : ℝ) : scaleLogRatio 0 r = ⊤ := by
  simp [scaleLogRatio_def]

@[simp, grind =] theorem scaleLogRatio_top (r : ℝ) : scaleLogRatio ⊤ r = 0 := by
  simp [scaleLogRatio_def]

@[simp, grind =] theorem scaleLogRatio_one (r : ℝ) : scaleLogRatio 1 r = 0 := by
  simp [scaleLogRatio_def]

/-- Evaluation of `scaleLogRatio` when $0 < m < \infty$. -/
theorem scaleLogRatio_of_ne {m : ℝ≥0∞} (h0 : m ≠ 0) (ht : m ≠ ⊤) (r : ℝ) :
    scaleLogRatio m r = ENNReal.ofReal (Real.log m.toReal / Real.log r) := by
  simp [scaleLogRatio_def, h0, ht]

/-- Antitonicity of `scaleLogRatio` in its mass argument for $0 < r < 1$. -/
theorem scaleLogRatio_anti_left {m₁ m₂ : ℝ≥0∞} (hm : m₁ ≤ m₂) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) : scaleLogRatio m₂ r ≤ scaleLogRatio m₁ r := by
  by_cases h₁0 : m₁ = 0
  · rw [h₁0, scaleLogRatio_zero]; exact le_top
  by_cases h₂top : m₂ = ⊤
  · rw [h₂top, scaleLogRatio_top]; exact zero_le
  have h₂0 : m₂ ≠ 0 := fun h ↦ h₁0 (le_antisymm (hm.trans_eq h) zero_le)
  have h₁top : m₁ ≠ ⊤ := ne_top_of_le_ne_top h₂top hm
  rw [scaleLogRatio_of_ne h₂0 h₂top, scaleLogRatio_of_ne h₁0 h₁top]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [div_eq_mul_inv] using mul_le_mul_of_nonpos_right
    (Real.log_le_log (ENNReal.toReal_pos h₁0 h₁top) (ENNReal.toReal_mono h₂top hm))
    (inv_lt_zero.mpr (Real.log_neg hr0 hr1)).le

/-- Upper power-law bound $m \le r^s$ implies `ENNReal.ofReal s ≤ scaleLogRatio m r` for
$0 < r < 1$. -/
theorem ofReal_le_scaleLogRatio_of_le_rpow {m : ℝ≥0∞} {r s : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hm : m ≤ ENNReal.ofReal (r ^ s)) :
    ENNReal.ofReal s ≤ scaleLogRatio m r := by
  by_cases hm0 : m = 0
  · rw [hm0, scaleLogRatio_zero]; exact le_top
  have hmtop : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm
  rw [scaleLogRatio_of_ne hm0 hmtop]
  have htoReal : m.toReal ≤ r ^ s := by
    simpa [ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hr0 s).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  exact ENNReal.ofReal_le_ofReal <| (le_div_iff_of_neg (Real.log_neg hr0 hr1)).mpr <|
    (Real.log_le_log (ENNReal.toReal_pos hm0 hmtop) htoReal).trans_eq (Real.log_rpow hr0 s)

/-- Strict lower bound `ENNReal.ofReal s < scaleLogRatio m r` implies $m < r^s$ for $0 < r < 1$. -/
theorem lt_rpow_of_ofReal_lt_scaleLogRatio {m : ℝ≥0∞} {r s : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (h : ENNReal.ofReal s < scaleLogRatio m r) :
    m < ENNReal.ofReal (r ^ s) := by
  by_cases hm0 : m = 0
  · rw [hm0]; exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr0 s)
  by_cases hmtop : m = ⊤
  · rw [hmtop, scaleLogRatio_top] at h; exact absurd h (not_lt_of_ge zero_le)
  rw [scaleLogRatio_of_ne hm0 hmtop] at h
  by_cases hs0 : 0 ≤ s
  · have hlog : Real.log m.toReal < s * Real.log r := (lt_div_iff_of_neg (Real.log_neg hr0 hr1)).mp
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0).mp h)
    rw [← ENNReal.ofReal_toReal hmtop, ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hr0 s),
      ← Real.log_lt_log_iff (ENNReal.toReal_pos hm0 hmtop) (Real.rpow_pos_of_pos hr0 s),
      Real.log_rpow hr0 s]
    exact hlog
  · push Not at hs0
    rw [ENNReal.ofReal_eq_zero.mpr hs0.le, ENNReal.ofReal_pos] at h
    have hlog : Real.log m.toReal < 0 := by
      have hmul := mul_neg_of_pos_of_neg h (Real.log_neg hr0 hr1)
      rwa [div_mul_cancel₀ _ (Real.log_neg hr0 hr1).ne] at hmul
    have hm_lt_one : m.toReal < 1 := by
      rwa [← Real.log_lt_log_iff (ENNReal.toReal_pos hm0 hmtop) zero_lt_one, Real.log_one]
    have hone_lt : 1 < r ^ s := by simpa using Real.rpow_lt_rpow_of_exponent_gt hr0 hr1 hs0
    rw [← ENNReal.ofReal_toReal hmtop]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hone_lt)).mpr (hm_lt_one.trans hone_lt)

/-- Lower power-law bound $r^s \le m$ implies `scaleLogRatio m r ≤ ENNReal.ofReal s` for
$0 < r < 1$. -/
theorem scaleLogRatio_le_ofReal_of_rpow_le {m : ℝ≥0∞} {r s : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hm : ENNReal.ofReal (r ^ s) ≤ m) :
    scaleLogRatio m r ≤ ENNReal.ofReal s := by
  have hrp : 0 < r ^ s := Real.rpow_pos_of_pos hr0 s
  have hm0 : m ≠ 0 := by
    rintro rfl; exact absurd (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hrp) hm) (lt_irrefl 0)
  by_cases hmtop : m = ⊤
  · rw [hmtop, scaleLogRatio_top]; exact zero_le
  rw [scaleLogRatio_of_ne hm0 hmtop]
  have htoReal : r ^ s ≤ m.toReal := by
    simpa [ENNReal.toReal_ofReal hrp.le] using ENNReal.toReal_mono hmtop hm
  exact ENNReal.ofReal_le_ofReal <| (div_le_iff_of_neg (Real.log_neg hr0 hr1)).mpr <|
    (Real.log_rpow hr0 s).symm.trans_le (Real.log_le_log hrp htoReal)

/-- Strict upper bound `scaleLogRatio m r < ENNReal.ofReal s` implies $r^s < m$ for $0 < r < 1$. -/
theorem rpow_lt_of_scaleLogRatio_lt_ofReal {m : ℝ≥0∞} {r s : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (h : scaleLogRatio m r < ENNReal.ofReal s) :
    ENNReal.ofReal (r ^ s) < m := by
  have hs : 0 < s := ENNReal.ofReal_pos.mp (zero_le.trans_lt h)
  by_cases hm0 : m = 0
  · rw [hm0, scaleLogRatio_zero] at h; exact absurd h (not_lt_of_ge le_top)
  by_cases hmtop : m = ⊤
  · rw [hmtop]; exact ENNReal.ofReal_lt_top
  rw [scaleLogRatio_of_ne hm0 hmtop] at h
  have hlt : Real.log m.toReal / Real.log r < s := by
    by_cases hpos : 0 < Real.log m.toReal / Real.log r
    · exact (ENNReal.ofReal_lt_ofReal_iff hs).mp h
    · exact (le_of_not_gt hpos).trans_lt hs
  have hlog : s * Real.log r < Real.log m.toReal :=
    (div_lt_iff_of_neg (Real.log_neg hr0 hr1)).mp hlt
  rw [← ENNReal.ofReal_toReal hmtop, ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hm0 hmtop),
    ← Real.log_lt_log_iff (Real.rpow_pos_of_pos hr0 s) (ENNReal.toReal_pos hm0 hmtop),
    Real.log_rpow hr0 s]
  exact hlog

/-- Dyadic logarithmic scale ratio $\log m / (-n \log 2) \in [0, \infty]$ at generation $n$. -/
noncomputable def dyadicLogRatio (m : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := scaleLogRatio m ((2 : ℝ)⁻¹ ^ n)

theorem dyadicLogRatio_def (m : ℝ≥0∞) (n : ℕ) :
    dyadicLogRatio m n = scaleLogRatio m ((2 : ℝ)⁻¹ ^ n) := rfl

@[simp, grind =] theorem dyadicLogRatio_zero (n : ℕ) : dyadicLogRatio 0 n = ⊤ := by
  simp [dyadicLogRatio_def]

@[simp, grind =] theorem dyadicLogRatio_top (n : ℕ) : dyadicLogRatio ⊤ n = 0 := by
  simp [dyadicLogRatio_def]

@[simp, grind =] theorem dyadicLogRatio_one (n : ℕ) : dyadicLogRatio 1 n = 0 := by
  simp [dyadicLogRatio_def]

/-- Explicit logarithmic formula for `dyadicLogRatio` when $0 < m < \infty$. -/
theorem dyadicLogRatio_of_ne {m : ℝ≥0∞} (h0 : m ≠ 0) (ht : m ≠ ⊤) (n : ℕ) :
    dyadicLogRatio m n = ENNReal.ofReal (Real.log m.toReal / (-(n : ℝ) * Real.log 2)) := by
  rw [dyadicLogRatio_def, scaleLogRatio_of_ne h0 ht]
  have hlog : Real.log ((2 : ℝ)⁻¹ ^ n) = -(n : ℝ) * Real.log 2 := by
    rw [Real.log_pow, Real.log_inv]; ring
  rw [hlog]

/-- Antitonicity of `dyadicLogRatio` in its mass argument for $1 \le n$. -/
theorem dyadicLogRatio_anti_left {m₁ m₂ : ℝ≥0∞} (hm : m₁ ≤ m₂) {n : ℕ} (hn : 1 ≤ n) :
    dyadicLogRatio m₂ n ≤ dyadicLogRatio m₁ n :=
  scaleLogRatio_anti_left hm (by positivity)
    (pow_lt_one₀ (by positivity) (by norm_num) (Nat.one_le_iff_ne_zero.mp hn))

/-- Upper dyadic power-law bound $m \le (2^{-n})^s$ implies `ENNReal.ofReal s ≤ dyadicLogRatio m n`
for $1 \le n$. -/
theorem ofReal_le_dyadicLogRatio_of_le_rpow {m : ℝ≥0∞} {n : ℕ} {s : ℝ} (hn : 1 ≤ n)
    (hm : m ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ s)) : ENNReal.ofReal s ≤ dyadicLogRatio m n :=
  ofReal_le_scaleLogRatio_of_le_rpow (by positivity)
    (pow_lt_one₀ (by positivity) (by norm_num) (Nat.one_le_iff_ne_zero.mp hn)) hm

/-- Strict lower bound `ENNReal.ofReal s < dyadicLogRatio m n` implies $m < (2^{-n})^s$ for
$1 \le n$. -/
theorem lt_rpow_of_ofReal_lt_dyadicLogRatio {m : ℝ≥0∞} {n : ℕ} {s : ℝ} (hn : 1 ≤ n)
    (h : ENNReal.ofReal s < dyadicLogRatio m n) : m < ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ s) :=
  lt_rpow_of_ofReal_lt_scaleLogRatio (by positivity)
    (pow_lt_one₀ (by positivity) (by norm_num) (Nat.one_le_iff_ne_zero.mp hn)) h

/-- Bridge identifying `scaleLogRatio` on open balls with `MeasureTheory.pointwiseDimRatio`. -/
theorem scaleLogRatio_measure_ball_eq_pointwiseDimRatio {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) (x : X) (r : ℝ) :
    scaleLogRatio (μ (Metric.ball x r)) r = pointwiseDimRatio μ x r := by
  rw [scaleLogRatio_def, pointwiseDimRatio_def, Measure.real_def]

end ScaleLogRatio


/-! ### 4. Correlation Integrals, Riesz Energy, and Correlation/Frostman Dimensions -/


section CorrelationAndEnergy

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The scale-$r$ ball correlation integral $\int \mu(\overline{B}(x, r)) \, \mathrm{d}\mu(x)$. -/
noncomputable def ballCorrelation (μ : Measure X) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, μ (Metric.closedBall x r) ∂μ

theorem ballCorrelation_def (μ : Measure X) (r : ℝ) :
    ballCorrelation μ r = ∫⁻ x, μ (Metric.closedBall x r) ∂μ := rfl

/-- Monotonicity of `ballCorrelation` in the radius $r$. -/
@[gcongr] theorem ballCorrelation_mono_radius {μ : Measure X} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    ballCorrelation μ r₁ ≤ ballCorrelation μ r₂ :=
  lintegral_mono fun _ ↦ measure_mono (Metric.closedBall_subset_closedBall hr)

/-- For a probability measure $\mu$, `ballCorrelation μ r ≤ 1` at every scale $r$. -/
theorem ballCorrelation_le_one (μ : Measure X) [IsProbabilityMeasure μ] (r : ℝ) :
    ballCorrelation μ r ≤ 1 :=
  (lintegral_mono fun _ ↦ prob_le_one).trans_eq (by simp)

/-- For a finite Borel measure $\mu$, $x \mapsto \mu(\overline{B}(x, r))$ is upper
semicontinuous. -/
theorem upperSemicontinuous_measure_closedBall [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (r : ℝ) :
    UpperSemicontinuous (fun x : X ↦ μ (Metric.closedBall x r)) := by
  intro x c hcx; dsimp only at hcx ⊢
  let A : ℕ → Set X := fun n ↦ Metric.closedBall x (r + 1 / ((n : ℝ) + 1))
  have hA_anti : Antitone A := fun m n hmn ↦ Metric.closedBall_subset_closedBall <|
    add_le_add_right (one_div_le_one_div_of_le (by positivity) (by gcongr)) r
  have hA_inter : (⋂ n : ℕ, A n) = Metric.closedBall x r := by
    have ht : Tendsto (fun n : ℕ ↦ r + 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
      simpa using (tendsto_const_nhds (x := r)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
    ext z; simp only [A, Set.mem_iInter, Metric.mem_closedBall]
    exact ⟨fun h ↦ le_of_tendsto_of_tendsto' tendsto_const_nhds ht h, fun h n ↦
      h.trans (le_add_of_nonneg_right (by positivity))⟩
  have htend : Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (Metric.closedBall x r))) := by
    rw [← hA_inter]
    exact tendsto_measure_iInter_atTop
      (fun _ ↦ Metric.isClosed_closedBall.measurableSet.nullMeasurableSet) hA_anti
      ⟨0, measure_ne_top μ _⟩
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hcx)).exists
  refine Metric.mem_nhds_iff.mpr ⟨1 / ((n : ℝ) + 1), by positivity, fun y hy ↦ ?_⟩
  refine (measure_mono fun z hz ↦ ?_).trans_lt hn
  rw [Metric.mem_closedBall] at hz ⊢; rw [Metric.mem_ball] at hy
  linarith [dist_triangle z y x]

/-- For a finite Borel measure $\mu$, $x \mapsto \mu(\overline{B}(x, r))$ is Borel measurable. -/
theorem measurable_measure_closedBall [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (r : ℝ) :
    Measurable (fun x : X ↦ μ (Metric.closedBall x r)) :=
  (upperSemicontinuous_measure_closedBall μ r).measurable

/-- Bochner integral representation of `(ballCorrelation μ r).toReal` for a finite Borel measure. -/
theorem ballCorrelation_toReal [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (r : ℝ) : (ballCorrelation μ r).toReal = ∫ x, (μ (Metric.closedBall x r)).toReal ∂μ :=
  (integral_toReal (measurable_measure_closedBall μ r).aemeasurable
    (Eventually.of_forall fun _ ↦ measure_lt_top μ _)).symm

/-- Product-measure representation:
$\int \mu(\overline{B}(x, r)) \, \mathrm{d}\mu(x) = (\mu \times \mu)\{(x, y) : d(x, y) \le r\}$. -/
theorem ballCorrelation_eq_prod [SecondCountableTopology X] [OpensMeasurableSpace X]
    (μ : Measure X) [SFinite μ] (r : ℝ) :
    ballCorrelation μ r = (μ.prod μ) {p : X × X | dist p.1 p.2 ≤ r} := by
  have hmeas : MeasurableSet {p : X × X | dist p.1 p.2 ≤ r} :=
    (isClosed_le continuous_dist continuous_const).measurableSet
  rw [Measure.prod_apply hmeas, ballCorrelation_def]
  refine lintegral_congr fun x ↦ congrArg μ ?_
  ext y; simp [Metric.mem_closedBall, dist_comm]

/-- The Riesz $s$-energy $\mathcal{E}_s(\mu) = \iint d(x, y)^{-s} \, \mathrm{d}(\mu \times \mu)$. -/
noncomputable def rieszEnergy (μ : Measure X) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ p : X × X, edist p.1 p.2 ^ (-s) ∂(μ.prod μ)

theorem rieszEnergy_def (μ : Measure X) (s : ℝ) :
    rieszEnergy μ s = ∫⁻ p : X × X, edist p.1 p.2 ^ (-s) ∂(μ.prod μ) := rfl

/-- Lower correlation dimension $\underline{\dim}_{\mathrm{C}} \mu$ of a measure $\mu$. -/
noncomputable def lowerCorrelationDim (μ : Measure X) : ℝ≥0∞ :=
  Filter.liminf (fun r : ℝ ↦ scaleLogRatio (ballCorrelation μ r) r) (𝓝[>] 0)

theorem lowerCorrelationDim_def (μ : Measure X) :
    lowerCorrelationDim μ =
      Filter.liminf (fun r : ℝ ↦ scaleLogRatio (ballCorrelation μ r) r) (𝓝[>] 0) := rfl

/-- Upper correlation dimension $\overline{\dim}_{\mathrm{C}} \mu$ of a measure $\mu$. -/
noncomputable def upperCorrelationDim (μ : Measure X) : ℝ≥0∞ :=
  Filter.limsup (fun r : ℝ ↦ scaleLogRatio (ballCorrelation μ r) r) (𝓝[>] 0)

theorem upperCorrelationDim_def (μ : Measure X) :
    upperCorrelationDim μ =
      Filter.limsup (fun r : ℝ ↦ scaleLogRatio (ballCorrelation μ r) r) (𝓝[>] 0) := rfl

/-- Predicate stating that $\mu$ has exact correlation dimension $s \in [0, \infty]$. -/
def HasCorrelationDim (μ : Measure X) (s : ℝ≥0∞) : Prop :=
  lowerCorrelationDim μ = s ∧ upperCorrelationDim μ = s

theorem hasCorrelationDim_def (μ : Measure X) (s : ℝ≥0∞) :
    HasCorrelationDim μ s = (lowerCorrelationDim μ = s ∧ upperCorrelationDim μ = s) := rfl

@[simp, grind =] theorem hasCorrelationDim_iff {μ : Measure X} {s : ℝ≥0∞} :
    HasCorrelationDim μ s ↔ lowerCorrelationDim μ = s ∧ upperCorrelationDim μ = s := Iff.rfl

/-- Lower correlation dimension of a measure is bounded above by its upper correlation dimension. -/
theorem lowerCorrelationDim_le_upperCorrelationDim (μ : Measure X) :
    lowerCorrelationDim μ ≤ upperCorrelationDim μ := Filter.liminf_le_limsup

/-- Frostman dimension $\dim_{\mathrm{F}} \mu$ of a measure $\mu$. -/
noncomputable def frostmanDim (μ : Measure X) : ℝ≥0∞ :=
  Filter.liminf (fun r : ℝ ↦ ⨅ x : X, scaleLogRatio (μ (Metric.closedBall x r)) r) (𝓝[>] 0)

theorem frostmanDim_def (μ : Measure X) :
    frostmanDim μ =
      Filter.liminf (fun r : ℝ ↦ ⨅ x : X, scaleLogRatio (μ (Metric.closedBall x r)) r)
        (𝓝[>] 0) := rfl

/-- Lower Minkowski dimension $\underline{\dim}_{\mathrm{M}} \mu$ of a measure $\mu$, taking the
supremum over $x \in \mathrm{spt}\,\mu$. -/
noncomputable def lowerMinkowskiDimMeasure (μ : Measure X) : ℝ≥0∞ :=
  Filter.liminf (fun r : ℝ ↦ ⨆ x ∈ μ.support, scaleLogRatio (μ (Metric.closedBall x r)) r)
    (𝓝[>] 0)

theorem lowerMinkowskiDimMeasure_def (μ : Measure X) :
    lowerMinkowskiDimMeasure μ =
      Filter.liminf (fun r : ℝ ↦ ⨆ x ∈ μ.support, scaleLogRatio (μ (Metric.closedBall x r)) r)
        (𝓝[>] 0) := rfl

end CorrelationAndEnergy



section SetCorrelationDim

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Lower correlation dimension $\underline{\dim}_{\mathrm{C}} E = \sup_{\mu \in \mathcal{P}(E)}
\underline{\dim}_{\mathrm{C}} \mu$ of $E \subseteq X$. -/
noncomputable def lowerCorrelationDimSet (E : Set X) : ℝ≥0∞ :=
  ⨆ μ ∈ probMeasuresOn E, lowerCorrelationDim μ

theorem lowerCorrelationDimSet_def (E : Set X) :
    lowerCorrelationDimSet E =
      ⨆ μ ∈ probMeasuresOn E, lowerCorrelationDim μ := rfl

/-- Upper correlation dimension $\overline{\dim}_{\mathrm{C}} E = \sup_{\mu \in \mathcal{P}(E)}
\overline{\dim}_{\mathrm{C}} \mu$ of $E \subseteq X$. -/
noncomputable def upperCorrelationDimSet (E : Set X) : ℝ≥0∞ :=
  ⨆ μ ∈ probMeasuresOn E, upperCorrelationDim μ

theorem upperCorrelationDimSet_def (E : Set X) :
    upperCorrelationDimSet E =
      ⨆ μ ∈ probMeasuresOn E, upperCorrelationDim μ := rfl

/-- Predicate stating that $E \subseteq X$ has exact correlation dimension $s \in [0, \infty]$. -/
def HasCorrelationDimSet (E : Set X) (s : ℝ≥0∞) : Prop :=
  lowerCorrelationDimSet E = s ∧ upperCorrelationDimSet E = s

theorem hasCorrelationDimSet_def (E : Set X) (s : ℝ≥0∞) :
    HasCorrelationDimSet E s = (lowerCorrelationDimSet E = s ∧ upperCorrelationDimSet E = s) := rfl

@[simp, grind =] theorem hasCorrelationDimSet_iff {E : Set X} {s : ℝ≥0∞} :
    HasCorrelationDimSet E s ↔ lowerCorrelationDimSet E = s ∧ upperCorrelationDimSet E = s :=
  Iff.rfl

/-- Lower correlation dimension of a set is bounded above by its upper correlation dimension. -/
theorem lowerCorrelationDimSet_le_upperCorrelationDimSet (E : Set X) :
    lowerCorrelationDimSet E ≤ upperCorrelationDimSet E :=
  iSup₂_mono fun μ _ ↦ lowerCorrelationDim_le_upperCorrelationDim μ

@[gcongr] theorem lowerCorrelationDimSet_mono {E F : Set X} (hEF : E ⊆ F) :
    lowerCorrelationDimSet E ≤ lowerCorrelationDimSet F :=
  iSup_le_iSup_of_subset (probMeasuresOn_mono hEF)

@[gcongr] theorem upperCorrelationDimSet_mono {E F : Set X} (hEF : E ⊆ F) :
    upperCorrelationDimSet E ≤ upperCorrelationDimSet F :=
  iSup_le_iSup_of_subset (probMeasuresOn_mono hEF)

@[simp] theorem lowerCorrelationDimSet_empty : lowerCorrelationDimSet (∅ : Set X) = 0 := by
  simp [lowerCorrelationDimSet_def]

@[simp] theorem upperCorrelationDimSet_empty : upperCorrelationDimSet (∅ : Set X) = 0 := by
  simp [upperCorrelationDimSet_def]

end SetCorrelationDim

/-! ### 5. Modified Upper and Lower Box-Counting Dimensions -/

section ModifiedBoxDimGeneral

variable {X : Type*} [PseudoMetricSpace X]

/-- Modified upper box-counting dimension $\overline{\dim}_{\mathrm{MB}} E$ via countable compact
coverings. -/
noncomputable def modifiedUpperBoxDim (E : Set X) : ℝ≥0∞ :=
  ⨅ (K : ℕ → Set X) (_ : ∀ i, IsCompact (K i)) (_ : E ⊆ ⋃ i, K i), ⨆ i, upperBoxDim (K i)

theorem modifiedUpperBoxDim_def (E : Set X) :
    modifiedUpperBoxDim E =
      ⨅ (K : ℕ → Set X) (_ : ∀ i, IsCompact (K i)) (_ : E ⊆ ⋃ i, K i),
        ⨆ i, upperBoxDim (K i) := rfl

/-- Modified lower box-counting dimension $\underline{\dim}_{\mathrm{MB}} E$ via countable compact
coverings. -/
noncomputable def modifiedLowerBoxDim (E : Set X) : ℝ≥0∞ :=
  ⨅ (K : ℕ → Set X) (_ : ∀ i, IsCompact (K i)) (_ : E ⊆ ⋃ i, K i), ⨆ i, lowerBoxDim (K i)

theorem modifiedLowerBoxDim_def (E : Set X) :
    modifiedLowerBoxDim E =
      ⨅ (K : ℕ → Set X) (_ : ∀ i, IsCompact (K i)) (_ : E ⊆ ⋃ i, K i),
        ⨆ i, lowerBoxDim (K i) := rfl

/-- Modified lower box dimension is bounded above by modified upper box dimension. -/
theorem modifiedLowerBoxDim_le_modifiedUpperBoxDim (E : Set X) :
    modifiedLowerBoxDim E ≤ modifiedUpperBoxDim E :=
  iInf_mono fun K ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iSup_mono fun i ↦
    lowerBoxDim_le_upperBoxDim (K i)

private lemma modifiedDim_le_of_cover {dim : Set X → ℝ≥0∞} {E : Set X}
    (K : ℕ → Set X) (hK : ∀ i, IsCompact (K i)) (hEK : E ⊆ ⋃ i, K i) :
    (⨅ (L : ℕ → Set X) (_ : ∀ i, IsCompact (L i)) (_ : E ⊆ ⋃ i, L i), ⨆ i, dim (L i)) ≤
      ⨆ i, dim (K i) :=
  iInf₂_le_of_le K hK (iInf_le _ hEK)

@[gcongr] theorem modifiedLowerBoxDim_mono {E F : Set X} (hEF : E ⊆ F) :
    modifiedLowerBoxDim E ≤ modifiedLowerBoxDim F :=
  le_iInf fun K ↦ le_iInf fun hK ↦ le_iInf fun hFK ↦ modifiedDim_le_of_cover K hK (hEF.trans hFK)

@[gcongr] theorem modifiedUpperBoxDim_mono {E F : Set X} (hEF : E ⊆ F) :
    modifiedUpperBoxDim E ≤ modifiedUpperBoxDim F :=
  le_iInf fun K ↦ le_iInf fun hK ↦ le_iInf fun hFK ↦ modifiedDim_le_of_cover K hK (hEF.trans hFK)

@[simp] theorem modifiedUpperBoxDim_empty : modifiedUpperBoxDim (∅ : Set X) = 0 :=
  le_antisymm
    ((modifiedDim_le_of_cover (fun _ : ℕ ↦ (∅ : Set X)) (fun _ ↦ isCompact_empty)
      (Set.empty_subset _)).trans_eq (by simp [upperBoxDim_empty])) zero_le

@[simp] theorem modifiedLowerBoxDim_empty : modifiedLowerBoxDim (∅ : Set X) = 0 :=
  le_antisymm
    ((modifiedLowerBoxDim_le_modifiedUpperBoxDim _).trans_eq modifiedUpperBoxDim_empty) zero_le

@[simp] theorem modifiedUpperBoxDim_singleton (x : X) : modifiedUpperBoxDim ({x} : Set X) = 0 :=
  le_antisymm
    ((modifiedDim_le_of_cover (fun _ : ℕ ↦ ({x} : Set X)) (fun _ ↦ isCompact_singleton)
      (fun _ hy ↦ Set.mem_iUnion.mpr ⟨0, hy⟩)).trans_eq (by simp [upperBoxDim_singleton])) zero_le

@[simp] theorem modifiedLowerBoxDim_singleton (x : X) : modifiedLowerBoxDim ({x} : Set X) = 0 :=
  le_antisymm
    ((modifiedLowerBoxDim_le_modifiedUpperBoxDim _).trans_eq (modifiedUpperBoxDim_singleton x))
    zero_le

private lemma modifiedDim_iUnion_eq {dim : Set X → ℝ≥0∞} (hdim_empty : dim ∅ = 0)
    {ι : Sort*} [Countable ι] (E : ι → Set X) :
    (⨅ (K : ℕ → Set X) (_ : ∀ n, IsCompact (K n)) (_ : (⋃ i, E i) ⊆ ⋃ n, K n),
        ⨆ n, dim (K n)) =
      ⨆ i, ⨅ (K : ℕ → Set X) (_ : ∀ n, IsCompact (K n)) (_ : E i ⊆ ⋃ n, K n),
        ⨆ n, dim (K n) := by
  let mdim : Set X → ℝ≥0∞ := fun S ↦
    ⨅ (K : ℕ → Set X) (_ : ∀ n, IsCompact (K n)) (_ : S ⊆ ⋃ n, K n), ⨆ n, dim (K n)
  have hmono : ∀ {A B : Set X}, A ⊆ B → mdim A ≤ mdim B := fun hAB ↦
    le_iInf fun K ↦ le_iInf fun hK ↦ le_iInf fun hBK ↦ modifiedDim_le_of_cover K hK (hAB.trans hBK)
  refine le_antisymm ?_ (iSup_le fun i ↦ hmono (Set.subset_iUnion E i))
  by_cases hι : Nonempty ι
  · by_cases htop : (⨆ i, mdim (E i)) = ⊤
    · rw [htop]; exact le_top
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hex : ∀ i : ι, ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ E i ⊆ ⋃ n, K n ∧
        (⨆ n, dim (K n)) < (⨆ j, mdim (E j)) + ε := fun i ↦ by
      simpa only [mdim, iInf_lt_iff, exists_prop] using (le_iSup (fun j ↦ mdim (E j)) i).trans_lt
        (ENNReal.lt_add_right htop (ENNReal.coe_pos.mpr hε).ne')
    choose K hK_comp hK_cov hK_lt using hex
    obtain ⟨p, hp⟩ := exists_surjective_nat (PLift ι × ℕ)
    let L : ℕ → Set X := fun n ↦ K (p n).1.down (p n).2
    have hL_cov : (⋃ i, E i) ⊆ ⋃ n, L n := fun x hx ↦ by
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp (hK_cov i hxi)
      obtain ⟨n, hn⟩ := hp (PLift.up i, m)
      exact Set.mem_iUnion.mpr ⟨n, by simpa [L, hn] using hxm⟩
    refine (modifiedDim_le_of_cover L (fun n ↦ hK_comp (p n).1.down (p n).2) hL_cov).trans
      (iSup_le fun n ↦ ?_)
    exact (le_iSup (fun m ↦ dim (K (p n).1.down m)) (p n).2).trans (hK_lt (p n).1.down).le
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    simp only [Set.iUnion_of_empty, iSup_of_empty, bot_eq_zero]
    exact (modifiedDim_le_of_cover (dim := dim) (fun _ : ℕ ↦ (∅ : Set X)) (fun _ ↦ isCompact_empty)
      (Set.empty_subset _)).trans_eq (by simp [hdim_empty])

/-- Countable union stability of modified lower box-counting dimension. -/
theorem modifiedLowerBoxDim_iUnion {ι : Sort*} [Countable ι] (E : ι → Set X) :
    modifiedLowerBoxDim (⋃ i, E i) = ⨆ i, modifiedLowerBoxDim (E i) :=
  modifiedDim_iUnion_eq lowerBoxDim_empty E

/-- Binary union stability of modified lower box-counting dimension. -/
theorem modifiedLowerBoxDim_union (E F : Set X) :
    modifiedLowerBoxDim (E ∪ F) = max (modifiedLowerBoxDim E) (modifiedLowerBoxDim F) := by
  rw [Set.union_eq_iUnion, modifiedLowerBoxDim_iUnion, iSup_bool_eq]; rfl

/-- Countable union stability of modified upper box-counting dimension. -/
theorem modifiedUpperBoxDim_iUnion {ι : Sort*} [Countable ι] (E : ι → Set X) :
    modifiedUpperBoxDim (⋃ i, E i) = ⨆ i, modifiedUpperBoxDim (E i) :=
  modifiedDim_iUnion_eq upperBoxDim_empty E

/-- Binary union stability of modified upper box-counting dimension. -/
theorem modifiedUpperBoxDim_union (E F : Set X) :
    modifiedUpperBoxDim (E ∪ F) = max (modifiedUpperBoxDim E) (modifiedUpperBoxDim F) := by
  rw [Set.union_eq_iUnion, modifiedUpperBoxDim_iUnion, iSup_bool_eq]; rfl

/-- Every countable set has modified upper box-counting dimension $0$. -/
theorem modifiedUpperBoxDim_eq_zero_of_countable {E : Set X} (hE : E.Countable) :
    modifiedUpperBoxDim E = 0 := by
  have : Countable E := hE.to_subtype
  have heq : E = ⋃ x : E, ({(x : X)} : Set X) := by ext y; simp
  rw [heq, modifiedUpperBoxDim_iUnion]; simp

/-- Every countable set has modified lower box-counting dimension $0$. -/
theorem modifiedLowerBoxDim_eq_zero_of_countable {E : Set X} (hE : E.Countable) :
    modifiedLowerBoxDim E = 0 :=
  le_antisymm ((modifiedLowerBoxDim_le_modifiedUpperBoxDim E).trans_eq
    (modifiedUpperBoxDim_eq_zero_of_countable hE)) zero_le

end ModifiedBoxDimGeneral

section ModifiedBoxDimProper

variable {X : Type*} [PseudoMetricSpace X] [ProperSpace X]

private lemma modifiedDim_eq_iInf_cover {dim : Set X → ℝ≥0∞}
    (hclos : ∀ S : Set X, dim (closure S) = dim S)
    (hunbdd : ∀ {S : Set X}, ¬ Bornology.IsBounded S → dim S = ⊤) (E : Set X) :
    (⨅ (K : ℕ → Set X) (_ : ∀ i, IsCompact (K i)) (_ : E ⊆ ⋃ i, K i), ⨆ i, dim (K i)) =
      ⨅ (A : ℕ → Set X) (_ : E ⊆ ⋃ i, A i), ⨆ i, dim (A i) := by
  refine le_antisymm ?_ (le_iInf fun K ↦ le_iInf fun _ ↦ le_iInf fun hEK ↦ iInf₂_le K hEK)
  refine le_iInf₂ fun A hEA ↦ ?_
  by_cases hbdd : ∀ i, Bornology.IsBounded (A i)
  · refine (modifiedDim_le_of_cover (fun i ↦ closure (A i)) (fun i ↦ (hbdd i).isCompact_closure)
      (hEA.trans (Set.iUnion_mono fun _ ↦ subset_closure))).trans_eq ?_
    simp_rw [hclos]
  · push Not at hbdd; rcases hbdd with ⟨i₀, hi₀⟩
    have htop : (⨆ i, dim (A i)) = ⊤ :=
      top_unique <| (hunbdd hi₀).symm.trans_le (le_iSup (fun i ↦ dim (A i)) i₀)
    rw [htop]; exact le_top

/-- In a proper pseudometric space, `modifiedUpperBoxDim E` equals the infimum over all countable
covers of $E$ of $\sup_i \overline{\dim}_{\mathrm{B}}(A_i)$. -/
theorem modifiedUpperBoxDim_eq_iInf_cover (E : Set X) :
    modifiedUpperBoxDim E = ⨅ (A : ℕ → Set X) (_ : E ⊆ ⋃ i, A i), ⨆ i, upperBoxDim (A i) :=
  modifiedDim_eq_iInf_cover upperBoxDim_closure upperBoxDim_eq_top_of_not_isBounded E

/-- In a proper pseudometric space, `modifiedLowerBoxDim E` equals the infimum over all countable
covers of $E$ of $\sup_i \underline{\dim}_{\mathrm{B}}(A_i)$. -/
theorem modifiedLowerBoxDim_eq_iInf_cover (E : Set X) :
    modifiedLowerBoxDim E = ⨅ (A : ℕ → Set X) (_ : E ⊆ ⋃ i, A i), ⨆ i, lowerBoxDim (A i) :=
  modifiedDim_eq_iInf_cover lowerBoxDim_closure lowerBoxDim_eq_top_of_not_isBounded E

/-- In a proper pseudometric space, $\underline{\dim}_{\mathrm{MB}} E \le
\underline{\dim}_{\mathrm{B}} E$. -/
theorem modifiedLowerBoxDim_le_lowerBoxDim (E : Set X) :
    modifiedLowerBoxDim E ≤ lowerBoxDim E := by
  rw [modifiedLowerBoxDim_eq_iInf_cover]
  have hcov : E ⊆ ⋃ _ : ℕ, E := fun _ hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩
  exact (iInf₂_le (fun _ : ℕ ↦ E) hcov).trans_eq iSup_const

/-- In a proper pseudometric space, $\overline{\dim}_{\mathrm{MB}} E \le
\overline{\dim}_{\mathrm{B}} E$. -/
theorem modifiedUpperBoxDim_le_upperBoxDim (E : Set X) :
    modifiedUpperBoxDim E ≤ upperBoxDim E := by
  rw [modifiedUpperBoxDim_eq_iInf_cover]
  have hcov : E ⊆ ⋃ _ : ℕ, E := fun _ hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩
  exact (iInf₂_le (fun _ : ℕ ↦ E) hcov).trans_eq iSup_const

end ModifiedBoxDimProper

/-- In any metric space, $\dim_{\mathrm{H}} E \le \underline{\dim}_{\mathrm{MB}} E$. -/
theorem dimH_le_modifiedLowerBoxDim {X : Type*} [MetricSpace X] (E : Set X) :
    dimH E ≤ modifiedLowerBoxDim E :=
  le_iInf fun K ↦ le_iInf fun _ ↦ le_iInf fun hEK ↦
    ((dimH_mono hEK).trans_eq (dimH_iUnion K)).trans (iSup_mono fun i ↦ dimH_le_lowerBoxDim (K i))


/-! ### 6. Non-Vacuity & Non-Tautology Witnesses on `EuclideanSpace ℝ (Fin 1)` -/


section CorrelationWitnesses

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

@[simp] theorem ballCorrelation_dirac (x : X) {r : ℝ} (hr : 0 ≤ r) :
    ballCorrelation (Measure.dirac x) r = 1 := by
  rw [ballCorrelation_def, lintegral_dirac' x (measurable_measure_closedBall _ r)]
  exact Measure.dirac_apply_of_mem (Metric.mem_closedBall_self hr)

@[simp] theorem upperCorrelationDim_dirac (x : X) : upperCorrelationDim (Measure.dirac x) = 0 := by
  rw [upperCorrelationDim_def, Filter.limsup_congr
    (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ by
      rw [ballCorrelation_dirac x hr.le, scaleLogRatio_one]), Filter.limsup_const]

@[simp] theorem lowerCorrelationDim_dirac (x : X) : lowerCorrelationDim (Measure.dirac x) = 0 :=
  le_antisymm ((lowerCorrelationDim_le_upperCorrelationDim _).trans_eq
    (upperCorrelationDim_dirac x)) zero_le

/-- Every Dirac mass $\delta_x$ has exact correlation dimension $0$. -/
theorem hasCorrelationDim_dirac (x : X) : HasCorrelationDim (Measure.dirac x) 0 :=
  ⟨lowerCorrelationDim_dirac x, upperCorrelationDim_dirac x⟩

/-- Non-vacuity witness for `HasCorrelationDim` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_hasCorrelationDim_euclideanOne :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 1)),
      μ ∈ probMeasuresOn Set.univ ∧ HasCorrelationDim μ 0 :=
  ⟨Measure.dirac 0, dirac_mem_probMeasuresOn (Set.mem_univ 0), hasCorrelationDim_dirac 0⟩

/-- Non-tautology witness for `HasCorrelationDim` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_not_hasCorrelationDim_euclideanOne :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 1)),
      μ ∈ probMeasuresOn Set.univ ∧ ¬ HasCorrelationDim μ 1 :=
  ⟨Measure.dirac 0, dirac_mem_probMeasuresOn (Set.mem_univ 0), by simp⟩

end CorrelationWitnesses



section SetDimensionWitnesses

@[simp] theorem upperCorrelationDimSet_singleton {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (x : X) : upperCorrelationDimSet ({x} : Set X) = 0 := by
  refine le_antisymm (iSup₂_le fun μ ⟨hprob, hcompl⟩ ↦ ?_) zero_le
  have hcorr : ∀ {r : ℝ}, 0 ≤ r → ballCorrelation μ r = 1 := fun {r} hr ↦ by
    refine le_antisymm (ballCorrelation_le_one μ r) ?_
    have hball : μ (Metric.closedBall x r) = 1 :=
      measure_eq_one_of_mem_probMeasuresOn (probMeasuresOn_mono
        (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self hr)) ⟨hprob, hcompl⟩)
    have hcongr : EqOn (fun y : X ↦ μ (Metric.closedBall y r)) (fun _ ↦ 1) ({x} : Set X) :=
      fun y hy ↦ (congrArg (fun z ↦ μ (Metric.closedBall z r))
        (Set.mem_singleton_iff.mp hy)).trans hball
    calc (1 : ℝ≥0∞) = μ {x} :=
          (measure_eq_one_of_mem_probMeasuresOn ⟨hprob, hcompl⟩).symm
      _ = ∫⁻ _ in ({x} : Set X), (1 : ℝ≥0∞) ∂μ := by simp
      _ = ∫⁻ y in ({x} : Set X), μ (Metric.closedBall y r) ∂μ :=
          (setLIntegral_congr_fun (measurableSet_singleton x) hcongr).symm
      _ ≤ ballCorrelation μ r := setLIntegral_le_lintegral _ _
  rw [upperCorrelationDim_def, Filter.limsup_congr
    (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ by
      rw [hcorr hr.le, scaleLogRatio_one]), Filter.limsup_const]

@[simp] theorem lowerCorrelationDimSet_singleton {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (x : X) : lowerCorrelationDimSet ({x} : Set X) = 0 :=
  le_antisymm ((lowerCorrelationDimSet_le_upperCorrelationDimSet _).trans_eq
    (upperCorrelationDimSet_singleton x)) zero_le

/-- Every singleton $\{x\}$ in a Borel metric space has exact correlation dimension $0$. -/
theorem hasCorrelationDimSet_singleton {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (x : X) : HasCorrelationDimSet ({x} : Set X) 0 :=
  ⟨lowerCorrelationDimSet_singleton x, upperCorrelationDimSet_singleton x⟩

/-- Non-vacuity witness for `HasCorrelationDimSet` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_hasCorrelationDimSet_euclideanOne :
    ∃ E : Set (EuclideanSpace ℝ (Fin 1)), E.Nonempty ∧ HasCorrelationDimSet E 0 :=
  ⟨{0}, Set.singleton_nonempty 0, hasCorrelationDimSet_singleton 0⟩

/-- Non-tautology witness for `HasCorrelationDimSet` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_not_hasCorrelationDimSet_euclideanOne :
    ∃ E : Set (EuclideanSpace ℝ (Fin 1)), E.Nonempty ∧ ¬ HasCorrelationDimSet E 1 :=
  ⟨{0}, Set.singleton_nonempty 0, by simp⟩

private lemma closure_unitCube_eq_image_Icc :
    closure (euclideanDyadicCube (d := 1) 0 0) =
      (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' Set.Icc (0 : ℝ) 1 := by
  rw [closure_euclideanDyadicCube]; ext x
  simp only [Pi.zero_apply, Int.cast_zero, zero_add, pow_zero, mul_one, Set.mem_ofPred_eq,
    Set.mem_image]
  refine ⟨fun hx ↦ ⟨x 0, hx 0, by ext i; fin_cases i; rfl⟩, ?_⟩
  rintro ⟨t, ht, rfl⟩ i; fin_cases i; exact ht

private lemma biLipschitzOnWith_toEuclideanOne (S : Set ℝ) :
    BiLipschitzOnWith 1 1 (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) S := by
  have hiso : Isometry (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) :=
    Isometry.of_dist_eq fun s t ↦ by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]; simp [Real.dist_eq, Real.sqrt_sq_eq_abs]
  exact ⟨hiso.antilipschitzWith.antilipschitzOnWith, hiso.lipschitzWith.lipschitzOnWith⟩

private lemma one_le_dimH_closure_unitCube_euclideanOne :
    (1 : ℝ≥0∞) ≤ dimH (closure (euclideanDyadicCube (d := 1) 0 0)) := by
  have hint : (interior (closure (euclideanDyadicCube (d := 1) 0 0))).Nonempty := by
    refine ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ)), interior_mono subset_closure ?_⟩
    rw [interior_euclideanDyadicCube]; intro i; fin_cases i
    simp only [Pi.zero_apply, Int.cast_zero, zero_add, pow_zero, mul_one, Set.mem_Ioo]; norm_num
  rw [Real.dimH_of_nonempty_interior hint, finrank_euclideanSpace_fin, Nat.cast_one]

/-- The closed unit interval $[0, 1] \subseteq \mathbb{R}^1$ has $\overline{\dim}_{\mathrm{MB}} =
1$. -/
theorem modifiedUpperBoxDim_closure_unitCube_euclideanOne :
    modifiedUpperBoxDim (closure (euclideanDyadicCube (d := 1) 0 0)) = 1 := by
  have hub : upperBoxDim (closure (euclideanDyadicCube (d := 1) 0 0)) = 1 := by
    rw [closure_unitCube_eq_image_Icc,
      (biLipschitzOnWith_toEuclideanOne (Set.Icc 0 1)).upperBoxDim_image, upperBoxDim_Icc_zero_one]
  exact le_antisymm ((modifiedUpperBoxDim_le_upperBoxDim _).trans_eq hub)
    (one_le_dimH_closure_unitCube_euclideanOne.trans
      ((dimH_le_modifiedLowerBoxDim _).trans (modifiedLowerBoxDim_le_modifiedUpperBoxDim _)))

/-- The closed unit interval $[0, 1] \subseteq \mathbb{R}^1$ has $\underline{\dim}_{\mathrm{MB}} =
1$. -/
theorem modifiedLowerBoxDim_closure_unitCube_euclideanOne :
    modifiedLowerBoxDim (closure (euclideanDyadicCube (d := 1) 0 0)) = 1 :=
  le_antisymm
    ((modifiedLowerBoxDim_le_modifiedUpperBoxDim _).trans_eq
      modifiedUpperBoxDim_closure_unitCube_euclideanOne)
    (one_le_dimH_closure_unitCube_euclideanOne.trans (dimH_le_modifiedLowerBoxDim _))

/-- Concrete separation witness on `EuclideanSpace ℝ (Fin 1)` distinguishing $\{0\}$
($\underline{\dim}_{\mathrm{MB}} = 0$) from $[0, 1]$ ($\underline{\dim}_{\mathrm{MB}} = 1$). -/
theorem modifiedLowerBoxDim_singleton_ne_unitCube_euclideanOne :
    modifiedLowerBoxDim ({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1))) = 0 ∧
      modifiedLowerBoxDim (closure (euclideanDyadicCube (d := 1) 0 0)) = 1 :=
  ⟨modifiedLowerBoxDim_singleton 0, modifiedLowerBoxDim_closure_unitCube_euclideanOne⟩

end SetDimensionWitnesses


end Papers.arxiv_2505_21217
