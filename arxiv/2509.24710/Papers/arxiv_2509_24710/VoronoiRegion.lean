module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Elbrächter, Giovanni S. Alberti,
   Matteo Santacesaria, "MAD: Manifold Attracted Diffusion", arXiv:2509.24710 (v3),
   https://arxiv.org/abs/2509.24710. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Papers.arxiv_2509_24710.ExtendedScore

import PaperLib.MeasureTheory.OptimalTransport.SemiDiscreteVoronoi

/-!
# Finite Dirac Mixtures, Voronoi Regions, and Piecewise Weights

This module formalizes finite mixtures of Dirac delta measures on `EuclideanSpace ℝ (Fin d)`,
their Gaussian convolutions, and the associated closed Voronoi cells `W_i` and piecewise Voronoi
weights `z_i(x)` from Lemma 3.3 (`lem:Dirac_mix`) and its accompanying remark in
Elbrächter–Alberti–Santacesaria (`arXiv:2509.24710` v2).

## Main declarations

- `diracMixture`, `diracMixture_def`, `diracMixture_apply`, `isProbabilityMeasure_diracMixture`,
  `integral_diracMixture`, `measureGaussianConv_diracMixture`: finite Dirac mixtures and their
  Gaussian convolutions.
- `voronoiRegion`, `voronoiRegion_def`, `voronoiRegion_eq_setOf`, `mem_voronoiRegion_iff`,
  `isClosed_voronoiRegion`, `exists_mem_voronoiRegion`, `mem_interior_voronoiRegion_iff`,
  `mem_frontier_voronoiRegion_iff`: closed Voronoi cells via `Metric.voronoiCell` and their
  interior and boundary characterizations for injective centers.
- `frontier_voronoiRegion_subset_iUnion_bisector`, `volume_frontier_voronoiRegion_eq_zero`,
  `ae_not_mem_frontier_voronoiRegion`, `ae_voronoiRegion_not_mem_or_mem_interior`: Lebesgue
  nullity of `∂W_i` and almost-everywhere dichotomy between `x ∉ W_i` and `x ∈ interior W_i`.
- `voronoiWeight`, `voronoiWeight_eq_zero_of_not_mem`, `voronoiWeight_eq_one_of_mem_interior`,
  `voronoiWeight_eq_of_mem_frontier`, `voronoiWeight_eq_of_mem_voronoiRegion`,
  `ae_voronoiWeight_eq_ite`: piecewise Voronoi weights `z_i(x)` and their a.e. reduction.

## Source correspondence

- `sec:concept`, `lem:Dirac_mix` & remark (`arxiv-v2.tex`): `diracMixture`,
  `voronoiRegion`, `mem_interior_voronoiRegion_iff`, `mem_frontier_voronoiRegion_iff`,
  `voronoiWeight`, `voronoiWeight_eq_of_mem_frontier`, `ae_voronoiRegion_not_mem_or_mem_interior`,
  `ae_voronoiWeight_eq_ite`.

## Formalization notes

- The interior, boundary, and Lebesgue a.e. characterizations (`mem_interior_voronoiRegion_iff`,
  `mem_frontier_voronoiRegion_iff`, `ae_voronoiRegion_not_mem_or_mem_interior`, and
  `ae_voronoiWeight_eq_ite`) require distinct centers (`Function.Injective μ`), which is stated
  explicitly.
-/

namespace Papers.arxiv_2509_24710

open MeasureTheory Filter Topology InnerProductSpace

@[expose] public section

noncomputable section

/-! ### Finite mixtures of Dirac delta measures -/

/-- Finite weighted combination `∑_{i=1}^n c_i δ_{μ_i}` of Dirac delta measures on
`EuclideanSpace ℝ (Fin d)`. -/
def diracMixture {d n : ℕ} (c : Fin n → ℝ)
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ i : Fin n, ENNReal.ofReal (c i) • Measure.dirac (μ i)

theorem diracMixture_def {d n : ℕ} (c : Fin n → ℝ)
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) :
    diracMixture c μ = ∑ i : Fin n, ENNReal.ofReal (c i) • Measure.dirac (μ i) :=
  rfl

private lemma finset_sum_dirac_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (μ : ι → EuclideanSpace ℝ (Fin d)) (A : Set (EuclideanSpace ℝ (Fin d))) :
    (∑ i ∈ s, ENNReal.ofReal (c i) • Measure.dirac (μ i)) A =
      ∑ i ∈ s, ENNReal.ofReal (c i) * Measure.dirac (μ i) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, smul_eq_mul, ih]

/-- Evaluation of a Dirac mixture measure on a set `s`. -/
theorem diracMixture_apply {d n : ℕ} (c : Fin n → ℝ)
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) (s : Set (EuclideanSpace ℝ (Fin d))) :
    diracMixture c μ s = ∑ i : Fin n, ENNReal.ofReal (c i) * Measure.dirac (μ i) s :=
  finset_sum_dirac_apply Finset.univ c μ s

/-- A convex combination of Dirac delta measures (`0 ≤ c i` and `∑ i, c i = 1`) is a probability
measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem isProbabilityMeasure_diracMixture {d n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hsum : ∑ i : Fin n, c i = 1)
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (diracMixture c μ) := by
  constructor
  rw [diracMixture_apply]
  simp only [measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hc i), hsum, ENNReal.ofReal_one]

private lemma integrable_finset_sum_dirac_meas {d : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (μ : ι → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Integrable f (∑ i ∈ s, ENNReal.ofReal (c i) • Measure.dirac (μ i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact integrable_add_measure.mpr
      ⟨(integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top, ih⟩

private lemma integral_finset_sum_dirac {d : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (μ : ι → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, f x ∂(∑ i ∈ s, ENNReal.ofReal (c i) • Measure.dirac (μ i)) =
      ∑ i ∈ s, c i * f (μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure]
    · rw [integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal (hc a (Finset.mem_insert_self a s)), smul_eq_mul,
        ih fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)]
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    · exact integrable_finset_sum_dirac_meas s c μ f

/-- Integration against a nonnegative weighted Dirac mixture reduces to a finite weighted sum. -/
theorem integral_diracMixture {d n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, f x ∂(diracMixture c μ) = ∑ i : Fin n, c i * f (μ i) :=
  integral_finset_sum_dirac Finset.univ c (fun i _ ↦ hc i) μ f

/-- Gaussian convolution `(p * g_γ)(x)` of a Dirac mixture `p = ∑ i, c_i δ_{μ_i}`. -/
theorem measureGaussianConv_diracMixture {d n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    measureGaussianConv (diracMixture c μ) γ x =
      ∑ i : Fin n, c i * gaussianDensity d γ (x - μ i) := by
  rw [measureGaussianConv_def, integral_diracMixture hc]

/-! ### Voronoi regions and piecewise Voronoi weights -/

/-- Closed Voronoi region `W_i = Metric.voronoiCell (Set.range μ) (μ i)` associated with center
`μ_i`. -/
def voronoiRegion {d n : ℕ} (μ : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.voronoiCell (Set.range μ) (μ i)

theorem voronoiRegion_def {d n : ℕ} (μ : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    voronoiRegion μ i = Metric.voronoiCell (Set.range μ) (μ i) :=
  rfl

theorem voronoiRegion_eq_setOf {d n : ℕ} (μ : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    voronoiRegion μ i = {x | ∀ j : Fin n, ‖x - μ i‖ ≤ ‖x - μ j‖} := by
  ext x
  simp only [voronoiRegion_def, Metric.mem_voronoiCell_iff, Set.forall_mem_range, dist_eq_norm,
    Set.mem_ofPred_eq]

theorem mem_voronoiRegion_iff {d n : ℕ} (μ : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ voronoiRegion μ i ↔ ∀ j : Fin n, ‖x - μ i‖ ≤ ‖x - μ j‖ := by
  simp only [voronoiRegion_def, Metric.mem_voronoiCell_iff, Set.forall_mem_range, dist_eq_norm]

/-- Every Voronoi region `W_i` is a closed subset of `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_voronoiRegion {d n : ℕ} (μ : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    IsClosed (voronoiRegion μ i) :=
  Metric.isClosed_voronoiCell (Set.range μ) (μ i)

/-- When `Fin n` is nonempty, every point `x ∈ ℝ^d` belongs to at least one Voronoi region. -/
theorem exists_mem_voronoiRegion {d n : ℕ} [Nonempty (Fin n)]
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ k : Fin n, x ∈ voronoiRegion μ k := by
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_min_image Finset.univ (fun j : Fin n ↦ ‖x - μ j‖) Finset.univ_nonempty
  exact ⟨k, (mem_voronoiRegion_iff μ k x).mpr fun j ↦ hk j (Finset.mem_univ j)⟩

private lemma norm_sq_sub_eq_of_norm_eq {d : ℕ}
    {x a b : EuclideanSpace ℝ (Fin d)} (heq : ‖x - a‖ = ‖x - b‖) (t : ℝ) :
    ‖(x + t • (b - x)) - a‖ ^ 2 - ‖(x + t • (b - x)) - b‖ ^ 2 = t * ‖b - a‖ ^ 2 := by
  rw [show (x + t • (b - x)) - a = (x - a) - t • (x - b) by rw [← neg_sub x b, smul_neg]; abel,
    show (x + t • (b - x)) - b = (1 - t) • (x - b) by
      rw [sub_smul, one_smul, ← neg_sub x b, smul_neg]; abel,
    norm_sub_sq_real (x - a) (t • (x - b)), inner_smul_right, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, heq,
    show b - a = (x - a) - (x - b) by abel, norm_sub_sq_real (x - a) (x - b), heq]
  ring

/-- For injective centers `μ : Fin n → ℝ^d`, the topological interior of `W_i` consists
precisely of points strictly closer to `μ_i` than to every `μ_j` (`j ≠ i`). -/
theorem mem_interior_voronoiRegion_iff {d n : ℕ}
    {μ : Fin n → EuclideanSpace ℝ (Fin d)} (hμ : Function.Injective μ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ interior (voronoiRegion μ i) ↔ ∀ j : Fin n, j ≠ i → ‖x - μ i‖ < ‖x - μ j‖ := by
  constructor
  · intro hx j hji
    have hle := (mem_voronoiRegion_iff μ i x).mp (interior_subset hx) j
    by_contra hnot
    have heq : ‖x - μ i‖ = ‖x - μ j‖ := le_antisymm hle (not_lt.mp hnot)
    have hcont : ContinuousAt (fun t : ℝ ↦ x + t • (μ j - x)) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hnhds_pos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        x + t • (μ j - x) ∈ voronoiRegion μ i :=
      nhdsWithin_le_nhds (hcont.tendsto (by simpa using mem_interior_iff_mem_nhds.mp hx))
    obtain ⟨t, ht_mem, ht_pos⟩ := (hnhds_pos.and self_mem_nhdsWithin).exists
    have hsq_le := pow_le_pow_left₀ (norm_nonneg _) ((mem_voronoiRegion_iff μ i _).mp ht_mem j) 2
    have hdiff := norm_sq_sub_eq_of_norm_eq heq t
    have hpos : 0 < t * ‖μ j - μ i‖ ^ 2 :=
      mul_pos ht_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hμ.ne hji))))
    linarith
  · intro hlt
    refine interior_maximal (Metric.openVoronoiCell_subset_voronoiCell (Set.range μ) (μ i))
      (Metric.isOpen_openVoronoiCell_of_finite (Set.finite_range μ) (μ i)) ?_
    rw [Metric.mem_openVoronoiCell_iff]
    rintro _ ⟨j, rfl⟩ hne
    simpa only [dist_eq_norm] using hlt j (fun h ↦ hne (congrArg μ h))

/-- For injective centers `μ : Fin n → ℝ^d`, the topological boundary `frontier (voronoiRegion μ i)`
consists precisely of points in `W_i` that are equidistant to `μ_i` and some `μ_j` with
`j ≠ i`. -/
theorem mem_frontier_voronoiRegion_iff {d n : ℕ}
    {μ : Fin n → EuclideanSpace ℝ (Fin d)} (hμ : Function.Injective μ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ frontier (voronoiRegion μ i) ↔
      x ∈ voronoiRegion μ i ∧ ∃ j : Fin n, j ≠ i ∧ ‖x - μ i‖ = ‖x - μ j‖ := by
  rw [frontier, (isClosed_voronoiRegion μ i).closure_eq, Set.mem_sdiff,
    mem_interior_voronoiRegion_iff hμ i x]
  constructor
  · rintro ⟨hx_mem, hx_not_int⟩
    push Not at hx_not_int
    obtain ⟨j, hji, hle⟩ := hx_not_int
    exact ⟨hx_mem, j, hji, le_antisymm ((mem_voronoiRegion_iff μ i x).mp hx_mem j) hle⟩
  · rintro ⟨hx_mem, j, hji, heq⟩
    refine ⟨hx_mem, fun hint ↦ absurd heq (ne_of_lt (hint j hji))⟩

/-- For injective centers `μ : Fin n → ℝ^d`, the topological boundary `frontier (voronoiRegion μ i)`
is contained in the union of pairwise equidistant bisectors `{x | dist x (μ i) = dist x (μ j)}`
over `j ≠ i`. -/
theorem frontier_voronoiRegion_subset_iUnion_bisector {d n : ℕ}
    {μ : Fin n → EuclideanSpace ℝ (Fin d)} (hμ : Function.Injective μ) (i : Fin n) :
    frontier (voronoiRegion μ i) ⊆
      ⋃ (j : Fin n) (_ : j ≠ i), {x | dist x (μ i) = dist x (μ j)} := by
  intro x hx
  obtain ⟨_, j, hji, heq⟩ := (mem_frontier_voronoiRegion_iff hμ i x).mp hx
  exact Set.mem_iUnion₂.mpr ⟨j, hji, by simp only [Set.mem_ofPred_eq, dist_eq_norm, heq]⟩

/-- For injective centers `μ : Fin n → ℝ^d`, the boundary `∂W_i = frontier (voronoiRegion μ i)` has
Lebesgue measure zero. -/
theorem volume_frontier_voronoiRegion_eq_zero {d n : ℕ}
    {μ : Fin n → EuclideanSpace ℝ (Fin d)} (hμ : Function.Injective μ) (i : Fin n) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (frontier (voronoiRegion μ i)) = 0 := by
  refine measure_mono_null (frontier_voronoiRegion_subset_iUnion_bisector hμ i) ?_
  refine measure_iUnion_null fun j ↦ measure_iUnion_null fun hji ↦ ?_
  exact volume_bisector_euclidean_eq_zero (hμ.ne hji.symm)

/-- For injective centers `μ : Fin n → ℝ^d`, Lebesgue-almost every `x ∈ ℝ^d` avoids the boundary
`frontier (voronoiRegion μ i)`. -/
theorem ae_not_mem_frontier_voronoiRegion {d n : ℕ}
    {μ : Fin n → EuclideanSpace ℝ (Fin d)} (hμ : Function.Injective μ) (i : Fin n) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), x ∉ frontier (voronoiRegion μ i) := by
  rw [ae_iff]
  simpa only [not_not, Set.ofPred_mem_eq] using volume_frontier_voronoiRegion_eq_zero hμ i

/-- Remark following Lemma 3.3 (`lem:Dirac_mix`, `arXiv:2509.24710` v2): for injective centers
`μ : Fin n → ℝ^d`, Lebesgue-almost every `x ∈ ℝ^d` satisfies `x ∉ W_i` or `x ∈ interior W_i` for
every `i : Fin n`, so the first two branches of `voronoiWeight` cover `volume`-almost every
`x ∈ ℝ^d`. -/
theorem ae_voronoiRegion_not_mem_or_mem_interior {d n : ℕ}
    {μ : Fin n → EuclideanSpace ℝ (Fin d)} (hμ : Function.Injective μ) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ i : Fin n, x ∉ voronoiRegion μ i ∨ x ∈ interior (voronoiRegion μ i) := by
  rw [ae_all_iff]
  intro i
  filter_upwards [ae_not_mem_frontier_voronoiRegion hμ i] with x hx
  by_cases hxi : x ∈ voronoiRegion μ i
  · exact Or.inr (by_contra fun hxint ↦ hx ⟨subset_closure hxi, hxint⟩)
  · exact Or.inl hxi

/-- Piecewise Voronoi weight `z_i(x)` of Lemma 3.3: `0` outside `W_i`, `1` on `interior W_i`, and
`c_i (∑_{j : x ∈ W_j} c_j)⁻¹` on the boundary `∂W_i`. -/
def voronoiWeight {d n : ℕ} (c : Fin n → ℝ)
    (μ : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let _ := Classical.propDecidable
  if x ∉ voronoiRegion μ i then 0
  else if x ∈ interior (voronoiRegion μ i) then 1
  else c i * (∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ voronoiRegion μ j), c j)⁻¹

theorem voronoiWeight_eq_zero_of_not_mem {d n : ℕ} (c : Fin n → ℝ)
    {μ : Fin n → EuclideanSpace ℝ (Fin d)} {i : Fin n} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ voronoiRegion μ i) :
    voronoiWeight c μ i x = 0 := by
  classical
  simp only [voronoiWeight, hx, not_false_eq_true, ↓reduceIte]

theorem voronoiWeight_eq_one_of_mem_interior {d n : ℕ} (c : Fin n → ℝ)
    {μ : Fin n → EuclideanSpace ℝ (Fin d)} {i : Fin n} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ interior (voronoiRegion μ i)) :
    voronoiWeight c μ i x = 1 := by
  classical
  have hxW : x ∈ voronoiRegion μ i := interior_subset hx
  simp only [voronoiWeight, hxW, not_true_eq_false, ↓reduceIte, hx]

/-- On the boundary `∂W_i = frontier (voronoiRegion μ i)`, the piecewise Voronoi weight `z_i(x)`
evaluates to `c_i (∑_{j : x ∈ W_j} c_j)⁻¹`. -/
theorem voronoiWeight_eq_of_mem_frontier {d n : ℕ} (c : Fin n → ℝ)
    {μ : Fin n → EuclideanSpace ℝ (Fin d)} {i : Fin n} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (voronoiRegion μ i)) :
    voronoiWeight c μ i x =
      (let _ := Classical.propDecidable
       c i * (∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ voronoiRegion μ j), c j)⁻¹) := by
  classical
  rw [frontier, (isClosed_voronoiRegion μ i).closure_eq] at hx
  rcases hx with ⟨hx_mem, hx_not_int⟩
  simp only [voronoiWeight, hx_mem, not_true_eq_false, ↓reduceIte, hx_not_int]

/-- For injective centers and `c i ≠ 0`, on the entire closed Voronoi cell `W_i` (both interior and
boundary), `voronoiWeight c μ i x` equals `c i * (∑_{j : x ∈ W_j} c_j)⁻¹`. -/
theorem voronoiWeight_eq_of_mem_voronoiRegion {d n : ℕ} {c : Fin n → ℝ}
    {μ : Fin n → EuclideanSpace ℝ (Fin d)} (hμ : Function.Injective μ)
    {i : Fin n} (hci : c i ≠ 0) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ voronoiRegion μ i) :
    voronoiWeight c μ i x =
      let _ := Classical.propDecidable
      c i * (∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ voronoiRegion μ j), c j)⁻¹ := by
  classical
  dsimp only
  by_cases hxint : x ∈ interior (voronoiRegion μ i)
  · rw [voronoiWeight_eq_one_of_mem_interior c hxint]
    have hfilt : Finset.univ.filter (fun j ↦ x ∈ voronoiRegion μ j) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hxj ↦ by_contra fun hji ↦ ?_, by rintro rfl; exact hx⟩
      linarith [(mem_voronoiRegion_iff μ j x).mp hxj i,
        (mem_interior_voronoiRegion_iff hμ i x).mp hxint j hji]
    rw [hfilt, Finset.sum_singleton, mul_inv_cancel₀ hci]
  · simp only [voronoiWeight, hx, not_true_eq_false, ↓reduceIte, hxint]

/-- For injective centers `μ : Fin n → ℝ^d`, `volume`-almost everywhere `voronoiWeight c μ i x`
reduces to the first two cases (`1` on `interior W_i`, `0` outside `W_i`). -/
theorem ae_voronoiWeight_eq_ite {d n : ℕ} (c : Fin n → ℝ)
    {μ : Fin n → EuclideanSpace ℝ (Fin d)} (hμ : Function.Injective μ) (i : Fin n) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      voronoiWeight c μ i x =
        let _ := Classical.propDecidable
        if x ∈ interior (voronoiRegion μ i) then 1 else 0 := by
  classical
  filter_upwards [ae_voronoiRegion_not_mem_or_mem_interior hμ] with x hx
  rcases hx i with hnot | hint
  · have hnot_int : x ∉ interior (voronoiRegion μ i) := fun h ↦ hnot (interior_subset h)
    simp only [voronoiWeight_eq_zero_of_not_mem c hnot, hnot_int, ↓reduceIte]
  · simp only [voronoiWeight_eq_one_of_mem_interior c hint, hint, ↓reduceIte]

end

end

end Papers.arxiv_2509_24710
