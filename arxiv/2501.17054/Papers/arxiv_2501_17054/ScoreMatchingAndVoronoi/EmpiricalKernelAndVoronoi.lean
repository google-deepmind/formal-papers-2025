module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Cao, Kimball Johnston, Thomas Laurent,
   Justin Le, Sébastien Motsch, "Generative diffusion models from a PDE perspective",
   arXiv:2501.17054, https://arxiv.org/abs/2501.17054. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Papers.arxiv_2501_17054.ExplicitAndDiscrete.ConditionalOrigin
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Empirical Kernel Formulation, Softmax, and Voronoi Asymptotics

Formalization in Lean 4 under standard Lean axioms of Section 4.5 ("Overfitting regime and
kernel formulation") of `reverse_diff.tex` (`arXiv:2501.17054`):

1. **Empirical uniform sample measure and kernel weights**: `empiricalKernelWeight`, simplex
   property (`isSimplexWeightOn_empiricalKernelWeight`), kernel representation on
   `TauCeti.Probability.empiricalMeasureOfFintype` (`ouExpectedOrigin_empiricalMeasureOfFintype`),
   and `Finset.softmax` representation (`empiricalKernelWeight_eq_softmax`).
2. **Large-$t$ asymptotics**: uniform weight convergence (`tendsto_empiricalKernelWeight_atTop`)
   and convergence of $\overline{\mathbf{x}}_0$ to the sample barycenter
   (`tendsto_ouExpectedOrigin_empiricalMeasureOfFintype_atTop`).
3. **Small-$t$ Voronoi asymptotics**: identification of Voronoi cell interiors
   (`interior_voronoiCell_of_finite`, `interior_voronoiCell_range_eq_openVoronoiCell`), weight
   concentration on tied nearest neighbors (`tendsto_empiricalKernelWeight_nhdsWithin_zero`) and
   one-hot weights for injective sites
   (`tendsto_empiricalKernelWeight_nhdsWithin_zero_of_injective`),
   and convergence $\overline{\mathbf{x}}_0(x, t) \to \mathbf{x}_i$ on the interior of the
   Voronoi cell $\mathcal{C}_i$
   (`tendsto_ouExpectedOrigin_empiricalMeasureOfFintype_nhdsWithin_zero`).

## Main declarations

* `Papers.arxiv_2501_17054.empiricalKernelWeight`,
  `Papers.arxiv_2501_17054.isSimplexWeightOn_empiricalKernelWeight`,
  `Papers.arxiv_2501_17054.ouExpectedOrigin_empiricalMeasureOfFintype`,
  `Papers.arxiv_2501_17054.empiricalKernelWeight_eq_softmax`.
* `Papers.arxiv_2501_17054.tendsto_empiricalKernelWeight_atTop`,
  `Papers.arxiv_2501_17054.tendsto_ouExpectedOrigin_empiricalMeasureOfFintype_atTop`.
* `Papers.arxiv_2501_17054.mem_voronoiCell_range_iff`,
  `Papers.arxiv_2501_17054.interior_voronoiCell_of_finite`,
  `Papers.arxiv_2501_17054.interior_voronoiCell_range_eq_openVoronoiCell`,
  `Papers.arxiv_2501_17054.tendsto_empiricalKernelWeight_nhdsWithin_zero`,
  `Papers.arxiv_2501_17054.tendsto_empiricalKernelWeight_nhdsWithin_zero_of_injective`,
  `Papers.arxiv_2501_17054.tendsto_ouExpectedOrigin_empiricalMeasureOfFintype_nhdsWithin_zero`.

## Source correspondence

`reverse_diff.tex`:
*  (compiled Section 4):
  *  (`\eqref{eq:rho_0_exp}`, `\eqref{eq:x0_empirical}`,
    `\eqref{eq:alpha_i}`): `TauCeti.Probability.empiricalMeasureOfFintype`,
    `empiricalKernelWeight`, `isSimplexWeightOn_empiricalKernelWeight`,
    `ouExpectedOrigin_empiricalMeasureOfFintype`.
  * `\eqref{eq:softmax_representation}`: `empiricalKernelWeight_eq_softmax`.
  * `\eqref{eq:weight_t_large}`: `tendsto_empiricalKernelWeight_atTop`,
    `tendsto_ouExpectedOrigin_empiricalMeasureOfFintype_atTop`.
  * `\eqref{eq:voronoi}`, `\eqref{eq:weight_t_small}`, `\eqref{eq:x0_voronoi}`:
    `mem_voronoiCell_range_iff`, `interior_voronoiCell_range_eq_openVoronoiCell`,
    `tendsto_empiricalKernelWeight_nhdsWithin_zero`,
    `tendsto_empiricalKernelWeight_nhdsWithin_zero_of_injective`,
    `tendsto_ouExpectedOrigin_empiricalMeasureOfFintype_nhdsWithin_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2501_17054

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 5. Empirical Kernel Formulation, Softmax, and Voronoi Asymptotics -/

section EmpiricalKernelAndVoronoi

private lemma tendsto_finset_sum_top {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert j u hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j u)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Normalized Ornstein--Uhlenbeck transition kernel weight:
$\lambda_i(x, t) = \frac{p_t(\mathbf{x}_i, x)}{\sum_{j=1}^N p_t(\mathbf{x}_j, x)}$. -/
def empiricalKernelWeight {d N : ℕ} (xData : Fin N → Euc(d)) (t : ℝ) (x : Euc(d))
    (i : Fin N) : ℝ :=
  ouTransitionDensity t (xData i) x / ∑ j : Fin N, ouTransitionDensity t (xData j) x

/-- Definitional unfolding of `empiricalKernelWeight`. -/
theorem empiricalKernelWeight_def {d N : ℕ} (xData : Fin N → Euc(d)) (t : ℝ) (x : Euc(d))
    (i : Fin N) :
    empiricalKernelWeight xData t x i =
      ouTransitionDensity t (xData i) x / ∑ j : Fin N, ouTransitionDensity t (xData j) x := rfl

/-- Positivity of `empiricalKernelWeight` for `t > 0` and `N ≠ 0`. -/
theorem empiricalKernelWeight_pos {d N : ℕ} [NeZero N] (xData : Fin N → Euc(d)) {t : ℝ}
    (ht : 0 < t) (x : Euc(d)) (i : Fin N) : 0 < empiricalKernelWeight xData t x i :=
  div_pos (ouTransitionDensity_pos ht (xData i) x)
    (Finset.sum_pos (fun j _ ↦ ouTransitionDensity_pos ht (xData j) x) Finset.univ_nonempty)

/-- Nonnegativity of `empiricalKernelWeight`. -/
theorem empiricalKernelWeight_nonneg {d N : ℕ} (xData : Fin N → Euc(d)) (t : ℝ) (x : Euc(d))
    (i : Fin N) : 0 ≤ empiricalKernelWeight xData t x i :=
  div_nonneg (ouTransitionDensity_nonneg t (xData i) x)
    (Finset.sum_nonneg fun j _ ↦ ouTransitionDensity_nonneg t (xData j) x)

/-- Normalization $\sum_{i=1}^N \lambda_i(x, t) = 1$ for `t > 0` and `N ≠ 0`. -/
theorem sum_empiricalKernelWeight {d N : ℕ} [NeZero N] (xData : Fin N → Euc(d)) {t : ℝ}
    (ht : 0 < t) (x : Euc(d)) : ∑ i : Fin N, empiricalKernelWeight xData t x i = 1 := by
  have hden : 0 < ∑ j : Fin N, ouTransitionDensity t (xData j) x :=
    Finset.sum_pos (fun j _ ↦ ouTransitionDensity_pos ht (xData j) x) Finset.univ_nonempty
  simp_rw [empiricalKernelWeight_def, ← Finset.sum_div]; exact div_self hden.ne'

/-- Simplex weight property: `empiricalKernelWeight xData t x` lies in the probability simplex
on `Finset.univ` whenever `t > 0` and `N ≠ 0`. -/
theorem isSimplexWeightOn_empiricalKernelWeight {d N : ℕ} [NeZero N] (xData : Fin N → Euc(d))
    {t : ℝ} (ht : 0 < t) (x : Euc(d)) :
    (Finset.univ : Finset (Fin N)).IsSimplexWeightOn (empiricalKernelWeight xData t x) :=
  ⟨fun i _ ↦ (empiricalKernelWeight_pos xData ht x i).le, sum_empiricalKernelWeight xData ht x⟩

/-- Kernel representation of conditional expected origin for the empirical sample measure
$\mu_0 = \frac{1}{N}\sum_{i=1}^N \delta_{\mathbf{x}_i}$:
$\overline{\mathbf{x}}_0(x, t) = \sum_{i=1}^N \lambda_i(x, t)\,\mathbf{x}_i$. -/
theorem ouExpectedOrigin_empiricalMeasureOfFintype {d N : ℕ} [NeZero N] (xData : Fin N → Euc(d))
    {t : ℝ} (ht : 0 < t) (x : Euc(d)) :
    ouExpectedOrigin (TauCeti.Probability.empiricalMeasureOfFintype xData : Measure (Euc(d))) t x =
      ∑ i : Fin N, empiricalKernelWeight xData t x i • xData i := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hden : (∑ j : Fin N, ouTransitionDensity t (xData j) x) ≠ 0 :=
    (Finset.sum_pos (fun j _ ↦ ouTransitionDensity_pos ht (xData j) x) Finset.univ_nonempty).ne'
  rw [ouExpectedOrigin_apply, ouForwardDensity_apply,
    TauCeti.Probability.integral_empiricalMeasureOfFintype
      (continuous_ouTransitionDensity_left ht x).stronglyMeasurable,
    TauCeti.Probability.integral_empiricalMeasureOfFintype
      (f := fun y : Euc(d) ↦ ouTransitionDensity t y x • y)
      ((continuous_ouTransitionDensity_left ht x).smul continuous_id).stronglyMeasurable,
    Fintype.card_fin, smul_eq_mul, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, empiricalKernelWeight_def]; congr 1; field_simp [hN, hden]

/-- Softmax representation of the empirical kernel weights for `t > 0`. -/
theorem empiricalKernelWeight_eq_softmax {d N : ℕ} (xData : Fin N → Euc(d)) {t : ℝ}
    (ht : 0 < t) (x : Euc(d)) (i : Fin N) :
    empiricalKernelWeight xData t x i =
      (Finset.univ : Finset (Fin N)).softmax
        (fun j : Fin N ↦ -‖x - Real.exp (-t) • xData j‖ ^ 2 / (2 * ouVariance t)) i := by
  have hv : 0 < ouVariance t := ouVariance_pos ht
  have hpref : (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) ≠ 0 := by positivity
  rw [empiricalKernelWeight_def, Finset.softmax_apply]
  simp_rw [ouTransitionDensity_of_pos ht]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hpref]

/-- Large-$t$ uniform convergence of empirical kernel weights: $\lambda_i(x, t) \to 1 / N$. -/
theorem tendsto_empiricalKernelWeight_atTop {d N : ℕ} [NeZero N] (xData : Fin N → Euc(d))
    (x : Euc(d)) (i : Fin N) :
    Tendsto (fun t ↦ empiricalKernelWeight xData t x i) atTop (𝓝 ((N : ℝ)⁻¹)) := by
  have heq : ∀ᶠ t : ℝ in atTop, empiricalKernelWeight xData t x i =
      (Finset.univ : Finset (Fin N)).softmax
        (fun j : Fin N ↦ -‖x - Real.exp (-t) • xData j‖ ^ 2 / (2 * ouVariance t)) i :=
    (eventually_gt_atTop 0).mono fun t ht ↦ empiricalKernelWeight_eq_softmax xData ht x i
  rw [tendsto_congr' heq]
  let L : ℝ := Real.exp (-‖x‖ ^ 2 / 2)
  have hL : 0 < L := Real.exp_pos _
  have h_exp_t (j : Fin N) : Tendsto (fun t : ℝ ↦
      Real.exp (-‖x - Real.exp (-t) • xData j‖ ^ 2 / (2 * ouVariance t))) atTop (𝓝 L) := by
    have h_et := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h_e2t := Real.tendsto_exp_atBot.comp
      (tendsto_const_nhds.neg_mul_atTop (by norm_num : (-2 : ℝ) < 0) tendsto_id)
    have h_var : Tendsto ouVariance atTop (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-2 * t)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub h_e2t
      rwa [show (fun t : ℝ ↦ 1 - Real.exp (-2 * t)) = ouVariance from
        (funext ouVariance_apply).symm, sub_zero] at h1
    have h_vec : Tendsto (fun t : ℝ ↦ x - Real.exp (-t) • xData j) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.sub (h_et.smul_const (xData j))
    have h_den : Tendsto (fun t : ℝ ↦ 2 * ouVariance t) atTop (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul h_var
    exact (Real.continuous_exp.tendsto _).comp (((h_vec.norm.pow 2).neg).div h_den (by norm_num))
  have h_sum : Tendsto (fun t : ℝ ↦ ∑ j : Fin N,
      Real.exp (-‖x - Real.exp (-t) • xData j‖ ^ 2 / (2 * ouVariance t))) atTop
      (𝓝 ((N : ℝ) * L)) := by
    simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
      tendsto_finset_sum_top Finset.univ fun j _ ↦ h_exp_t j
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp_rw [Finset.softmax_apply]
  convert (h_exp_t i).div h_sum (mul_ne_zero hN hL.ne') using 1; field_simp [hN, hL.ne']

/-- Large-$t$ barycenter convergence of conditional expected origin for the empirical sample
measure: $\overline{\mathbf{x}}_0(x, t) \to \frac{1}{N}\sum_{i=1}^N \mathbf{x}_i$. -/
theorem tendsto_ouExpectedOrigin_empiricalMeasureOfFintype_atTop {d N : ℕ} [NeZero N]
    (xData : Fin N → Euc(d)) (x : Euc(d)) :
    Tendsto
      (fun t ↦ ouExpectedOrigin
        (TauCeti.Probability.empiricalMeasureOfFintype xData : Measure (Euc(d))) t x)
      atTop (𝓝 ((N : ℝ)⁻¹ • ∑ i : Fin N, xData i)) := by
  have heq : ∀ᶠ t : ℝ in atTop,
      ouExpectedOrigin
        (TauCeti.Probability.empiricalMeasureOfFintype xData : Measure (Euc(d))) t x =
      ∑ i : Fin N, empiricalKernelWeight xData t x i • xData i :=
    (eventually_gt_atTop 0).mono fun t ht ↦ ouExpectedOrigin_empiricalMeasureOfFintype xData ht x
  rw [tendsto_congr' heq, Finset.smul_sum]
  exact tendsto_finset_sum_top Finset.univ fun i _ ↦
    (tendsto_empiricalKernelWeight_atTop xData x i).smul_const (xData i)

/-- Voronoi cell membership characterization for a finite indexed family `xData`. -/
theorem mem_voronoiCell_range_iff {d N : ℕ} [NeZero N] (xData : Fin N → Euc(d))
    (x : Euc(d)) (i : Fin N) :
    x ∈ Metric.voronoiCell (Set.range xData) (xData i) ↔
      ‖x - xData i‖ = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ‖x - xData j‖) := by
  rw [Metric.mem_voronoiCell_iff]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, dist_eq_norm]
  exact ⟨fun h ↦ le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ h j)
      (Finset.inf'_le (fun j ↦ ‖x - xData j‖) (Finset.mem_univ i)),
    fun h j ↦ h ▸ Finset.inf'_le (fun k ↦ ‖x - xData k‖) (Finset.mem_univ j)⟩

/-- In a real inner product space, `interior (Metric.voronoiCell S c) = Metric.openVoronoiCell S c`
for any finite set `S`. -/
theorem interior_voronoiCell_of_finite {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hS : S.Finite) (c : E) :
    interior (Metric.voronoiCell S c) = Metric.openVoronoiCell S c := by
  refine subset_antisymm ?_
    (interior_maximal (Metric.openVoronoiCell_subset_voronoiCell S c)
      (Metric.isOpen_openVoronoiCell_of_finite hS c))
  intro y hy; rw [Metric.mem_openVoronoiCell_iff]; intro z hzS hzc
  have hle : dist y c ≤ dist y z := (Metric.mem_voronoiCell_iff.mp (interior_subset hy)) z hzS
  by_contra! hge
  have heq_hs : 2 * ⟪y, z - c⟫ = ‖z‖ ^ 2 - ‖c‖ ^ 2 := by
    have h1 := Metric.dist_le_dist_iff_mem_bisectorHalfSpace.mp hle
    have h2 := Metric.dist_le_dist_iff_mem_bisectorHalfSpace.mp hge
    rw [Metric.mem_bisectorHalfSpace_iff] at h1 h2
    have : ⟪y, c - z⟫ = -⟪y, z - c⟫ := by rw [← neg_sub z c, inner_neg_right]
    linarith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  have hzc_pos : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
  let δ : ℝ := ε / (2 * ‖z - c‖)
  have hδ : 0 < δ := div_pos hε (mul_pos two_pos hzc_pos)
  let p : E := y + δ • (z - c)
  have hp_ball : p ∈ Metric.ball y ε := by
    rw [Metric.mem_ball, dist_eq_norm, show p - y = δ • (z - c) by simp [p], norm_smul,
      Real.norm_of_nonneg hδ.le,
      show δ * ‖z - c‖ = ε / 2 by dsimp only [δ]; field_simp [hzc_pos.ne']]
    linarith
  have hp_le := Metric.dist_le_dist_iff_mem_bisectorHalfSpace.mp
    ((Metric.mem_voronoiCell_iff.mp (hball hp_ball)) z hzS)
  rw [Metric.mem_bisectorHalfSpace_iff] at hp_le
  have hp_in : ⟪p, z - c⟫ = ⟪y, z - c⟫ + δ * ‖z - c‖ ^ 2 := by
    dsimp only [p]
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  linarith [mul_pos hδ (sq_pos_of_pos hzc_pos)]

/-- Specialization of `interior_voronoiCell_of_finite` to `Set.range xData`. -/
theorem interior_voronoiCell_range_eq_openVoronoiCell {d N : ℕ} (xData : Fin N → Euc(d))
    (i : Fin N) :
    interior (Metric.voronoiCell (Set.range xData) (xData i)) =
      Metric.openVoronoiCell (Set.range xData) (xData i) :=
  interior_voronoiCell_of_finite (Set.finite_range xData) (xData i)

private lemma tendsto_ouVariance_nhdsWithin_zero :
    Tendsto ouVariance (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, eventually_mem_nhdsWithin.mono fun _ ht ↦ ouVariance_pos ht⟩
  have hcont : Continuous ouVariance :=
    (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).sub
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  simpa [ouVariance_zero] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_softmax_diff_nhdsWithin_zero {d : ℕ} {x y₁ y₂ : Euc(d)}
    (hdist : dist x y₁ < dist x y₂) :
    Tendsto (fun t : ℝ ↦ Real.exp
        (-(‖x - Real.exp (-t) • y₂‖ ^ 2 - ‖x - Real.exp (-t) • y₁‖ ^ 2) / (2 * ouVariance t)))
      (𝓝[>] 0) (𝓝 0) := by
  let g : ℝ → ℝ := fun t ↦ ‖x - Real.exp (-t) • y₂‖ ^ 2 - ‖x - Real.exp (-t) • y₁‖ ^ 2
  have hg_cont : Continuous g := by
    have hec : Continuous fun t : ℝ ↦ Real.exp (-t) := Real.continuous_exp.comp continuous_neg
    have hf (z : Euc(d)) : Continuous fun t : ℝ ↦ ‖x - Real.exp (-t) • z‖ ^ 2 :=
      ((continuous_const : Continuous fun _ : ℝ ↦ x).sub (hec.smul continuous_const)).norm.pow 2
    exact (hf y₂).sub (hf y₁)
  have hpos_diff : 0 < ‖x - y₂‖ ^ 2 - ‖x - y₁‖ ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm] at hdist; nlinarith [norm_nonneg (x - y₁), norm_nonneg (x - y₂)]
  let Δ : ℝ := (‖x - y₂‖ ^ 2 - ‖x - y₁‖ ^ 2) / 2
  have hΔ : 0 < Δ := half_pos hpos_diff
  have h_ev : ∀ᶠ t in 𝓝[>] 0, Δ < g t := by
    have h2Δ : g 0 = 2 * Δ := by dsimp only [g, Δ]; simp; ring
    have htend : Tendsto g (𝓝[>] 0) (𝓝 (2 * Δ)) := by
      simpa [h2Δ] using (hg_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact htend.eventually (lt_mem_nhds (by linarith))
  have h_squeeze : ∀ᶠ t in 𝓝[>] 0,
      0 ≤ Real.exp (-g t / (2 * ouVariance t)) ∧
        Real.exp (-g t / (2 * ouVariance t)) ≤ Real.exp (-Δ / (2 * ouVariance t)) := by
    filter_upwards [h_ev, eventually_mem_nhdsWithin] with t htΔ ht_pos
    have hv : 0 < ouVariance t := ouVariance_pos ht_pos
    exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg htΔ.le) (by positivity))⟩
  have h_upper : Tendsto (fun t : ℝ ↦ Real.exp (-Δ / (2 * ouVariance t))) (𝓝[>] 0) (𝓝 0) := by
    have hv_t := tendsto_nhdsWithin_iff.mp tendsto_ouVariance_nhdsWithin_zero
    have h_2v : Tendsto (fun t : ℝ ↦ 2 * ouVariance t) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hv_t.1,
        hv_t.2.mono fun _ hv ↦ mul_pos two_pos hv⟩
    have h_neg : Tendsto (fun t : ℝ ↦ -Δ * (2 * ouVariance t)⁻¹) (𝓝[>] 0) atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hΔ) (tendsto_inv_nhdsGT_zero.comp h_2v)
    have h_comp : Tendsto (fun t : ℝ ↦ Real.exp (-Δ * (2 * ouVariance t)⁻¹)) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h_neg
    simpa only [← div_eq_mul_inv] using h_comp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (h_squeeze.mono fun _ h ↦ h.1) (h_squeeze.mono fun _ h ↦ h.2)

/-- **Small-$t$ weight limit (`\eqref{eq:weight_t_small}`, general case without injectivity)**. -/
theorem tendsto_empiricalKernelWeight_nhdsWithin_zero {d N : ℕ}
    (xData : Fin N → Euc(d)) {x : Euc(d)} {i : Fin N}
    (hx : x ∈ interior (Metric.voronoiCell (Set.range xData) (xData i))) (j : Fin N) :
    Tendsto (fun t ↦ empiricalKernelWeight xData t x j) (𝓝[>] 0)
      (𝓝 (if xData j = xData i then
        ((Finset.univ.filter fun k : Fin N ↦ xData k = xData i).card : ℝ)⁻¹ else 0)) := by
  have hx_open : x ∈ Metric.openVoronoiCell (Set.range xData) (xData i) := by
    rwa [← interior_voronoiCell_range_eq_openVoronoiCell]
  let S₀ : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ xData k = xData i
  let S₁ : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ xData k ≠ xData i
  have hS₀_pos : (0 : ℝ) < S₀.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩)
  let r : Fin N → ℝ → ℝ := fun k t ↦ Real.exp
    (-(‖x - Real.exp (-t) • xData k‖ ^ 2 - ‖x - Real.exp (-t) • xData i‖ ^ 2) / (2 * ouVariance t))
  have heq : ∀ᶠ t : ℝ in 𝓝[>] 0,
      empiricalKernelWeight xData t x j = r j t / ∑ k : Fin N, r k t := by
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [empiricalKernelWeight_eq_softmax xData ht x j,
      ← Finset.softmax_add_const Finset.univ _
        (‖x - Real.exp (-t) • xData i‖ ^ 2 / (2 * ouVariance t)),
      Finset.softmax_apply]
    congr 1 <;> [skip; refine Finset.sum_congr rfl fun k _ ↦ ?_] <;>
      · dsimp only [r]; congr 1; ring
  rw [tendsto_congr' heq]
  have hr_eq (k : Fin N) (hk : xData k = xData i) (t : ℝ) : r k t = 1 := by simp [r, hk]
  have hr_tendsto_zero (k : Fin N) (hk : xData k ≠ xData i) : Tendsto (r k) (𝓝[>] 0) (𝓝 0) :=
    tendsto_softmax_diff_nhdsWithin_zero
      (Metric.mem_openVoronoiCell_iff.mp hx_open (xData k) ⟨k, rfl⟩ hk)
  have h_sum_split (t : ℝ) : ∑ k : Fin N, r k t = (S₀.card : ℝ) + ∑ k ∈ S₁, r k t := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin N ↦ xData k = xData i)]
    congr 1
    calc ∑ k ∈ S₀, r k t = ∑ _ ∈ S₀, (1 : ℝ) :=
          Finset.sum_congr rfl fun k hk ↦ hr_eq k (Finset.mem_filter.mp hk).2 t
      _ = (S₀.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have h_den : Tendsto (fun t ↦ ∑ k : Fin N, r k t) (𝓝[>] 0) (𝓝 (S₀.card : ℝ)) := by
    simp_rw [h_sum_split]
    have h_S₁ : Tendsto (fun t ↦ ∑ k ∈ S₁, r k t) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_finset_sum_top S₁ fun k hk ↦ hr_tendsto_zero k (Finset.mem_filter.mp hk).2
    simpa using tendsto_const_nhds.add h_S₁
  by_cases hj : xData j = xData i
  · simp only [hj, ↓reduceIte]
    have h_num : Tendsto (fun t ↦ r j t) (𝓝[>] 0) (𝓝 1) := by
      simp_rw [hr_eq j hj]; exact tendsto_const_nhds
    simpa only [Pi.div_def, one_div] using h_num.div h_den hS₀_pos.ne'
  · simp only [hj, ↓reduceIte]
    simpa only [Pi.div_def, zero_div] using (hr_tendsto_zero j hj).div h_den hS₀_pos.ne'

/-- Small-$t$ one-hot weight convergence for injective sample sites: $\lambda_j(x, t) \to
\mathbf{1}_{j = i}$ as $t \to 0^+$ when $x$ lies in the interior of the $i$-th Voronoi cell. -/
theorem tendsto_empiricalKernelWeight_nhdsWithin_zero_of_injective {d N : ℕ}
    (xData : Fin N → Euc(d)) (hinj : Function.Injective xData) {x : Euc(d)} {i : Fin N}
    (hx : x ∈ interior (Metric.voronoiCell (Set.range xData) (xData i))) (j : Fin N) :
    Tendsto (fun t ↦ empiricalKernelWeight xData t x j) (𝓝[>] 0)
      (𝓝 (if j = i then (1 : ℝ) else 0)) := by
  have h_flt : (Finset.univ.filter fun k : Fin N ↦ xData k = xData i) = {i} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact hinj.eq_iff
  have h_gen := tendsto_empiricalKernelWeight_nhdsWithin_zero xData hx j
  rw [h_flt, Finset.card_singleton, Nat.cast_one, inv_one] at h_gen
  simpa only [hinj.eq_iff] using h_gen

/-- Small-$t$ Voronoi interior convergence without injectivity:
$\overline{\mathbf{x}}_0(x, t) \to \mathbf{x}_i$ as $t \to 0^+$ whenever
`x ∈ interior (Metric.voronoiCell (Set.range xData) (xData i))`. -/
theorem tendsto_ouExpectedOrigin_empiricalMeasureOfFintype_nhdsWithin_zero {d N : ℕ} [NeZero N]
    (xData : Fin N → Euc(d)) {x : Euc(d)} {i : Fin N}
    (hx : x ∈ interior (Metric.voronoiCell (Set.range xData) (xData i))) :
    Tendsto
      (fun t ↦ ouExpectedOrigin
        (TauCeti.Probability.empiricalMeasureOfFintype xData : Measure (Euc(d))) t x)
      (𝓝[>] 0) (𝓝 (xData i)) := by
  let S₀ : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ xData k = xData i
  have hi_mem : i ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  have hS₀_ne : (S₀.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i, hi_mem⟩).ne'
  have heq : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ouExpectedOrigin
        (TauCeti.Probability.empiricalMeasureOfFintype xData : Measure (Euc(d))) t x =
      ∑ j : Fin N, empiricalKernelWeight xData t x j • xData j :=
    eventually_mem_nhdsWithin.mono fun t ht ↦ ouExpectedOrigin_empiricalMeasureOfFintype xData ht x
  rw [tendsto_congr' heq]
  have h_sum_lim :
      ∑ j : Fin N, (if xData j = xData i then (S₀.card : ℝ)⁻¹ else 0) • xData j = xData i := by
    have h_term (j : Fin N) :
        (if xData j = xData i then (S₀.card : ℝ)⁻¹ else 0) • xData j =
          if xData j = xData i then (S₀.card : ℝ)⁻¹ • xData i else 0 := by
      split_ifs with hj
      · rw [hj]
      · rw [zero_smul]
    simp_rw [h_term, ← Finset.sum_filter (fun j : Fin N ↦ xData j = xData i)
      (fun _ ↦ (S₀.card : ℝ)⁻¹ • xData i)]
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    change ((S₀.card : ℝ) * (S₀.card : ℝ)⁻¹) • xData i = xData i
    rw [mul_inv_cancel₀ hS₀_ne, one_smul]
  rw [← h_sum_lim]
  exact tendsto_finset_sum_top Finset.univ fun j _ ↦
    (tendsto_empiricalKernelWeight_nhdsWithin_zero xData hx j).smul_const (xData j)

end EmpiricalKernelAndVoronoi

end Papers.arxiv_2501_17054

end
