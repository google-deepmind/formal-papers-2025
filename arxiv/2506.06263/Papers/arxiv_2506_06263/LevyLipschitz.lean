module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Galligo, Joseph Najnudel, Truong Vu,
   "Dynamics of rotationally invariant polynomial root sets under iterated differentiations",
   arXiv:2506.06263, https://arxiv.org/abs/2506.06263. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import PaperLib.Probability.Cdf.LevyDistance
public import Papers.arxiv_2506_06263.RealRootMonotonicity

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf


/-!
# Lévy Distance Lipschitz Continuity and Limit Universality for Real-Rooted Polynomials

Formalization under standard Lean axioms of Theorem 2.1 Part 2 and the
Proposition of Section 2 of Galligo, Najnudel, and Vu (`arXiv:2506.06263v2`).

## Main declarations

- `Papers.arxiv_2506_06263.levyDist_le_levyProkhorovDist`,
  `Papers.arxiv_2506_06263.tendsto_levyDist_zero_of_tendsto_probabilityMeasure`,
  `Papers.arxiv_2506_06263.tendsto_probabilityMeasure_of_tendsto_levyDist`,
  `Papers.arxiv_2506_06263.tendsto_probabilityMeasure_iff_tendsto_levyDist`:
  metrization bridge between weak convergence in `ProbabilityMeasure ℝ` and
  `ProbabilityTheory.levyDist`.
- `Papers.arxiv_2506_06263.levyDist_weightedDerivSortedRoots_le`: Theorem 2.1 Part 2, proving
  that for equal positive weights $w_1 = \dots = w_n > 0$, the map sending $(z_1, \dots, z_n)$ to
  the roots of $\sum_{j=1}^n w_j \prod_{\ell \ne j} (X - z_\ell)$ is $n/(n-1)$-Lipschitz in the
  Lévy metric between empirical measures.
- `Papers.arxiv_2506_06263.iterated_derivative_splits_and_card_roots`,
  `Papers.arxiv_2506_06263.levyDist_iterated_derivative_empiricalMeasure_le`: iterated
  differentiation preserves real splitting and yields the $n/(n - k)$ Lévy Lipschitz bound.
- `Papers.arxiv_2506_06263.tendsto_iterated_derivative_empiricalMeasure_of_tendsto`: Section 2
  Proposition showing that if two sequences of real-rooted degree-$n$ polynomials have the same
  limiting root distribution $\mu_0$ as $n \to \infty$, then the empirical root measures of their
  $\lfloor t n \rfloor$-th derivatives ($t \in (0, 1)$) share the same weak limit $\mu_t$.

## Source correspondence

- `Dynamicsofrootsets.tex` (`arXiv:2506.06263v2`):
  - Section 2 (Theorem 2.1, lines 210–219 & proof lines 253–327):
    `levyDist_weightedDerivSortedRoots_le`.
  - Section 2 (Proposition 2.2, lines 334–346):
    `levyDist_iterated_derivative_empiricalMeasure_le` and
    `tendsto_iterated_derivative_empiricalMeasure_of_tendsto`.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_06263

/-! ### Weak convergence and Lévy distance bridge on `ProbabilityMeasure ℝ` -/

section LevyWeakConvergence

private lemma thickening_Iic_sub_subset_Iic (x ε : ℝ) :
    Metric.thickening ε (Set.Iic (x - ε)) ⊆ Set.Iic x := by
  intro y hy
  rw [Metric.mem_thickening_iff] at hy
  rcases hy with ⟨z, hz, hdist⟩
  rw [Real.dist_eq, abs_lt] at hdist
  have hzy : y - z < ε := hdist.2
  have hzx : z ≤ x - ε := hz
  change y ≤ x
  linarith

private lemma cdf_sub_le_cdf_of_levyProkhorovDist_lt
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ε : ℝ} (hε : levyProkhorovDist μ ν < ε) (x : ℝ) :
    cdf μ (x - ε) - ε ≤ cdf ν x := by
  have hε_pos : 0 < ε := lt_of_le_of_lt ENNReal.toReal_nonneg hε
  have hed : levyProkhorovEDist μ ν < ENNReal.ofReal ε := by
    rw [levyProkhorovDist] at hε
    exact (ENNReal.lt_ofReal_iff_toReal_lt (levyProkhorovEDist_ne_top μ ν)).mpr hε
  have hmeas := left_measure_le_of_levyProkhorovEDist_lt hed (B := Set.Iic (x - ε))
    measurableSet_Iic
  rw [ENNReal.toReal_ofReal hε_pos.le] at hmeas
  have hmono : ν (Metric.thickening ε (Set.Iic (x - ε))) ≤ ν (Set.Iic x) :=
    measure_mono (thickening_Iic_sub_subset_Iic x ε)
  have hle : μ (Set.Iic (x - ε)) ≤ ν (Set.Iic x) + ENNReal.ofReal ε := by
    calc μ (Set.Iic (x - ε)) ≤ ν (Metric.thickening ε (Set.Iic (x - ε))) + ENNReal.ofReal ε :=
          hmeas
      _ ≤ ν (Set.Iic x) + ENNReal.ofReal ε := by gcongr
  have hreal : (μ (Set.Iic (x - ε))).toReal ≤ (ν (Set.Iic x) + ENNReal.ofReal ε).toReal :=
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν _, ENNReal.ofReal_ne_top⟩) hle
  rw [ENNReal.toReal_add (measure_ne_top ν _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hε_pos.le] at hreal
  rw [cdf_eq_real, cdf_eq_real, Measure.real_def, Measure.real_def]
  linarith

/-- The Lévy distance between two Borel probability measures on `ℝ` is bounded above by their
Lévy-Prokhorov distance. -/
theorem levyDist_le_levyProkhorovDist
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    levyDist μ ν ≤ levyProkhorovDist μ ν := by
  refine le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_
  have hε_pos : 0 < ε := lt_of_le_of_lt ENNReal.toReal_nonneg hε
  refine levyDist_le_of_forall_cdf hε_pos fun x ↦ ⟨?_, ?_⟩
  · exact cdf_sub_le_cdf_of_levyProkhorovDist_lt hε x
  · have hsymm : levyProkhorovDist ν μ < ε := by
      rwa [levyProkhorovDist_comm]
    have h1 := cdf_sub_le_cdf_of_levyProkhorovDist_lt hsymm (x + ε)
    have heq : x + ε - ε = x := by ring
    rw [heq] at h1
    linarith

/-- Weak convergence in `ProbabilityMeasure ℝ` implies convergence to `0` in `levyDist`. -/
theorem tendsto_levyDist_zero_of_tendsto_probabilityMeasure
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (h : Tendsto μs l (𝓝 μ)) :
    Tendsto (fun i ↦ levyDist (μs i : Measure ℝ) (μ : Measure ℝ)) l (𝓝 0) := by
  have hLP : Tendsto (fun i ↦ LevyProkhorov.ofMeasure (μs i)) l
      (𝓝 (LevyProkhorov.ofMeasure μ)) :=
    (LevyProkhorov.probabilityMeasureHomeomorph.continuous.tendsto μ).comp h
  rw [tendsto_iff_dist_tendsto_zero] at hLP
  simp_rw [LevyProkhorov.dist_probabilityMeasure_def] at hLP
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLP
    (fun i ↦ levyDist_nonneg (μs i : Measure ℝ) (μ : Measure ℝ))
    (fun i ↦ levyDist_le_levyProkhorovDist (μs i : Measure ℝ) (μ : Measure ℝ))

/-- Convergence to `0` in `levyDist` along a countably generated filter implies weak convergence
in `ProbabilityMeasure ℝ`. -/
theorem tendsto_probabilityMeasure_of_tendsto_levyDist
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (h : Tendsto (fun i ↦ levyDist (μs i : Measure ℝ) (μ : Measure ℝ)) l (𝓝 0)) :
    Tendsto μs l (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_continuousAt_tendsto_cdf]
  intro x hx
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  rw [Metric.continuousAt_iff] at hx
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hx (ε / 2) (half_pos hε)
  set δ : ℝ := min (δ₁ / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (half_pos hε)
  filter_upwards [h δ hδ_pos] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (levyDist_nonneg _ _)] at hi
  have hsymm : levyDist (μ : Measure ℝ) (μs i : Measure ℝ) < δ := by
    rwa [levyDist_symm]
  have hcdf_bounds := forall_cdf_of_levyDist_lt hsymm x
  have hdist_lo : dist (x - δ) x < δ₁ := by
    rw [Real.dist_eq]
    have h_eq : x - δ - x = -δ := by ring
    rw [h_eq, abs_neg, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁_pos)
  have hdist_hi : dist (x + δ) x < δ₁ := by
    rw [Real.dist_eq]
    have h_eq : x + δ - x = δ := by ring
    rw [h_eq, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁_pos)
  have hlo_val := abs_lt.mp (by simpa [Real.dist_eq] using hδ₁ hdist_lo)
  have hhi_val := abs_lt.mp (by simpa [Real.dist_eq] using hδ₁ hdist_hi)
  have hδ_le : δ ≤ ε / 2 := min_le_right _ _
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hcdf_bounds.1, hcdf_bounds.2, hlo_val.1, hhi_val.2]

/-- Along a countably generated filter, weak convergence in `ProbabilityMeasure ℝ` is equivalent
to convergence to `0` in `levyDist`. -/
theorem tendsto_probabilityMeasure_iff_tendsto_levyDist
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (μs : ι → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ) :
    Tendsto μs l (𝓝 μ) ↔
      Tendsto (fun i ↦ levyDist (μs i : Measure ℝ) (μ : Measure ℝ)) l (𝓝 0) :=
  ⟨tendsto_levyDist_zero_of_tendsto_probabilityMeasure,
   tendsto_probabilityMeasure_of_tendsto_levyDist⟩

end LevyWeakConvergence

/-! ### Empirical CDF index bounds and sign-reversal symmetry -/

section EmpiricalCdfAndReflection

private lemma cdf_empiricalMeasureOfFintype_eq_card_div
    {m : ℕ} [Nonempty (Fin m)] (y : Fin m → ℝ) (x : ℝ) :
    cdf (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ) x =
      ((Finset.univ.filter (fun i : Fin m ↦ y i ≤ x)).card : ℝ) / (m : ℝ) := by
  rw [cdf_eq_real, Measure.real_def,
    TauCeti.Probability.empiricalMeasureOfFintype_apply measurableSet_Iic]
  simp only [Fintype.card_fin, Set.indicator_apply, Set.mem_Iic, Pi.one_apply,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]
  congr 1
  have hsum : (∑ i : Fin m, if y i ≤ x then (1 : ℝ≥0∞) else 0) =
      ((Finset.univ.filter (fun i : Fin m ↦ y i ≤ x)).card : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [hsum, ENNReal.toReal_natCast]

private lemma cdf_empiricalMeasureOfFintype_orderedTuple_le_of_lt
    {m : ℕ} [Nonempty (Fin m)] (hm : 0 < m) (z : OrderedTuple m) (k : Fin m) {x : ℝ}
    (hx : x < z.1 k) :
    cdf (TauCeti.Probability.empiricalMeasureOfFintype z.1 : Measure ℝ) x ≤
      (k.val : ℝ) / (m : ℝ) := by
  rw [cdf_empiricalMeasureOfFintype_eq_card_div]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  refine div_le_div_of_nonneg_right ?_ hm_pos.le
  norm_cast
  have hsub : Finset.univ.filter (fun i : Fin m ↦ z.1 i ≤ x) ⊆ Finset.Iio k := by
    intro i hi
    have hzi : z.1 i ≤ x := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_Iio]
    by_contra! hki
    have hzk : z.1 k ≤ z.1 i := z.2 hki
    linarith
  exact (Finset.card_le_card hsub).trans (by rw [Fin.card_Iio])

private lemma le_cdf_empiricalMeasureOfFintype_orderedTuple_of_le
    {m : ℕ} [Nonempty (Fin m)] (hm : 0 < m) (z : OrderedTuple m) (k : Fin m) {x : ℝ}
    (hx : z.1 k ≤ x) :
    ((k.val + 1 : ℕ) : ℝ) / (m : ℝ) ≤
      cdf (TauCeti.Probability.empiricalMeasureOfFintype z.1 : Measure ℝ) x := by
  rw [cdf_empiricalMeasureOfFintype_eq_card_div]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  refine div_le_div_of_nonneg_right ?_ hm_pos.le
  norm_cast
  have hsub : Finset.Iic k ⊆ Finset.univ.filter (fun i : Fin m ↦ z.1 i ≤ x) := by
    intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    exact (z.2 (Finset.mem_Iic.mp hi)).trans hx
  calc k.val + 1 = (Finset.Iic k).card := by rw [Fin.card_Iic]
    _ ≤ (Finset.univ.filter (fun i : Fin m ↦ z.1 i ≤ x)).card := Finset.card_le_card hsub

private lemma sub_le_entry_of_levyDist_empiricalMeasure_lt
    {n : ℕ} [Nonempty (Fin n)] (hn : 0 < n) (z z' : OrderedTuple n) {ε : ℝ}
    (hdist :
      ProbabilityTheory.levyDist
        (TauCeti.Probability.empiricalMeasureOfFintype z.1 : Measure ℝ)
        (TauCeti.Probability.empiricalMeasureOfFintype z'.1 : Measure ℝ) < ε)
    (s : Fin n) (hk : s.val + ⌊(n : ℝ) * ε⌋₊ < n) :
    z.1 s - ε ≤ z'.1 ⟨s.val + ⌊(n : ℝ) * ε⌋₊, hk⟩ := by
  by_contra! hlt
  set k : Fin n := ⟨s.val + ⌊(n : ℝ) * ε⌋₊, hk⟩
  set y : ℝ := z'.1 k
  have hcdf_step := (forall_cdf_of_levyDist_lt hdist y).2
  have hlo := le_cdf_empiricalMeasureOfFintype_orderedTuple_of_le hn z' k le_rfl
  have hhi := cdf_empiricalMeasureOfFintype_orderedTuple_le_of_lt hn z s
    (show y + ε < z.1 s by dsimp [y]; linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hineq : ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) ≤ (s.val : ℝ) / (n : ℝ) + ε := by
    linarith
  have hmul : ((k.val + 1 : ℕ) : ℝ) ≤ (s.val : ℝ) + (n : ℝ) * ε := by
    have h1 := (div_le_iff₀ hn_pos).mp hineq
    rw [add_mul, div_mul_cancel₀ _ hn_pos.ne'] at h1
    linarith
  have hk_cast : ((k.val + 1 : ℕ) : ℝ) = (s.val : ℝ) + (⌊(n : ℝ) * ε⌋₊ : ℝ) + 1 := by
    dsimp [k]
    push_cast
    ring
  have hfloor := Nat.lt_floor_add_one ((n : ℝ) * ε)
  linarith

/-- Reversing index order and negating coordinates maps `OrderedTuple m` to `OrderedTuple m`. -/
def revNegTuple {m : ℕ} (z : OrderedTuple m) : OrderedTuple m :=
  ⟨fun j : Fin m ↦ -z.1 ⟨m - 1 - j.val, by omega⟩, fun i j hij ↦ by
    have hidx : (⟨m - 1 - j.val, by omega⟩ : Fin m) ≤ ⟨m - 1 - i.val, by omega⟩ :=
      Fin.mk_le_mk.mpr (by have : i.val ≤ j.val := hij; omega)
    exact neg_le_neg (z.2 hidx)⟩

/-- Definitional unfolding of `revNegTuple`. -/
theorem revNegTuple_def {m : ℕ} (z : OrderedTuple m) :
    revNegTuple z = ⟨fun j : Fin m ↦ -z.1 ⟨m - 1 - j.val, by omega⟩, fun i j hij ↦ by
      have hidx : (⟨m - 1 - j.val, by omega⟩ : Fin m) ≤ ⟨m - 1 - i.val, by omega⟩ :=
        Fin.mk_le_mk.mpr (by have : i.val ≤ j.val := hij; omega)
      exact neg_le_neg (z.2 hidx)⟩ := (rfl)

/-- Componentwise evaluation of `revNegTuple`. -/
@[simp, grind =]
theorem revNegTuple_apply {m : ℕ} (z : OrderedTuple m) (j : Fin m) :
    (revNegTuple z).1 j = -z.1 ⟨m - 1 - j.val, by omega⟩ := (rfl)

/-- `revNegTuple` is an involution on `OrderedTuple m`. -/
@[simp]
theorem revNegTuple_revNegTuple {m : ℕ} (z : OrderedTuple m) :
    revNegTuple (revNegTuple z) = z := by
  apply Subtype.ext
  funext j
  rw [revNegTuple_apply, revNegTuple_apply, neg_neg]
  exact congrArg z.1 (Fin.ext (by simp; omega))

private lemma empiricalMeasureOfFintype_revNegTuple {m : ℕ} [Nonempty (Fin m)]
    (z : OrderedTuple m) :
    (TauCeti.Probability.empiricalMeasureOfFintype (revNegTuple z).1 : Measure ℝ) =
      (TauCeti.Probability.empiricalMeasureOfFintype z.1 : Measure ℝ).map Neg.neg := by
  let e : Fin m ≃ Fin m :=
    { toFun := fun j ↦ ⟨m - 1 - j.val, by omega⟩
      invFun := fun j ↦ ⟨m - 1 - j.val, by omega⟩
      left_inv := fun j ↦ Fin.ext (by dsimp; omega)
      right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
  have hcomp : (revNegTuple z).1 = Neg.neg ∘ (z.1 ∘ e) := by
    funext j
    rfl
  rw [hcomp, ← TauCeti.Probability.map_empiricalMeasureOfFintype measurable_neg (z.1 ∘ e),
    TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv e z.1]
  rfl

private lemma levyDist_map_neg_le
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    levyDist (μ.map Neg.neg) (ν.map Neg.neg) ≤ levyDist μ ν := by
  refine le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_
  have hd_nonneg : 0 ≤ levyDist μ ν := levyDist_nonneg μ ν
  have hε_pos : 0 < ε := lt_of_le_of_lt hd_nonneg hε
  set δ : ℝ := (ε - levyDist μ ν) / 2
  set ε₀ : ℝ := levyDist μ ν + δ
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hε₀_gt : levyDist μ ν < ε₀ := by dsimp [ε₀]; linarith
  have hε₀_add : ε₀ + δ = ε := by dsimp [ε₀, δ]; ring
  have hcdf_neg (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (t : ℝ) :
      cdf (ρ.map Neg.neg) t = 1 - ρ.real (Set.Iio (-t)) := by
    rw [cdf_eq_real, Measure.real_def, Measure.map_apply measurable_neg measurableSet_Iic]
    have hpre : Neg.neg ⁻¹' Set.Iic t = Set.Ici (-t) := by
      ext y
      simp
    rw [hpre]
    have hdisj : Disjoint (Set.Iio (-t)) (Set.Ici (-t)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1
    have hunion : Set.Iio (-t) ∪ Set.Ici (-t) = Set.univ := Set.Iio_union_Ici
    have hsum : ρ.real (Set.Iio (-t)) + ρ.real (Set.Ici (-t)) = 1 := by
      rw [← measureReal_union hdisj measurableSet_Ici, hunion]
      simp [Measure.real_def]
    rw [← Measure.real_def]
    linarith
  have hone_side (ρ₁ ρ₂ : Measure ℝ) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
      (h12 : levyDist ρ₁ ρ₂ < ε₀) (x : ℝ) :
      cdf (ρ₂.map Neg.neg) x ≤ cdf (ρ₁.map Neg.neg) (x + ε) + ε := by
    rw [hcdf_neg ρ₂ x, hcdf_neg ρ₁ (x + ε)]
    have hsub₁ : Set.Iic (-x - δ) ⊆ Set.Iio (-x) := fun y hy ↦ by
      change y ≤ -x - δ at hy
      change y < -x
      linarith
    have hsub₂ : Set.Iio (-x - ε) ⊆ Set.Iic (-x - ε) := Set.Iio_subset_Iic_self
    have hm₁ : cdf ρ₂ (-x - δ) ≤ ρ₂.real (Set.Iio (-x)) := by
      rw [cdf_eq_real]
      exact measureReal_mono hsub₁
    have hm₂ : ρ₁.real (Set.Iio (-x - ε)) ≤ cdf ρ₁ (-x - ε) := by
      rw [cdf_eq_real]
      exact measureReal_mono hsub₂
    have hstep := (forall_cdf_of_levyDist_lt h12 (-x - δ)).1
    have harg : -x - δ - ε₀ = -x - ε := by linarith [hε₀_add]
    have hneg_add : -(x + ε) = -x - ε := by ring
    rw [harg] at hstep
    rw [hneg_add]
    linarith
  refine levyDist_le_of_forall_cdf hε_pos fun x ↦ ⟨?_, hone_side μ ν hε₀_gt x⟩
  have hsymm : levyDist ν μ < ε₀ := by rwa [levyDist_symm]
  have h := hone_side ν μ hsymm (x - ε)
  have heq : x - ε + ε = x := by ring
  rw [heq] at h
  linarith

private lemma levyDist_map_neg_eq
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    levyDist (μ.map Neg.neg) (ν.map Neg.neg) = levyDist μ ν := by
  refine le_antisymm (levyDist_map_neg_le μ ν) ?_
  have h := levyDist_map_neg_le (μ.map Neg.neg) (ν.map Neg.neg)
  rwa [Measure.map_map measurable_neg measurable_neg, Measure.map_map measurable_neg measurable_neg,
    Function.comp_def, show (fun x : ℝ ↦ - -x) = id by funext x; exact neg_neg x,
    Measure.map_id, Measure.map_id] at h

private lemma weightedDerivSortedRoots_revNegTuple
    {n : ℕ} (hn : 2 ≤ n) (z : OrderedTuple n) :
    weightedDerivSortedRoots hn (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (revNegTuple z) =
      revNegTuple (weightedDerivSortedRoots hn (fun _ ↦ 1) (fun _ ↦ zero_lt_one) z) := by
  let w1 : Fin n → ℝ := fun _ ↦ 1
  have hw1 : ∀ j : Fin n, 0 < w1 j := fun _ ↦ zero_lt_one
  let μ := weightedDerivSortedRoots hn w1 hw1 z
  have hsplits := splits_weightedRootDerivPoly hn w1 hw1 z
  have hcard := card_roots_weightedRootDerivPoly hn w1 hw1 z
  have hdeg_lc := natDegree_and_leadingCoeff_weightedRootDerivPoly
    (show ∑ j : Fin n, w1 j ≠ 0 by simp [w1]; omega) z.1
  have hlc : (weightedRootDerivPoly w1 z.1).leadingCoeff = (n : ℝ) := by
    rw [hdeg_lc.2]
    simp [w1]
  have hfac_rhs : (weightedRootDerivPoly w1 z.1).comp (-X) =
      C ((-1 : ℝ) ^ (n - 1)) * (C (n : ℝ) * ∏ s : Fin (n - 1), (X - C ((revNegTuple μ).1 s))) := by
    have hfac := eq_prod_sortedRootsAsc_of_splits hsplits (n - 1) hcard
    rw [hlc, ← weightedDerivSortedRoots_def hn w1 hw1 z] at hfac
    conv_lhs => rw [hfac]
    rw [mul_comp, C_comp, prod_comp]
    have hprod_neg : ∏ s : Fin (n - 1), (X - C (μ.1 s)).comp (-X) =
        C ((-1 : ℝ) ^ (n - 1)) * ∏ s : Fin (n - 1), (X - C (-μ.1 s)) := by
      have hterm : ∀ s : Fin (n - 1), (X - C (μ.1 s)).comp (-X) = C (-1) * (X - C (-μ.1 s)) := by
        intro s
        simp [sub_comp, X_comp, C_comp, map_neg]
        ring
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, map_pow]
    rw [hprod_neg]
    let e : Fin (n - 1) ≃ Fin (n - 1) :=
      { toFun := fun s ↦ ⟨n - 1 - 1 - s.val, by omega⟩
        invFun := fun s ↦ ⟨n - 1 - 1 - s.val, by omega⟩
        left_inv := fun s ↦ Fin.ext (by dsimp; omega)
        right_inv := fun s ↦ Fin.ext (by dsimp; omega) }
    have hreindex : ∏ s : Fin (n - 1), (X - C (-μ.1 s)) =
        ∏ s : Fin (n - 1), (X - C ((revNegTuple μ).1 s)) := by
      refine Fintype.prod_equiv e _ _ fun s ↦ ?_
      simp only [e, Equiv.coe_fn_mk, revNegTuple_apply]
      have hidx : (⟨n - 1 - 1 - (n - 1 - 1 - s.val), by omega⟩ : Fin (n - 1)) = s :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
    rw [hreindex]
    ring
  have hfac_lhs : (weightedRootDerivPoly w1 z.1).comp (-X) =
      C ((-1 : ℝ) ^ (n - 1)) * weightedRootDerivPoly w1 (revNegTuple z).1 := by
    rw [weightedRootDerivPoly_def, weightedRootDerivPoly_def, sum_comp, Finset.mul_sum]
    let e : Fin n ≃ Fin n :=
      { toFun := fun j ↦ ⟨n - 1 - j.val, by omega⟩
        invFun := fun j ↦ ⟨n - 1 - j.val, by omega⟩
        left_inv := fun j ↦ Fin.ext (by dsimp; omega)
        right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
    refine Fintype.sum_equiv e _ _ fun j ↦ ?_
    rw [mul_comp, C_comp, prod_comp]
    have hprod_j : ∏ l ∈ Finset.univ.erase j, (X - C (z.1 l)).comp (-X) =
        C ((-1 : ℝ) ^ (n - 1)) * ∏ l ∈ Finset.univ.erase (e j), (X - C ((revNegTuple z).1 l)) := by
      have hterm : ∀ l : Fin n, (X - C (z.1 l)).comp (-X) = C (-1) * (X - C (-z.1 l)) := by
        intro l
        simp [sub_comp, X_comp, C_comp, map_neg]
        ring
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, map_pow]
      congr 1
      refine Finset.prod_bij (fun (l : Fin n) _ ↦ e l)
        (fun l hl ↦ Finset.mem_erase.mpr
          ⟨fun h_eq ↦ (Finset.mem_erase.mp hl).1 (e.injective h_eq), Finset.mem_univ _⟩)
        (fun a _ b _ hab ↦ e.injective hab)
        (fun l hl ↦ ⟨e.symm l, Finset.mem_erase.mpr
          ⟨fun h_eq ↦ (Finset.mem_erase.mp hl).1 (by rw [← h_eq, e.apply_symm_apply]),
           Finset.mem_univ _⟩, e.apply_symm_apply l⟩)
        (fun l _ ↦ by
          simp [e, revNegTuple_apply, show n - 1 - (n - 1 - l.val) = l.val by omega])
    rw [hprod_j]
    ring
  have hunit : IsUnit (C ((-1 : ℝ) ^ (n - 1))) :=
    IsUnit.map C (pow_ne_zero (n - 1) (by norm_num : (-1 : ℝ) ≠ 0)).isUnit
  have hpoly_eq : weightedRootDerivPoly w1 (revNegTuple z).1 =
      C (n : ℝ) * ∏ s : Fin (n - 1), (X - C ((revNegTuple μ).1 s)) :=
    hunit.mul_left_cancel (hfac_lhs.symm.trans hfac_rhs)
  rw [weightedDerivSortedRoots_def]
  exact sortedRootsAsc_unique (card_roots_weightedRootDerivPoly hn w1 hw1 (revNegTuple z))
    (Nat.cast_ne_zero.mpr (by omega)) (revNegTuple μ) hpoly_eq

end EmpiricalCdfAndReflection

/-! ### Theorem 2.1 Part 2: Lévy Lipschitz bound for equal-weight derivative roots -/

section LevyLipschitzTheorem

private lemma weightedDerivSortedRoots_sub_le_shift_of_levyDist_lt
    {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n) (z z' : OrderedTuple n) {ε : ℝ}
    (hdist :
      ProbabilityTheory.levyDist
        (TauCeti.Probability.empiricalMeasureOfFintype z.1 : Measure ℝ)
        (TauCeti.Probability.empiricalMeasureOfFintype z'.1 : Measure ℝ) < ε)
    (r : Fin (n - 1)) (hr : r.val + ⌊(n : ℝ) * ε⌋₊ < n - 1) :
    (weightedDerivSortedRoots hn (fun _ ↦ 1) (fun _ ↦ zero_lt_one) z).1 r - ε ≤
      (weightedDerivSortedRoots hn (fun _ ↦ 1) (fun _ ↦ zero_lt_one) z').1
        ⟨r.val + ⌊(n : ℝ) * ε⌋₊, hr⟩ := by
  set q : ℕ := ⌊(n : ℝ) * ε⌋₊
  have hq_lt : q < n := by omega
  set A : ℝ := max 0 (z'.1 ⟨q, hq_lt⟩ - (z.1 ⟨0, by omega⟩ - ε))
  have hA_nonneg : 0 ≤ A := le_max_left _ _
  have hA_bound : z'.1 ⟨q, hq_lt⟩ - A ≤ z.1 ⟨0, by omega⟩ - ε := by
    have hle := le_max_right (0 : ℝ) (z'.1 ⟨q, hq_lt⟩ - (z.1 ⟨0, by omega⟩ - ε))
    dsimp [A]
    linarith
  let zTildeFun : Fin n → ℝ := fun j ↦
    if h : j.val < q then z'.1 j - A else z.1 ⟨j.val - q, by omega⟩ - ε
  have hzTilde_mono : Monotone zTildeFun := by
    intro i j hij
    dsimp [zTildeFun]
    split_ifs with hi hj hj
    · exact sub_le_sub_right (z'.2 hij) A
    · have hi_le : z'.1 i ≤ z'.1 ⟨q, hq_lt⟩ := z'.2 (Fin.mk_le_mk.mpr (by omega))
      have hz_le : z.1 ⟨0, by omega⟩ ≤ z.1 ⟨j.val - q, by omega⟩ :=
        z.2 (Fin.mk_le_mk.mpr (by omega))
      linarith
    · exfalso
      have hij' : i.val ≤ j.val := hij
      omega
    · exact sub_le_sub_right (z.2 (Fin.mk_le_mk.mpr (by omega))) ε
  let zTilde : OrderedTuple n := ⟨zTildeFun, hzTilde_mono⟩
  have hzTilde_le : zTilde ≤ z' := by
    intro j
    change zTildeFun j ≤ z'.1 j
    dsimp [zTildeFun]
    split_ifs with hj
    · linarith
    · let s : Fin n := ⟨j.val - q, by omega⟩
      have hs_eq : (⟨s.val + q, by dsimp [s]; omega⟩ : Fin n) = j :=
        Fin.ext (by dsimp [s]; omega)
      have hentry := sub_le_entry_of_levyDist_empiricalMeasure_lt (by omega) z z' hdist s
        (by dsimp [s]; omega)
      rw [hs_eq] at hentry
      exact hentry
  let w1 : Fin n → ℝ := fun _ ↦ 1
  have hw1 : ∀ j : Fin n, 0 < w1 j := fun _ ↦ zero_lt_one
  have hmono_le : (weightedDerivSortedRoots hn w1 hw1 zTilde).1 ⟨r.val + q, hr⟩ ≤
      (weightedDerivSortedRoots hn w1 hw1 z').1 ⟨r.val + q, hr⟩ :=
    monotone_weightedDerivSortedRoots hn w1 hw1 hzTilde_le ⟨r.val + q, hr⟩
  let zShift : OrderedTuple n :=
    ⟨fun j ↦ z.1 j - ε, fun i j hij ↦ sub_le_sub_right (z.2 hij) ε⟩
  have hshift_eq : (weightedDerivSortedRoots hn w1 hw1 zShift).1 r =
      (weightedDerivSortedRoots hn w1 hw1 z).1 r - ε :=
    congrFun (weightedDerivSortedRoots_sub_const hn w1 hw1 z ε) r
  suffices hcmp : (weightedDerivSortedRoots hn w1 hw1 zShift).1 r ≤
      (weightedDerivSortedRoots hn w1 hw1 zTilde).1 ⟨r.val + q, hr⟩ by
    linarith
  let i₀ : Fin n := ⟨r.val, by omega⟩
  let i₁ : Fin n := ⟨r.val + 1, by omega⟩
  let k₀ : Fin n := ⟨r.val + q, by omega⟩
  let k₁ : Fin n := ⟨r.val + q + 1, by omega⟩
  have hμShift_Icc := weightedDerivSortedRoots_mem_Icc hn w1 hw1 zShift r
  have hμTilde_Icc := weightedDerivSortedRoots_mem_Icc hn w1 hw1 zTilde ⟨r.val + q, hr⟩
  have hk₀_eq : zTilde.1 k₀ = z.1 i₀ - ε := by
    change zTildeFun k₀ = z.1 i₀ - ε
    dsimp [zTildeFun, k₀, i₀]
    split_ifs with hlt_q
    · omega
    · exact congrArg (fun x ↦ x - ε) (congrArg z.1 (Fin.ext (by simp)))
  have hk₁_eq : zTilde.1 k₁ = z.1 i₁ - ε := by
    change zTildeFun k₁ = z.1 i₁ - ε
    dsimp [zTildeFun, k₁, i₁]
    split_ifs with hlt_q
    · omega
    · exact congrArg (fun x ↦ x - ε) (congrArg z.1 (Fin.ext (by simp; omega)))
  rw [hk₀_eq, hk₁_eq] at hμTilde_Icc
  rcases eq_or_lt_of_le (z.2 (Fin.mk_le_mk.mpr (show i₀.val ≤ i₁.val by dsimp [i₀, i₁]; omega)))
    with heq | hlt
  · have h1 : (weightedDerivSortedRoots hn w1 hw1 zShift).1 r = z.1 i₀ - ε :=
      le_antisymm (by simpa [zShift, heq] using hμShift_Icc.2) hμShift_Icc.1
    have h2 : (weightedDerivSortedRoots hn w1 hw1 zTilde).1 ⟨r.val + q, hr⟩ = z.1 i₀ - ε :=
      le_antisymm (by simpa [heq] using hμTilde_Icc.2) hμTilde_Icc.1
    linarith
  · have hlt_shift : zShift.1 i₀ < zShift.1 i₁ := sub_lt_sub_right hlt ε
    obtain ⟨hμShift_Ioo, hμShift_sum⟩ :=
      weightedDerivSortedRoots_mem_Ioo_and_sum_eq_zero hn w1 hw1 zShift r hlt_shift
    have hlt_tilde : zTilde.1 k₀ < zTilde.1 k₁ := by
      rw [hk₀_eq, hk₁_eq]
      exact sub_lt_sub_right hlt ε
    obtain ⟨hμTilde_Ioo, hμTilde_sum⟩ :=
      weightedDerivSortedRoots_mem_Ioo_and_sum_eq_zero hn w1 hw1 zTilde ⟨r.val + q, hr⟩ hlt_tilde
    rw [hk₀_eq, hk₁_eq] at hμTilde_Ioo
    set x₀ : ℝ := (weightedDerivSortedRoots hn w1 hw1 zShift).1 r
    have hx₀_Ioo : x₀ ∈ Set.Ioo (z.1 i₀ - ε) (z.1 i₁ - ε) := hμShift_Ioo
    have hsum_le : ∑ j : Fin n, w1 j / (x₀ - zShift.1 j) ≤
        ∑ j : Fin n, w1 j / (x₀ - zTilde.1 j) := by
      have hsplit_shift : ∑ j : Fin n, w1 j / (x₀ - zShift.1 j) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < n - q), w1 j / (x₀ - zShift.1 j)) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < n - q), w1 j / (x₀ - zShift.1 j)) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
      have hsplit_tilde : ∑ j : Fin n, w1 j / (x₀ - zTilde.1 j) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < q), w1 j / (x₀ - zTilde.1 j)) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < q), w1 j / (x₀ - zTilde.1 j)) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
      have hmatch :
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < n - q), w1 j / (x₀ - zShift.1 j)) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < q), w1 j / (x₀ - zTilde.1 j)) := by
        refine Finset.sum_bij (fun (j : Fin n) hj ↦ (⟨j.val + q, by
            have hj_lt : j.val < n - q := (Finset.mem_filter.mp hj).2
            omega⟩ : Fin n))
          (fun j hj ↦ by
            have hj_lt : j.val < n - q := (Finset.mem_filter.mp hj).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
          (fun a _ b _ hab ↦ Fin.ext (by
            have := Fin.mk.inj hab
            omega))
          (fun j hj ↦ ?_)
          (fun j hj ↦ ?_)
        · have hj_ge : q ≤ j.val := not_lt.mp (Finset.mem_filter.mp hj).2
          exact ⟨⟨j.val - q, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by simp; omega)⟩
        · have hj_lt : j.val < n - q := (Finset.mem_filter.mp hj).2
          have hzt : zTilde.1 ⟨j.val + q, by omega⟩ = zShift.1 j := by
            change zTildeFun ⟨j.val + q, by omega⟩ = z.1 j - ε
            dsimp [zTildeFun]
            split_ifs with hlt_q
            · omega
            · exact congrArg (fun x ↦ x - ε) (congrArg z.1 (Fin.ext (by simp)))
          rw [hzt]
      have hnonpos :
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < n - q),
            w1 j / (x₀ - zShift.1 j) ≤ 0 := by
        refine Finset.sum_nonpos fun j hj ↦ ?_
        have hj_ge : n - q ≤ j.val := not_lt.mp (Finset.mem_filter.mp hj).2
        have hi₁_le : i₁ ≤ j := Fin.mk_le_mk.mpr (by omega)
        have hzj_ge : z.1 i₁ - ε ≤ zShift.1 j := sub_le_sub_right (z.2 hi₁_le) ε
        have hden_neg : x₀ - zShift.1 j < 0 := by linarith [hx₀_Ioo.2]
        exact div_nonpos_of_nonneg_of_nonpos zero_le_one hden_neg.le
      have hnonneg :
          0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < q),
            w1 j / (x₀ - zTilde.1 j) := by
        refine Finset.sum_nonneg fun j hj ↦ ?_
        have hj_lt : j.val < q := (Finset.mem_filter.mp hj).2
        have hzt_eq : zTilde.1 j = z'.1 j - A := by
          change zTildeFun j = z'.1 j - A
          dsimp [zTildeFun]
          split_ifs
          rfl
        have hzj_le : z'.1 j ≤ z'.1 ⟨q, hq_lt⟩ := z'.2 (Fin.mk_le_mk.mpr hj_lt.le)
        have hz0_le : z.1 ⟨0, by omega⟩ ≤ z.1 i₀ := z.2 (Fin.mk_le_mk.mpr (Nat.zero_le _))
        have hden_pos : 0 < x₀ - zTilde.1 j := by linarith [hx₀_Ioo.1]
        exact div_nonneg zero_le_one hden_pos.le
      linarith
    have hno_root : ∀ j : Fin n, zTilde.1 j ∉ Set.Ioo (z.1 i₀ - ε) (z.1 i₁ - ε) := by
      intro j hj
      by_cases hjq : j.val < q
      · have hzt_eq : zTilde.1 j = z'.1 j - A := by
          change zTildeFun j = z'.1 j - A
          dsimp [zTildeFun]
          split_ifs
          rfl
        have hzj_le : z'.1 j ≤ z'.1 ⟨q, hq_lt⟩ := z'.2 (Fin.mk_le_mk.mpr hjq.le)
        have hz0_le : z.1 ⟨0, by omega⟩ ≤ z.1 i₀ := z.2 (Fin.mk_le_mk.mpr (Nat.zero_le _))
        linarith [hj.1]
      · have hzt_eq : zTilde.1 j = z.1 ⟨j.val - q, by omega⟩ - ε := by
          change zTildeFun j = z.1 ⟨j.val - q, by omega⟩ - ε
          dsimp [zTildeFun]
          split_ifs
          rfl
        by_cases hjr : j.val - q ≤ r.val
        · have hle_i₀ : z.1 ⟨j.val - q, by omega⟩ ≤ z.1 i₀ :=
            z.2 (Fin.mk_le_mk.mpr hjr)
          linarith [hj.1]
        · have hge_i₁ : z.1 i₁ ≤ z.1 ⟨j.val - q, by omega⟩ :=
            z.2 (Fin.mk_le_mk.mpr (by omega))
          linarith [hj.2]
    have hanti := strictAntiOn_weightedRootDerivSum (by omega) hw1 zTilde.1 hno_root
    by_contra! hlt_x₀
    have hval_lt := hanti hμTilde_Ioo hx₀_Ioo hlt_x₀
    linarith

private lemma cdf_weightedDerivSortedRoots_le_of_levyDist_lt
    {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n) (z z' : OrderedTuple n) {ε : ℝ} (hε0 : 0 < ε)
    (hdist :
      ProbabilityTheory.levyDist
        (TauCeti.Probability.empiricalMeasureOfFintype z.1 : Measure ℝ)
        (TauCeti.Probability.empiricalMeasureOfFintype z'.1 : Measure ℝ) < ε)
    (x : ℝ) :
    cdf (realRootEmpiricalMeasure (weightedRootDerivPoly (fun _ ↦ 1) z'.1) (n - 1) (by omega)
      (card_roots_weightedRootDerivPoly hn (fun _ ↦ 1) (fun _ ↦ zero_lt_one) z') : Measure ℝ) x ≤
    cdf (realRootEmpiricalMeasure (weightedRootDerivPoly (fun _ ↦ 1) z.1) (n - 1) (by omega)
      (card_roots_weightedRootDerivPoly hn (fun _ ↦ 1) (fun _ ↦ zero_lt_one) z) : Measure ℝ)
      (x + ε) + (n : ℝ) / ((n - 1 : ℕ) : ℝ) * ε := by
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  let w1 : Fin n → ℝ := fun _ ↦ 1
  have hw1 : ∀ j : Fin n, 0 < w1 j := fun _ ↦ zero_lt_one
  let μ := weightedDerivSortedRoots hn w1 hw1 z
  let μ' := weightedDerivSortedRoots hn w1 hw1 z'
  have hF_eq :
      (realRootEmpiricalMeasure (weightedRootDerivPoly w1 z.1) (n - 1) (by omega)
        (card_roots_weightedRootDerivPoly hn w1 hw1 z) : Measure ℝ) =
      (TauCeti.Probability.empiricalMeasureOfFintype μ.1 : Measure ℝ) := by
    rw [realRootEmpiricalMeasure_def, ← weightedDerivSortedRoots_def hn w1 hw1 z]
  have hG_eq :
      (realRootEmpiricalMeasure (weightedRootDerivPoly w1 z'.1) (n - 1) (by omega)
        (card_roots_weightedRootDerivPoly hn w1 hw1 z') : Measure ℝ) =
      (TauCeti.Probability.empiricalMeasureOfFintype μ'.1 : Measure ℝ) := by
    rw [realRootEmpiricalMeasure_def, ← weightedDerivSortedRoots_def hn w1 hw1 z']
  rw [hF_eq, hG_eq]
  have hm : 0 < n - 1 := by omega
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm
  set q : ℕ := ⌊(n : ℝ) * ε⌋₊
  have hq_le : (q : ℝ) ≤ (n : ℝ) * ε := Nat.floor_le (by positivity)
  have hq_div : (q : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) / ((n - 1 : ℕ) : ℝ) * ε := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hq_le hm_pos.le
  by_cases hqm : n - 1 ≤ q
  · have hq_ge_m : ((n - 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hqm
    have hone_le : 1 ≤ (n : ℝ) / ((n - 1 : ℕ) : ℝ) * ε := by
      have h1 : 1 ≤ (q : ℝ) / ((n - 1 : ℕ) : ℝ) := (one_le_div hm_pos).mpr hq_ge_m
      linarith
    have hG_le1 : cdf (TauCeti.Probability.empiricalMeasureOfFintype μ'.1 : Measure ℝ) x ≤ 1 :=
      cdf_le_one _ x
    have hF_nonneg :
        0 ≤ cdf (TauCeti.Probability.empiricalMeasureOfFintype μ.1 : Measure ℝ) (x + ε) :=
      cdf_nonneg _ (x + ε)
    linarith
  · push Not at hqm
    set rLast : Fin (n - 1) := ⟨(n - 1) - 1 - q, by omega⟩
    by_cases hx_last : μ.1 rLast - ε ≤ x
    · have hlo := le_cdf_empiricalMeasureOfFintype_orderedTuple_of_le hm μ rLast
        (show μ.1 rLast ≤ x + ε by linarith)
      have hcast_rLast : ((rLast.val + 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) - (q : ℝ) := by
        dsimp [rLast]
        have hsub_eq : (n - 1) - 1 - q + 1 = (n - 1) - q := by omega
        rw [hsub_eq, Nat.cast_sub hqm.le]
      rw [hcast_rLast] at hlo
      have hG_le1 : cdf (TauCeti.Probability.empiricalMeasureOfFintype μ'.1 : Measure ℝ) x ≤ 1 :=
        cdf_le_one _ x
      have hsum_ge1 :
          1 ≤ (((n - 1 : ℕ) : ℝ) - (q : ℝ)) / ((n - 1 : ℕ) : ℝ) +
            (n : ℝ) / ((n - 1 : ℕ) : ℝ) * ε := by
        have hsub_div : (((n - 1 : ℕ) : ℝ) - (q : ℝ)) / ((n - 1 : ℕ) : ℝ) =
            1 - (q : ℝ) / ((n - 1 : ℕ) : ℝ) := by
          rw [sub_div, div_self hm_pos.ne']
        linarith
      linarith
    · push Not at hx_last
      let S : Finset (Fin (n - 1)) :=
        Finset.univ.filter (fun r : Fin (n - 1) ↦ r.val + q < n - 1 ∧ x < μ.1 r - ε)
      have hS_ne : S.Nonempty := ⟨rLast, Finset.mem_filter.mpr
        ⟨Finset.mem_univ rLast, ⟨by dsimp [rLast]; omega, hx_last⟩⟩⟩
      let r₀ : Fin (n - 1) := S.min' hS_ne
      have hr₀_mem := Finset.mem_filter.mp (Finset.min'_mem S hS_ne)
      have hr₀_q : r₀.val + q < n - 1 := hr₀_mem.2.1
      have hr₀_x : x < μ.1 r₀ - ε := hr₀_mem.2.2
      have hstep : μ.1 r₀ - ε ≤ μ'.1 ⟨r₀.val + q, hr₀_q⟩ :=
        weightedDerivSortedRoots_sub_le_shift_of_levyDist_lt hn z z' hdist r₀ hr₀_q
      have hG_upper := cdf_empiricalMeasureOfFintype_orderedTuple_le_of_lt hm μ'
        ⟨r₀.val + q, hr₀_q⟩ (show x < μ'.1 ⟨r₀.val + q, hr₀_q⟩ by linarith)
      have hcast_rq : (((⟨r₀.val + q, hr₀_q⟩ : Fin (n - 1)).val : ℝ) / ((n - 1 : ℕ) : ℝ)) =
          (r₀.val : ℝ) / ((n - 1 : ℕ) : ℝ) + (q : ℝ) / ((n - 1 : ℕ) : ℝ) := by
        simp [Nat.cast_add, add_div]
      rw [hcast_rq] at hG_upper
      rcases Nat.eq_zero_or_pos r₀.val with hr₀_zero | hr₀_pos
      · have hF_nonneg :
            0 ≤ cdf (TauCeti.Probability.empiricalMeasureOfFintype μ.1 : Measure ℝ) (x + ε) :=
          cdf_nonneg _ (x + ε)
        rw [hr₀_zero, Nat.cast_zero, zero_div, zero_add] at hG_upper
        linarith
      · let r₁ : Fin (n - 1) := ⟨r₀.val - 1, by omega⟩
        have hr₁_not : r₁ ∉ S := fun hm_in ↦ by
          have hle := Finset.min'_le S r₁ hm_in
          have hlt : r₁.val < r₀.val := by dsimp [r₁]; omega
          exact not_lt_of_ge hle (Fin.mk_lt_mk.mpr hlt)
        have hr₁_le : μ.1 r₁ - ε ≤ x := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hr₁_not
          exact hr₁_not (by dsimp [r₁]; omega)
        have hF_lower := le_cdf_empiricalMeasureOfFintype_orderedTuple_of_le hm μ r₁
          (show μ.1 r₁ ≤ x + ε by linarith)
        have hr₁_cast : ((r₁.val + 1 : ℕ) : ℝ) = (r₀.val : ℝ) := by
          dsimp [r₁]
          have h_eq : r₀.val - 1 + 1 = r₀.val := Nat.sub_add_cancel hr₀_pos
          rw [h_eq]
        rw [hr₁_cast] at hF_lower
        linarith

/-- **Theorem 2.1 Part 2** (`\label{monotonicity}` in `Dynamicsofrootsets.tex`):
for `n ≥ 2` and equal positive weights $w_1 = \dots = w_n > 0$, the map sending an ordered root
tuple $z \in \Delta_n$ to the sorted roots of
$\sum_{j=1}^n w_j \prod_{\ell \ne j} (X - z_\ell) \in \Delta_{n-1}$ is $n/(n-1)$-Lipschitz
with respect to the Lévy metric between empirical measures. -/
theorem levyDist_weightedDerivSortedRoots_le {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n)
    (w : Fin n → ℝ) (hw_pos : ∀ j : Fin n, 0 < w j) (hw_eq : ∀ j : Fin n, w j = w ⟨0, by omega⟩)
    (z z' : OrderedTuple n) :
    ProbabilityTheory.levyDist
      (realRootEmpiricalMeasure (weightedRootDerivPoly w z.1) (n - 1) (by omega)
        (card_roots_weightedRootDerivPoly hn w hw_pos z) : Measure ℝ)
      (realRootEmpiricalMeasure (weightedRootDerivPoly w z'.1) (n - 1) (by omega)
        (card_roots_weightedRootDerivPoly hn w hw_pos z') : Measure ℝ) ≤
      (n : ℝ) / ((n - 1 : ℕ) : ℝ) *
        ProbabilityTheory.levyDist
          (TauCeti.Probability.empiricalMeasureOfFintype z.1 : Measure ℝ)
          (TauCeti.Probability.empiricalMeasureOfFintype z'.1 : Measure ℝ) := by
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  let w1 : Fin n → ℝ := fun _ ↦ 1
  have hw1 : ∀ j : Fin n, 0 < w1 j := fun _ ↦ zero_lt_one
  have hreduce : ∀ y : OrderedTuple n,
      (realRootEmpiricalMeasure (weightedRootDerivPoly w y.1) (n - 1) (by omega)
        (card_roots_weightedRootDerivPoly hn w hw_pos y) : Measure ℝ) =
      (realRootEmpiricalMeasure (weightedRootDerivPoly w1 y.1) (n - 1) (by omega)
        (card_roots_weightedRootDerivPoly hn w1 hw1 y) : Measure ℝ) := by
    intro y
    have hsmul := weightedDerivSortedRoots_smul hn w1 hw1 (hw_pos ⟨0, by omega⟩) y
    have hw_smul : (fun j : Fin n ↦ w ⟨0, by omega⟩ * w1 j) = w := by
      funext j
      simp [w1, hw_eq j]
    have hsorted_eq : weightedDerivSortedRoots hn w hw_pos y =
        weightedDerivSortedRoots hn w1 hw1 y := by
      convert hsmul using 2
      exact hw_smul.symm
    rw [realRootEmpiricalMeasure_def, realRootEmpiricalMeasure_def,
      ← weightedDerivSortedRoots_def hn w hw_pos y,
      ← weightedDerivSortedRoots_def hn w1 hw1 y, hsorted_eq]
  rw [hreduce z, hreduce z']
  set d : ℝ := ProbabilityTheory.levyDist
    (TauCeti.Probability.empiricalMeasureOfFintype z.1 : Measure ℝ)
    (TauCeti.Probability.empiricalMeasureOfFintype z'.1 : Measure ℝ)
  have hd_nonneg : 0 ≤ d := levyDist_nonneg _ _
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcoeff_ge1 : 1 ≤ (n : ℝ) / ((n - 1 : ℕ) : ℝ) := by
    rw [one_le_div hm_pos]
    exact Nat.cast_le.mpr (by omega)
  have hcoeff_pos : 0 < (n : ℝ) / ((n - 1 : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hcoeff_ge1
  suffices hforall : ∀ ε' : ℝ, d < ε' →
      ProbabilityTheory.levyDist
        (realRootEmpiricalMeasure (weightedRootDerivPoly w1 z.1) (n - 1) (by omega)
          (card_roots_weightedRootDerivPoly hn w1 hw1 z) : Measure ℝ)
        (realRootEmpiricalMeasure (weightedRootDerivPoly w1 z'.1) (n - 1) (by omega)
          (card_roots_weightedRootDerivPoly hn w1 hw1 z') : Measure ℝ) ≤
      (n : ℝ) / ((n - 1 : ℕ) : ℝ) * ε' by
    have ht : Tendsto (fun ε' : ℝ ↦ (n : ℝ) / ((n - 1 : ℕ) : ℝ) * ε') (𝓝[>] d)
        (𝓝 ((n : ℝ) / ((n - 1 : ℕ) : ℝ) * d)) :=
      (continuous_const.mul continuous_id).continuousWithinAt
    exact ge_of_tendsto ht (eventually_nhdsWithin_iff.mpr
      (Eventually.of_forall fun ε' hε' ↦ hforall ε' hε'))
  intro ε' hε'
  have hε'_pos : 0 < ε' := lt_of_le_of_lt hd_nonneg hε'
  by_cases hε'_ge1 : 1 ≤ ε'
  · have hle1 : ProbabilityTheory.levyDist
        (realRootEmpiricalMeasure (weightedRootDerivPoly w1 z.1) (n - 1) (by omega)
          (card_roots_weightedRootDerivPoly hn w1 hw1 z) : Measure ℝ)
        (realRootEmpiricalMeasure (weightedRootDerivPoly w1 z'.1) (n - 1) (by omega)
          (card_roots_weightedRootDerivPoly hn w1 hw1 z') : Measure ℝ) ≤ 1 :=
      levyDist_le_one _ _
    have hmul_ge1 : 1 ≤ (n : ℝ) / ((n - 1 : ℕ) : ℝ) * ε' := by
      nlinarith
    exact hle1.trans hmul_ge1
  · push Not at hε'_ge1
    set ε : ℝ := (d + ε') / 2
    set η : ℝ := ε' - ε
    have hε_gt : d < ε := by dsimp [ε]; linarith
    have hε_pos : 0 < ε := lt_of_le_of_lt hd_nonneg hε_gt
    have hη_pos : 0 < η := by dsimp [η, ε]; linarith
    have hε_add_η : ε + η = ε' := by dsimp [η]; ring
    have hε_le_ε' : ε ≤ ε' := by linarith
    let μ := weightedDerivSortedRoots hn w1 hw1 z
    let μ' := weightedDerivSortedRoots hn w1 hw1 z'
    have hF_eq :
        (realRootEmpiricalMeasure (weightedRootDerivPoly w1 z.1) (n - 1) (by omega)
          (card_roots_weightedRootDerivPoly hn w1 hw1 z) : Measure ℝ) =
        (TauCeti.Probability.empiricalMeasureOfFintype μ.1 : Measure ℝ) := by
      rw [realRootEmpiricalMeasure_def, ← weightedDerivSortedRoots_def hn w1 hw1 z]
    have hG_eq :
        (realRootEmpiricalMeasure (weightedRootDerivPoly w1 z'.1) (n - 1) (by omega)
          (card_roots_weightedRootDerivPoly hn w1 hw1 z') : Measure ℝ) =
        (TauCeti.Probability.empiricalMeasureOfFintype μ'.1 : Measure ℝ) := by
      rw [realRootEmpiricalMeasure_def, ← weightedDerivSortedRoots_def hn w1 hw1 z']
    have hrev_dist : ProbabilityTheory.levyDist
        (TauCeti.Probability.empiricalMeasureOfFintype (revNegTuple z).1 : Measure ℝ)
        (TauCeti.Probability.empiricalMeasureOfFintype (revNegTuple z').1 : Measure ℝ) < ε := by
      rw [empiricalMeasureOfFintype_revNegTuple z,
        empiricalMeasureOfFintype_revNegTuple z', levyDist_map_neg_eq]
      exact hε_gt
    refine levyDist_le_of_forall_cdf (mul_pos hcoeff_pos hε'_pos) fun x ↦ ⟨?_, ?_⟩
    · -- Lower bound via sign-reversal / order-reversal reflection
      have hrev_bound := cdf_weightedDerivSortedRoots_le_of_levyDist_lt hn
        (revNegTuple z) (revNegTuple z') hε_pos hrev_dist (-x)
      have hrev_z : weightedDerivSortedRoots hn (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
          (revNegTuple z) = revNegTuple μ :=
        weightedDerivSortedRoots_revNegTuple hn z
      have hrev_z' : weightedDerivSortedRoots hn (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
          (revNegTuple z') = revNegTuple μ' :=
        weightedDerivSortedRoots_revNegTuple hn z'
      have hF_rev :
          (realRootEmpiricalMeasure (weightedRootDerivPoly (fun _ ↦ 1) (revNegTuple z).1) (n - 1)
            (by omega)
            (card_roots_weightedRootDerivPoly hn (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
              (revNegTuple z)) : Measure ℝ) =
          (TauCeti.Probability.empiricalMeasureOfFintype μ.1 : Measure ℝ).map Neg.neg := by
        rw [realRootEmpiricalMeasure_def,
          ← weightedDerivSortedRoots_def hn (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (revNegTuple z),
          hrev_z, empiricalMeasureOfFintype_revNegTuple μ]
      have hG_rev :
          (realRootEmpiricalMeasure (weightedRootDerivPoly (fun _ ↦ 1) (revNegTuple z').1)
            (n - 1) (by omega)
            (card_roots_weightedRootDerivPoly hn (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
              (revNegTuple z')) : Measure ℝ) =
          (TauCeti.Probability.empiricalMeasureOfFintype μ'.1 : Measure ℝ).map Neg.neg := by
        rw [realRootEmpiricalMeasure_def,
          ← weightedDerivSortedRoots_def hn (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (revNegTuple z'),
          hrev_z', empiricalMeasureOfFintype_revNegTuple μ']
      rw [hF_rev, hG_rev] at hrev_bound
      have hcdf_neg (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (t : ℝ) :
          cdf (ρ.map Neg.neg) t = 1 - ρ.real (Set.Iio (-t)) := by
        rw [cdf_eq_real, Measure.real_def, Measure.map_apply measurable_neg measurableSet_Iic]
        have hpre : Neg.neg ⁻¹' Set.Iic t = Set.Ici (-t) := by
          ext y
          simp
        rw [hpre]
        have hdisj : Disjoint (Set.Iio (-t)) (Set.Ici (-t)) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1
        have hsum : ρ.real (Set.Iio (-t)) + ρ.real (Set.Ici (-t)) = 1 := by
          rw [← measureReal_union hdisj measurableSet_Ici, Set.Iio_union_Ici]
          simp [Measure.real_def]
        rw [← Measure.real_def]
        linarith
      rw [hcdf_neg, hcdf_neg] at hrev_bound
      have hneg_neg : -(-x) = x := neg_neg x
      have hneg_arg : -(-x + ε) = x - ε := by ring
      rw [hneg_neg, hneg_arg] at hrev_bound
      have hG_Iio : (TauCeti.Probability.empiricalMeasureOfFintype μ'.1 : Measure ℝ).real
          (Set.Iio x) ≤
          cdf (TauCeti.Probability.empiricalMeasureOfFintype μ'.1 : Measure ℝ) x := by
        rw [cdf_eq_real]
        exact measureReal_mono Set.Iio_subset_Iic_self
      have hF_Iio : cdf (TauCeti.Probability.empiricalMeasureOfFintype μ.1 : Measure ℝ)
          (x - ((n : ℝ) / ((n - 1 : ℕ) : ℝ) * ε')) ≤
          (TauCeti.Probability.empiricalMeasureOfFintype μ.1 : Measure ℝ).real
            (Set.Iio (x - ε)) := by
        rw [cdf_eq_real]
        refine measureReal_mono fun y hy ↦ ?_
        change y ≤ x - ((n : ℝ) / ((n - 1 : ℕ) : ℝ) * ε') at hy
        change y < x - ε
        have hmul_ge : ε' ≤ (n : ℝ) / ((n - 1 : ℕ) : ℝ) * ε' := by nlinarith
        linarith
      rw [hF_eq, hG_eq]
      have hmul_mono : (n : ℝ) / ((n - 1 : ℕ) : ℝ) * ε ≤ (n : ℝ) / ((n - 1 : ℕ) : ℝ) * ε' :=
        mul_le_mul_of_nonneg_left hε_le_ε' hcoeff_pos.le
      linarith
    · -- Upper bound directly from `cdf_weightedDerivSortedRoots_le_of_levyDist_lt`
      have hup := cdf_weightedDerivSortedRoots_le_of_levyDist_lt hn z z' hε_pos hε_gt x
      rw [hF_eq, hG_eq] at hup ⊢
      have hcdf_mono :
          cdf (TauCeti.Probability.empiricalMeasureOfFintype μ.1 : Measure ℝ) (x + ε) ≤
          cdf (TauCeti.Probability.empiricalMeasureOfFintype μ.1 : Measure ℝ)
            (x + (n : ℝ) / ((n - 1 : ℕ) : ℝ) * ε') :=
        monotone_cdf _ (by nlinarith)
      have hmul_mono : (n : ℝ) / ((n - 1 : ℕ) : ℝ) * ε ≤ (n : ℝ) / ((n - 1 : ℕ) : ℝ) * ε' :=
        mul_le_mul_of_nonneg_left hε_le_ε' hcoeff_pos.le
      linarith

end LevyLipschitzTheorem

/-! ### Iterated derivative Lévy Lipschitz bound and Section 2 Proposition -/

section IteratedDerivativeAndProposition

/-- For a splitting real polynomial `p` with `p.roots.card = n` and `k < n`, the `k`-th
derivative `derivative^[k] p` splits over `ℝ` and has `n - k` roots counted with multiplicity. -/
theorem iterated_derivative_splits_and_card_roots {p : ℝ[X]} (hp : p.Splits) {n : ℕ}
    (hcard : p.roots.card = n) {k : ℕ} (hk : k < n) :
    (derivative^[k] p).Splits ∧ (derivative^[k] p).roots.card = n - k := by
  induction k with
  | zero =>
    simpa using ⟨hp, hcard⟩
  | succ k ih =>
    obtain ⟨hsp_k, hcard_k⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    refine ⟨derivative_splits_of_splits hsp_k (by omega) hcard_k, ?_⟩
    obtain ⟨hcard_k1, _⟩ := card_roots_derivative_of_splits hsp_k (by omega) hcard_k
    omega

/-- Iterated derivative Lévy Lipschitz bound: for real-splitting polynomials `p, q` of root count
`n ≥ 1` and any `0 ≤ k < n`, the Lévy distance between the empirical root measures of
`derivative^[k] p` and `derivative^[k] q` is at most `n / (n - k)` times the Lévy distance
between the empirical root measures of `p` and `q`. -/
theorem levyDist_iterated_derivative_empiricalMeasure_le {p q : ℝ[X]}
    (hp : p.Splits) (hq : q.Splits)
    {n : ℕ} (hn : 1 ≤ n) (hcardp : p.roots.card = n) (hcardq : q.roots.card = n)
    {k : ℕ} (hk : k < n)
    (hcardp_k : (derivative^[k] p).roots.card = n - k)
    (hcardq_k : (derivative^[k] q).roots.card = n - k) :
    ProbabilityTheory.levyDist
      (realRootEmpiricalMeasure (derivative^[k] p) (n - k) (by omega) hcardp_k : Measure ℝ)
      (realRootEmpiricalMeasure (derivative^[k] q) (n - k) (by omega) hcardq_k : Measure ℝ) ≤
      (n : ℝ) / ((n - k : ℕ) : ℝ) *
        ProbabilityTheory.levyDist
          (realRootEmpiricalMeasure p n (by omega) hcardp : Measure ℝ)
          (realRootEmpiricalMeasure q n (by omega) hcardq : Measure ℝ) := by
  induction k with
  | zero =>
    have hn_ne : ((n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Function.iterate_zero_apply, Nat.sub_zero, div_self hn_ne, one_mul]
    exact le_rfl
  | succ k ih =>
    have : Nonempty (Fin (n - k)) := ⟨⟨0, by omega⟩⟩
    obtain ⟨hsp_p, hcard_p⟩ :=
      iterated_derivative_splits_and_card_roots hp hcardp (k := k) (by omega)
    obtain ⟨hsp_q, hcard_q⟩ :=
      iterated_derivative_splits_and_card_roots hq hcardq (k := k) (by omega)
    have hih := ih (by omega) hcard_p hcard_q
    obtain ⟨hcard_p1, hsorted_p1⟩ := card_roots_derivative_of_splits hsp_p (by omega) hcard_p
    obtain ⟨hcard_q1, hsorted_q1⟩ := card_roots_derivative_of_splits hsp_q (by omega) hcard_q
    let w1 : Fin (n - k) → ℝ := fun _ ↦ 1
    have hw1 : ∀ j : Fin (n - k), 0 < w1 j := fun _ ↦ zero_lt_one
    have hsub_eq : ((n - k) - 1 : ℕ) = n - (k + 1) := by omega
    have hp_meas :
        (realRootEmpiricalMeasure (derivative^[k + 1] p) (n - (k + 1)) (by omega) hcardp_k :
          Measure ℝ) =
        (realRootEmpiricalMeasure (weightedRootDerivPoly w1 (sortedRootsAsc (derivative^[k] p)
          (n - k) hcard_p).1) ((n - k) - 1) (by omega)
          (card_roots_weightedRootDerivPoly (by omega) w1 hw1 _) : Measure ℝ) := by
      have h1 :
          (realRootEmpiricalMeasure (derivative^[k + 1] p) (n - (k + 1)) (by omega) hcardp_k :
            Measure ℝ) =
          (realRootEmpiricalMeasure (derivative^[k] p).derivative ((n - k) - 1) (by omega)
            hcard_p1 : Measure ℝ) := by
        congr 1
        congr 1
        exact Function.iterate_succ_apply' derivative k p
      rw [h1, realRootEmpiricalMeasure_def, realRootEmpiricalMeasure_def,
        ← weightedDerivSortedRoots_def (by omega) w1 hw1 _, hsorted_p1]
    have hq_meas :
        (realRootEmpiricalMeasure (derivative^[k + 1] q) (n - (k + 1)) (by omega) hcardq_k :
          Measure ℝ) =
        (realRootEmpiricalMeasure (weightedRootDerivPoly w1 (sortedRootsAsc (derivative^[k] q)
          (n - k) hcard_q).1) ((n - k) - 1) (by omega)
          (card_roots_weightedRootDerivPoly (by omega) w1 hw1 _) : Measure ℝ) := by
      have h1 :
          (realRootEmpiricalMeasure (derivative^[k + 1] q) (n - (k + 1)) (by omega) hcardq_k :
            Measure ℝ) =
          (realRootEmpiricalMeasure (derivative^[k] q).derivative ((n - k) - 1) (by omega)
            hcard_q1 : Measure ℝ) := by
        congr 1
        congr 1
        exact Function.iterate_succ_apply' derivative k q
      rw [h1, realRootEmpiricalMeasure_def, realRootEmpiricalMeasure_def,
        ← weightedDerivSortedRoots_def (by omega) w1 hw1 _, hsorted_q1]
    rw [hp_meas, hq_meas]
    have hstep := levyDist_weightedDerivSortedRoots_le (by omega) w1 hw1 (fun _ ↦ rfl)
      (sortedRootsAsc (derivative^[k] p) (n - k) hcard_p)
      (sortedRootsAsc (derivative^[k] q) (n - k) hcard_q)
    have hemp_p :
        (TauCeti.Probability.empiricalMeasureOfFintype
          (sortedRootsAsc (derivative^[k] p) (n - k) hcard_p).1 : Measure ℝ) =
        (realRootEmpiricalMeasure (derivative^[k] p) (n - k) (by omega) hcard_p : Measure ℝ) := by
      rw [realRootEmpiricalMeasure_def]
    have hemp_q :
        (TauCeti.Probability.empiricalMeasureOfFintype
          (sortedRootsAsc (derivative^[k] q) (n - k) hcard_q).1 : Measure ℝ) =
        (realRootEmpiricalMeasure (derivative^[k] q) (n - k) (by omega) hcard_q : Measure ℝ) := by
      rw [realRootEmpiricalMeasure_def]
    rw [hemp_p, hemp_q] at hstep
    have hratio_nonneg : 0 ≤ ((n - k : ℕ) : ℝ) / (((n - k) - 1 : ℕ) : ℝ) := by positivity
    have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc ProbabilityTheory.levyDist
          (realRootEmpiricalMeasure (weightedRootDerivPoly w1 (sortedRootsAsc (derivative^[k] p)
            (n - k) hcard_p).1) ((n - k) - 1) (by omega)
            (card_roots_weightedRootDerivPoly (by omega) w1 hw1 _) : Measure ℝ)
          (realRootEmpiricalMeasure (weightedRootDerivPoly w1 (sortedRootsAsc (derivative^[k] q)
            (n - k) hcard_q).1) ((n - k) - 1) (by omega)
            (card_roots_weightedRootDerivPoly (by omega) w1 hw1 _) : Measure ℝ)
        ≤ ((n - k : ℕ) : ℝ) / (((n - k) - 1 : ℕ) : ℝ) *
            ProbabilityTheory.levyDist
              (realRootEmpiricalMeasure (derivative^[k] p) (n - k) (by omega) hcard_p : Measure ℝ)
              (realRootEmpiricalMeasure (derivative^[k] q) (n - k) (by omega)
                hcard_q : Measure ℝ) :=
          hstep
      _ ≤ ((n - k : ℕ) : ℝ) / (((n - k) - 1 : ℕ) : ℝ) *
            ((n : ℝ) / ((n - k : ℕ) : ℝ) *
              ProbabilityTheory.levyDist
                (realRootEmpiricalMeasure p n (by omega) hcardp : Measure ℝ)
                (realRootEmpiricalMeasure q n (by omega) hcardq : Measure ℝ)) :=
          mul_le_mul_of_nonneg_left hih hratio_nonneg
      _ = (n : ℝ) / ((n - (k + 1) : ℕ) : ℝ) *
            ProbabilityTheory.levyDist
              (realRootEmpiricalMeasure p n (by omega) hcardp : Measure ℝ)
              (realRootEmpiricalMeasure q n (by omega) hcardq : Measure ℝ) := by
          rw [hsub_eq]
          field_simp [hnk_ne]

/-- **Section 2 Proposition** (`Dynamicsofrootsets.tex`, lines 334–346):
let $t \in (0, 1)$, and let $P_n, Q_n$ be real-splitting polynomials of degree $n \ge 1$ whose
empirical root measures both converge weakly to $\mu_0$ as $n \to \infty$. If the empirical
root measures of the $\lfloor t n \rfloor$-th derivatives of $P_n$ converge weakly to $\mu_t$,
then the empirical root measures of the $\lfloor t n \rfloor$-th derivatives of $Q_n$ also
converge weakly to $\mu_t$. -/
theorem tendsto_iterated_derivative_empiricalMeasure_of_tendsto {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) (P Q : ℕ → ℝ[X])
    (hP_splits : ∀ n : ℕ, 1 ≤ n → (P n).Splits)
    (hQ_splits : ∀ n : ℕ, 1 ≤ n → (Q n).Splits)
    (hP_card : ∀ n : ℕ, 1 ≤ n → (P n).roots.card = n)
    (hQ_card : ∀ n : ℕ, 1 ≤ n → (Q n).roots.card = n)
    (μ₀ μₜ : ProbabilityMeasure ℝ)
    (hP_lim : Tendsto (fun n : ℕ ↦
        realRootEmpiricalMeasure (P (n + 1)) (n + 1) (Nat.succ_pos n)
          (hP_card (n + 1) (by omega)))
      atTop (𝓝 μ₀))
    (hQ_lim : Tendsto (fun n : ℕ ↦
        realRootEmpiricalMeasure (Q (n + 1)) (n + 1) (Nat.succ_pos n)
          (hQ_card (n + 1) (by omega)))
      atTop (𝓝 μ₀))
    (hPt_lim : Tendsto (fun n : ℕ ↦
        realRootEmpiricalMeasure
          ((derivative^[⌊t * ((n + 1 : ℕ) : ℝ)⌋₊]) (P (n + 1)))
          ((n + 1) - ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊)
          (Nat.sub_pos_of_lt ((Nat.floor_lt (by positivity)).mpr (by
            have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            nlinarith)))
          (iterated_derivative_splits_and_card_roots
            (hP_splits (n + 1) (by omega)) (hP_card (n + 1) (by omega))
            ((Nat.floor_lt (by positivity)).mpr (by
              have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
              nlinarith))).2)
      atTop (𝓝 μₜ)) :
    Tendsto (fun n : ℕ ↦
        realRootEmpiricalMeasure
          ((derivative^[⌊t * ((n + 1 : ℕ) : ℝ)⌋₊]) (Q (n + 1)))
          ((n + 1) - ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊)
          (Nat.sub_pos_of_lt ((Nat.floor_lt (by positivity)).mpr (by
            have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            nlinarith)))
          (iterated_derivative_splits_and_card_roots
            (hQ_splits (n + 1) (by omega)) (hQ_card (n + 1) (by omega))
            ((Nat.floor_lt (by positivity)).mpr (by
              have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
              nlinarith))).2)
      atTop (𝓝 μₜ) := by
  have hk_lt : ∀ n : ℕ, ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊ < n + 1 := fun n ↦
    (Nat.floor_lt (by positivity)).mpr (by
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      nlinarith)
  have hP0_levy := tendsto_levyDist_zero_of_tendsto_probabilityMeasure hP_lim
  have hQ0_levy := tendsto_levyDist_zero_of_tendsto_probabilityMeasure hQ_lim
  have hPt_levy := tendsto_levyDist_zero_of_tendsto_probabilityMeasure hPt_lim
  have hPQ0_levy : Tendsto (fun n : ℕ ↦
      ProbabilityTheory.levyDist
        (realRootEmpiricalMeasure (P (n + 1)) (n + 1) (Nat.succ_pos n)
          (hP_card (n + 1) (by omega)) : Measure ℝ)
        (realRootEmpiricalMeasure (Q (n + 1)) (n + 1) (Nat.succ_pos n)
          (hQ_card (n + 1) (by omega)) : Measure ℝ))
      atTop (𝓝 0) := by
    have hsum : Tendsto (fun n : ℕ ↦
        ProbabilityTheory.levyDist
          (realRootEmpiricalMeasure (P (n + 1)) (n + 1) (Nat.succ_pos n)
            (hP_card (n + 1) (by omega)) : Measure ℝ) (μ₀ : Measure ℝ) +
        ProbabilityTheory.levyDist
          (realRootEmpiricalMeasure (Q (n + 1)) (n + 1) (Nat.succ_pos n)
            (hQ_card (n + 1) (by omega)) : Measure ℝ) (μ₀ : Measure ℝ))
        atTop (𝓝 (0 + 0)) := hP0_levy.add hQ0_levy
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ levyDist_nonneg _ _) (fun n ↦ ?_)
    calc ProbabilityTheory.levyDist
          (realRootEmpiricalMeasure (P (n + 1)) (n + 1) (Nat.succ_pos n)
            (hP_card (n + 1) (by omega)) : Measure ℝ)
          (realRootEmpiricalMeasure (Q (n + 1)) (n + 1) (Nat.succ_pos n)
            (hQ_card (n + 1) (by omega)) : Measure ℝ)
        ≤ ProbabilityTheory.levyDist
            (realRootEmpiricalMeasure (P (n + 1)) (n + 1) (Nat.succ_pos n)
              (hP_card (n + 1) (by omega)) : Measure ℝ) (μ₀ : Measure ℝ) +
          ProbabilityTheory.levyDist (μ₀ : Measure ℝ)
            (realRootEmpiricalMeasure (Q (n + 1)) (n + 1) (Nat.succ_pos n)
              (hQ_card (n + 1) (by omega)) : Measure ℝ) :=
          levyDist_triangle _ _ _
      _ = ProbabilityTheory.levyDist
            (realRootEmpiricalMeasure (P (n + 1)) (n + 1) (Nat.succ_pos n)
              (hP_card (n + 1) (by omega)) : Measure ℝ) (μ₀ : Measure ℝ) +
          ProbabilityTheory.levyDist
            (realRootEmpiricalMeasure (Q (n + 1)) (n + 1) (Nat.succ_pos n)
              (hQ_card (n + 1) (by omega)) : Measure ℝ) (μ₀ : Measure ℝ) := by
          rw [levyDist_symm (μ₀ : Measure ℝ)]
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have hPQt_levy : Tendsto (fun n : ℕ ↦
      ProbabilityTheory.levyDist
        (realRootEmpiricalMeasure
          ((derivative^[⌊t * ((n + 1 : ℕ) : ℝ)⌋₊]) (P (n + 1)))
          ((n + 1) - ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊) (Nat.sub_pos_of_lt (hk_lt n))
          (iterated_derivative_splits_and_card_roots
            (hP_splits (n + 1) (by omega)) (hP_card (n + 1) (by omega))
            (hk_lt n)).2 : Measure ℝ)
        (realRootEmpiricalMeasure
          ((derivative^[⌊t * ((n + 1 : ℕ) : ℝ)⌋₊]) (Q (n + 1)))
          ((n + 1) - ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊) (Nat.sub_pos_of_lt (hk_lt n))
          (iterated_derivative_splits_and_card_roots
            (hQ_splits (n + 1) (by omega)) (hQ_card (n + 1) (by omega))
            (hk_lt n)).2 : Measure ℝ))
      atTop (𝓝 0) := by
    have hscaled : Tendsto (fun n : ℕ ↦
        (1 - t)⁻¹ * ProbabilityTheory.levyDist
          (realRootEmpiricalMeasure (P (n + 1)) (n + 1) (Nat.succ_pos n)
            (hP_card (n + 1) (by omega)) : Measure ℝ)
          (realRootEmpiricalMeasure (Q (n + 1)) (n + 1) (Nat.succ_pos n)
            (hQ_card (n + 1) (by omega)) : Measure ℝ))
        atTop (𝓝 ((1 - t)⁻¹ * 0)) := hPQ0_levy.const_mul (1 - t)⁻¹
    rw [mul_zero] at hscaled
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscaled
      (fun _ ↦ levyDist_nonneg _ _) (fun n ↦ ?_)
    have hlip := levyDist_iterated_derivative_empiricalMeasure_le
      (hP_splits (n + 1) (by omega)) (hQ_splits (n + 1) (by omega)) (by omega)
      (hP_card (n + 1) (by omega)) (hQ_card (n + 1) (by omega)) (hk_lt n)
      (iterated_derivative_splits_and_card_roots
        (hP_splits (n + 1) (by omega)) (hP_card (n + 1) (by omega)) (hk_lt n)).2
      (iterated_derivative_splits_and_card_roots
        (hQ_splits (n + 1) (by omega)) (hQ_card (n + 1) (by omega)) (hk_lt n)).2
    have hfloor_le : (⌊t * ((n + 1 : ℕ) : ℝ)⌋₊ : ℝ) ≤ t * ((n + 1 : ℕ) : ℝ) :=
      Nat.floor_le (by positivity)
    have hden_ge : (1 - t) * ((n + 1 : ℕ) : ℝ) ≤
        (((n + 1) - ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) := by
      rw [Nat.cast_sub (le_of_lt (hk_lt n))]
      linarith
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hratio_le : ((n + 1 : ℕ) : ℝ) / (((n + 1) - ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) ≤
        (1 - t)⁻¹ := by
      calc ((n + 1 : ℕ) : ℝ) / (((n + 1) - ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊ : ℕ) : ℝ)
          ≤ ((n + 1 : ℕ) : ℝ) / ((1 - t) * ((n + 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_left hn_pos.le (mul_pos h1t_pos hn_pos) hden_ge
        _ = (1 - t)⁻¹ := by
            field_simp [hn_pos.ne', h1t_pos.ne']
    exact hlip.trans (mul_le_mul_of_nonneg_right hratio_le (levyDist_nonneg _ _))
  refine tendsto_probabilityMeasure_of_tendsto_levyDist ?_
  have hsum : Tendsto (fun n : ℕ ↦
      ProbabilityTheory.levyDist
        (realRootEmpiricalMeasure
          ((derivative^[⌊t * ((n + 1 : ℕ) : ℝ)⌋₊]) (P (n + 1)))
          ((n + 1) - ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊) (Nat.sub_pos_of_lt (hk_lt n))
          (iterated_derivative_splits_and_card_roots
            (hP_splits (n + 1) (by omega)) (hP_card (n + 1) (by omega))
            (hk_lt n)).2 : Measure ℝ)
        (realRootEmpiricalMeasure
          ((derivative^[⌊t * ((n + 1 : ℕ) : ℝ)⌋₊]) (Q (n + 1)))
          ((n + 1) - ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊) (Nat.sub_pos_of_lt (hk_lt n))
          (iterated_derivative_splits_and_card_roots
            (hQ_splits (n + 1) (by omega)) (hQ_card (n + 1) (by omega))
            (hk_lt n)).2 : Measure ℝ) +
      ProbabilityTheory.levyDist
        (realRootEmpiricalMeasure
          ((derivative^[⌊t * ((n + 1 : ℕ) : ℝ)⌋₊]) (P (n + 1)))
          ((n + 1) - ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊) (Nat.sub_pos_of_lt (hk_lt n))
          (iterated_derivative_splits_and_card_roots
            (hP_splits (n + 1) (by omega)) (hP_card (n + 1) (by omega))
            (hk_lt n)).2 : Measure ℝ) (μₜ : Measure ℝ))
      atTop (𝓝 (0 + 0)) := hPQt_levy.add hPt_levy
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ levyDist_nonneg _ _) (fun n ↦ ?_)
  calc ProbabilityTheory.levyDist
        (realRootEmpiricalMeasure
          ((derivative^[⌊t * ((n + 1 : ℕ) : ℝ)⌋₊]) (Q (n + 1)))
          ((n + 1) - ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊) (Nat.sub_pos_of_lt (hk_lt n))
          (iterated_derivative_splits_and_card_roots
            (hQ_splits (n + 1) (by omega)) (hQ_card (n + 1) (by omega))
            (hk_lt n)).2 : Measure ℝ) (μₜ : Measure ℝ)
      ≤ ProbabilityTheory.levyDist
          (realRootEmpiricalMeasure
            ((derivative^[⌊t * ((n + 1 : ℕ) : ℝ)⌋₊]) (Q (n + 1)))
            ((n + 1) - ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊) (Nat.sub_pos_of_lt (hk_lt n))
            (iterated_derivative_splits_and_card_roots
              (hQ_splits (n + 1) (by omega)) (hQ_card (n + 1) (by omega))
              (hk_lt n)).2 : Measure ℝ)
          (realRootEmpiricalMeasure
            ((derivative^[⌊t * ((n + 1 : ℕ) : ℝ)⌋₊]) (P (n + 1)))
            ((n + 1) - ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊) (Nat.sub_pos_of_lt (hk_lt n))
            (iterated_derivative_splits_and_card_roots
              (hP_splits (n + 1) (by omega)) (hP_card (n + 1) (by omega))
              (hk_lt n)).2 : Measure ℝ) +
        ProbabilityTheory.levyDist
          (realRootEmpiricalMeasure
            ((derivative^[⌊t * ((n + 1 : ℕ) : ℝ)⌋₊]) (P (n + 1)))
            ((n + 1) - ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊) (Nat.sub_pos_of_lt (hk_lt n))
            (iterated_derivative_splits_and_card_roots
              (hP_splits (n + 1) (by omega)) (hP_card (n + 1) (by omega))
              (hk_lt n)).2 : Measure ℝ) (μₜ : Measure ℝ) :=
        levyDist_triangle _ _ _
    _ = ProbabilityTheory.levyDist
          (realRootEmpiricalMeasure
            ((derivative^[⌊t * ((n + 1 : ℕ) : ℝ)⌋₊]) (P (n + 1)))
            ((n + 1) - ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊) (Nat.sub_pos_of_lt (hk_lt n))
            (iterated_derivative_splits_and_card_roots
              (hP_splits (n + 1) (by omega)) (hP_card (n + 1) (by omega))
              (hk_lt n)).2 : Measure ℝ)
          (realRootEmpiricalMeasure
            ((derivative^[⌊t * ((n + 1 : ℕ) : ℝ)⌋₊]) (Q (n + 1)))
            ((n + 1) - ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊) (Nat.sub_pos_of_lt (hk_lt n))
            (iterated_derivative_splits_and_card_roots
              (hQ_splits (n + 1) (by omega)) (hQ_card (n + 1) (by omega))
              (hk_lt n)).2 : Measure ℝ) +
        ProbabilityTheory.levyDist
          (realRootEmpiricalMeasure
            ((derivative^[⌊t * ((n + 1 : ℕ) : ℝ)⌋₊]) (P (n + 1)))
            ((n + 1) - ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊) (Nat.sub_pos_of_lt (hk_lt n))
            (iterated_derivative_splits_and_card_roots
              (hP_splits (n + 1) (by omega)) (hP_card (n + 1) (by omega))
              (hk_lt n)).2 : Measure ℝ) (μₜ : Measure ℝ) := by
        rw [levyDist_symm]

end IteratedDerivativeAndProposition

end Papers.arxiv_2506_06263
